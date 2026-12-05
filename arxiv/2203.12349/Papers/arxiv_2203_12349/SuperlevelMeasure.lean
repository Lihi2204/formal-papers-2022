module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Measure
public import Papers.arxiv_2203_12349.WeightedBergman
public import TauCeti.Analysis.Green.Basic
public import TauCeti.MeasureTheory.Function.Coarea.Integral

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Order.Separable
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Green.Orientation
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Superlevel Sets, Nullity, and Coarea Bounds (Section 2)

Foundational Section 2 infrastructure for Aleksei Kulikov, *Functionals with extrema at reproducing
kernels* (`arXiv:2203.12349`):

1. **Superlevel weights and hyperbolic distribution function**: `superlevelWeight`
   $u(z) = |f(z)|^a (1 - |z|^2)^b$, `superlevelSet` $A_t = \{z \in \mathbb{D} : u(z) > t\}$, and
   `hypDistFun` $\mu(t) = m(A_t)$, with compactness, finiteness, and maximum attainment under
   uniform boundary decay.
2. **Harmonicity of $\log|f|$ and Laplacian of $\log u$**: `laplacian_log_norm_eq_zero`,
   `laplacian_log_one_sub_norm_sq`, `contDiffAt_log_superlevelWeight`, and
   `curl_neg_grad_log_superlevelWeight`.
3. **Measure-zero level sets and continuity of $\mu(t)$ (`main.tex:350`)**:
   `volume_levelSet_eq_zero`, `hypMeasure_levelSet_eq_zero`, and `continuousOn_hypDistFun`.
4. **Weighted coarea derivative bound (`\eqref{derivative}`)**:
   `hypMeasure_preimage_inter_fderiv_ne_zero` and `ae_hyp_levelIntegral_le_ofReal_neg_deriv`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `superlevelWeight`, `superlevelSet`, `hypDistFun`, `bddAbove_superlevelWeight_of_decay`,
  `exists_isMaxOn_superlevelWeight_of_decay`, `hypDistFun_pos_of_lt_sSup`
* `laplacian_log_norm_eq_zero`, `laplacian_log_one_sub_norm_sq`,
  `curl_neg_grad_log_superlevelWeight`
* `volume_levelSet_eq_zero`, `hypMeasure_levelSet_eq_zero`, `continuousOn_hypDistFun`
* `hypMeasure_preimage_inter_fderiv_ne_zero`, `ae_hyp_levelIntegral_le_ofReal_neg_deriv`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`), Section 2 (lines 257--308) and
  Section 3 (line 350): `superlevelWeight`, `hypDistFun`, `laplacian_log_norm_eq_zero`,
  `volume_levelSet_eq_zero`, `continuousOn_hypDistFun`, `ae_hyp_levelIntegral_le_ofReal_neg_deriv`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349

/-! ### 1. Superlevel Weights, Compact Containment, and Distribution Function -/

section SuperlevelSetup

/-- The superlevel weight $u(z) = |f(z)|^a (1 - |z|^2)^b$ on $\mathbb{C}$. -/
def superlevelWeight (f : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  ‖f z‖ ^ a * (1 - ‖z‖ ^ 2) ^ b

/-- Definitional expansion of `superlevelWeight`. -/
theorem superlevelWeight_def (f : ℂ → ℂ) (a b : ℝ) (z : ℂ) :
    superlevelWeight f a b z = ‖f z‖ ^ a * (1 - ‖z‖ ^ 2) ^ b := rfl

/-- Nonnegativity of `superlevelWeight` on `Metric.ball (0 : ℂ) 1`. -/
theorem superlevelWeight_nonneg {f : ℂ → ℂ} {a b : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ superlevelWeight f a b z := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  exact mul_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) a) (Real.rpow_nonneg h1z b)

/-- Continuity of `superlevelWeight f a b` on `Metric.ball (0 : ℂ) 1` when `f` is holomorphic on
`ball 0 1` and `0 ≤ a`, `0 ≤ b`. -/
theorem continuousOn_superlevelWeight {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ContinuousOn (superlevelWeight f a b) (ball (0 : ℂ) 1) := by
  refine (hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr ha).mul ?_
  exact (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
    Or.inl (by
      change 1 - ‖z‖ ^ 2 ≠ 0
      exact ne_of_gt (by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]))

/-- The superlevel set $A_t = \{z \in \mathbb{D} : u(z) > t\}$. -/
def superlevelSet (f : ℂ → ℂ) (a b t : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | t < superlevelWeight f a b z}

/-- Definitional expansion of `superlevelSet`. -/
theorem superlevelSet_def (f : ℂ → ℂ) (a b t : ℝ) :
    superlevelSet f a b t = {z ∈ ball (0 : ℂ) 1 | t < superlevelWeight f a b z} := rfl

/-- For `t > 0` and uniform boundary decay, `{z ∈ ball 0 1 | t ≤ u z}` is contained in a closed
sub-disc `closedBall 0 R` (`0 ≤ R < 1`). -/
theorem exists_closedBall_superset_of_decay {f : ℂ → ℂ} {a b t : ℝ} (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ {z ∈ ball (0 : ℂ) 1 | t ≤ superlevelWeight f a b z} ⊆
      closedBall (0 : ℂ) R := by
  obtain ⟨r, hr1, hr⟩ := hdecay t ht
  refine ⟨max r 0, le_max_right _ _, max_lt hr1 zero_lt_one, fun z ⟨hzb, htz⟩ ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  have hlt' : superlevelWeight f a b z < t := hr z hzb ((le_max_left r 0).trans hlt.le)
  linarith

/-- `{z ∈ ball 0 1 | t < u z}` is open in `ℂ`. -/
theorem isOpen_superlevelSet {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (t : ℝ) :
    IsOpen (superlevelSet f a b t) :=
  (continuousOn_superlevelWeight ha hb hf).isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := t))

/-- Under uniform boundary decay, `{z ∈ ball 0 1 | t ≤ u z}` is compact for `t > 0`. -/
theorem isCompact_ge_levelSet_of_decay {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    IsCompact {z ∈ ball (0 : ℂ) 1 | t ≤ superlevelWeight f a b z} := by
  obtain ⟨R, _, hR1, hsub⟩ := exists_closedBall_superset_of_decay ht hdecay
  have hclosed_in : IsClosed {z ∈ closedBall (0 : ℂ) R | t ≤ superlevelWeight f a b z} := by
    have hcont : ContinuousOn (superlevelWeight f a b) (closedBall (0 : ℂ) R) :=
      (continuousOn_superlevelWeight ha hb hf).mono (closedBall_subset_ball hR1)
    exact hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
  have heq : {z ∈ ball (0 : ℂ) 1 | t ≤ superlevelWeight f a b z} =
      {z ∈ closedBall (0 : ℂ) R | t ≤ superlevelWeight f a b z} := by
    ext z; constructor
    · intro hz; exact ⟨hsub hz, hz.2⟩
    · intro hz; exact ⟨closedBall_subset_ball hR1 hz.1, hz.2⟩
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed_in (fun _ hz ↦ hz.1)

/-- Under uniform boundary decay, the level set `{z ∈ ball 0 1 | u z = t}` is compact for
`t > 0`. -/
theorem isCompact_levelSet_of_decay {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    IsCompact {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t} := by
  have hge := isCompact_ge_levelSet_of_decay ha hb hf ht hdecay
  obtain ⟨R, _, hR1, hsub⟩ := exists_closedBall_superset_of_decay ht hdecay
  have hle_closed : IsClosed {z ∈ closedBall (0 : ℂ) R | superlevelWeight f a b z ≤ t} :=
    ((continuousOn_superlevelWeight ha hb hf).mono
      (closedBall_subset_ball hR1)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have heq' : {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t} =
      {z ∈ ball (0 : ℂ) 1 | t ≤ superlevelWeight f a b z} ∩
        {z ∈ closedBall (0 : ℂ) R | superlevelWeight f a b z ≤ t} := by
    ext z; constructor
    · intro ⟨hz, h⟩; exact ⟨⟨hz, h.ge⟩, ⟨hsub ⟨hz, h.ge⟩, h.le⟩⟩
    · intro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩; exact ⟨hz, le_antisymm h2 h1⟩
  rw [heq']
  exact hge.inter_right hle_closed

/-- Uniform boundary decay implies `superlevelWeight f a b` is bounded above on
`Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_superlevelWeight_of_decay {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    BddAbove (superlevelWeight f a b '' ball (0 : ℂ) 1) := by
  obtain ⟨R, _, hR1, hsub⟩ := exists_closedBall_superset_of_decay zero_lt_one hdecay
  have hcont : ContinuousOn (superlevelWeight f a b) (closedBall (0 : ℂ) R) :=
    (continuousOn_superlevelWeight ha hb hf).mono (closedBall_subset_ball hR1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases h1 : 1 ≤ superlevelWeight f a b z
  · exact ((le_abs_self _).trans (hM z (hsub ⟨hz, h1⟩))).trans (le_max_left _ _)
  · exact (not_le.mp h1).le.trans (le_max_right _ _)

/-- Whenever `0 < sSup (u '' ball 0 1)`, `superlevelWeight f a b` attains its maximum on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_isMaxOn_superlevelWeight_of_decay {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε)
    (hpos : 0 < sSup (superlevelWeight f a b '' ball (0 : ℂ) 1)) :
    ∃ z₀ ∈ ball (0 : ℂ) 1, IsMaxOn (superlevelWeight f a b) (ball (0 : ℂ) 1) z₀ ∧
      superlevelWeight f a b z₀ = sSup (superlevelWeight f a b '' ball (0 : ℂ) 1) := by
  have hbdd := bddAbove_superlevelWeight_of_decay ha hb hf hdecay
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_gt⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨0, mem_ball_self zero_lt_one⟩) (half_lt_self hpos)
  set K := {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z₁ ≤ superlevelWeight f a b z}
  have hK_cpt : IsCompact K :=
    isCompact_ge_levelSet_of_decay ha hb hf ((half_pos hpos).trans hz₁_gt) hdecay
  have hK_ne : K.Nonempty := ⟨z₁, hz₁, le_rfl⟩
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
  obtain ⟨z₀, hz₀K, hz₀_max⟩ :=
    hK_cpt.exists_isMaxOn hK_ne ((continuousOn_superlevelWeight ha hb hf).mono hK_sub)
  refine ⟨z₀, hz₀K.1, fun z hz ↦ ?_, ?_⟩
  · by_cases hzK : z ∈ K
    · exact hz₀_max hzK
    · have hz_lt : superlevelWeight f a b z < superlevelWeight f a b z₁ :=
        not_le.mp fun h ↦ hzK ⟨hz, h⟩
      exact hz_lt.le.trans (hz₀_max ⟨hz₁, le_rfl⟩)
  · refine le_antisymm (le_csSup hbdd ⟨z₀, hz₀K.1, rfl⟩) ?_
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_ball_self zero_lt_one⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzK : z ∈ K
    · exact hz₀_max hzK
    · exact (not_le.mp fun h ↦ hzK ⟨hz, h⟩).le.trans (hz₀_max ⟨hz₁, le_rfl⟩)

/-- The hyperbolic distribution function $\mu(t) = m(A_t)$ of $u(z) = |f(z)|^a (1 - |z|^2)^b$. -/
def hypDistFun (f : ℂ → ℂ) (a b t : ℝ) : ℝ :=
  hypMeasure.real (superlevelSet f a b t)

/-- Definitional expansion of `hypDistFun`. -/
theorem hypDistFun_def (f : ℂ → ℂ) (a b t : ℝ) :
    hypDistFun f a b t = hypMeasure.real (superlevelSet f a b t) := rfl

/-- Nonnegativity of `hypDistFun`. -/
theorem hypDistFun_nonneg (f : ℂ → ℂ) (a b t : ℝ) : 0 ≤ hypDistFun f a b t :=
  measureReal_nonneg

/-- Finiteness of `hypMeasure (superlevelSet f a b t)` for `t > 0` under uniform decay. -/
theorem hypMeasure_superlevelSet_ne_top_of_decay {f : ℂ → ℂ} {a b t : ℝ} (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    hypMeasure (superlevelSet f a b t) ≠ ⊤ := by
  obtain ⟨R, hR0, hR1, hsub⟩ := exists_closedBall_superset_of_decay ht hdecay
  have hle : hypMeasure (superlevelSet f a b t) ≤ hypMeasure (closedBall (0 : ℂ) R) :=
    measure_mono fun z hz ↦ hsub ⟨hz.1, hz.2.le⟩
  rw [hypMeasure_closedBall_zero hR0 hR1] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Antitonicity of `hypDistFun f a b` on `(0, ∞)` under uniform decay. -/
theorem antitoneOn_hypDistFun {f : ℂ → ℂ} {a b : ℝ}
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    AntitoneOn (hypDistFun f a b) (Ioi 0) := fun _ ht₁ _ _ h12 ↦
  measureReal_mono (fun _ hz ↦ ⟨hz.1, h12.trans_lt hz.2⟩)
    (hypMeasure_superlevelSet_ne_top_of_decay ht₁ hdecay)

/-- Positivity of `hypDistFun f a b t` whenever `0 < t < sSup (u '' ball 0 1)`. -/
theorem hypDistFun_pos_of_lt_sSup {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε)
    (ht : 0 < t) (ht₀ : t < sSup (superlevelWeight f a b '' ball (0 : ℂ) 1)) :
    0 < hypDistFun f a b t := by
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hgt⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨0, mem_ball_self zero_lt_one⟩) ht₀
  have hopen := isOpen_superlevelSet ha hb hf t
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen z₀ ⟨hz₀, hgt⟩
  have hvol_pos : 0 < volume (ball z₀ δ) :=
    isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self hδ_pos⟩
  have hhyp_pos : 0 < hypMeasure (superlevelSet f a b t) := by
    refine lt_of_lt_of_le ?_ (measure_mono hδ_ball)
    rw [hypMeasure_apply isOpen_ball.measurableSet]
    have hsub : ball z₀ δ ⊆ ball (0 : ℂ) 1 := hδ_ball.trans (fun _ hz ↦ hz.1)
    rw [inter_eq_left.mpr hsub]
    refine (lintegral_pos_iff_support ?_).mpr ?_
    · refine ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul ?_))
      exact (measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 2
    · have hsub_supp : ball z₀ δ ⊆
          Function.support fun z : ℂ ↦
            ENNReal.ofReal (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) := by
        intro z hz
        have h1z : 0 < 1 - ‖z‖ ^ 2 := by
          nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp (hsub hz)]
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact div_pos zero_lt_one (mul_pos Real.pi_pos (sq_pos_of_pos h1z))
      refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
      rw [Measure.restrict_apply_self volume (ball z₀ δ)]
      exact hvol_pos
  exact ENNReal.toReal_pos hhyp_pos.ne' (hypMeasure_superlevelSet_ne_top_of_decay ht hdecay)

/-- `hypDistFun f a b t = 0` whenever `sSup (u '' ball 0 1) ≤ t`. -/
theorem hypDistFun_eq_zero_of_sSup_le {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε)
    (ht : sSup (superlevelWeight f a b '' ball (0 : ℂ) 1) ≤ t) :
    hypDistFun f a b t = 0 := by
  have hbdd := bddAbove_superlevelWeight_of_decay ha hb hf hdecay
  have hempty : superlevelSet f a b t = ∅ := by
    ext z; simp only [superlevelSet_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro hz
    exact (le_csSup hbdd ⟨z, hz, rfl⟩).trans ht
  simp [hypDistFun_def, hempty]

end SuperlevelSetup

/-! ### 2. Smoothness and Laplacian of $\log u$ -/

section Laplacian

private lemma hasFDerivAt_norm_sq_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      (((2 : ℝ) * z.re) • Complex.reCLM + ((2 : ℝ) * z.im) • Complex.imCLM) z := by
  have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 := by
    funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  have hre := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have him := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  refine (hre.add him).congr_fderiv ?_
  ext v; simp [Complex.reCLM_apply, Complex.imCLM_apply]

private lemma hasFDerivAt_log_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log ‖f w‖)
      ((deriv f z / f z).re • Complex.reCLM + (-(deriv f z / f z).im) • Complex.imCLM) z := by
  have hf_diff : DifferentiableAt ℂ f z := hf.differentiableAt
  have hf_rderiv : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv f z)).restrictScalars ℝ) z := hf_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hsq : HasFDerivAt (fun w ↦ ‖f w‖ ^ 2)
      ((((2 : ℝ) * (f z).re) • Complex.reCLM + ((2 : ℝ) * (f z).im) • Complex.imCLM).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ)) z :=
    (hasFDerivAt_norm_sq_complex (f z)).comp z hf_rderiv
  have hpos : 0 < ‖f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfz)
  have hlog := hsq.log hpos.ne'
  have hhalf : HasFDerivAt (fun w ↦ (2 : ℝ)⁻¹ * Real.log (‖f w‖ ^ 2)) _ z :=
    hlog.const_mul (2 : ℝ)⁻¹
  have hev : (fun w ↦ (2 : ℝ)⁻¹ * Real.log (‖f w‖ ^ 2)) =ᶠ[𝓝 z] (fun w ↦ Real.log ‖f w‖) := by
    filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  refine (hhalf.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, add_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, smul_eq_mul]
  rw [Complex.div_re, Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hden : (f z).re * (f z).re + (f z).im * (f z).im ≠ 0 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact hpos.ne'
  simp only [Complex.mul_re, Complex.mul_im]
  field_simp [hden]
  ring

/-- **Harmonicity of $\log|f|$**: wherever $f$ is analytic and nonvanishing, the real Laplacian of
`w₁ z = Real.log ‖f z‖` vanishes (`∂_x(∂_x w₁) + ∂_y(∂_y w₁) = 0`). -/
theorem laplacian_log_norm_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    let X₁ : ℂ → ℝ := fun w ↦ fderiv ℝ (fun ζ ↦ Real.log ‖f ζ‖) w 1
    let Y₁ : ℂ → ℝ := fun w ↦ fderiv ℝ (fun ζ ↦ Real.log ‖f ζ‖) w Complex.I
    fderiv ℝ X₁ z 1 + fderiv ℝ Y₁ z Complex.I = 0 := by
  intro X₁ Y₁
  let h : ℂ → ℂ := fun w ↦ deriv f w / f w
  have hh_diff : DifferentiableAt ℂ h z :=
    (hf.deriv.differentiableAt).div hf.differentiableAt hfz
  have hev_ne : ∀ᶠ w in 𝓝 z, f w ≠ 0 ∧ AnalyticAt ℂ f w :=
    (hf.continuousAt.eventually_ne hfz).and hf.eventually_analyticAt
  have hX₁_eq : X₁ =ᶠ[𝓝 z] fun w ↦ (h w).re := by
    filter_upwards [hev_ne] with w ⟨hw0, hwa⟩
    dsimp [X₁, h]
    rw [(hasFDerivAt_log_norm_of_analyticAt hwa hw0).fderiv]
    simp
  have hY₁_eq : Y₁ =ᶠ[𝓝 z] fun w ↦ -(h w).im := by
    filter_upwards [hev_ne] with w ⟨hw0, hwa⟩
    dsimp [Y₁, h]
    rw [(hasFDerivAt_log_norm_of_analyticAt hwa hw0).fderiv]
    simp
  have hh_r : HasFDerivAt h ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv h z)).restrictScalars ℝ) z := hh_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hre_deriv := (Complex.reCLM.hasFDerivAt (x := h z)).comp z hh_r
  have him_deriv := ((-Complex.imCLM).hasFDerivAt (x := h z)).comp z hh_r
  rw [hX₁_eq.fderiv_eq, hY₁_eq.fderiv_eq,
    show (fun w ↦ (h w).re) = ⇑Complex.reCLM ∘ h from rfl,
    show (fun w ↦ -(h w).im) = ⇑(-Complex.imCLM) ∘ h from rfl,
    hre_deriv.fderiv, him_deriv.fderiv]
  simp [Complex.reCLM_apply, Complex.imCLM_apply]

private lemma hasFDerivAt_log_one_sub_norm_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (fun w : ℂ ↦ Real.log (1 - ‖w‖ ^ 2))
      (((-2 : ℝ) * z.re / (1 - ‖z‖ ^ 2)) • Complex.reCLM +
        ((-2 : ℝ) * z.im / (1 - ‖z‖ ^ 2)) • Complex.imCLM) z := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hsub := ((hasFDerivAt_norm_sq_complex z).const_sub 1).log hpos.ne'
  refine hsub.congr_fderiv ?_
  ext v
  simp only [neg_apply, add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  ring

/-- **Hyperbolic Laplacian of $\log(1 - |z|^2)$**: for `z ∈ ball 0 1`, the real Laplacian of
`w₂ z = Real.log (1 - ‖z‖^2)` equals `-4 / (1 - ‖z‖^2)^2`. -/
theorem laplacian_log_one_sub_norm_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let X₂ : ℂ → ℝ := fun w ↦ fderiv ℝ (fun ζ ↦ Real.log (1 - ‖ζ‖ ^ 2)) w 1
    let Y₂ : ℂ → ℝ := fun w ↦ fderiv ℝ (fun ζ ↦ Real.log (1 - ‖ζ‖ ^ 2)) w Complex.I
    fderiv ℝ X₂ z 1 + fderiv ℝ Y₂ z Complex.I = -4 / (1 - ‖z‖ ^ 2) ^ 2 := by
  intro X₂ Y₂
  have hX₂_eq : X₂ =ᶠ[𝓝 z] fun w : ℂ ↦ -2 * w.re / (1 - ‖w‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    dsimp [X₂]
    rw [(hasFDerivAt_log_one_sub_norm_sq hw).fderiv]
    simp
  have hY₂_eq : Y₂ =ᶠ[𝓝 z] fun w : ℂ ↦ -2 * w.im / (1 - ‖w‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    dsimp [Y₂]
    rw [(hasFDerivAt_log_one_sub_norm_sq hw).fderiv]
    simp
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hd_den : HasFDerivAt (fun w : ℂ ↦ 1 - ‖w‖ ^ 2)
      (-(((2 : ℝ) * z.re) • Complex.reCLM + ((2 : ℝ) * z.im) • Complex.imCLM)) z :=
    (hasFDerivAt_norm_sq_complex z).const_sub 1
  have hd_inv := (hasFDerivAt_inv hpos.ne').comp z hd_den
  have hd_X' := HasFDerivAt.mul ((Complex.reCLM.hasFDerivAt (x := z)).const_mul (-2 : ℝ)) hd_inv
  have hd_Y' := HasFDerivAt.mul ((Complex.imCLM.hasFDerivAt (x := z)).const_mul (-2 : ℝ)) hd_inv
  rw [hX₂_eq.fderiv_eq, hY₂_eq.fderiv_eq,
    show (fun w : ℂ ↦ -2 * w.re / (1 - ‖w‖ ^ 2)) =
      (fun y : ℂ ↦ (-2 : ℝ) * Complex.reCLM y) * (fun x : ℝ ↦ x⁻¹) ∘ fun w : ℂ ↦ 1 - ‖w‖ ^ 2 by
        ext w; simp [div_eq_mul_inv],
    show (fun w : ℂ ↦ -2 * w.im / (1 - ‖w‖ ^ 2)) =
      (fun y : ℂ ↦ (-2 : ℝ) * Complex.imCLM y) * (fun x : ℝ ↦ x⁻¹) ∘ fun w : ℂ ↦ 1 - ‖w‖ ^ 2 by
        ext w; simp [div_eq_mul_inv],
    hd_X'.fderiv, hd_Y'.fderiv]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp [hpos.ne']
  rw [hsq]
  ring

/-- Openness of `{z ∈ ball 0 1 | c < superlevelWeight f a b z}` for holomorphic `f` and `0 ≤ a`. -/
theorem isOpen_ball_inter_gt {f : ℂ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    IsOpen {z ∈ ball (0 : ℂ) 1 | c < superlevelWeight f a b z} := by
  have hcont : ContinuousOn (superlevelWeight f a b) (ball (0 : ℂ) 1) :=
    (hf.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr ha)).mul
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun ξ hξ ↦
        Or.inl (by
          change 1 - ‖ξ‖ ^ 2 ≠ 0
          exact ne_of_gt (by nlinarith [_root_.norm_nonneg ξ, mem_ball_zero_iff.mp hξ])))
  exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := c))

/-- Smoothness (`ContDiffOn ℝ ∞`) of `superlevelWeight f a b` on `{z ∈ ball 0 1 | c < u z}` for
`c > 0`, `0 ≤ a`, and holomorphic `f`. -/
theorem contDiffOn_superlevelWeight_of_pos {f : ℂ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ContDiffOn ℝ ∞ (superlevelWeight f a b)
      {z ∈ ball (0 : ℂ) 1 | c < superlevelWeight f a b z} := by
  intro z hz
  have hzb : z ∈ ball (0 : ℂ) 1 := hz.1
  have huc : c < superlevelWeight f a b z := hz.2
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hzb]
  have hCD_ball : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1) :=
    ((hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hCD_fz : ContDiffAt ℝ ∞ f z := (hCD_ball z hzb).contDiffAt (isOpen_ball.mem_nhds hzb)
  have hCD_b : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ b) z := by
    have hnormsq : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 2) z := by
      have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 := by
        funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (Complex.reCLM.contDiff.contDiffAt.pow 2).add
        (Complex.imCLM.contDiff.contDiffAt.pow 2)
    exact (contDiffAt_const.sub hnormsq).rpow_const_of_ne h1z.ne'
  have hCD_a : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖f w‖ ^ a) z := by
    rcases ha.eq_or_lt with rfl | _
    · simpa using contDiffAt_const
    · have hnz : f z ≠ 0 := by
        intro h0
        have hu0 : superlevelWeight f a b z = 0 := by
          rw [superlevelWeight_def, h0, norm_zero, Real.zero_rpow (by positivity), zero_mul]
        linarith
      have hsq_pos : ‖f z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hnz)).ne'
      have heq : (fun w : ℂ ↦ ‖f w‖ ^ a) = fun w ↦ (‖f w‖ ^ 2) ^ (a / 2) := by
        funext w
        rw [← Real.rpow_natCast ‖f w‖ 2, ← Real.rpow_mul (_root_.norm_nonneg _)]
        congr 1; norm_num; ring
      rw [heq]
      have hnormsq_f : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖f w‖ ^ 2) z := by
        have heq2 : (fun w : ℂ ↦ ‖f w‖ ^ 2) = fun w ↦ (f w).re ^ 2 + (f w).im ^ 2 := by
          funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [heq2]
        exact ((Complex.reCLM.contDiff.contDiffAt.comp z hCD_fz).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp z hCD_fz).pow 2)
      exact hnormsq_f.rpow_const_of_ne hsq_pos
  exact (hCD_a.mul hCD_b).contDiffWithinAt

/-- Smoothness (`ContDiffAt ℝ ∞`) of `Real.log ∘ superlevelWeight f a b` on
`{w ∈ ball 0 1 | c < u w}` for `c > 0`, `0 ≤ a`, and holomorphic `f`. -/
theorem contDiffAt_log_superlevelWeight {f : ℂ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ {w ∈ ball (0 : ℂ) 1 | c < superlevelWeight f a b w}) :
    ContDiffAt ℝ ∞ (fun w ↦ Real.log (superlevelWeight f a b w)) z := by
  have hopen := isOpen_ball_inter_gt (b := b) (c := c) ha hf
  have hcd_at := (contDiffOn_superlevelWeight_of_pos ha hc hf z hz).contDiffAt (hopen.mem_nhds hz)
  exact hcd_at.log (hc.trans hz.2).ne'

private lemma fderiv_eventuallyEq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : E → F} {z : E}
    (h : g₁ =ᶠ[𝓝 z] g₂) : fderiv ℝ g₁ =ᶠ[𝓝 z] fderiv ℝ g₂ := by
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.eventually_nhds_iff.mp h
  filter_upwards [hV_open.mem_nhds hzV] with ζ hζ
  have hζ' : g₁ =ᶠ[𝓝 ζ] g₂ := _root_.eventually_nhds_iff.mpr ⟨V, hV_sub, hV_open, hζ⟩
  exact hζ'.fderiv_eq

/-- For `w = Real.log ∘ superlevelWeight f a b`, `curl (-∂_y w) (∂_x w) = -4 * b / (1 - |z|^2)^2`
where `u z > c > 0`. -/
theorem curl_neg_grad_log_superlevelWeight {f : ℂ → ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ {w ∈ ball (0 : ℂ) 1 | c < superlevelWeight f a b w}) :
    let w : ℂ → ℝ := fun ζ ↦ Real.log (superlevelWeight f a b ζ)
    let X : ℂ → ℝ := fun ζ ↦ fderiv ℝ w ζ 1
    let Y : ℂ → ℝ := fun ζ ↦ fderiv ℝ w ζ Complex.I
    TauCeti.Green.curl (-Y) X z = -4 * b / (1 - ‖z‖ ^ 2) ^ 2 := by
  intro w X Y
  have hopen := isOpen_ball_inter_gt (b := b) (c := c) ha hf
  have hzb : z ∈ ball (0 : ℂ) 1 := hz.1
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hzb]
  have hw2 : ContDiffAt ℝ ∞ (fun ζ ↦ Real.log (1 - ‖ζ‖ ^ 2)) z := by
    have hns : ContDiffAt ℝ ∞ (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) z := by
      have heq : (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) = fun ζ ↦ ζ.re ^ 2 + ζ.im ^ 2 := by
        funext ζ; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (Complex.reCLM.contDiff.contDiffAt.pow 2).add
        (Complex.imCLM.contDiff.contDiffAt.pow 2)
    exact (contDiffAt_const.sub hns).log h1z.ne'
  let X₂ : ℂ → ℝ := fun ζ ↦ fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ 1
  let Y₂ : ℂ → ℝ := fun ζ ↦ fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ Complex.I
  have h11 : ((1 : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := by norm_num
  have hdiff_X₂ : DifferentiableAt ℝ X₂ z :=
    ((hw2.fderiv_right (m := 1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hdiff_Y₂ : DifferentiableAt ℝ Y₂ z :=
    ((hw2.fderiv_right (m := 1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hlap₂ := laplacian_log_one_sub_norm_sq hzb
  have hcurl_def : TauCeti.Green.curl (-Y) X z = fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by
    have hw_cd := contDiffAt_log_superlevelWeight ha hc hf hz
    have hY_diff : DifferentiableAt ℝ Y z :=
      ((hw_cd.fderiv_right (m := 1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hY_neg : fderiv ℝ (-Y) z Complex.I = -fderiv ℝ Y z Complex.I := by
      rw [fderiv_neg]; rfl
    change fderiv ℝ X z 1 - fderiv ℝ (-Y) z Complex.I = _
    rw [hY_neg, sub_neg_eq_add]
  rw [hcurl_def]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hev : w =ᶠ[𝓝 z] fun ζ ↦ b * Real.log (1 - ‖ζ‖ ^ 2) := by
      filter_upwards [hopen.mem_nhds hz] with ζ hζ
      dsimp [w]; rw [superlevelWeight_def, Real.rpow_zero, one_mul, Real.log_rpow]
      nlinarith [_root_.norm_nonneg ζ, mem_ball_zero_iff.mp hζ.1]
    have hfev := fderiv_eventuallyEq_of_eventuallyEq hev
    have hX : X =ᶠ[𝓝 z] fun ζ ↦ b * X₂ ζ := by
      filter_upwards [hfev, isOpen_ball.mem_nhds hzb] with ζ hζ hζb
      have hdiff2 := hasFDerivAt_log_one_sub_norm_sq hζb
      change fderiv ℝ w ζ 1 = b * fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ 1
      rw [hζ, (hdiff2.const_mul b).fderiv, hdiff2.fderiv]
      simp
    have hY : Y =ᶠ[𝓝 z] fun ζ ↦ b * Y₂ ζ := by
      filter_upwards [hfev, isOpen_ball.mem_nhds hzb] with ζ hζ hζb
      have hdiff2 := hasFDerivAt_log_one_sub_norm_sq hζb
      change fderiv ℝ w ζ Complex.I = b * fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ Complex.I
      rw [hζ, (hdiff2.const_mul b).fderiv, hdiff2.fderiv]
      simp
    rw [hX.fderiv_eq, hY.fderiv_eq, (hdiff_X₂.hasFDerivAt.const_mul b).fderiv,
      (hdiff_Y₂.hasFDerivAt.const_mul b).fderiv]
    simp only [smul_apply, smul_eq_mul]
    calc
      b * fderiv ℝ X₂ z 1 + b * fderiv ℝ Y₂ z Complex.I =
          b * (fderiv ℝ X₂ z 1 + fderiv ℝ Y₂ z Complex.I) := by ring
      _ = b * (-4 / (1 - ‖z‖ ^ 2) ^ 2) := by rw [hlap₂]
      _ = -4 * b / (1 - ‖z‖ ^ 2) ^ 2 := by ring
  · have hf_an : AnalyticAt ℂ f z := hf.analyticAt (isOpen_ball.mem_nhds hzb)
    have hfz_ne : f z ≠ 0 := by
      intro h0
      have hu0 : superlevelWeight f a b z = 0 := by
        rw [superlevelWeight_def, h0, norm_zero, Real.zero_rpow ha_pos.ne', zero_mul]
      linarith [hc.trans hz.2]
    have hw1 : ContDiffAt ℝ ∞ (fun ζ ↦ Real.log ‖f ζ‖) z := by
      have hCD_ball : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1) :=
        ((hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
      have hCD_fz : ContDiffAt ℝ ∞ f z := (hCD_ball z hzb).contDiffAt (isOpen_ball.mem_nhds hzb)
      have hsq_pos : ‖f z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hfz_ne)).ne'
      have hnormsq_f : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖f w‖ ^ 2) z := by
        have heq2 : (fun w : ℂ ↦ ‖f w‖ ^ 2) = fun w ↦ (f w).re ^ 2 + (f w).im ^ 2 := by
          funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [heq2]
        exact ((Complex.reCLM.contDiff.contDiffAt.comp z hCD_fz).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp z hCD_fz).pow 2)
      have hev1 : (fun ζ ↦ (2 : ℝ)⁻¹ * Real.log (‖f ζ‖ ^ 2)) =ᶠ[𝓝 z] fun ζ ↦ Real.log ‖f ζ‖ := by
        filter_upwards [hf_an.continuousAt.eventually_ne hfz_ne] with ζ hζ
        rw [Real.log_pow, Nat.cast_ofNat]; ring
      exact (contDiffAt_const.mul (hnormsq_f.log hsq_pos)).congr_of_eventuallyEq hev1.symm
    let X₁ : ℂ → ℝ := fun ζ ↦ fderiv ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ 1
    let Y₁ : ℂ → ℝ := fun ζ ↦ fderiv ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ Complex.I
    have hdiff_X₁ : DifferentiableAt ℝ X₁ z :=
      ((hw1.fderiv_right (m := 1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdiff_Y₁ : DifferentiableAt ℝ Y₁ z :=
      ((hw1.fderiv_right (m := 1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hlap₁ := laplacian_log_norm_eq_zero hf_an hfz_ne
    have hev : w =ᶠ[𝓝 z] fun ζ ↦ a * Real.log ‖f ζ‖ + b * Real.log (1 - ‖ζ‖ ^ 2) := by
      filter_upwards [hopen.mem_nhds hz] with ζ hζ
      have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [_root_.norm_nonneg ζ, mem_ball_zero_iff.mp hζ.1]
      have hfζ_ne : f ζ ≠ 0 := by
        intro h0
        have hu0 : superlevelWeight f a b ζ = 0 := by
          rw [superlevelWeight_def, h0, norm_zero, Real.zero_rpow ha_pos.ne', zero_mul]
        linarith [hc.trans hζ.2]
      have hpow1 : 0 < ‖f ζ‖ ^ a := Real.rpow_pos_of_pos (norm_pos_iff.mpr hfζ_ne) a
      have hpow2 : 0 < (1 - ‖ζ‖ ^ 2) ^ b := Real.rpow_pos_of_pos h1ζ b
      dsimp [w]
      rw [superlevelWeight_def, Real.log_mul hpow1.ne' hpow2.ne',
        Real.log_rpow (norm_pos_iff.mpr hfζ_ne), Real.log_rpow h1ζ]
    have hfev := fderiv_eventuallyEq_of_eventuallyEq hev
    have hgood : ∀ᶠ ζ in 𝓝 z,
        fderiv ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ =
          ((deriv f ζ / f ζ).re • Complex.reCLM + (-(deriv f ζ / f ζ).im) • Complex.imCLM) ∧
        DifferentiableAt ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ ∧
        DifferentiableAt ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ := by
      filter_upwards [(hf_an.continuousAt.eventually_ne hfz_ne).and hf_an.eventually_analyticAt,
        isOpen_ball.mem_nhds hzb] with ζ ⟨hζ0, hζa⟩ hζb
      have h1 := hasFDerivAt_log_norm_of_analyticAt hζa hζ0
      have h2 := hasFDerivAt_log_one_sub_norm_sq hζb
      exact ⟨h1.fderiv, h1.differentiableAt, h2.differentiableAt⟩
    have hX : X =ᶠ[𝓝 z] fun ζ ↦ a * X₁ ζ + b * X₂ ζ := by
      filter_upwards [hfev, hgood] with ζ hζ ⟨_, hd1, hd2⟩
      have hfd := ((hd1.hasFDerivAt.const_mul a).add (hd2.hasFDerivAt.const_mul b)).fderiv
      change fderiv ℝ (fun ξ ↦ a * Real.log ‖f ξ‖ + b * Real.log (1 - ‖ξ‖ ^ 2)) ζ =
        a • fderiv ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ +
          b • fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ at hfd
      change fderiv ℝ w ζ 1 = a * X₁ ζ + b * X₂ ζ
      rw [hζ, hfd]
      simp [X₁, X₂]
    have hY : Y =ᶠ[𝓝 z] fun ζ ↦ a * Y₁ ζ + b * Y₂ ζ := by
      filter_upwards [hfev, hgood] with ζ hζ ⟨_, hd1, hd2⟩
      have hfd := ((hd1.hasFDerivAt.const_mul a).add (hd2.hasFDerivAt.const_mul b)).fderiv
      change fderiv ℝ (fun ξ ↦ a * Real.log ‖f ξ‖ + b * Real.log (1 - ‖ξ‖ ^ 2)) ζ =
        a • fderiv ℝ (fun ξ ↦ Real.log ‖f ξ‖) ζ +
          b • fderiv ℝ (fun ξ ↦ Real.log (1 - ‖ξ‖ ^ 2)) ζ at hfd
      change fderiv ℝ w ζ Complex.I = a * Y₁ ζ + b * Y₂ ζ
      rw [hζ, hfd]
      simp [Y₁, Y₂]
    have hfdX := ((hdiff_X₁.hasFDerivAt.const_mul a).add (hdiff_X₂.hasFDerivAt.const_mul b)).fderiv
    change fderiv ℝ (fun ζ ↦ a * X₁ ζ + b * X₂ ζ) z =
      a • fderiv ℝ X₁ z + b • fderiv ℝ X₂ z at hfdX
    have hfdY := ((hdiff_Y₁.hasFDerivAt.const_mul a).add (hdiff_Y₂.hasFDerivAt.const_mul b)).fderiv
    change fderiv ℝ (fun ζ ↦ a * Y₁ ζ + b * Y₂ ζ) z =
      a • fderiv ℝ Y₁ z + b • fderiv ℝ Y₂ z at hfdY
    rw [hX.fderiv_eq, hY.fderiv_eq, hfdX, hfdY]
    simp only [add_apply, smul_apply, smul_eq_mul]
    calc
      (a * fderiv ℝ X₁ z 1 + b * fderiv ℝ X₂ z 1) +
          (a * fderiv ℝ Y₁ z Complex.I + b * fderiv ℝ Y₂ z Complex.I)
          = a * (fderiv ℝ X₁ z 1 + fderiv ℝ Y₁ z Complex.I) +
            b * (fderiv ℝ X₂ z 1 + fderiv ℝ Y₂ z Complex.I) := by ring
      _ = a * 0 + b * (-4 / (1 - ‖z‖ ^ 2) ^ 2) := by rw [hlap₁, hlap₂]
      _ = -4 * b / (1 - ‖z‖ ^ 2) ^ 2 := by ring

end Laplacian

/-! ### 3. Nullity of Level Sets and Continuity of $\mu(t)$ -/

section LevelSetNull

private lemma deriv_eq_zero_of_eq_zero_of_not_isolated {φ : ℝ → ℝ} {S : Set ℝ} {d x : ℝ}
    (hxS : x ∈ S) (hφ : ∀ y ∈ S, φ y = 0) (hd : HasDerivAt φ d x)
    (hacc : 𝓝[S \ {x}] x ≠ ⊥) : d = 0 := by
  have : NeBot (𝓝[S \ {x}] x) := ⟨hacc⟩
  have hslope : Tendsto (slope φ x) (𝓝[S \ {x}] x) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun _ hy ↦ hy.2)
  have hzero : Tendsto (slope φ x) (𝓝[S \ {x}] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
      simp [slope, hφ y hy.1, hφ x hxS])
  exact tendsto_nhds_unique hslope hzero

/-- Every positive level set `{z ∈ ball 0 1 | superlevelWeight f a b z = t}` (`t > 0`, `0 ≤ a`,
`0 < b`) has zero 2D Lebesgue measure. -/
theorem volume_levelSet_eq_zero {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    volume {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t} = 0 := by
  set E := {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t}
  have hE_cpt : IsCompact E := isCompact_levelSet_of_decay ha hb.le hf ht hdecay
  have hE_meas : MeasurableSet E := hE_cpt.measurableSet
  set U := {z ∈ ball (0 : ℂ) 1 | t / 2 < superlevelWeight f a b z}
  have hU_open : IsOpen U := isOpen_ball_inter_gt ha hf
  have hEU : E ⊆ U := fun z ⟨hzb, hzt⟩ ↦ ⟨hzb, by linarith⟩
  let w : ℂ → ℝ := fun z ↦ Real.log (superlevelWeight f a b z)
  let X : ℂ → ℝ := fun z ↦ fderiv ℝ w z 1
  let Y : ℂ → ℝ := fun z ↦ fderiv ℝ w z Complex.I
  have hw_cd : ∀ z ∈ U, ContDiffAt ℝ ∞ w z := fun z hz ↦
    contDiffAt_log_superlevelWeight ha (half_pos ht) hf hz
  have h11 : ((1 : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := by norm_num
  have hX_diff : ∀ z ∈ U, DifferentiableAt ℝ X z := fun z hz ↦
    (((hw_cd z hz).fderiv_right (m := 1) h11).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hY_diff : ∀ z ∈ U, DifferentiableAt ℝ Y z := fun z hz ↦
    (((hw_cd z hz).fderiv_right (m := 1) h11).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hX_meas : Measurable X :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.measurable.comp (measurable_fderiv ℝ w)
  have hY_meas : Measurable Y :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.measurable.comp (measurable_fderiv ℝ w)
  set Bad₁ : Set ℂ := {z ∈ E | fderiv ℝ X z 1 ≠ 0}
  set Bad₂ : Set ℂ := {z ∈ E | fderiv ℝ Y z Complex.I ≠ 0}
  have hBad₁_meas : MeasurableSet Bad₁ :=
    hE_meas.inter ((measurableSet_singleton 0).compl.preimage
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.measurable.comp (measurable_fderiv ℝ X)))
  have hBad₂_meas : MeasurableSet Bad₂ :=
    hE_meas.inter ((measurableSet_singleton 0).compl.preimage
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.measurable.comp
        (measurable_fderiv ℝ Y)))
  have hE_cov : E ⊆ Bad₁ ∪ Bad₂ := fun z hz ↦ by
    by_contra hnot
    have h1 : fderiv ℝ X z 1 = 0 := by by_contra hne; exact hnot (Or.inl ⟨hz, hne⟩)
    have h2 : fderiv ℝ Y z Complex.I = 0 := by by_contra hne; exact hnot (Or.inr ⟨hz, hne⟩)
    have hcurl := curl_neg_grad_log_superlevelWeight ha (half_pos ht) hf (hEU hz)
    have hY_neg : fderiv ℝ (-Y) z Complex.I = -fderiv ℝ Y z Complex.I := by
      rw [fderiv_neg]; rfl
    change fderiv ℝ X z 1 - fderiv ℝ (-Y) z Complex.I = -4 * b / (1 - ‖z‖ ^ 2) ^ 2 at hcurl
    have hsum : fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I = -4 * b / (1 - ‖z‖ ^ 2) ^ 2 := by
      rwa [hY_neg, sub_neg_eq_add] at hcurl
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz.1]
    have hneg : -4 * b / (1 - ‖z‖ ^ 2) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos h1z)
    linarith [h1, h2, hsum]
  have hBad₁_zero : volume Bad₁ = 0 := by
    let mp := Complex.volume_preserving_equiv_real_prod
    have hpre_meas : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' Bad₁) :=
      Complex.measurableEquivRealProd.symm.measurable hBad₁_meas
    rw [← mp.symm.measure_preimage hBad₁_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm hpre_meas]
    refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun y ↦ ?_)
    · exact (measurable_measure_prodMk_right hpre_meas).aemeasurable
    · change volume {x : ℝ | (⟨x, y⟩ : ℂ) ∈ Bad₁} = 0
      set Sy : Set ℝ := {x : ℝ | (⟨x, y⟩ : ℂ) ∈ E}
      set Sy' : Set ℝ := {x ∈ Sy | X ⟨x, y⟩ = 0}
      set Iso₁ : Set ℝ := {x ∈ Sy | 𝓝[Sy \ {x}] x = ⊥}
      set Iso₂ : Set ℝ := {x ∈ Sy' | 𝓝[Sy' \ {x}] x = ⊥}
      have hsub : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ Bad₁} ⊆ Iso₁ ∪ Iso₂ := fun x hx ↦ by
        have hxSy : x ∈ Sy := hx.1
        have hxE : (⟨x, y⟩ : ℂ) ∈ E := hx.1
        have hxU : (⟨x, y⟩ : ℂ) ∈ U := hEU hxE
        let ι : ℝ → ℂ := fun ξ ↦ ⟨ξ, y⟩
        have hι : HasDerivAt ι (1 : ℂ) x := by
          have heq : ι = fun ξ : ℝ ↦ (ξ : ℂ) + (y : ℂ) * Complex.I := by
            funext ξ; apply Complex.ext <;> simp [ι]
          rw [heq]
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        by_cases hx_iso1 : 𝓝[Sy \ {x}] x = ⊥
        · exact Or.inl ⟨hxSy, hx_iso1⟩
        · have hxX : X ⟨x, y⟩ = 0 := by
            have hdw : HasDerivAt (fun ξ ↦ w (ι ξ) - Real.log t) (X ⟨x, y⟩) x := by
              have hw_at := ((hw_cd _ hxU).differentiableAt (by simp)).hasFDerivAt
              have hcomp := (hw_at.comp_hasDerivAt x hι).sub_const (Real.log t)
              simpa [X, ι] using hcomp
            exact deriv_eq_zero_of_eq_zero_of_not_isolated hxSy
              (fun ξ hξ ↦ by dsimp [w, ι]; rw [hξ.2, sub_self]) hdw hx_iso1
          have hxSy' : x ∈ Sy' := ⟨hxSy, hxX⟩
          by_cases hx_iso2 : 𝓝[Sy' \ {x}] x = ⊥
          · exact Or.inr ⟨hxSy', hx_iso2⟩
          · exfalso
            have hdX : HasDerivAt (fun ξ ↦ X (ι ξ)) (fderiv ℝ X ⟨x, y⟩ 1) x := by
              change HasDerivAt (X ∘ ι) (fderiv ℝ X ⟨x, y⟩ 1) x
              exact (hX_diff _ hxU).hasFDerivAt.comp_hasDerivAt x hι
            exact hx.2 (deriv_eq_zero_of_eq_zero_of_not_isolated hxSy'
              (fun ξ hξ ↦ hξ.2) hdX hx_iso2)
      exact measure_mono_null hsub
        ((countable_ofPred_isolated_within.union countable_ofPred_isolated_within).measure_zero _)
  have hBad₂_zero : volume Bad₂ = 0 := by
    let mp := Complex.volume_preserving_equiv_real_prod
    have hpre_meas : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' Bad₂) :=
      Complex.measurableEquivRealProd.symm.measurable hBad₂_meas
    rw [← mp.symm.measure_preimage hBad₂_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hpre_meas]
    refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun x ↦ ?_)
    · exact (measurable_measure_prodMk_left hpre_meas).aemeasurable
    · change volume {y : ℝ | (⟨x, y⟩ : ℂ) ∈ Bad₂} = 0
      set Sx : Set ℝ := {y : ℝ | (⟨x, y⟩ : ℂ) ∈ E}
      set Sx' : Set ℝ := {y ∈ Sx | Y ⟨x, y⟩ = 0}
      set Iso₁ : Set ℝ := {y ∈ Sx | 𝓝[Sx \ {y}] y = ⊥}
      set Iso₂ : Set ℝ := {y ∈ Sx' | 𝓝[Sx' \ {y}] y = ⊥}
      have hsub : {y : ℝ | (⟨x, y⟩ : ℂ) ∈ Bad₂} ⊆ Iso₁ ∪ Iso₂ := fun y hy ↦ by
        have hySx : y ∈ Sx := hy.1
        have hyE : (⟨x, y⟩ : ℂ) ∈ E := hy.1
        have hyU : (⟨x, y⟩ : ℂ) ∈ U := hEU hyE
        let ι : ℝ → ℂ := fun η ↦ ⟨x, η⟩
        have hι : HasDerivAt ι Complex.I y := by
          have heq : ι = fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * Complex.I := by
            funext η; apply Complex.ext <;> simp [ι]
          rw [heq]
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
            (x : ℂ)
        by_cases hy_iso1 : 𝓝[Sx \ {y}] y = ⊥
        · exact Or.inl ⟨hySx, hy_iso1⟩
        · have hyY : Y ⟨x, y⟩ = 0 := by
            have hdw : HasDerivAt (fun η ↦ w (ι η) - Real.log t) (Y ⟨x, y⟩) y := by
              have hw_at := ((hw_cd _ hyU).differentiableAt (by simp)).hasFDerivAt
              have hcomp := (hw_at.comp_hasDerivAt y hι).sub_const (Real.log t)
              simpa [Y, ι] using hcomp
            exact deriv_eq_zero_of_eq_zero_of_not_isolated hySx
              (fun η hη ↦ by dsimp [w, ι]; rw [hη.2, sub_self]) hdw hy_iso1
          have hySx' : y ∈ Sx' := ⟨hySx, hyY⟩
          by_cases hy_iso2 : 𝓝[Sx' \ {y}] y = ⊥
          · exact Or.inr ⟨hySx', hy_iso2⟩
          · exfalso
            have hdY : HasDerivAt (fun η ↦ Y (ι η)) (fderiv ℝ Y ⟨x, y⟩ Complex.I) y := by
              change HasDerivAt (Y ∘ ι) (fderiv ℝ Y ⟨x, y⟩ Complex.I) y
              exact (hY_diff _ hyU).hasFDerivAt.comp_hasDerivAt y hι
            exact hy.2 (deriv_eq_zero_of_eq_zero_of_not_isolated hySx'
              (fun η hη ↦ hη.2) hdY hy_iso2)
      exact measure_mono_null hsub
        ((countable_ofPred_isolated_within.union countable_ofPred_isolated_within).measure_zero _)
  exact measure_mono_null hE_cov (measure_union_null hBad₁_zero hBad₂_zero)

/-- Every positive level set `{z ∈ ball 0 1 | superlevelWeight f a b z = t}` (`t > 0`, `0 ≤ a`,
`0 < b`) has zero hyperbolic measure. -/
theorem hypMeasure_levelSet_eq_zero {f : ℂ → ℂ} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t} = 0 :=
  hypMeasure_absolutelyContinuous_volume (volume_levelSet_eq_zero ha hb hf ht hdecay)

/-- **Continuity of the hyperbolic distribution function $\mu(t)$ on `(0, ∞)`** (`main.tex:350`). -/
theorem continuousOn_hypDistFun {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    ContinuousOn (hypDistFun f a b) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  have hanti := antitoneOn_hypDistFun hdecay
  have hmeas_set : ∀ t : ℝ, MeasurableSet (superlevelSet f a b t) := fun t ↦
    (isOpen_superlevelSet ha hb.le hf t).measurableSet
  have hright : ContinuousWithinAt (hypDistFun f a b) (Ici t₀) t₀ := by
    let seq : ℕ → ℝ := fun n ↦ t₀ + ((n : ℝ) + 1)⁻¹
    have hUnion : (⋃ n : ℕ, superlevelSet f a b (seq n)) = superlevelSet f a b t₀ := by
      ext z; simp only [mem_iUnion, superlevelSet_def, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hzb, hlt⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        exact ⟨hzb, by linarith⟩
      · rintro ⟨hzb, hlt⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨n, hzb, ?_⟩
        dsimp [seq]; linarith [show ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 1) from inv_eq_one_div _]
    have hmono : Monotone (fun n : ℕ ↦ superlevelSet f a b (seq n)) := fun m n hmn z hz ↦ by
      refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
      dsimp [seq]
      have : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by gcongr
      linarith
    have hlim_enn : Tendsto (fun n : ℕ ↦ hypMeasure (superlevelSet f a b (seq n))) atTop
        (𝓝 (hypMeasure (superlevelSet f a b t₀))) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    have hlim : Tendsto (fun n : ℕ ↦ hypDistFun f a b (seq n)) atTop (𝓝 (hypDistFun f a b t₀)) :=
      (ENNReal.tendsto_toReal (hypMeasure_superlevelSet_ne_top_of_decay ht₀_pos hdecay)).comp
        hlim_enn
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨((N : ℝ) + 1)⁻¹, by positivity, fun t ht_mem hdist ↦ ?_⟩
    specialize hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN ⊢
    have ht_ge : t₀ ≤ t := ht_mem
    have hdist' : t - t₀ < ((N : ℝ) + 1)⁻¹ := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)] using hdist
    have ht_le : t ≤ seq N := by dsimp [seq]; linarith
    have hmono1 : hypDistFun f a b t ≤ hypDistFun f a b t₀ :=
      hanti ht₀_pos (lt_of_lt_of_le ht₀_pos ht_ge) ht_ge
    have hmono2 : hypDistFun f a b (seq N) ≤ hypDistFun f a b t :=
      hanti (lt_of_lt_of_le ht₀_pos ht_ge) (lt_of_lt_of_le ht₀_pos (ht_ge.trans ht_le)) ht_le
    constructor <;> linarith [hN.1, hN.2]
  have hleft : ContinuousWithinAt (hypDistFun f a b) (Iic t₀) t₀ := by
    let seq : ℕ → ℝ := fun n ↦ t₀ - (t₀ / 2) / ((n : ℝ) + 1)
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by
      have h1 : (t₀ / 2) / ((n : ℝ) + 1) ≤ t₀ / 2 :=
        div_le_self (by positivity) (by linarith)
      dsimp [seq]; linarith
    have hInter : (⋂ n : ℕ, superlevelSet f a b (seq n)) =
        superlevelSet f a b t₀ ∪ {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t₀} := by
      ext z; simp only [mem_iInter, mem_union, superlevelSet_def, mem_ofPred_eq]
      constructor
      · intro hall
        have hz0 : z ∈ ball (0 : ℂ) 1 := (hall 0).1
        refine by_cases (fun hlt : t₀ < superlevelWeight f a b z ↦ Or.inl ⟨hz0, hlt⟩) fun hnot ↦ ?_
        right; refine ⟨hz0, le_antisymm (not_lt.mp hnot) ?_⟩
        have hseq_lim : Tendsto seq atTop (𝓝 t₀) := by
          have htend : Tendsto (fun n : ℕ ↦ (t₀ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
          simpa [seq] using tendsto_const_nhds.sub htend
        exact le_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ (hall n).2.le)
      · rintro (⟨hzb, hlt⟩ | ⟨hzb, heq⟩) n
        · have hpos : 0 < (t₀ / 2) / ((n : ℝ) + 1) := by positivity
          have : seq n < t₀ := by dsimp [seq]; linarith
          exact ⟨hzb, this.trans hlt⟩
        · have hpos : 0 < (t₀ / 2) / ((n : ℝ) + 1) := by positivity
          have : seq n < t₀ := by dsimp [seq]; linarith
          exact ⟨hzb, by linarith⟩
    have hanti_set : Antitone (fun n : ℕ ↦ superlevelSet f a b (seq n)) := fun m n hmn z hz ↦ by
      refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
      dsimp [seq]
      have hdiv : (t₀ / 2) / ((n : ℝ) + 1) ≤ (t₀ / 2) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
      linarith
    have hlim_enn : Tendsto (fun n : ℕ ↦ hypMeasure (superlevelSet f a b (seq n))) atTop
        (𝓝 (hypMeasure (superlevelSet f a b t₀ ∪
          {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t₀}))) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas_set (seq n)).nullMeasurableSet) hanti_set
        ⟨0, hypMeasure_superlevelSet_ne_top_of_decay (hseq_pos 0) hdecay⟩
    have hmeas_union :
        hypMeasure (superlevelSet f a b t₀ ∪ {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t₀}) =
          hypMeasure (superlevelSet f a b t₀) :=
      le_antisymm
        ((measure_union_le _ _).trans
          (by rw [hypMeasure_levelSet_eq_zero ha hb hf ht₀_pos hdecay, add_zero]))
        (measure_mono subset_union_left)
    rw [hmeas_union] at hlim_enn
    have hlim : Tendsto (fun n : ℕ ↦ hypDistFun f a b (seq n)) atTop (𝓝 (hypDistFun f a b t₀)) :=
      (ENNReal.tendsto_toReal (hypMeasure_superlevelSet_ne_top_of_decay ht₀_pos hdecay)).comp
        hlim_enn
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨(t₀ / 2) / ((N : ℝ) + 1), by positivity, fun t ht_mem hdist ↦ ?_⟩
    specialize hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN ⊢
    have ht_le : t ≤ t₀ := ht_mem
    have ht_ge : seq N ≤ t := by
      have : t₀ - t < (t₀ / 2) / ((N : ℝ) + 1) := by
        simpa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le)] using hdist
      dsimp [seq]; linarith
    have hmono1 : hypDistFun f a b t₀ ≤ hypDistFun f a b t :=
      hanti (lt_of_lt_of_le (hseq_pos N) ht_ge) ht₀_pos ht_le
    have hmono2 : hypDistFun f a b t ≤ hypDistFun f a b (seq N) :=
      hanti (hseq_pos N) (lt_of_lt_of_le (hseq_pos N) ht_ge) ht_ge
    constructor <;> linarith [hN.1, hN.2]
  exact (hright.union hleft).mono fun x _ ↦ le_total t₀ x

end LevelSetNull

/-! ### 4. Weighted Coarea Derivative Bound -/

section CoareaBound

/-- Weighted hyperbolic coarea formula decomposing `hypMeasure (h ⁻¹' I ∩ {fderiv ≠ 0})` into an
outer integral over `I` of `μHE[1]`-integrals along regular fibers `h ⁻¹' {t}`. -/
theorem hypMeasure_preimage_inter_fderiv_ne_zero {h : ℂ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    hypMeasure (h ⁻¹' I ∩ {z | fderiv ℝ h z ≠ 0}) =
      ∫⁻ t in I, ∫⁻ z in {z | fderiv ℝ h z ≠ 0} ∩ h ⁻¹' {t},
        ((ball (0 : ℂ) 1).indicator
          fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) z *
          ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1] := by
  set R : Set ℂ := {z | fderiv ℝ h z ≠ 0}
  set ρ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))
  have hρ_meas : Measurable ρ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator isOpen_ball.measurableSet
  have hR : MeasurableSet R := (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ h)
  have hsurj (z : ℂ) (hz : z ∈ R) : Function.Surjective (fderiv ℝ h z) :=
    surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ)
      (f := (fderiv ℝ h z).toLinearMap)
      ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hz)
  have hm : MeasurableSet (h ⁻¹' I ∩ R) :=
    TauCeti.measurableSet_preimage_inter_setOf_fderiv_ne_zero hI
  let w : ℂ → ℝ≥0∞ := (h ⁻¹' I ∩ R).indicator fun z ↦ ρ z * ‖fderiv ℝ h z‖ₑ⁻¹
  have hw : Measurable w := (hρ_meas.mul (measurable_fderiv ℝ h).eNorm.inv).indicator hm
  have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hR.nullMeasurableSet (fun _ hz ↦ TauCeti.differentiableAt_of_fderiv_ne_zero hz) hsurj hw
  rw [Complex.finrank_real_complex, Module.finrank_self ℝ, show 2 - 1 = 1 by rfl] at hcoarea
  have hlhs : ∫⁻ z in R, ENNReal.ofReal (fderiv ℝ h z).adjoint.normDet * w z =
      hypMeasure (h ⁻¹' I ∩ R) := by
    rw [hypMeasure_eq_withDensity_volume, withDensity_apply _ hm]
    calc ∫⁻ z in R, ENNReal.ofReal (fderiv ℝ h z).adjoint.normDet * w z
        = ∫⁻ z in R, (h ⁻¹' I ∩ R).indicator ρ z := by
          refine setLIntegral_congr_fun hR fun z hz ↦ ?_
          dsimp only [w]
          by_cases hzI : z ∈ h ⁻¹' I ∩ R
          · rw [indicator_of_mem hzI, indicator_of_mem hzI,
              ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm, mul_comm (ρ z),
              ← mul_assoc,
              ENNReal.mul_inv_cancel (eNorm_ne_zero.mpr hz) eNorm_ne_top,
              one_mul]
          · rw [indicator_of_notMem hzI, indicator_of_notMem hzI, mul_zero]
      _ = ∫⁻ z in h ⁻¹' I ∩ R, ρ z := by
          rw [lintegral_indicator hm, Measure.restrict_restrict hm,
            inter_eq_left.mpr inter_subset_right]
  have hrhs (t : ℝ) : ∫⁻ z in R ∩ h ⁻¹' {t}, w z ∂μHE[1] =
      I.indicator (fun t ↦ ∫⁻ z in R ∩ h ⁻¹' {t}, ρ z * ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1]) t := by
    have hfib : MeasurableSet (R ∩ h ⁻¹' {t}) := by
      rw [inter_comm]
      exact TauCeti.measurableSet_preimage_inter_setOf_fderiv_ne_zero (measurableSet_singleton t)
    dsimp only [w]
    by_cases htI : t ∈ I
    · rw [indicator_of_mem htI]
      refine setLIntegral_congr_fun hfib fun z hz ↦ ?_
      have hzt : h z = t := hz.2
      have hzI : z ∈ h ⁻¹' I ∩ R := ⟨by rwa [mem_preimage, hzt], hz.1⟩
      exact indicator_of_mem hzI _
    · rw [indicator_of_notMem htI]
      refine (setLIntegral_congr_fun hfib fun z hz ↦ ?_).trans lintegral_zero
      have hzt : h z = t := hz.2
      have hzI : z ∉ h ⁻¹' I ∩ R := fun h' ↦ htI (hzt ▸ h'.1)
      exact indicator_of_notMem hzI _
  rw [hlhs, lintegral_congr hrhs, lintegral_indicator hI] at hcoarea
  exact hcoarea

private lemma ae_hyp_levelIntegral_le_ofReal_neg_deriv_of_lt {h : ℂ → ℝ} {c : ℝ} (hc : 0 < c)
    (hfin : ∀ t, 0 < t → hypMeasure {z | t < h z} ≠ ⊤) :
    ∀ᵐ t, c < t →
      ∫⁻ z in {z | fderiv ℝ h z ≠ 0} ∩ h ⁻¹' {t},
          ((ball (0 : ℂ) 1).indicator
            fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) z *
            ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1] ≤
        ENNReal.ofReal (-deriv (fun s ↦ hypMeasure.real {z | s < h z}) t) := by
  set R : Set ℂ := {z | fderiv ℝ h z ≠ 0}
  set ρ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))
  set m : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ z in R ∩ h ⁻¹' {t}, ρ z * ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1]
  set μr : ℝ → ℝ := fun s ↦ hypMeasure.real {z | s < h z}
  have hρ_meas : Measurable ρ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator isOpen_ball.measurableSet
  have hR : MeasurableSet R := (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ h)
  have hm : AEMeasurable m := by
    have := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt (F := ℝ) volume
      hR.nullMeasurableSet
      (fun _ hz ↦ (TauCeti.differentiableAt_of_fderiv_ne_zero hz).hasFDerivAt.hasFDerivWithinAt)
      (hρ_meas.mul (measurable_fderiv ℝ h).eNorm.inv)
    simpa only [Complex.finrank_real_complex, Module.finrank_self ℝ,
      show 2 - 1 = 1 by rfl, m, Pi.mul_apply, Pi.inv_apply] using this
  have hmc : ∫⁻ t in Ioi c, m t ≠ ⊤ := by
    rw [← hypMeasure_preimage_inter_fderiv_ne_zero measurableSet_Ioi]
    exact ne_top_of_le_ne_top (hfin c hc) (measure_mono fun _ hx ↦ hx.1)
  have hfinite : ∀ᵐ t ∂volume.restrict (Ioi c), m t < ⊤ := ae_lt_top' hm.restrict hmc
  let g : ℝ → ℝ := (Ioi c).indicator fun t ↦ (m t).toReal
  have hg : Integrable g := IntegrableOn.integrable_indicator
    (integrable_toReal_of_lintegral_ne_top hm.restrict hmc) measurableSet_Ioi
  have hdrop {u v : ℝ} (hu : c < u) (huv : u ≤ v) : μr v + ∫ t in u..v, g t ≤ μr u := by
    have hsub : Ioc u v ⊆ Ioi c := fun t ht ↦ hu.trans ht.1
    have hint : ∫ t in u..v, g t = (∫⁻ t in Ioc u v, m t).toReal := by
      rw [intervalIntegral.integral_of_le huv,
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ indicator_of_mem (hsub ht) _,
        integral_toReal hm.restrict (ae_restrict_of_ae_restrict_of_subset hsub hfinite)]
    rw [hint]
    have hle : hypMeasure {z | v < h z} + ∫⁻ t in Ioc u v, m t ≤ hypMeasure {z | u < h z} := by
      rw [← hypMeasure_preimage_inter_fderiv_ne_zero measurableSet_Ioc, ← measure_union
        (disjoint_left.2 fun z (hz : v < h z) (hz' : z ∈ h ⁻¹' Ioc u v ∩ R) ↦ not_lt.2 hz'.1.2 hz)
        (TauCeti.measurableSet_preimage_inter_setOf_fderiv_ne_zero measurableSet_Ioc)]
      exact measure_mono (union_subset (fun z hz ↦ huv.trans_lt hz) fun z hz ↦ hz.1.1)
    have hu_ne : hypMeasure {z | u < h z} ≠ ⊤ := hfin u (hc.trans hu)
    dsimp [μr]
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add
      (ne_top_of_le_ne_top hu_ne (le_self_add.trans hle))
      (ne_top_of_le_ne_top hu_ne (le_add_self.trans hle))]
    exact ENNReal.toReal_mono hu_ne hle
  have hanti : AntitoneOn (fun u ↦ μr u + ∫ t in c..u, g t) (Ioi c) := fun u hu v _ huv ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := c) (b := u) (c := v)
      hg.intervalIntegrable hg.intervalIntegrable
    dsimp only; linarith [hdrop hu huv]
  have hμr : AntitoneOn μr (Ioi 0) := fun u hu v _ huv ↦
    measureReal_mono (fun z hz ↦ huv.trans_lt hz) (hfin u hu)
  filter_upwards [hμr.neg.ae_differentiableWithinAt_of_mem,
    LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable,
    (ae_restrict_iff' measurableSet_Ioi).1 hfinite] with t hdiff hderiv hfin_t hct
  have hdμ : DifferentiableAt ℝ μr t := by
    simpa using ((hdiff (hc.trans hct)).differentiableAt (Ioi_mem_nhds (hc.trans hct))).neg
  have hacc : AccPt t (𝓟 (Ioi c)) := isOpen_Ioi.preperfect t hct
  have hnonpos :=
    ((hdμ.hasDerivAt.add (hderiv c)).hasDerivWithinAt).nonpos_of_antitoneOn hacc hanti
  have hgt : g t = (m t).toReal := indicator_of_mem hct _
  rw [hgt] at hnonpos
  have hle : (m t).toReal ≤ -deriv μr t := by linarith
  calc m t = ENNReal.ofReal (m t).toReal := (ENNReal.ofReal_toReal (hfin_t hct).ne).symm
    _ ≤ ENNReal.ofReal (-deriv μr t) := ENNReal.ofReal_le_ofReal hle

/-- **Weighted coarea bound (`\eqref{derivative}`)**: for almost every `t > 0`, the weighted
`μHE[1]` level integral over `{fderiv ℝ h ≠ 0} ∩ h ⁻¹' {t}` is at most `-deriv (μr) t`. -/
theorem ae_hyp_levelIntegral_le_ofReal_neg_deriv {h : ℂ → ℝ}
    (hfin : ∀ t, 0 < t → hypMeasure {z | t < h z} ≠ ⊤) :
    ∀ᵐ t, 0 < t →
      ∫⁻ z in {z | fderiv ℝ h z ≠ 0} ∩ h ⁻¹' {t},
          ((ball (0 : ℂ) 1).indicator
            fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) z *
            ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1] ≤
        ENNReal.ofReal (-deriv (fun s ↦ hypMeasure.real {z | s < h z}) t) := by
  have hk (k : ℕ) := ae_hyp_levelIntegral_le_ofReal_neg_deriv_of_lt
    (Nat.one_div_pos_of_nat (n := k)) hfin
  filter_upwards [ae_all_iff.2 hk] with t ht htpos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt htpos
  exact ht k hk

end CoareaBound

end Papers.arxiv_2203_12349

end

