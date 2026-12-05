module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.LocalGevreyEstimate
public import Papers.arxiv_2201_04526.NormalForm
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.FormalExtractionAux
import Papers.arxiv_2201_04526.FormalExtractionTaylor
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RemovableSingularity

/-!
# Normalised Systems and Reduction from Normal Form

Formalizes Definition 7
and Lemma 2 from Section 1.4 and Section 2.0
(`project.tex:411-524`) of `arXiv:2201.04526v4`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section NormalisedSystemDef

/-- **Normalised system** (Definition 7, , ,
): `ℏ V g = g + ℏ G(x, ℏ, g)` on `X × S × Y`, where `V_i = λ_i⁻¹ ∂_x`
with holomorphic nonvanishing `lam i` on open `X`, `Y` is an open neighbourhood of `0`, `S` is open
with `0 ∈ closure (S \ {0})`, and `G_an ~ ∑_k G_ser k ℏ^k` locally uniformly on `X ×ˢ Y`. -/
@[expose]
def IsNormalisedSystem {N : ℕ} (X S : Set ℂ) (Y : Set (Fin N → ℂ))
    (lam : Fin N → ℂ → ℂ)
    (G_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) : Prop :=
  IsOpen X ∧ IsOpen Y ∧ (0 : Fin N → ℂ) ∈ Y ∧ IsOpen S ∧ (0 : ℂ) ∈ closure (S \ {0}) ∧
    (∀ i, DifferentiableOn ℂ (lam i) X ∧ ∀ x ∈ X, lam i x ≠ 0) ∧
    DifferentiableOn ℂ G_an (X ×ˢ (S ×ˢ Y)) ∧
    (∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y)) ∧
    HasLocallyUniformAsymptoticExpansion X S Y G_an G_ser

/-- Characterization of `IsNormalisedSystem`. -/
theorem isNormalisedSystem_iff {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {lam : Fin N → ℂ → ℂ}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} :
    IsNormalisedSystem X S Y lam G_an G_ser ↔
      IsOpen X ∧ IsOpen Y ∧ (0 : Fin N → ℂ) ∈ Y ∧ IsOpen S ∧ (0 : ℂ) ∈ closure (S \ {0}) ∧
        (∀ i, DifferentiableOn ℂ (lam i) X ∧ ∀ x ∈ X, lam i x ≠ 0) ∧
        DifferentiableOn ℂ G_an (X ×ˢ (S ×ˢ Y)) ∧
        (∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y)) ∧
        HasLocallyUniformAsymptoticExpansion X S Y G_an G_ser :=
  Iff.rfl

/-- Restricting a normalised system to smaller open subdomains `X' ⊆ X`, `S' ⊆ S`, `Y' ⊆ Y`. -/
theorem IsNormalisedSystem.mono {N : ℕ} {X X' S S' : Set ℂ} {Y Y' : Set (Fin N → ℂ)}
    {lam : Fin N → ℂ → ℂ} {G_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (h : IsNormalisedSystem X S Y lam G_an G_ser)
    (hX' : IsOpen X') (hX_sub : X' ⊆ X)
    (hY' : IsOpen Y') (h0Y' : (0 : Fin N → ℂ) ∈ Y') (hY_sub : Y' ⊆ Y)
    (hS' : IsOpen S') (hS'_cl : (0 : ℂ) ∈ closure (S' \ {0})) (hS_sub : S' ⊆ S) :
    IsNormalisedSystem X' S' Y' lam G_an G_ser := by
  rcases h with ⟨_, _, _, _, _, hlam, hGan, hGser, hAsymp⟩
  refine ⟨hX', hY', h0Y', hS', hS'_cl,
    fun i ↦ ⟨(hlam i).1.mono hX_sub, fun x hx ↦ (hlam i).2 x (hX_sub hx)⟩,
    hGan.mono (Set.prod_mono hX_sub (Set.prod_mono hS_sub hY_sub)),
    fun k ↦ (hGser k).mono (Set.prod_mono hX_sub hY_sub), fun x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  obtain ⟨Wx, Wy, hWx, hWy, hWx_sub, hWy_sub, hx₀W, hy₀W, hbd⟩ :=
    hAsymp x₀ (hX_sub hx₀) y₀ (hY_sub hy₀)
  refine ⟨Wx ∩ X', Wy ∩ Y', hWx.inter hX', hWy.inter hY', Set.inter_subset_right,
    Set.inter_subset_right, ⟨hx₀W, hx₀⟩, ⟨hy₀W, hy₀⟩, fun n ↦ ?_⟩
  obtain ⟨C, hC, δ, hδ, hbdn⟩ := hbd n
  exact ⟨C, hC, δ, hδ, fun x hx y hy h hh hlt ↦
    hbdn x hx.1 y hy.1 h ⟨hS_sub hh.1, hh.2⟩ hlt⟩

/-- A normalised system `ℏ V g = g + ℏ G(x, ℏ, g)` defines a singularly perturbed holomorphic
differential system `ℏ ∂_x g = Λ(x) (g + ℏ G(x, ℏ, g))` with formal series
`normalisedFormalSystem G_ser lam`. -/
theorem IsNormalisedSystem.isSingularlyPerturbedSystem {N : ℕ} {X S : Set ℂ}
    {Y : Set (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (h : IsNormalisedSystem X S Y lam G_an G_ser) :
    IsSingularlyPerturbedSystem X S Y
      (fun p i ↦ lam i p.1 * (p.2.2 i + p.2.1 * G_an p i))
      (normalisedFormalSystem G_ser lam) := by
  rcases h with ⟨hX, hY, _, hS, hS_cl, hlam, hGan, hGser, hAsymp⟩
  have hFan_diff : DifferentiableOn ℂ
      (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ fun i ↦ lam i p.1 * (p.2.2 i + p.2.1 * G_an p i))
      (X ×ˢ (S ×ˢ Y)) := differentiableOn_pi.mpr fun i ↦
    ((hlam i).1.comp (differentiableOn_fst (s := X ×ˢ (S ×ˢ Y))) fun _ hp ↦ hp.1).mul
      (((differentiableOn_pi.mp
        (differentiable_snd.comp differentiable_snd :
          Differentiable ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2)).differentiableOn) i).add
        ((differentiable_fst.comp differentiable_snd :
          Differentiable ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1)).differentiableOn.mul
          ((differentiableOn_pi.mp hGan) i)))
  refine ⟨hX, hY, hS, hS_cl, hFan_diff,
    differentiableOn_normalisedFormalSystem (fun i ↦ (hlam i).1) hGser, fun x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  obtain ⟨Wx, Wy, hWx, hWy, hWx_sub, hWy_sub, hx₀W, hy₀W, hbd⟩ := hAsymp x₀ hx₀ y₀ hy₀
  obtain ⟨r_x, hr_x, hbx⟩ := Metric.isOpen_iff.mp hWx x₀ hx₀W
  obtain ⟨r_y, hr_y, hby⟩ := Metric.isOpen_iff.mp hWy y₀ hy₀W
  let Vx : Set ℂ := Metric.ball x₀ (r_x / 2)
  let Vy : Set (Fin N → ℂ) := Metric.ball y₀ (r_y / 2)
  have hVx_cb : Metric.closedBall x₀ (r_x / 2) ⊆ Wx :=
    (Metric.closedBall_subset_ball (half_lt_self hr_x)).trans hbx
  have hVy_cb : Metric.closedBall y₀ (r_y / 2) ⊆ Wy :=
    (Metric.closedBall_subset_ball (half_lt_self hr_y)).trans hby
  have hlam_bd (i : Fin N) : ∃ B : ℝ, ∀ x ∈ Metric.closedBall x₀ (r_x / 2), ‖lam i x‖ ≤ B :=
    (isCompact_closedBall x₀ (r_x / 2)).exists_bound_of_continuousOn
      ((hlam i).1.continuousOn.mono (hVx_cb.trans hWx_sub))
  choose B_lam hB_lam using hlam_bd
  let B : ℝ := max (∑ i : Fin N, max (B_lam i) 0) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_le (i : Fin N) {x : ℂ} (hx : x ∈ Vx) : ‖lam i x‖ ≤ B :=
    ((hB_lam i x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun j _ ↦ le_max_right (B_lam j) 0) (Finset.mem_univ i)).trans
        (le_max_left _ _))
  refine ⟨Vx, Vy, Metric.isOpen_ball, Metric.isOpen_ball,
    (Metric.ball_subset_ball (half_le_self hr_x.le)).trans (hbx.trans hWx_sub),
    (Metric.ball_subset_ball (half_le_self hr_y.le)).trans (hby.trans hWy_sub),
    Metric.mem_ball_self (half_pos hr_x), Metric.mem_ball_self (half_pos hr_y), fun n ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd₀⟩ := hbd 0
    let M_y : ℝ := ‖y₀‖ + r_y / 2
    refine ⟨B * (M_y + C₀ + 1), by positivity, min δ₀ 1, lt_min hδ₀ zero_lt_one,
      fun x hx y hy h hh hlt ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ M_y := by
      have hdy : ‖y - y₀‖ < r_y / 2 := by simpa [Vy, Metric.mem_ball, dist_eq_norm] using hy
      have := norm_sub_norm_le y y₀; dsimp [M_y]; linarith
    have hG0 : ‖G_an (x, h, y)‖ ≤ C₀ := by
      simpa using hbd₀ x (hVx_cb (Metric.ball_subset_closedBall hx)) y
        (hVy_cb (Metric.ball_subset_closedBall hy)) h hh (hlt.trans_le (min_le_left _ _))
    have hh1 : ‖h‖ ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hyi : ‖y i‖ ≤ M_y := (norm_le_pi_norm y i).trans hy_norm
    have hGi : ‖G_an (x, h, y) i‖ ≤ C₀ := (norm_le_pi_norm (G_an (x, h, y)) i).trans hG0
    have hmul_G : ‖h‖ * ‖G_an (x, h, y) i‖ ≤ 1 * C₀ :=
      mul_le_mul hh1 hGi (norm_nonneg _) zero_le_one
    rw [norm_mul]
    calc ‖lam i x‖ * ‖y i + h * G_an (x, h, y) i‖
        ≤ B * (‖y i‖ + ‖h‖ * ‖G_an (x, h, y) i‖) :=
          mul_le_mul (hB_le i hx) ((norm_add_le _ _).trans (by rw [norm_mul])) (norm_nonneg _)
            hB_pos.le
      _ ≤ B * (M_y + C₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
  | succ m =>
    obtain ⟨Cm, hCm, δm, hδm, hbdm⟩ := hbd m
    refine ⟨B * Cm + 1, by positivity, δm, hδm, fun x hx y hy h hh hlt ↦ ?_⟩
    have hGm := hbdm x (hVx_cb (Metric.ball_subset_closedBall hx)) y
      (hVy_cb (Metric.ball_subset_closedBall hy)) h hh hlt
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hdiff : (fun j ↦ lam j x * (y j + h * G_an (x, h, y) j)) i -
        (∑ k ∈ Finset.range (m + 1), h ^ k • normalisedFormalSystem G_ser lam k (x, y)) i =
        lam i x * (h * (G_an (x, h, y) i - ∑ k ∈ Finset.range m, h ^ k • G_ser k (x, y) i)) := by
      rw [Finset.sum_apply, Finset.sum_range_succ']
      simp only [normalisedFormalSystem_zero, normalisedFormalSystem_succ, Pi.smul_apply,
        smul_eq_mul, pow_zero, one_mul]
      have hpow : ∑ k ∈ Finset.range m, h ^ (k + 1) * (lam i x * G_ser k (x, y) i) =
          lam i x * (h * ∑ k ∈ Finset.range m, h ^ k * G_ser k (x, y) i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      rw [hpow]; ring
    have hcoord : ‖G_an (x, h, y) i - ∑ k ∈ Finset.range m, h ^ k • G_ser k (x, y) i‖ ≤
        Cm * ‖h‖ ^ m := by
      have h1 : G_an (x, h, y) i - ∑ k ∈ Finset.range m, h ^ k • G_ser k (x, y) i =
          (G_an (x, h, y) - ∑ k ∈ Finset.range m, h ^ k • G_ser k (x, y)) i := by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact h1 ▸ (norm_le_pi_norm _ i).trans hGm
    change ‖(fun j ↦ lam j x * (y j + h * G_an (x, h, y) j)) i -
        (∑ k ∈ Finset.range (m + 1), h ^ k • normalisedFormalSystem G_ser lam k (x, y)) i‖ ≤ _
    rw [hdiff, norm_mul, norm_mul]
    calc ‖lam i x‖ * (‖h‖ * ‖G_an (x, h, y) i - ∑ k ∈ Finset.range m, h ^ k • G_ser k (x, y) i‖)
        ≤ B * (‖h‖ * (Cm * ‖h‖ ^ m)) :=
          mul_le_mul (hB_le i hx) (mul_le_mul_of_nonneg_left hcoord (norm_nonneg _))
            (by positivity) hB_pos.le
      _ ≤ (B * Cm + 1) * ‖h‖ ^ (m + 1) := by
          rw [show ‖h‖ * (Cm * ‖h‖ ^ m) = Cm * ‖h‖ ^ (m + 1) by rw [pow_succ']; ring,
            ← mul_assoc]
          gcongr; linarith

/-- Existence and uniqueness of the formal perturbative solution `normalisedFormalCoeff G_ser lam`
on `X` for a normalised system (`project.tex:522`). -/
theorem IsNormalisedSystem.unique_formal_solution {N : ℕ} {X S : Set ℂ}
    {Y : Set (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (h : IsNormalisedSystem X S Y lam G_an G_ser) :
    IsFormalSolution X Y (normalisedFormalSystem G_ser lam) (normalisedFormalCoeff G_ser lam) ∧
      ∀ g_ser : ℕ → ℂ → Fin N → ℂ,
        IsFormalSolution X Y (normalisedFormalSystem G_ser lam) g_ser →
          ∀ n, Set.EqOn (g_ser n) (normalisedFormalCoeff G_ser lam n) X := by
  rcases h with ⟨hX, hY, h0Y, _, _, hlam, _, hGser, _⟩
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hY 0 h0Y
  have hGser_ball : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Metric.ball (0 : Fin N → ℂ) R) :=
    fun k ↦ (hGser k).mono (Set.prod_mono Subset.rfl hball_sub)
  refine ⟨(isFormalSolution_normalisedFormalCoeff hX hR (fun i ↦ (hlam i).1)
      (fun i ↦ (hlam i).2) hGser_ball).mono_Y hY hball_sub, fun g_ser hg n ↦ ?_⟩
  refine eqOn_normalisedFormalCoeff_of_isFormalSolution hX hR hGser_ball (fun i ↦ (hlam i).2)
    ⟨hg.1, Metric.isOpen_ball, hg.2.2.1, fun x hx ↦ ?_, hg.2.2.2.2⟩ n
  have hg0 : g_ser 0 x = 0 := by
    ext i; have h0 := congrFun (hg.2.2.2.2 x hx).1 i
    rw [formalComposeCoeff_normalisedFormalSystem_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left ((hlam i).2 x hx)
  exact hg0 ▸ Metric.mem_ball_self hR

end NormalisedSystemDef

section NormalisedReductionDefs

/-- `H_an := Λ⁻¹ F_an`. -/
noncomputable def normalisedHAn {N : ℕ}
    (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ) :
    ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ :=
  fun p i ↦ (lam i p.1)⁻¹ * F_an p i

/-- Definitional unfolding of `normalisedHAn`. -/
theorem normalisedHAn_def {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) :
    normalisedHAn F_an lam = fun p i ↦ (lam i p.1)⁻¹ * F_an p i := by rfl

/-- Coordinate evaluation of `normalisedHAn`. -/
theorem normalisedHAn_apply {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) (p : ℂ × ℂ × (Fin N → ℂ)) (i : Fin N) :
    normalisedHAn F_an lam p i = (lam i p.1)⁻¹ * F_an p i := by rfl

/-- `H_ser := Λ⁻¹ F_ser`. -/
noncomputable def normalisedHSer {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ) :
    ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ :=
  fun k p i ↦ (lam i p.1)⁻¹ * F_ser k p i

/-- Definitional unfolding of `normalisedHSer`. -/
theorem normalisedHSer_def {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) :
    normalisedHSer F_ser lam = fun k p i ↦ (lam i p.1)⁻¹ * F_ser k p i := by rfl

/-- Coordinate evaluation of `normalisedHSer`. -/
theorem normalisedHSer_apply {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) (k : ℕ) (p : ℂ × (Fin N → ℂ)) (i : Fin N) :
    normalisedHSer F_ser lam k p i = (lam i p.1)⁻¹ * F_ser k p i := by rfl

/-- Leading order-`1` coefficient `a(x) := -H^(1)(x, 0) = -Λ(x)⁻¹ F^(1)(x, 0)` in Lemma 2. -/
noncomputable def normalFormOrderOneCoeff {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (x : ℂ) (i : Fin N) : ℂ :=
  -(lam i x)⁻¹ * F_ser 1 (x, 0) i

/-- Definitional unfolding of `normalFormOrderOneCoeff`. -/
theorem normalFormOrderOneCoeff_def {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) :
    normalFormOrderOneCoeff F_ser lam = fun x i ↦ -(lam i x)⁻¹ * F_ser 1 (x, 0) i := by rfl

/-- Coordinate evaluation of `normalFormOrderOneCoeff`. -/
theorem normalFormOrderOneCoeff_apply {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) (x : ℂ) (i : Fin N) :
    normalFormOrderOneCoeff F_ser lam x i = -(lam i x)⁻¹ * F_ser 1 (x, 0) i := by rfl

/-- Analytic right-hand side `G_an` of the normalised reduction :
`G(x, ℏ, y) = ℏ⁻² (H(x, ℏ, ℏ(a(x) + y)) - ℏ y) - V a(x)`. -/
noncomputable def normalisedReductionGAn {N : ℕ}
    (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ) :
    ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ :=
  fun p i ↦
    let a := normalFormOrderOneCoeff F_ser lam
    (p.2.1 ^ 2)⁻¹ *
        (normalisedHAn F_an lam (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) i - p.2.1 * p.2.2 i) -
      (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1

/-- Definitional unfolding of `normalisedReductionGAn`. -/
theorem normalisedReductionGAn_def {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ) :
    normalisedReductionGAn F_an F_ser lam = fun p i ↦
      let a := normalFormOrderOneCoeff F_ser lam
      (p.2.1 ^ 2)⁻¹ *
          (normalisedHAn F_an lam (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) i - p.2.1 * p.2.2 i) -
        (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1 := by rfl

/-- Coordinate evaluation of `normalisedReductionGAn`. -/
theorem normalisedReductionGAn_apply {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (p : ℂ × ℂ × (Fin N → ℂ)) (i : Fin N) :
    normalisedReductionGAn F_an F_ser lam p i =
      let a := normalFormOrderOneCoeff F_ser lam
      (p.2.1 ^ 2)⁻¹ *
          (normalisedHAn F_an lam (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) i - p.2.1 * p.2.2 i) -
        (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1 := by rfl

/-- Formal series coefficients `G_ser` of the normalised reduction :
order `k + 2` coefficient of `Ĥ(x, ℏ, ℏ(a(x) + y)) - ℏ y`, minus `V a(x)` at `k = 0`. -/
noncomputable def normalisedReductionGSer {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ) :
    ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ :=
  fun k p i ↦
    let a := normalFormOrderOneCoeff F_ser lam
    (∑ r ∈ Finset.range (k + 3),
        ((k + 2 - r).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + 2 - r)
            (fun h : ℂ ↦ normalisedHSer F_ser lam r (p.1, h • (a p.1 + p.2)) i) 0) -
      if k = 0 then (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1 else 0

/-- Definitional unfolding of `normalisedReductionGSer`. -/
theorem normalisedReductionGSer_def {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) :
    normalisedReductionGSer F_ser lam = fun k p i ↦
      let a := normalFormOrderOneCoeff F_ser lam
      (∑ r ∈ Finset.range (k + 3),
          ((k + 2 - r).factorial : ℂ)⁻¹ *
            iteratedDeriv (k + 2 - r)
              (fun h : ℂ ↦ normalisedHSer F_ser lam r (p.1, h • (a p.1 + p.2)) i) 0) -
        if k = 0 then (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1 else 0 := by rfl

/-- Coordinate evaluation of `normalisedReductionGSer`. -/
theorem normalisedReductionGSer_apply {N : ℕ} (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ)
    (lam : Fin N → ℂ → ℂ) (k : ℕ) (p : ℂ × (Fin N → ℂ)) (i : Fin N) :
    normalisedReductionGSer F_ser lam k p i =
      let a := normalFormOrderOneCoeff F_ser lam
      (∑ r ∈ Finset.range (k + 3),
          ((k + 2 - r).factorial : ℂ)⁻¹ *
            iteratedDeriv (k + 2 - r)
              (fun h : ℂ ↦ normalisedHSer F_ser lam r (p.1, h • (a p.1 + p.2)) i) 0) -
        if k = 0 then (lam i p.1)⁻¹ * deriv (fun u ↦ a u i) p.1 else 0 := by rfl

/-- Lift a formal series `g` under `f = ℏ (a + g)`. -/
noncomputable def normalisedReductionLift {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (g : ℕ → ℂ → Fin N → ℂ) : ℕ → ℂ → Fin N → ℂ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ normalFormOrderOneCoeff F_ser lam x + g 0 x
  | k + 2 => fun x ↦ g (k + 1) x

@[simp, grind =] theorem normalisedReductionLift_zero {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (g : ℕ → ℂ → Fin N → ℂ) (x : ℂ) : normalisedReductionLift F_ser lam g 0 x = 0 := by rfl

@[simp, grind =] theorem normalisedReductionLift_one {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (g : ℕ → ℂ → Fin N → ℂ) (x : ℂ) :
    normalisedReductionLift F_ser lam g 1 x = normalFormOrderOneCoeff F_ser lam x + g 0 x := by
  rfl

@[simp, grind =] theorem normalisedReductionLift_add_two {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (g : ℕ → ℂ → Fin N → ℂ) (k : ℕ) (x : ℂ) :
    normalisedReductionLift F_ser lam g (k + 2) x = g (k + 1) x := by rfl

/-- Descend a formal series `f` under `g = ℏ⁻¹ f - a`. -/
noncomputable def normalisedReductionDescend {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (f : ℕ → ℂ → Fin N → ℂ) : ℕ → ℂ → Fin N → ℂ
  | 0 => fun x ↦ f 1 x - normalFormOrderOneCoeff F_ser lam x
  | k + 1 => fun x ↦ f (k + 2) x

@[simp, grind =] theorem normalisedReductionDescend_zero {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (f : ℕ → ℂ → Fin N → ℂ) (x : ℂ) :
    normalisedReductionDescend F_ser lam f 0 x =
      f 1 x - normalFormOrderOneCoeff F_ser lam x := by rfl

@[simp, grind =] theorem normalisedReductionDescend_succ {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (f : ℕ → ℂ → Fin N → ℂ) (k : ℕ) (x : ℂ) :
    normalisedReductionDescend F_ser lam f (k + 1) x = f (k + 2) x := by rfl

theorem normalisedReductionDescend_lift {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    (g : ℕ → ℂ → Fin N → ℂ) (n : ℕ) (x : ℂ) :
    normalisedReductionDescend F_ser lam (normalisedReductionLift F_ser lam g) n x = g n x := by
  cases n <;> simp

theorem normalisedReductionLift_descend {N : ℕ}
    (F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ) (lam : Fin N → ℂ → ℂ)
    {f : ℕ → ℂ → Fin N → ℂ} {x : ℂ} (hf0 : f 0 x = 0) (n : ℕ) :
    normalisedReductionLift F_ser lam (normalisedReductionDescend F_ser lam f) n x = f n x := by
  rcases n with _ | _ | k <;> simp [hf0]

end NormalisedReductionDefs

section NormalisedReductionCorrespondence

/-- Exact ODE correspondence for the substitution `f = ℏ (a + g)`:
for `ℏ ≠ 0` and nonvanishing `lam i x`, `f` solves `ℏ ∂_x f = F_an(x, ℏ, f)` at `x` iff `g` solves
`ℏ V g = g + ℏ G_an(x, ℏ, g)` at `x`. -/
theorem normalisedReduction_exact_iff {N : ℕ}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ} {g : ℂ → Fin N → ℂ} {x h : ℂ}
    (hh : h ≠ 0) (hlam : ∀ i, lam i x ≠ 0)
    (ha : DifferentiableAt ℂ (normalFormOrderOneCoeff F_ser lam) x)
    (hg : DifferentiableAt ℂ g x) :
    h • deriv (fun z ↦ h • (normalFormOrderOneCoeff F_ser lam z + g z)) x =
        F_an (x, h, h • (normalFormOrderOneCoeff F_ser lam x + g x)) ↔
      h • deriv g x = fun i ↦
        lam i x * (g x i + h * normalisedReductionGAn F_an F_ser lam (x, h, g x) i) := by
  let a := normalFormOrderOneCoeff F_ser lam
  have hf_deriv : deriv (fun z ↦ h • (a z + g z)) x = h • (deriv a x + deriv g x) :=
    ((ha.hasDerivAt.add hg.hasDerivAt).const_smul h).deriv
  have hproj {f : ℂ → Fin N → ℂ} (hf : DifferentiableAt ℂ f x) (i : Fin N) :
      deriv f x i = deriv (fun u ↦ f u i) x :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
      x hf.hasDerivAt).deriv).symm
  have hproj_a (i : Fin N) : deriv a x i = deriv (fun u ↦ a u i) x := hproj ha i
  have hproj_g (i : Fin N) : deriv g x i = deriv (fun u ↦ g u i) x := hproj hg i
  rw [hf_deriv]
  simp only [funext_iff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hproj_a, hproj_g,
    normalisedReductionGAn_apply, normalisedHAn_apply]
  refine forall_congr' fun i ↦ ?_
  have hli : lam i x ≠ 0 := hlam i
  constructor <;> intro heq
  · have h1 := congrArg (· * h⁻¹) heq
    have h2 : h * deriv (fun u ↦ a u i) x + h * deriv (fun u ↦ g u i) x =
        F_an (x, h, h • (a x + g x)) i * h⁻¹ := by
      rw [← h1]; field_simp [hh]
    rw [eq_sub_of_add_eq' h2]; field_simp [hh, hli]; ring
  · have h1 := congrArg (· * h) heq
    have hrhs : lam i x * (g x i + h * ((h ^ 2)⁻¹ * ((lam i x)⁻¹ *
          F_an (x, h, h • (a x + g x)) i - h * g x i) -
          (lam i x)⁻¹ * deriv (fun u ↦ a u i) x)) * h =
        F_an (x, h, h • (a x + g x)) i - h ^ 2 * deriv (fun u ↦ a u i) x := by
      field_simp [hh, hli]; ring
    rw [hrhs] at h1
    linear_combination h1

private lemma norm_iteratedDeriv_le_of_closedBall' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E} {r K : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) r))
    (hb : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ 0‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hφ
  have hnorm_circ : ‖∮ w in C((0 : ℂ), r), (1 / (w - 0) ^ (n + 1)) • φ w‖ ≤
      2 * Real.pi * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - 0‖ = r := by simpa [dist_eq_norm] using hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; simpa using hw_norm.le
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw_cb) (by positivity)
  have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ 0‖ =
      (2 * Real.pi / (n.factorial : ℝ)) * ‖iteratedDeriv n φ 0‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs, show 2 * Real.pi * r * (K / r ^ (n + 1)) =
      (2 * Real.pi / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) by
    rw [pow_succ']; field_simp [hr.ne', (Nat.cast_pos.mpr n.factorial_pos).ne',
      Real.two_pi_pos.ne']] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

theorem norm_taylor_sub_sum_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℂ → E} {R B : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R))
    (hb : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖g w‖ ≤ B)
    (M : ℕ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (R / 2)) :
    ‖g t - ∑ m ∈ Finset.range M, (t ^ m / (m.factorial : ℂ)) • iteratedDeriv m g 0‖ ≤
      2 * max B 0 * (‖t‖ / R) ^ M := by
  have hsum := Complex.hasSum_taylorSeries_on_ball (hg.mono Metric.ball_subset_closedBall)
    (Metric.ball_subset_ball (half_le_self hR.le) ht)
  have hterm_eq (n : ℕ) : (n.factorial : ℂ)⁻¹ • (t - 0) ^ n • iteratedDeriv n g 0 =
      (t ^ n / (n.factorial : ℂ)) • iteratedDeriv n g 0 := by
    rw [sub_zero, smul_smul, div_eq_mul_inv, mul_comm]
  have hsub : g t - ∑ m ∈ Finset.range M, (t ^ m / (m.factorial : ℂ)) • iteratedDeriv m g 0 =
      ∑' j : ℕ, (t ^ (j + M) / ((j + M).factorial : ℂ)) • iteratedDeriv (j + M) g 0 := by
    have h1 : (∑ m ∈ Finset.range M, (t ^ m / (m.factorial : ℂ)) • iteratedDeriv m g 0) +
        (∑' j : ℕ, (t ^ (j + M) / ((j + M).factorial : ℂ)) • iteratedDeriv (j + M) g 0) = g t := by
      rw [← (hsum.summable.sum_add_tsum_nat_add M).trans hsum.tsum_eq]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ (hterm_eq n).symm)
        (tsum_congr fun j ↦ (hterm_eq (j + M)).symm)
    exact sub_eq_of_eq_add' h1.symm
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have htr : ‖t‖ / R ≤ 1 / 2 := by
    have ht2 : ‖t‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    rw [div_le_iff₀ hR]; linarith
  have hgeom : Summable fun j : ℕ ↦ (max B 0 * (‖t‖ / R) ^ M) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hbd_j (j : ℕ) :
      ‖(t ^ (j + M) / ((j + M).factorial : ℂ)) • iteratedDeriv (j + M) g 0‖ ≤
        (max B 0 * (‖t‖ / R) ^ M) * (1 / 2 : ℝ) ^ j := by
    have hd := norm_iteratedDeriv_le_of_closedBall' hR hg
      (fun w hw ↦ (hb w hw).trans (le_max_left B 0)) (j + M)
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    calc (‖t‖ ^ (j + M) / ((j + M).factorial : ℝ)) * ‖iteratedDeriv (j + M) g 0‖
        ≤ (‖t‖ ^ (j + M) / ((j + M).factorial : ℝ)) *
            (((j + M).factorial : ℝ) * max B 0 / R ^ (j + M)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (max B 0 * (‖t‖ / R) ^ M) * (‖t‖ / R) ^ j := by
          rw [div_pow, div_pow, pow_add]
          field_simp [hR.ne', (Nat.cast_pos.mpr (j + M).factorial_pos).ne']; ring
      _ ≤ (max B 0 * (‖t‖ / R) ^ M) * (1 / 2 : ℝ) ^ j := by gcongr
  have hs_n := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_j
  rw [hsub]
  refine (norm_tsum_le_tsum_norm hs_n).trans ((hs_n.tsum_le_tsum hbd_j hgeom).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num; ring_nf; exact le_rfl

private lemma iteratedDeriv_id_mul_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun h : ℂ ↦ h * φ h) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k φ 0 := by
  induction k generalizing φ with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have hderiv : HasDerivAt (fun h : ℂ ↦ h * φ h) (1 * φ 0 + 0 * deriv φ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hφ.differentiableAt.hasDerivAt
    simpa using hderiv.deriv
  | succ k ih =>
    have hev : deriv (fun h : ℂ ↦ h * φ h) =ᶠ[𝓝 (0 : ℂ)] fun h ↦ φ h + h * deriv φ h := by
      filter_upwards [hφ.eventually_analyticAt] with h hh
      exact ((hasDerivAt_id h).mul hh.differentiableAt.hasDerivAt).deriv.trans (by simp)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
    have hcd1 : ContDiffAt ℂ (k + 1) φ 0 := hφ.contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (k + 1) (fun h : ℂ ↦ h * deriv φ h) 0 :=
      (analyticAt_id.mul hφ.deriv).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hcd1 hcd2, ih hφ.deriv, ← iteratedDeriv_succ' (n := k)]
    push_cast; ring

private lemma iteratedDeriv_pow_mul_zero {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    {r m : ℕ} (hrm : r ≤ m) :
    ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun h : ℂ ↦ h ^ r * φ h) 0) =
      ((m - r).factorial : ℂ)⁻¹ * iteratedDeriv (m - r) φ 0 := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hrk : r ≤ k := by omega
    have hrew : (fun h : ℂ ↦ h ^ (r + 1) * φ h) = fun h ↦ h * (h ^ r * φ h) := by
      ext h; rw [pow_succ']; ring
    have hpow_an : AnalyticAt ℂ (fun h : ℂ ↦ h ^ r * φ h) 0 :=
      (analyticAt_id.pow r).mul hφ
    rw [hrew, iteratedDeriv_id_mul_zero hpow_an k]
    have hk_eq : ((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)⁻¹ = (k.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
    calc ((k + 1).factorial : ℂ)⁻¹ * (((k + 1 : ℕ) : ℂ) * iteratedDeriv k (fun h ↦ h ^ r * φ h) 0)
        = (((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)⁻¹) *
            iteratedDeriv k (fun h ↦ h ^ r * φ h) 0 := by ring
      _ = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun h ↦ h ^ r * φ h) 0 := by rw [hk_eq]
      _ = ((k - r).factorial : ℂ)⁻¹ * iteratedDeriv (k - r) φ 0 := ih hrk
      _ = ((k + 1 - (r + 1)).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1 - (r + 1)) φ 0 := by
          simp [Nat.succ_sub_succ]

theorem differentiableOn_normalisedHSer {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y)) (k : ℕ) :
    DifferentiableOn ℂ (normalisedHSer F_ser lam k) (X ×ˢ Y) := differentiableOn_pi.mpr fun i ↦
  ((((hlam_diff i).comp (differentiableOn_fst (s := X ×ˢ Y)) fun _ hp ↦ hp.1).inv
    fun _ hp ↦ hlam_ne i _ hp.1).mul ((differentiableOn_pi.mp (hF k)) i)).congr
    fun _ _ ↦ (normalisedHSer_apply _ _ _ _ _).symm

theorem differentiableOn_normalFormOrderOneCoeff {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (h0Y : (0 : Fin N → ℂ) ∈ Y) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hF1 : DifferentiableOn ℂ (F_ser 1) (X ×ˢ Y)) :
    DifferentiableOn ℂ (normalFormOrderOneCoeff F_ser lam) X := differentiableOn_pi.mpr fun i ↦
  (((hlam_diff i).inv (hlam_ne i)).neg.mul ((differentiableOn_pi.mp (hF1.comp
    (differentiableOn_id.prodMk (differentiableOn_const 0)) fun _ hx ↦ ⟨hx, h0Y⟩)) i)).congr
    fun _ _ ↦ (normalFormOrderOneCoeff_apply _ _ _ _).symm

private lemma differentiableOn_iteratedDeriv_H_slice {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hY : IsOpen Y) (h0Y : (0 : Fin N → ℂ) ∈ Y)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y)) (r d : ℕ) (i : Fin N) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦
      iteratedDeriv d (fun h : ℂ ↦
        normalisedHSer F_ser lam r (p.1, h • (normalFormOrderOneCoeff F_ser lam p.1 + p.2)) i) 0)
      (X ×ˢ Set.univ) := by
  let a := normalFormOrderOneCoeff F_ser lam
  have ha_diff := differentiableOn_normalFormOrderOneCoeff h0Y hlam_diff hlam_ne (hF 1)
  have hH_diff := differentiableOn_normalisedHSer hlam_diff hlam_ne hF r
  intro p₀ hp₀
  have hmapY_cont : ContinuousAt (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ q.2 • (a q.1.1 + q.1.2))
      (p₀, 0) :=
    continuousAt_snd.smul ((ha_diff.continuousOn.continuousAt (hX.mem_nhds hp₀.1)).comp_of_eq
      (continuousAt_fst.comp continuousAt_fst) rfl |>.add (continuousAt_snd.comp continuousAt_fst))
  have hnhds := hmapY_cont.preimage_mem_nhds (by simpa using hY.mem_nhds h0Y)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hnhds
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (continuousAt_fst.preimage_mem_nhds (hX.mem_nhds hp₀.1)) hU₁)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  let R : ℝ := r₂ / 2
  have hR : 0 < R := half_pos hr₂
  have hΦ_an : ∀ p ∈ Metric.ball p₀ r₁, ∀ h ∈ Metric.closedBall (0 : ℂ) R,
      AnalyticAt ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦
        normalisedHSer F_ser lam r (q.1.1, q.2 • (a q.1.1 + q.1.2)) i) (p, h) := fun p hp h hh ↦ by
    have hhU₂ : h ∈ U₂ := hr₂_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖h‖ ≤ r₂ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right, R] using hh
      linarith)
    have hH_an : AnalyticAt ℂ (fun z : ℂ × (Fin N → ℂ) ↦ normalisedHSer F_ser lam r z i)
        (p.1, h • (a p.1 + p.2)) :=
      ((differentiableOn_pi.mp hH_diff) i).analyticAt_of_finiteDimensional
        ((hX.prod hY).mem_nhds ⟨(hr₁_sub hp).1, hU_sub (Set.mk_mem_prod (hr₁_sub hp).2 hhU₂)⟩)
    have ha_an : AnalyticAt ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ a q.1.1) (p, h) :=
      (ha_diff.analyticAt_of_finiteDimensional (hX.mem_nhds (hr₁_sub hp).1)).comp_of_eq
        (analyticAt_fst.comp analyticAt_fst) rfl
    exact hH_an.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.smul (ha_an.add (analyticAt_snd.comp analyticAt_fst)))) rfl
  let F_circ : (ℂ × (Fin N → ℂ)) × ℂ → ℂ := fun q ↦
    (1 / (q.2 - 0) ^ (d + 1)) • normalisedHSer F_ser lam r (q.1.1, q.2 • (a q.1.1 + q.1.2)) i
  have hInt_an : AnalyticAt ℂ (fun p : ℂ × (Fin N → ℂ) ↦
      ∮ ζ in C((0 : ℂ), R), F_circ (p, ζ)) p₀ := by
    refine TauCeti.analyticAt_circleIntegral (V := ℂ × (Fin N → ℂ)) (E := ℂ) (f := F_circ)
      (c := 0) (R := R) fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = R := by
      rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] at hζ; exact hζ
    exact (analyticAt_const.div ((analyticAt_snd.sub analyticAt_const).pow (d + 1))
      (pow_ne_zero (d + 1) (by simpa using norm_ne_zero_iff.mp (hζ_norm ▸ hR.ne')))).smul
        (hΦ_an p₀ (Metric.mem_ball_self hr₁) ζ (by rw [Metric.mem_closedBall, dist_zero_right,
          hζ_norm]))
  let c₀ : ℂ := (d.factorial : ℂ) / (2 * Real.pi * Complex.I)
  have hev : (fun p : ℂ × (Fin N → ℂ) ↦
      c₀ • ∮ ζ in C((0 : ℂ), R), F_circ (p, ζ)) =ᶠ[𝓝 p₀]
      fun p : ℂ × (Fin N → ℂ) ↦ iteratedDeriv d (fun h : ℂ ↦
        normalisedHSer F_ser lam r (p.1, h • (a p.1 + p.2)) i) 0 := by
    filter_upwards [Metric.ball_mem_nhds p₀ hr₁] with p hp
    have hslice : DifferentiableOn ℂ
        (fun h : ℂ ↦ normalisedHSer F_ser lam r (p.1, h • (a p.1 + p.2)) i)
        (Metric.closedBall (0 : ℂ) R) := fun h hh ↦
      ((hΦ_an p hp h hh).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt
    change c₀ • ∮ ζ in C((0 : ℂ), R), (1 / (ζ - 0) ^ (d + 1)) •
        normalisedHSer F_ser lam r (p.1, ζ • (a p.1 + p.2)) i = _
    rw [hslice.circleIntegral_one_div_sub_center_pow_smul hR d, smul_smul, show c₀ *
        (2 * Real.pi * Complex.I / (d.factorial : ℂ)) = 1 by
      simp only [c₀]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)], one_smul]
  exact (((((c₀ • ContinuousLinearMap.id ℂ ℂ).analyticAt _).comp hInt_an).congr
    hev).differentiableAt).differentiableWithinAt

theorem differentiableOn_normalisedReductionGSer {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hY : IsOpen Y) (h0Y : (0 : Fin N → ℂ) ∈ Y)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y)) (k : ℕ) :
    DifferentiableOn ℂ (normalisedReductionGSer F_ser lam k) (X ×ˢ Set.univ) := by
  let a := normalFormOrderOneCoeff F_ser lam
  have ha_diff := differentiableOn_normalFormOrderOneCoeff h0Y hlam_diff hlam_ne (hF 1)
  refine differentiableOn_pi.mpr fun i ↦ ((DifferentiableOn.fun_sum fun r _ ↦
    (differentiableOn_iteratedDeriv_H_slice hX hY h0Y hlam_diff hlam_ne hF r (k + 2 - r)
      i).const_mul _).sub ?_).congr fun _ _ ↦ (normalisedReductionGSer_apply _ _ _ _ _).symm
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    have hfst : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ p.1) (X ×ˢ Set.univ) :=
      differentiableOn_fst
    exact ((hlam_diff i |>.comp hfst fun _ hp ↦ hp.1).inv fun _ hp ↦ hlam_ne i _ hp.1).mul
      ((((differentiableOn_pi.mp ha_diff) i).deriv hX).comp hfst fun _ hp ↦ hp.1)
  · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0

private lemma deriv_apply_eq {N : ℕ} {f : ℂ → Fin N → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (i : Fin N) :
    deriv f x i = deriv (fun u ↦ f u i) x :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
    x hf.hasDerivAt).deriv).symm

private lemma iteratedDeriv_apply_eq {N : ℕ} {g : ℂ → Fin N → ℂ} {x : ℂ} {n : ℕ}
    (hg : ContDiffAt ℂ n g x) (i : Fin N) :
    iteratedDeriv n g x i = iteratedDeriv n (fun h ↦ g h i) x :=
  (continuousLinearMap_iteratedDeriv_comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i) hg).symm

private lemma isFormalSolution_congr' {N : ℕ} {U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {f g : ℕ → ℂ → Fin N → ℂ}
    (hfg : ∀ n, Set.EqOn (f n) (g n) U) :
    IsFormalSolution U Y F f ↔ IsFormalSolution U Y F g := by
  have fwd (a b : ℕ → ℂ → Fin N → ℂ) (hab : ∀ n, Set.EqOn (a n) (b n) U)
      (ha : IsFormalSolution U Y F a) : IsFormalSolution U Y F b := by
    rcases ha with ⟨hU, hY, ha_diff, ha0, ha_eq⟩
    refine ⟨hU, hY, fun n ↦ (ha_diff n).congr fun x hx ↦ (hab n hx).symm,
      fun x hx ↦ hab 0 hx ▸ ha0 x hx, fun x hx ↦ ⟨?_, fun n ↦ ?_⟩⟩
    · exact (formalComposeCoeff_congr_upto fun j _ ↦ (hab j hx).symm).trans (ha_eq x hx).1
    · have hev : b n =ᶠ[𝓝 x] a n :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ (hab n hz).symm
      rw [hev.deriv_eq, formalComposeCoeff_congr_upto fun j _ ↦ (hab j hx).symm]
      exact (ha_eq x hx).2 n
  exact ⟨fwd f g hfg, fwd g f fun n x hx ↦ (hfg n hx).symm⟩

private lemma iteratedDeriv_eq_zero_of_bound_pow {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    {K ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    (hbd : ∀ h ∈ Metric.ball (0 : ℂ) ρ, ‖φ h‖ ≤ K * ‖h‖ ^ (m + 1)) :
    iteratedDeriv m φ 0 = 0 := by
  obtain ⟨r_a, hr_a, hball_a⟩ := Metric.mem_nhds_iff.mp
    (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  let K' : ℝ := max K 0
  let M_c : ℝ := (m.factorial : ℝ) * K' + 1
  have hM_c : 0 < M_c := by positivity
  let δ := min (min (ρ / 2) (r_a / 2)) (ε / M_c)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hρ) (half_pos hr_a)) (div_pos hε hM_c)
  have hcb : Metric.closedBall (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) r_a :=
    Metric.closedBall_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self hr_a))
  have hca := norm_iteratedDeriv_le_of_closedBall' hδ
    (fun _ hw ↦ (hball_a (hcb hw)).differentiableWithinAt) (fun w hw ↦ by
      have hw_le : ‖w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hw_ρ : w ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (hw_le.trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)))
      exact (hbd w hw_ρ).trans (mul_le_mul (le_max_left K 0)
        (pow_le_pow_left₀ (norm_nonneg w) hw_le (m + 1)) (by positivity) (le_max_right K 0))) m
  rw [show (m.factorial : ℝ) * (K' * δ ^ (m + 1)) / δ ^ m = (m.factorial : ℝ) * K' * δ by
    rw [pow_succ]; field_simp [hδ.ne']] at hca
  calc ‖iteratedDeriv m φ 0‖ ≤ (m.factorial : ℝ) * K' * δ := hca
    _ ≤ M_c * δ := mul_le_mul_of_nonneg_right (by dsimp [M_c]; linarith) hδ.le
    _ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_c.le).trans_eq
        (mul_div_cancel₀ ε hM_c.ne')

theorem sum_normalisedReductionGSer_reidx {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hY : IsOpen Y) {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF0 : DifferentiableOn ℂ (F_ser 0) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    {x : ℂ} (hx : x ∈ X) (y : Fin N → ℂ) (i : Fin N) (n : ℕ) (h : ℂ) :
    h * y i + ∑ k ∈ Finset.range n, h ^ (k + 2) *
        (normalisedReductionGSer F_ser lam k (x, y) i +
          if k = 0 then (lam i x)⁻¹ *
            deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x else 0) =
      ∑ r ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (n + 2 - r),
        (h ^ (r + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ normalisedHSer F_ser lam r
            (x, t • (normalFormOrderOneCoeff F_ser lam x + y)) i) 0 := by
  let a := normalFormOrderOneCoeff F_ser lam
  let H_ser := normalisedHSer F_ser lam
  have hli : lam i x ≠ 0 := (hNF.2.1 i).2 x hx
  have hH0_0 : H_ser 0 (x, 0) i = 0 := by
    simp [H_ser, normalisedHSer_apply, hNF.2.2.1 x hx]
  have hH0_1 : iteratedDeriv 1 (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) 0 = a x i + y i := by
    have hF0_diff : DifferentiableAt ℂ (fun z : Fin N → ℂ ↦ F_ser 0 (x, z)) 0 :=
      (hF0.comp ((differentiableOn_const x).prodMk differentiableOn_id)
        fun _ hy ↦ ⟨hx, hy⟩).differentiableAt (hY.mem_nhds hNF.1)
    have hlin : HasDerivAt (fun t : ℂ ↦ t • (a x + y)) (a x + y) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (a x + y)
    have hF0_i : HasFDerivAt (fun z : Fin N → ℂ ↦ F_ser 0 (x, z) i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).comp
          (fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0)) ((0 : ℂ) • (a x + y)) := by
      rw [zero_smul]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp
        0 hF0_diff.hasFDerivAt
    rw [iteratedDeriv_one,
      show (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) =
          fun y_1 ↦ (lam i x)⁻¹ * ((fun z ↦ F_ser 0 (x, z) i) ∘ fun t ↦ t • (a x + y)) y_1
        from rfl, ((hF0_i.comp_hasDerivAt 0 hlin).const_mul (lam i x)⁻¹).deriv]
    change (lam i x)⁻¹ * fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0 (a x + y) i = a x i + y i
    rw [hNF.2.2.2 x hx (a x + y) i, inv_mul_cancel_left₀ hli]; rfl
  have hH1_0 : H_ser 1 (x, 0) i = -a x i := by
    simp [H_ser, normalisedHSer_apply, a, normalFormOrderOneCoeff_apply]
  let T : ℕ → ℕ → ℂ := fun r m ↦
    if 2 ≤ r + m then (h ^ (r + m) / (m.factorial : ℂ)) *
      iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0 else 0
  have hsum_G : (∑ k ∈ Finset.range n, h ^ (k + 2) *
      (normalisedReductionGSer F_ser lam k (x, y) i +
        if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0)) =
      ∑ d ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (d + 1), T r (d - r) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz0 : (∑ r ∈ Finset.range (0 + 1), T r (0 - r)) = 0 := by simp [T]
    have hz1 : (∑ r ∈ Finset.range (0 + 1 + 1), T r (1 - r)) = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [T]
    rw [hz1, hz0, add_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [normalisedReductionGSer_apply]
    rw [show (∑ r ∈ Finset.range (k + 3), ((k + 2 - r).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + 2 - r) (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0) -
          (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) +
          (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) =
        ∑ r ∈ Finset.range (k + 3), ((k + 2 - r).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + 2 - r) (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0 by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ k + 1 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    dsimp only [T]
    rw [ite_eq_left_iff.mpr fun hle ↦ absurd (by omega : 2 ≤ r + (k + 1 + 1 - r)) hle,
      show r + (k + 1 + 1 - r) = k + 2 by omega, div_eq_mul_inv]; ring
  have hmiss : (∑ r ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (n + 2 - r),
      (if 2 ≤ r + m then (0 : ℂ) else (h ^ (r + m) / (m.factorial : ℂ)) *
        iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0)) = h * y i := by
    rw [Finset.sum_range_succ']
    have h0_sum : (∑ m ∈ Finset.range (n + 2 - 0),
        if 2 ≤ 0 + m then (0 : ℂ) else (h ^ (0 + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) 0) =
        h * (a x i + y i) := by
      rw [Nat.sub_zero, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero (fun m _ ↦ ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm)]
      simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, div_one, iteratedDeriv_zero, zero_smul, hH0_0, hH0_1, mul_zero,
        zero_add, add_zero, ↓reduceIte, show ¬(2 ≤ 1) by omega, ite_self]
    have h1_sum : (∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 2 - (r + 1)),
        if 2 ≤ r + 1 + m then (0 : ℂ) else (h ^ (r + 1 + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ H_ser (r + 1) (x, t • (a x + y)) i) 0) =
        -(h * a x i) := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ Finset.sum_eq_zero fun m _ ↦
          ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm),
        show n + 2 - (0 + 1) = n + 1 by omega, Finset.sum_range_succ',
        Finset.sum_eq_zero (fun m _ ↦ ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm)]
      simp only [Nat.add_zero, pow_one, Nat.factorial_zero, Nat.cast_one, div_one,
        iteratedDeriv_zero, zero_smul, hH1_0, zero_add, ↓reduceIte, show ¬(2 ≤ 1) by omega]
      ring
    rw [h0_sum, h1_sum]; ring
  rw [hsum_G, ← reidx_triangular_sum (n + 2) T, ← hmiss, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [T]; split_ifs <;> ring

private lemma analyticAt_poly {N : ℕ} (c : ℕ → Fin N → ℂ) (d : ℕ) :
    AnalyticAt ℂ (fun h : ℂ ↦ ∑ j ∈ Finset.range (d + 1), h ^ j • c j) 0 :=
  Finset.analyticAt_fun_sum _ fun j _ ↦
    ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow j).smul analyticAt_const

private lemma contDiffAt_poly_comp {N : ℕ} {Y : Set (Fin N → ℂ)} (hY : IsOpen Y)
    {Φ : (Fin N → ℂ) → Fin N → ℂ} (hΦ : DifferentiableOn ℂ Φ Y) {c : ℕ → Fin N → ℂ}
    (hc0 : c 0 ∈ Y) (d m : ℕ) :
    ContDiffAt ℂ m (fun h : ℂ ↦ Φ (∑ j ∈ Finset.range (d + 1), h ^ j • c j)) 0 := by
  have hsum0 : (∑ j ∈ Finset.range (d + 1), (0 : ℂ) ^ j • c j) = c 0 := by
    simp [Finset.sum_range_succ']
  exact ((hΦ.analyticAt_of_finiteDimensional (hY.mem_nhds hc0)).comp_of_eq
    (analyticAt_poly c d) hsum0).contDiffAt.of_le le_top

private lemma iteratedDeriv_comp_trunc_coord {N : ℕ} {Y : Set (Fin N → ℂ)} (hY : IsOpen Y)
    {Φ : (Fin N → ℂ) → Fin N → ℂ} (hΦ : DifferentiableOn ℂ Φ Y) {c : ℕ → Fin N → ℂ}
    (hc0 : c 0 ∈ Y) {m M : ℕ} (hmM : m ≤ M) (i : Fin N) :
    iteratedDeriv m (fun h : ℂ ↦ Φ (∑ j ∈ Finset.range (M + 1), h ^ j • c j) i) 0 =
      iteratedDeriv m (fun h : ℂ ↦ Φ (∑ j ∈ Finset.range (m + 1), h ^ j • c j) i) 0 := by
  rw [← iteratedDeriv_apply_eq (contDiffAt_poly_comp hY hΦ hc0 M m) i,
    iteratedDeriv_comp_trunc_eq hY hΦ hc0 hmM,
    iteratedDeriv_apply_eq (contDiffAt_poly_comp hY hΦ hc0 m m) i]

private lemma formalComposeCoeff_normalisedReductionGSer {N : ℕ} {X U : Set ℂ}
    {Y : Set (Fin N → ℂ)} (hX : IsOpen X) (hY : IsOpen Y) (hsub : U ⊆ X)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    (g : ℕ → ℂ → Fin N → ℂ) (hg0 : ∀ x ∈ U, g 0 x = 0) (n : ℕ) {x : ℂ} (hx : x ∈ U)
    (i : Fin N) :
    formalComposeCoeff (normalisedHSer F_ser lam) (normalisedReductionLift F_ser lam g)
        (n + 2) x i =
      g (n + 1) x i + formalComposeCoeff (normalisedReductionGSer F_ser lam) g n x i +
        if n = 0 then (lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x
        else 0 := by
  let a := normalFormOrderOneCoeff F_ser lam
  let H_ser := normalisedHSer F_ser lam
  let G_ser := normalisedReductionGSer F_ser lam
  let f := normalisedReductionLift F_ser lam g
  have hxX : x ∈ X := hsub hx
  have h0Y : (0 : Fin N → ℂ) ∈ Y := hNF.1
  have hlam_diff : ∀ j, DifferentiableOn ℂ (lam j) X := fun j ↦ (hNF.2.1 j).1
  have hlam_ne : ∀ j, ∀ z ∈ X, lam j z ≠ 0 := fun j ↦ (hNF.2.1 j).2
  have hH_diff := differentiableOn_normalisedHSer hlam_diff hlam_ne hF
  have hG_diff := differentiableOn_normalisedReductionGSer hX hY h0Y hlam_diff hlam_ne hF
  have hH_slice (r : ℕ) : DifferentiableOn ℂ (fun y : Fin N → ℂ ↦ H_ser r (x, y)) Y :=
    (hH_diff r).comp ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hxX, hy⟩
  have hG_slice (k : ℕ) : DifferentiableOn ℂ (fun y : Fin N → ℂ ↦ G_ser k (x, y)) Set.univ :=
    (hG_diff k).comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun _ _ ↦ ⟨hxX, trivial⟩
  let P : ℂ → Fin N → ℂ := fun h ↦ ∑ j ∈ Finset.range (n + 2), h ^ j • g j x
  have hP0 : P 0 = 0 := by simp [P, Finset.sum_range_succ', hg0 x hx]
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_poly (fun j ↦ g j x) (n + 1)
  have hQ_eq (h : ℂ) : h • (a x + P h) = ∑ j ∈ Finset.range (n + 3), h ^ j • f j x := by
    ext j; dsimp only [P, f, a]
    rw [Finset.sum_range_succ' (fun j ↦ h ^ j • normalisedReductionLift F_ser lam g j x) (n + 2),
      Finset.sum_range_succ'
        (fun j ↦ h ^ (j + 1) • normalisedReductionLift F_ser lam g (j + 1) x) (n + 1),
      Finset.sum_range_succ' (fun k ↦ h ^ k • g k x) (n + 1)]
    simp only [normalisedReductionLift_zero, normalisedReductionLift_one,
      normalisedReductionLift_add_two, pow_zero, one_smul, pow_one, hg0 x hx, zero_add, add_zero,
      Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum,
      mul_add]
    have hpow : ∀ k, h * (h ^ (k + 1) * g (k + 1) x j) = h ^ (k + 1 + 1) * g (k + 1) x j :=
      fun k ↦ by rw [pow_succ']; ring
    simp_rw [hpow]; ring
  let pi_i := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i
  let L : ℂ → ℂ := fun h ↦ ∑ r ∈ Finset.range (n + 3), h ^ r * H_ser r (x, h • (a x + P h)) i
  let G_tilde : ℕ → (Fin N → ℂ) → ℂ := fun k y ↦
    G_ser k (x, y) i + if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0
  let R : ℂ → ℂ := fun h ↦ h * P h i + ∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * G_tilde k (P h)
  have hH_y_an (r : ℕ) := (hH_slice r).analyticAt_of_finiteDimensional (hY.mem_nhds h0Y)
  have hL_an_slice (r : ℕ) : AnalyticAt ℂ (fun h : ℂ ↦ H_ser r (x, h • (a x + P h)) i) 0 :=
    (pi_i.analyticAt _).comp ((hH_y_an r).comp_of_eq
      (analyticAt_id.smul (analyticAt_const.add hP_an)) (by simp))
  have hL_an : AnalyticAt ℂ L 0 :=
    Finset.analyticAt_fun_sum _ fun r _ ↦ (analyticAt_id.pow r).mul (hL_an_slice r)
  have hGk_y_an (k : ℕ) : AnalyticAt ℂ (fun y : Fin N → ℂ ↦ G_ser k (x, y)) 0 :=
    (hG_slice k).analyticAt_of_finiteDimensional (isOpen_univ.mem_nhds trivial)
  have hGt_an (k : ℕ) : AnalyticAt ℂ (G_tilde k) 0 :=
    ((pi_i.analyticAt _).comp (hGk_y_an k)).add analyticAt_const
  have hR_an : AnalyticAt ℂ R 0 :=
    (analyticAt_id.mul ((pi_i.analyticAt _).comp hP_an)).add (Finset.analyticAt_fun_sum _ fun k _ ↦
      (analyticAt_id.pow (k + 2)).mul ((hGt_an k).comp_of_eq hP_an hP0))
  have hL_coeff : ((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) L 0 =
      formalComposeCoeff H_ser f (n + 2) x i := by
    have hcd (r : ℕ) (_ : r ∈ Finset.range (n + 3)) :
        ContDiffAt ℂ (n + 2) (fun h : ℂ ↦ h ^ r * H_ser r (x, h • (a x + P h)) i) 0 :=
      ((analyticAt_id.pow r).mul (hL_an_slice r)).contDiffAt.of_le le_top
    rw [show iteratedDeriv (n + 2) L 0 = ∑ r ∈ Finset.range (n + 3),
          iteratedDeriv (n + 2) (fun h : ℂ ↦ h ^ r * H_ser r (x, h • (a x + P h)) i) 0 from
        iteratedDeriv_fun_sum hcd, Finset.mul_sum, formalComposeCoeff_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [iteratedDeriv_pow_mul_zero (hL_an_slice r) hr_le, Pi.smul_apply, smul_eq_mul,
      show (fun h : ℂ ↦ H_ser r (x, h • (a x + P h)) i) =
          fun h : ℂ ↦ H_ser r (x, ∑ j ∈ Finset.range (n + 2 + 1), h ^ j • f j x) i from
        funext fun h ↦ congrArg (fun z ↦ H_ser r (x, z) i) (hQ_eq h),
      iteratedDeriv_comp_trunc_coord hY (hH_slice r) (c := fun j ↦ f j x) (by simp [f, h0Y])
        (by omega : n + 2 - r ≤ n + 2) i,
      ← iteratedDeriv_apply_eq (contDiffAt_poly_comp hY (hH_slice r) (c := fun j ↦ f j x)
        (by simp [f, h0Y]) (n + 2 - r) (n + 2 - r)) i]
  have hR_coeff : ((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) R 0 =
      g (n + 1) x i + formalComposeCoeff G_ser g n x i +
        if n = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0 := by
    have hcd1 : ContDiffAt ℂ (n + 2) (fun h : ℂ ↦ h * P h i) 0 :=
      (analyticAt_id.mul ((pi_i.analyticAt _).comp hP_an)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (n + 2)
        (fun h : ℂ ↦ ∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * G_tilde k (P h)) 0 :=
      (Finset.analyticAt_fun_sum _ fun k _ ↦
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (k + 2)).mul
          ((hGt_an k).comp_of_eq hP_an hP0)).contDiffAt.of_le le_top
    have hP_term : ((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) (fun h : ℂ ↦ h * P h i) 0 =
        g (n + 1) x i := by
      have hpoly : (fun h : ℂ ↦ h * P h i) =
          fun h ↦ ∑ j ∈ Finset.range (n + 2), h ^ (j + 1) * g j x i := by
        ext h; simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
      have hcd_j (j : ℕ) (_ : j ∈ Finset.range (n + 2)) :
          ContDiffAt ℂ (n + 2) (fun h : ℂ ↦ h ^ (j + 1) * g j x i) 0 :=
        (((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (j + 1)).mul
          analyticAt_const).contDiffAt.of_le le_top
      rw [hpoly, iteratedDeriv_fun_sum hcd_j, Finset.mul_sum]
      have hterm (j : ℕ) (_ : j ∈ Finset.range (n + 2)) :
          ((n + 2).factorial : ℂ)⁻¹ *
              iteratedDeriv (n + 2) (fun h : ℂ ↦ h ^ (j + 1) * g j x i) 0 =
            if j = n + 1 then g (n + 1) x i else 0 := by
        rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
        split_ifs with h1 h2
        · subst h2; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))]
        · exact absurd (by omega) h2
        · exact absurd (by omega) h1
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_range]
    have hsum_term : ((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2)
        (fun h : ℂ ↦ ∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * G_tilde k (P h)) 0 =
        formalComposeCoeff G_ser g n x i +
          if n = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0 := by
      have hcd_k (k : ℕ) (_ : k ∈ Finset.range (n + 1)) :
          ContDiffAt ℂ (n + 2) (fun h : ℂ ↦ h ^ (k + 2) * G_tilde k (P h)) 0 :=
        (((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow (k + 2)).mul
          ((hGt_an k).comp_of_eq hP_an hP0)).contDiffAt.of_le le_top
      rw [iteratedDeriv_fun_sum hcd_k, Finset.mul_sum, formalComposeCoeff_def, Finset.sum_apply]
      have hcomp_k (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
          ((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2)
            (fun h : ℂ ↦ h ^ (k + 2) * G_tilde k (P h)) 0 =
          ((n - k).factorial : ℂ)⁻¹ * iteratedDeriv (n - k)
            (fun h : ℂ ↦ G_ser k (x, ∑ j ∈ Finset.range (n - k + 1), h ^ j • g j x)) 0 i +
            if k = 0 ∧ n = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0 := by
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcomp_an : AnalyticAt ℂ (fun h : ℂ ↦ G_tilde k (P h)) 0 :=
          (hGt_an k).comp_of_eq hP_an hP0
        rw [iteratedDeriv_pow_mul_zero hcomp_an (by omega : k + 2 ≤ n + 2),
          show n + 2 - (k + 2) = n - k by omega]
        have hcd_g : ContDiffAt ℂ (n - k) (fun h : ℂ ↦ G_ser k (x, P h) i) 0 :=
          ((pi_i.analyticAt _ |>.comp (hGk_y_an k)).comp_of_eq hP_an hP0).contDiffAt.of_le le_top
        rw [show (fun h : ℂ ↦ G_tilde k (P h)) = fun h : ℂ ↦ G_ser k (x, P h) i +
            (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) from rfl,
          iteratedDeriv_fun_add hcd_g contDiffAt_const, mul_add]
        congr 1
        · dsimp only [P]
          rw [show n + 2 = (n + 1) + 1 from rfl,
            iteratedDeriv_comp_trunc_coord isOpen_univ (hG_slice k) (c := fun j ↦ g j x) trivial
              (by omega : n - k ≤ n + 1) i,
            ← iteratedDeriv_apply_eq (contDiffAt_poly_comp isOpen_univ (hG_slice k)
              (c := fun j ↦ g j x) trivial (n - k) (n - k)) i]
        · rw [iteratedDeriv_const]
          by_cases hk0 : k = 0 <;> by_cases hn0 : n = 0 <;> simp [hk0, hn0]
      rw [Finset.sum_congr rfl hcomp_k, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul]) (by by_cases hn0 : n = 0 <;> simp [hn0])
    rw [show R = fun h : ℂ ↦ (h * P h i) +
          ∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * G_tilde k (P h) from rfl,
      iteratedDeriv_fun_add hcd1 hcd2, mul_add, hP_term, hsum_term]; ring
  have hLR_deriv : iteratedDeriv (n + 2) (fun h ↦ L h - R h) 0 = 0 := by
    have hdiff_rew (h : ℂ) : L h - R h = ∑ r ∈ Finset.range (n + 3), h ^ r *
        (H_ser r (x, h • (a x + P h)) i - ∑ m ∈ Finset.range (n + 3 - r),
          (h ^ m / (m.factorial : ℂ)) *
            iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + P h)) i) 0) := by
      dsimp only [L, R]
      rw [sum_normalisedReductionGSer_reidx hY (hF 0) hNF hxX (P h) i (n + 1) h,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring)
    obtain ⟨δ_Y, hδ_Y, hball_Y⟩ := Metric.isOpen_iff.mp hY 0 h0Y
    obtain ⟨ρ₁, hρ₁, hP_bd⟩ := Metric.mem_nhds_iff.mp
      ((by fun_prop : Continuous P).continuousAt.preimage_mem_nhds
        (hP0 ▸ Metric.ball_mem_nhds (0 : Fin N → ℂ) one_pos))
    let M_v : ℝ := ‖a x‖ + 1
    let R_t : ℝ := δ_Y / (2 * (M_v + 1))
    have hR_t : 0 < R_t := by positivity
    have hnorm_le {h t : ℂ} (hh1 : h ∈ Metric.ball (0 : ℂ) ρ₁)
        (ht : t ∈ Metric.closedBall (0 : ℂ) R_t) : ‖t • (a x + P h)‖ ≤ δ_Y / 2 := by
      have hPh : ‖P h‖ < 1 := by simpa [hP0, Metric.mem_ball, dist_zero_right] using hP_bd hh1
      have ht_le : ‖t‖ ≤ R_t := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      rw [norm_smul]
      calc ‖t‖ * ‖a x + P h‖ ≤ R_t * M_v := mul_le_mul ht_le
            ((norm_add_le _ _).trans (by dsimp [M_v]; linarith)) (norm_nonneg _) hR_t.le
        _ ≤ δ_Y / 2 := by
            dsimp [R_t]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [norm_nonneg (a x)]
    have hB_ex (r : ℕ) : ∃ B > (0 : ℝ), ∀ h ∈ Metric.ball (0 : ℂ) ρ₁,
        ∀ t ∈ Metric.closedBall (0 : ℂ) R_t, ‖H_ser r (x, t • (a x + P h)) i‖ ≤ B := by
      obtain ⟨B₀, hB₀⟩ :=
        (isCompact_closedBall (0 : Fin N → ℂ) (δ_Y / 2)).exists_bound_of_continuousOn
          (((differentiableOn_pi.mp (hH_slice r)) i).continuousOn.mono
            ((Metric.closedBall_subset_ball (half_lt_self hδ_Y)).trans hball_Y))
      exact ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun h hh t ht ↦
        (hB₀ _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le hh ht)).trans
          (le_max_left _ _)⟩
    choose B_fn hB_pos hB_bd using hB_ex
    refine iteratedDeriv_eq_zero_of_bound_pow (hL_an.sub hR_an)
      (K := ∑ r ∈ Finset.range (n + 3), 2 * B_fn r / R_t ^ (n + 3 - r))
      (lt_min hρ₁ (half_pos hR_t)) fun h hh ↦ ?_
    have hh1 : h ∈ Metric.ball (0 : ℂ) ρ₁ := Metric.ball_subset_ball (min_le_left _ _) hh
    have hh2 : h ∈ Metric.ball (0 : ℂ) (R_t / 2) := Metric.ball_subset_ball (min_le_right _ _) hh
    rw [Pi.sub_apply, hdiff_rew h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r hr ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    have hr_le : r ≤ n + 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (by omega)
    have hg_diff : DifferentiableOn ℂ (fun t : ℂ ↦ H_ser r (x, t • (a x + P h)) i)
        (Metric.closedBall (0 : ℂ) R_t) :=
      ((differentiableOn_pi.mp (hH_slice r)) i).comp
        (by fun_prop : DifferentiableOn ℂ (fun t : ℂ ↦ t • (a x + P h))
          (Metric.closedBall (0 : ℂ) R_t))
        fun t ht ↦ hball_Y (by simpa [Metric.mem_ball, dist_zero_right] using
          (hnorm_le hh1 ht).trans_lt (half_lt_self hδ_Y))
    have htay := norm_taylor_sub_sum_le_of_closedBall hR_t hg_diff (hB_bd r h hh1) (n + 3 - r) hh2
    simp only [smul_eq_mul, max_eq_left (hB_pos r).le] at htay
    rw [norm_mul, norm_pow]
    calc ‖h‖ ^ r * ‖H_ser r (x, h • (a x + P h)) i - ∑ m ∈ Finset.range (n + 3 - r),
            (h ^ m / (m.factorial : ℂ)) *
              iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + P h)) i) 0‖
        ≤ ‖h‖ ^ r * (2 * B_fn r * (‖h‖ / R_t) ^ (n + 3 - r)) :=
          mul_le_mul_of_nonneg_left htay (by positivity)
      _ = (2 * B_fn r / R_t ^ (n + 3 - r)) * ‖h‖ ^ (n + 3) := by
          rw [div_pow, ← mul_assoc, mul_div_assoc', mul_comm (‖h‖ ^ r), mul_assoc,
            ← pow_add, add_tsub_cancel_of_le hr_le]; ring
  have hLR_eq : iteratedDeriv (n + 2) L 0 = iteratedDeriv (n + 2) R 0 :=
    sub_eq_zero.mp ((iteratedDeriv_fun_sub (hL_an.contDiffAt.of_le le_top)
      (hR_an.contDiffAt.of_le le_top)).symm.trans hLR_deriv)
  have hmain := congrArg (((n + 2).factorial : ℂ)⁻¹ * ·) hLR_eq
  rwa [hL_coeff, hR_coeff] at hmain

/-- Formal perturbative solution correspondence under `f = ℏ(a + g)`. -/
theorem normalisedReduction_isFormalSolution_iff {N : ℕ} {X U : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} (hX : IsOpen X) (hU : IsOpen U) (hY : IsOpen Y)
    (hYt : IsOpen Y_tilde) (h0Yt : (0 : Fin N → ℂ) ∈ Y_tilde) (hsub : U ⊆ X)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    (g : ℕ → ℂ → Fin N → ℂ) :
    IsFormalSolution U Y_tilde (normalisedFormalSystem (normalisedReductionGSer F_ser lam) lam) g ↔
      IsFormalSolution U Y F_ser (normalisedReductionLift F_ser lam g) := by
  let a := normalFormOrderOneCoeff F_ser lam
  let G_ser := normalisedReductionGSer F_ser lam
  let f := normalisedReductionLift F_ser lam g
  have h0Y : (0 : Fin N → ℂ) ∈ Y := hNF.1
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have ha_diff : DifferentiableOn ℂ a U :=
    (differentiableOn_normalFormOrderOneCoeff h0Y hlam_diff hlam_ne (hF 1)).mono hsub
  have hG_diff : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Y_tilde) := fun k ↦
    (differentiableOn_normalisedReductionGSer hX hY h0Y hlam_diff hlam_ne hF k).mono
      (Set.prod_mono hsub (Set.subset_univ _))
  have hdiff_iff : (∀ n, DifferentiableOn ℂ (g n) U) ↔ (∀ n, DifferentiableOn ℂ (f n) U) := by
    refine ⟨fun hg n ↦ ?_, fun hf n ↦ ?_⟩
    · rcases n with _ | _ | k
      · exact differentiableOn_const 0
      · exact ha_diff.add (hg 0)
      · exact hg (k + 1)
    · cases n with
      | zero => exact ((hf 1).sub ha_diff).congr fun x _ ↦
          (normalisedReductionDescend_lift F_ser lam g 0 x).symm
      | succ k => exact (hf (k + 2)).congr fun x _ ↦
          (normalisedReductionDescend_lift F_ser lam g (k + 1) x).symm
  have hH_fc (h_ser : ℕ → ℂ → Fin N → ℂ) (m : ℕ) {x : ℂ} (hx : x ∈ U) (hh0 : h_ser 0 x ∈ Y)
      (i : Fin N) :
      formalComposeCoeff (normalisedHSer F_ser lam) h_ser m x i =
        (lam i x)⁻¹ * formalComposeCoeff F_ser h_ser m x i := by
    rw [formalComposeCoeff_def, formalComposeCoeff_def, Finset.sum_apply, Finset.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hF_sl : DifferentiableOn ℂ (fun y ↦ F_ser k (x, y)) Y :=
      (hF k).comp ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hsub hx, hy⟩
    have hH_sl : DifferentiableOn ℂ (fun y ↦ normalisedHSer F_ser lam k (x, y)) Y :=
      (differentiableOn_normalisedHSer hlam_diff hlam_ne hF k).comp
        ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hy ↦ ⟨hsub hx, hy⟩
    have hcd := contDiffAt_poly_comp hY hF_sl (c := fun j ↦ h_ser j x) hh0 (m - k) (m - k)
    have hH_cd := contDiffAt_poly_comp hY hH_sl (c := fun j ↦ h_ser j x) hh0 (m - k) (m - k)
    rw [iteratedDeriv_apply_eq hH_cd i, iteratedDeriv_apply_eq hcd i,
      show (fun h : ℂ ↦ normalisedHSer F_ser lam k
          (x, ∑ j ∈ Finset.range (m - k + 1), h ^ j • h_ser j x) i) =
        fun h : ℂ ↦ (lam i x)⁻¹ *
          F_ser k (x, ∑ j ∈ Finset.range (m - k + 1), h ^ j • h_ser j x) i from rfl,
      iteratedDeriv_const_mul_field]; ring
  have hderiv_g0 (hg_diff : DifferentiableOn ℂ (g 0) U) (hg0 : ∀ x ∈ U, g 0 x = 0)
      {x : ℂ} (hx : x ∈ U) (i : Fin N) : deriv (g 0) x i = 0 := by
    have hev : (fun u ↦ g 0 u i) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun u hu ↦ by simp [hg0 u hu]
    rw [deriv_apply_eq (hg_diff.differentiableAt (hU.mem_nhds hx)) i, hev.deriv_eq, deriv_const]
  have hderiv_f1 (hf_diff : DifferentiableOn ℂ (f 1) U) (hg0 : ∀ x ∈ U, g 0 x = 0)
      {x : ℂ} (hx : x ∈ U) (i : Fin N) : deriv (f 1) x i = deriv (fun u ↦ a u i) x := by
    have hev : (fun u ↦ f 1 u i) =ᶠ[𝓝 x] fun u ↦ a u i :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun u hu ↦ by
        simp [f, normalisedReductionLift_one, hg0 u hu, a]
    rw [deriv_apply_eq (hf_diff.differentiableAt (hU.mem_nhds hx)) i, hev.deriv_eq]
  have hderiv_fk (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U)
      (hg_diff : ∀ n, DifferentiableOn ℂ (g n) U) (k : ℕ) {x : ℂ} (hx : x ∈ U) (i : Fin N) :
      deriv (f (k + 2)) x i = deriv (g (k + 1)) x i := by
    have hev : (fun u ↦ f (k + 2) u i) =ᶠ[𝓝 x] fun u ↦ g (k + 1) u i :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun _ _ ↦ rfl
    rw [deriv_apply_eq ((hf_diff (k + 2)).differentiableAt (hU.mem_nhds hx)) i,
      deriv_apply_eq ((hg_diff (k + 1)).differentiableAt (hU.mem_nhds hx)) i, hev.deriv_eq]
  constructor
  · intro ⟨_, _, hg_diff, hg0_mem, hg_eq⟩
    have hg0 : ∀ x ∈ U, g 0 x = 0 := fun x hx ↦ by
      ext i; have h0 := congrFun (hg_eq x hx).1 i
      rw [formalComposeCoeff_normalisedFormalSystem_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hlam_ne i x (hsub hx))
    have hf_diff := hdiff_iff.mp hg_diff
    refine ⟨hU, hY, hf_diff, fun x _ ↦ by simp [h0Y], fun x hx ↦ ⟨?_, ?_⟩⟩
    · ext i; simp [formalComposeCoeff_zero, hNF.2.2.1 x (hsub hx)]
    · intro m; rcases m with _ | _ | k
      · ext i
        rw [show normalisedReductionLift F_ser lam g 0 = fun _ ↦ (0 : Fin N → ℂ) from rfl,
          deriv_const, formalComposeCoeff_succ_eq_fderiv_add hY hF f 0 (hsub hx)
            (by simpa [f] using h0Y), formalComposeLower_def]
        have hzero : iteratedDeriv 1 (fun _ : ℂ ↦ F_ser 0 (x, (0 : Fin N → ℂ))) 0 = 0 := by simp
        simp [f, hg0 x hx, hzero, hNF.2.2.2 x (hsub hx) (a x) i, a, normalFormOrderOneCoeff_apply,
          mul_inv_cancel_left₀ (hlam_ne i x (hsub hx))]
      · ext i
        have hfc := formalComposeCoeff_normalisedReductionGSer hX hY hsub hF hNF g hg0 0 hx i
        rw [hH_fc f 2 hx (by simpa [f] using h0Y) i] at hfc
        have h0_eq := congrFun ((hg_eq x hx).2 0) i
        rw [formalComposeCoeff_normalisedFormalSystem_succ hU hYt hG_diff lam hx (hg0_mem x hx)
          0 i, hderiv_g0 (hg_diff 0) hg0 hx i, zero_add] at h0_eq
        have hsum_zero : g 1 x i + formalComposeCoeff G_ser g 0 x i = 0 :=
          (mul_eq_zero.mp (by rw [mul_add]; exact h0_eq.symm)).resolve_left (hlam_ne i x (hsub hx))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hsum_zero, zero_add] at hfc
        have hres : formalComposeCoeff F_ser f 2 x i = deriv (fun u ↦ a u i) x := by
          simpa [mul_inv_cancel_left₀ (hlam_ne i x (hsub hx))] using congrArg (lam i x * ·) hfc
        rw [hderiv_f1 (hf_diff 1) hg0 hx i, hres]
      · ext i
        have hfc := formalComposeCoeff_normalisedReductionGSer hX hY hsub hF hNF g hg0 (k + 1) hx i
        rw [hH_fc f (k + 3) hx (by simpa [f] using h0Y) i,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), add_zero] at hfc
        have hgk_eq := congrFun ((hg_eq x hx).2 (k + 1)) i
        rw [formalComposeCoeff_normalisedFormalSystem_succ hU hYt hG_diff lam hx
          (hg0_mem x hx) (k + 1) i] at hgk_eq
        have hres : formalComposeCoeff F_ser f (k + 3) x i =
            lam i x * (g (k + 2) x i + formalComposeCoeff G_ser g (k + 1) x i) := by
          simpa [mul_inv_cancel_left₀ (hlam_ne i x (hsub hx))] using congrArg (lam i x * ·) hfc
        rw [hderiv_fk hf_diff hg_diff k hx i, hgk_eq, hres, mul_add]
  · intro ⟨_, _, hf_diff, hf0_mem, hf_eq⟩
    have hg0 : ∀ x ∈ U, g 0 x = 0 := fun x hx ↦ by
      have h1 := (hf_eq x hx).2 0
      have hderiv0 : deriv (f 0) x = 0 := by
        rw [show f 0 = fun _ ↦ (0 : Fin N → ℂ) from rfl, deriv_const]
      rw [formalComposeCoeff_succ_eq_fderiv_add hY hF f 0 (hsub hx) (hf0_mem x hx),
        formalComposeLower_def, hderiv0] at h1
      ext i; have h1i := congrFun h1 i
      have hzero : iteratedDeriv 1 (fun _ : ℂ ↦ F_ser 0 (x, (0 : Fin N → ℂ))) 0 = 0 := by simp
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, inv_one, pow_zero, one_smul, iteratedDeriv_zero, Pi.zero_apply,
        Pi.add_apply, f, normalisedReductionLift_zero, normalisedReductionLift_one, hzero,
        smul_zero, zero_add, hNF.2.2.2 x (hsub hx) _ i] at h1i
      have hli : lam i x * (a x i + g 0 x i) + F_ser 1 (x, 0) i = lam i x * g 0 x i := by
        simp [a, normalFormOrderOneCoeff_apply, mul_add, mul_neg,
          mul_inv_cancel_left₀ (hlam_ne i x (hsub hx))]
      rw [hli] at h1i
      exact (mul_eq_zero.mp h1i.symm).resolve_left (hlam_ne i x (hsub hx))
    have hg_diff := hdiff_iff.mpr hf_diff
    refine ⟨hU, hYt, hg_diff, fun x hx ↦ hg0 x hx ▸ h0Yt, fun x hx ↦ ⟨?_, ?_⟩⟩
    · ext i; simp [formalComposeCoeff_normalisedFormalSystem_zero, hg0 x hx]
    · intro m; cases m with
      | zero =>
        ext i
        have hfc := formalComposeCoeff_normalisedReductionGSer hX hY hsub hF hNF g hg0 0 hx i
        rw [hH_fc f 2 hx (hf0_mem x hx) i, ← congrFun ((hf_eq x hx).2 1) i,
          hderiv_f1 (hf_diff 1) hg0 hx i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hfc
        have hzero : g 1 x i + formalComposeCoeff G_ser g 0 x i = 0 := by
          simpa [a] using (congrArg (· - (lam i x)⁻¹ * deriv (fun u ↦ a u i) x) hfc).symm
        rw [formalComposeCoeff_normalisedFormalSystem_succ hU hYt hG_diff lam hx
          (hg0 x hx ▸ h0Yt) 0 i, hderiv_g0 (hg_diff 0) hg0 hx i, ← mul_add, hzero, mul_zero]
      | succ k =>
        ext i
        have hfc := formalComposeCoeff_normalisedReductionGSer hX hY hsub hF hNF g hg0 (k + 1) hx i
        rw [hH_fc f (k + 3) hx (hf0_mem x hx) i,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), add_zero] at hfc
        have hres : formalComposeCoeff F_ser f (k + 3) x i =
            lam i x * (g (k + 2) x i + formalComposeCoeff G_ser g (k + 1) x i) := by
          simpa [mul_inv_cancel_left₀ (hlam_ne i x (hsub hx))] using congrArg (lam i x * ·) hfc
        rw [formalComposeCoeff_normalisedFormalSystem_succ hU hYt hG_diff lam hx
          (hg0 x hx ▸ h0Yt) (k + 1) i, ← hderiv_fk hf_diff hg_diff k hx i,
          congrFun ((hf_eq x hx).2 (k + 2)) i, hres, mul_add]

/-- Descend version of `normalisedReduction_isFormalSolution_iff`. -/
theorem normalisedReduction_isFormalSolution_descend_iff {N : ℕ} {X U : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} (hX : IsOpen X) (hU : IsOpen U) (hY : IsOpen Y)
    (hYt : IsOpen Y_tilde) (h0Yt : (0 : Fin N → ℂ) ∈ Y_tilde) (hsub : U ⊆ X)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    {f : ℕ → ℂ → Fin N → ℂ} (hf0 : ∀ x ∈ U, f 0 x = 0) :
    IsFormalSolution U Y F_ser f ↔
      IsFormalSolution U Y_tilde (normalisedFormalSystem (normalisedReductionGSer F_ser lam) lam)
        (normalisedReductionDescend F_ser lam f) :=
  (isFormalSolution_congr' fun n x hx ↦
    normalisedReductionLift_descend F_ser lam (hf0 x hx) n).symm.trans
    (normalisedReduction_isFormalSolution_iff hX hU hY hYt h0Yt hsub hF hNF
      (normalisedReductionDescend F_ser lam f)).symm

end NormalisedReductionCorrespondence

end Papers.arxiv_2201_04526
