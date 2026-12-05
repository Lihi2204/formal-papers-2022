module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.ConicGraph
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Planar Examples, Unidimensional Rigidity, and One-Dimensional Conjecture Proofs

Formalizes Section 2.2 (the hyperbolic, elliptical, and two-locus rigid planar examples and
Equation 2.22), Section 3 (Theorem 3.1 characterizing infinitesimal rigidity of unidimensional
conic frameworks via connectivity of $G_+$ and $G_-$, and non-genericity of 1D conic rigidity),
and Section 5 (Conjectures 5.1 and 5.2 and their unconditional resolution in dimension $d = 1$) of
Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal Rigidity*
(`arXiv:2207.03310v1`), proved under standard Lean axioms.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Section 2.2 (L107–163), `\label{eq: Example rigidity matrix}` (L222–228), and L379.
  - Section 3 (`\label{sec: Rigidity of unidimensional frameworks}`, L274–339),
    Theorem 3.1 (`\label{the: Unidimensional case rigidity}`, L314–331), and Figure 2 (L338).
  - Section 5 Conjectures 5.1 & 5.2 (L866–876).
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace Papers.arxiv_2207_03310

/-! ### Section 2.2: Two-Dimensional Conic Framework Examples -/

section PlanarExamples

private lemma sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ !₂[f x, g x]) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> [simpa using hf; simpa using hg]

private lemma norm_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖!₂[x₁, y₁] - !₂[x₂, y₂]‖ = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_sub_vec2 (x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : ℝ) :
    ⟪!₂[x₁, y₁] - !₂[x₂, y₂], !₂[u₁, v₁] - !₂[u₂, v₂]⟫_ℝ =
      (x₁ - x₂) * (u₁ - u₂) + (y₁ - y₂) * (v₁ - v₂) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Directed graph $\Gamma_1$ of the hyperbolic planar example (`article.tex` L139–145), with arcs
$(0, 1)$, $(1, 0)$, $(0, 2)$, and $(1, 2)$ on `Fin 3`. -/
def hyperbolicExampleDigraph : Digraph (Fin 3) where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2)

/-- Definitional equation for `hyperbolicExampleDigraph`. -/
theorem hyperbolicExampleDigraph_def :
    hyperbolicExampleDigraph =
      ⟨fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2)⟩ := by
  rfl

@[simp]
theorem hyperbolicExampleDigraph_adj (u w : Fin 3) :
    hyperbolicExampleDigraph.Adj u w ↔
      (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2) := by rfl

/-- The digraph $\Gamma_1$ is loopless. -/
theorem isLoopless_hyperbolicExampleDigraph : hyperbolicExampleDigraph.IsLoopless := by
  intro v; fin_cases v <;> simp

/-- Explicit four-row admissibility system $M(\Gamma_1, p)\,q = 0$ matching Equation 2.22
(`\label{eq: Example rigidity matrix}`, `article.tex` L222–228). -/
theorem isAdmissibleConicVelocity_hyperbolicExampleDigraph_iff
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ)
    (q : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × (Fin 3 → ℝ)) :
    IsAdmissibleConicVelocity hyperbolicExampleDigraph p q ↔
      ⟪(p 0).1 - (p 1).1, q.1 0 - q.1 1⟫_ℝ + ‖(p 0).1 - (p 1).1‖ * (q.2 1 - q.2 0) = 0 ∧
      ⟪(p 1).1 - (p 0).1, q.1 1 - q.1 0⟫_ℝ + ‖(p 1).1 - (p 0).1‖ * (q.2 0 - q.2 1) = 0 ∧
      ⟪(p 0).1 - (p 2).1, q.1 0 - q.1 2⟫_ℝ + ‖(p 0).1 - (p 2).1‖ * (q.2 2 - q.2 0) = 0 ∧
      ⟪(p 1).1 - (p 2).1, q.1 1 - q.1 2⟫_ℝ + ‖(p 1).1 - (p 2).1‖ * (q.2 2 - q.2 1) = 0 := by
  rw [isAdmissibleConicVelocity_iff]
  refine ⟨fun h ↦ ⟨h 0 1 (by simp), h 1 0 (by simp), h 0 2 (by simp), h 1 2 (by simp)⟩, ?_⟩
  rintro ⟨h01, h10, h02, h12⟩ u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    assumption

/-- Hyperbolic locus identity (`article.tex` L146–149): preserving the four pseudo-ranges of
$\Gamma_1$ fixes $\|x_0 - x_1\|$, $\beta_0 - \beta_1$, and $\|x_0 - x_2\| - \|x_1 - x_2\|$. -/
theorem hyperbolic_example_locus {p p' : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ u w : Fin 3, hyperbolicExampleDigraph.Adj u w →
      pseudoRange (p' u) (p' w) = pseudoRange (p u) (p w)) :
    ‖(p' 0).1 - (p' 1).1‖ = ‖(p 0).1 - (p 1).1‖ ∧ (p' 0).2 - (p' 1).2 = (p 0).2 - (p 1).2 ∧
      ‖(p' 0).1 - (p' 2).1‖ - ‖(p' 1).1 - (p' 2).1‖ =
        ‖(p 0).1 - (p 2).1‖ - ‖(p 1).1 - (p 2).1‖ := by
  have h01 := h 0 1 (by simp); have h10 := h 1 0 (by simp)
  have h02 := h 0 2 (by simp); have h12 := h 1 2 (by simp)
  have hb : (p' 0).2 - (p' 1).2 = (p 0).2 - (p 1).2 := by
    rw [bias_sub_eq_half_sub_pseudoRange, bias_sub_eq_half_sub_pseudoRange, h01, h10]
  refine ⟨by rw [norm_sub_eq_half_add_pseudoRange, norm_sub_eq_half_add_pseudoRange, h01, h10],
    hb, ?_⟩
  simp only [pseudoRange_apply] at h02 h12; linarith

/-- Explicit planar configuration $p_1$ for $\Gamma_1$:
$x_0 = (-1, 0)$, $x_1 = (1, 0)$, $x_2 = (0, 1)$, and $\beta = 0$. -/
noncomputable def hyperbolicExampleConfig : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 1], 0)]

/-- Definitional equation for `hyperbolicExampleConfig`. -/
theorem hyperbolicExampleConfig_def :
    hyperbolicExampleConfig = ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 1], 0)] := by rfl

@[simp] private lemma hyperbolicExampleConfig_zero : hyperbolicExampleConfig 0 = (!₂[-1, 0], 0) :=
  by rfl
@[simp] private lemma hyperbolicExampleConfig_one : hyperbolicExampleConfig 1 = (!₂[1, 0], 0) :=
  by rfl
@[simp] private lemma hyperbolicExampleConfig_two : hyperbolicExampleConfig 2 = (!₂[0, 1], 0) :=
  by rfl

/-- The hyperbolic example $(\Gamma_1, p_1)$ admits an explicit continuous flexing along the
perpendicular bisector branch of the hyperbola (`article.tex` L150). -/
theorem exists_isConicFlexing_hyperbolicExampleDigraph :
    ∃ P : Set.Icc (0 : ℝ) 1 → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsConicFlexing hyperbolicExampleDigraph hyperbolicExampleConfig P := by
  let P : Set.Icc (0 : ℝ) 1 → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦
    ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 1 + t.1], √2 - √(1 + (1 + t.1) ^ 2))]
  have hP0 : ∀ t, P t 0 = (!₂[-1, 0], 0) := fun _ ↦ rfl
  have hP1 : ∀ t, P t 1 = (!₂[1, 0], 0) := fun _ ↦ rfl
  have hP2 : ∀ t, P t 2 = (!₂[0, 1 + t.1], √2 - √(1 + (1 + t.1) ^ 2)) := fun _ ↦ rfl
  refine ⟨P, isConicFlexing_iff.mpr ⟨⟨P ⟨1, ⟨zero_le_one, le_rfl⟩⟩,
    isConicMotion_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩⟩
  · intro u; refine ⟨?_, rfl⟩; fin_cases u <;> simp [hP0, hP1, hP2]; norm_num
  · intro u; fin_cases u
    · exact continuous_const
    · exact continuous_const
    · have hc : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦
          (!₂[0, 1 + t.1], √2 - √(1 + (1 + t.1) ^ 2)) :=
        Continuous.prodMk (continuous_vec2 continuous_const (by fun_prop))
          (Continuous.sub continuous_const (Real.continuous_sqrt.comp (by fun_prop)))
      simpa only [Fin.reduceFinMk, hP2] using hc
  · rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t
    · rfl
    · rfl
    · simp only [hP0, hP2, hyperbolicExampleConfig_zero, hyperbolicExampleConfig_two,
        pseudoRange_apply, norm_sub_vec2]
      rw [show ((-1 : ℝ) - 0) ^ 2 + (0 - (1 + t.1)) ^ 2 = 1 + (1 + t.1) ^ 2 by ring,
        show ((-1 : ℝ) - 0) ^ 2 + (0 - 1) ^ 2 = 2 by norm_num]; ring
    · simp only [hP1, hP2, hyperbolicExampleConfig_one, hyperbolicExampleConfig_two,
        pseudoRange_apply, norm_sub_vec2]
      rw [show ((1 : ℝ) - 0) ^ 2 + (0 - (1 + t.1)) ^ 2 = 1 + (1 + t.1) ^ 2 by ring,
        show ((1 : ℝ) - 0) ^ 2 + (0 - 1) ^ 2 = 2 by norm_num]; ring
  · intro t ht hcong
    have hd := (areConicCongruent_iff_dist_and_bias.mp hcong).1 0 2
    simp only [spatialPos_apply, hP0, hP2, hyperbolicExampleConfig_zero,
      hyperbolicExampleConfig_two, norm_sub_vec2] at hd
    have hsq := congrArg (· ^ 2) hd
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; nlinarith

/-- The hyperbolic example $(\Gamma_1, p_1)$ is flexible (`¬ IsConicRigid`). -/
theorem not_isConicRigid_hyperbolicExampleDigraph :
    ¬ IsConicRigid hyperbolicExampleDigraph hyperbolicExampleConfig :=
  fun h ↦ (isConicRigid_iff.mp h) exists_isConicFlexing_hyperbolicExampleDigraph

/-- The hyperbolic example $(\Gamma_1, p_1)$ is not infinitesimally rigid (`article.tex` L379). -/
theorem not_isConicInfinitesimallyRigid_hyperbolicExampleDigraph :
    ¬ IsConicInfinitesimallyRigid hyperbolicExampleDigraph hyperbolicExampleConfig := by
  rw [isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial]; intro hall
  let q : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × (Fin 3 → ℝ) :=
    (![!₂[0, 0], !₂[0, 0], !₂[0, √2]], ![0, 0, -1])
  have hq10 : q.1 0 = !₂[0, 0] := rfl; have hq11 : q.1 1 = !₂[0, 0] := rfl
  have hq12 : q.1 2 = !₂[0, √2] := rfl; have hq20 : q.2 0 = 0 := rfl
  have hq21 : q.2 1 = 0 := rfl; have hq22 : q.2 2 = -1 := rfl
  have hadm : IsAdmissibleConicVelocity hyperbolicExampleDigraph hyperbolicExampleConfig q := by
    rw [isAdmissibleConicVelocity_hyperbolicExampleDigraph_iff]
    simp only [hq10, hq11, hq12, hq20, hq21, hq22, hyperbolicExampleConfig_zero,
      hyperbolicExampleConfig_one, hyperbolicExampleConfig_two, inner_sub_vec2, norm_sub_vec2]
    norm_num
  obtain ⟨_, c, hc⟩ := isTrivialConicVelocity_iff.mp (hall q hadm)
  linarith [hc 0, hc 2, hq20, hq22]

/-- Directed graph $\Gamma_2$ of the elliptical planar example (`article.tex` L152–155), obtained
from $\Gamma_1$ by reversing $(1, 2)$ to $(2, 1)$. -/
def ellipticalExampleDigraph : Digraph (Fin 3) where
  Adj u w := (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1)

/-- Definitional equation for `ellipticalExampleDigraph`. -/
theorem ellipticalExampleDigraph_def :
    ellipticalExampleDigraph =
      ⟨fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1)⟩ := by
  rfl

@[simp]
theorem ellipticalExampleDigraph_adj (u w : Fin 3) :
    ellipticalExampleDigraph.Adj u w ↔
      (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 1) := by rfl

/-- The digraph $\Gamma_2$ is loopless. -/
theorem isLoopless_ellipticalExampleDigraph : ellipticalExampleDigraph.IsLoopless := by
  intro v; fin_cases v <;> simp

/-- Digraphs $\Gamma_1$ and $\Gamma_2$ are conic-equivalent (`article.tex` L379). -/
theorem areConicEquivalent_hyperbolic_elliptical :
    AreConicEquivalent hyperbolicExampleDigraph ellipticalExampleDigraph := by
  rw [areConicEquivalent_iff_inclusive_and_strict]
  constructor <;> (ext u w; fin_cases u <;> fin_cases w <;>
    simp [Digraph.toSimpleGraphInclusive, Digraph.toSimpleGraphStrict, SimpleGraph.fromRel_adj])

/-- Elliptical locus identity (`article.tex` L157–159): preserving the four pseudo-ranges of
$\Gamma_2$ fixes $\|x_0 - x_1\|$, $\beta_0 - \beta_1$, and $\|x_0 - x_2\| + \|x_1 - x_2\|$. -/
theorem elliptical_example_locus {p p' : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ u w : Fin 3, ellipticalExampleDigraph.Adj u w →
      pseudoRange (p' u) (p' w) = pseudoRange (p u) (p w)) :
    ‖(p' 0).1 - (p' 1).1‖ = ‖(p 0).1 - (p 1).1‖ ∧ (p' 0).2 - (p' 1).2 = (p 0).2 - (p 1).2 ∧
      ‖(p' 0).1 - (p' 2).1‖ + ‖(p' 1).1 - (p' 2).1‖ =
        ‖(p 0).1 - (p 2).1‖ + ‖(p 1).1 - (p 2).1‖ := by
  have h01 := h 0 1 (by simp); have h10 := h 1 0 (by simp)
  have h02 := h 0 2 (by simp); have h21 := h 2 1 (by simp)
  have hb : (p' 0).2 - (p' 1).2 = (p 0).2 - (p 1).2 := by
    rw [bias_sub_eq_half_sub_pseudoRange, bias_sub_eq_half_sub_pseudoRange, h01, h10]
  refine ⟨by rw [norm_sub_eq_half_add_pseudoRange, norm_sub_eq_half_add_pseudoRange, h01, h10],
    hb, ?_⟩
  simp only [pseudoRange_apply] at h02 h21
  rw [norm_sub_rev (p' 2).1 (p' 1).1, norm_sub_rev (p 2).1 (p 1).1] at h21; linarith

/-- Explicit planar configuration $p_2$ for $\Gamma_2$:
$x_0 = (-1, 0)$, $x_1 = (1, 0)$, $x_2 = (0, \sqrt{3})$, and $\beta = 0$. -/
noncomputable def ellipticalExampleConfig : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, √3], 0)]

/-- Definitional equation for `ellipticalExampleConfig`. -/
theorem ellipticalExampleConfig_def :
    ellipticalExampleConfig = ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, √3], 0)] := by rfl

@[simp] private lemma ellipticalExampleConfig_zero : ellipticalExampleConfig 0 = (!₂[-1, 0], 0) :=
  by rfl
@[simp] private lemma ellipticalExampleConfig_one : ellipticalExampleConfig 1 = (!₂[1, 0], 0) :=
  by rfl
@[simp] private lemma ellipticalExampleConfig_two : ellipticalExampleConfig 2 = (!₂[0, √3], 0) :=
  by rfl

/-- The elliptical example $(\Gamma_2, p_2)$ admits an explicit continuous flexing along the
ellipse $\|x_0 - x_2\| + \|x_1 - x_2\| = 4$ (`article.tex` L160). -/
theorem exists_isConicFlexing_ellipticalExampleDigraph :
    ∃ P : Set.Icc (0 : ℝ) 1 → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsConicFlexing ellipticalExampleDigraph ellipticalExampleConfig P := by
  let P : Set.Icc (0 : ℝ) 1 → Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦
    ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[2 * Real.sin t.1, √3 * Real.cos t.1], -Real.sin t.1)]
  have hP0 : ∀ t, P t 0 = (!₂[-1, 0], 0) := fun _ ↦ rfl
  have hP1 : ∀ t, P t 1 = (!₂[1, 0], 0) := fun _ ↦ rfl
  have hP2 : ∀ t, P t 2 = (!₂[2 * Real.sin t.1, √3 * Real.cos t.1], -Real.sin t.1) := fun _ ↦ rfl
  refine ⟨P, isConicFlexing_iff.mpr ⟨⟨P ⟨1, ⟨zero_le_one, le_rfl⟩⟩,
    isConicMotion_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩⟩
  · intro u; refine ⟨?_, rfl⟩; fin_cases u <;> simp [hP0, hP1, hP2]
  · intro u; fin_cases u
    · exact continuous_const
    · exact continuous_const
    · simpa only [Fin.reduceFinMk, hP2] using
        Continuous.prodMk (continuous_vec2 (by fun_prop) (by fun_prop)) (by fun_prop)
  · rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t
    · rfl
    · rfl
    · have hsc := Real.sin_sq_add_cos_sq t.1
      have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [hP0, hP2, ellipticalExampleConfig_zero, ellipticalExampleConfig_two,
        pseudoRange_apply, norm_sub_vec2]
      have h1 : (-1 - 2 * Real.sin t.1) ^ 2 + (0 - √3 * Real.cos t.1) ^ 2 =
          (2 + Real.sin t.1) ^ 2 := by
        calc (-1 - 2 * Real.sin t.1) ^ 2 + (0 - √3 * Real.cos t.1) ^ 2
            = 1 + 4 * Real.sin t.1 + 4 * Real.sin t.1 ^ 2 + √3 ^ 2 * Real.cos t.1 ^ 2 := by ring
          _ = (2 + Real.sin t.1) ^ 2 := by rw [hsq3]; linear_combination 3 * hsc
      have h2 : ((-1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 2 ^ 2 := by
        calc ((-1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 1 + √3 ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hsq3]; norm_num
      rw [h1, h2, Real.sqrt_sq (by linarith [Real.neg_one_le_sin t.1]),
        Real.sqrt_sq (by norm_num)]; ring
    · have hsc := Real.sin_sq_add_cos_sq t.1
      have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [hP1, hP2, ellipticalExampleConfig_one, ellipticalExampleConfig_two,
        pseudoRange_apply, norm_sub_vec2]
      have h1 : (2 * Real.sin t.1 - 1) ^ 2 + (√3 * Real.cos t.1 - 0) ^ 2 =
          (2 - Real.sin t.1) ^ 2 := by
        calc (2 * Real.sin t.1 - 1) ^ 2 + (√3 * Real.cos t.1 - 0) ^ 2
            = 1 - 4 * Real.sin t.1 + 4 * Real.sin t.1 ^ 2 + √3 ^ 2 * Real.cos t.1 ^ 2 := by ring
          _ = (2 - Real.sin t.1) ^ 2 := by rw [hsq3]; linear_combination 3 * hsc
      have h2 : (0 - (1 : ℝ)) ^ 2 + (√3 - 0) ^ 2 = 2 ^ 2 := by
        calc (0 - (1 : ℝ)) ^ 2 + (√3 - 0) ^ 2 = 1 + √3 ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hsq3]; norm_num
      rw [h1, h2, Real.sqrt_sq (by linarith [Real.sin_le_one t.1]),
        Real.sqrt_sq (by norm_num)]; ring
  · intro t ht hcong
    have hb := (areConicCongruent_iff_dist_and_bias.mp hcong).2 2 0
    simp only [clockBias_apply, hP0, hP2, ellipticalExampleConfig_zero,
      ellipticalExampleConfig_two] at hb
    linarith [Real.sin_pos_of_pos_of_lt_pi ht
      (lt_of_le_of_lt t.2.2 (by linarith [Real.two_le_pi]))]

/-- The elliptical example $(\Gamma_2, p_2)$ is flexible (`¬ IsConicRigid`). -/
theorem not_isConicRigid_ellipticalExampleDigraph :
    ¬ IsConicRigid ellipticalExampleDigraph ellipticalExampleConfig :=
  fun h ↦ (isConicRigid_iff.mp h) exists_isConicFlexing_ellipticalExampleDigraph

/-- The elliptical example $(\Gamma_2, p_2)$ is not infinitesimally rigid (`article.tex` L379). -/
theorem not_isConicInfinitesimallyRigid_ellipticalExampleDigraph :
    ¬ IsConicInfinitesimallyRigid ellipticalExampleDigraph ellipticalExampleConfig := by
  rw [isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial]; intro hall
  let q : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × (Fin 3 → ℝ) :=
    (![!₂[0, 0], !₂[0, 0], !₂[2, 0]], ![0, 0, -1])
  have hq10 : q.1 0 = !₂[0, 0] := rfl; have hq11 : q.1 1 = !₂[0, 0] := rfl
  have hq12 : q.1 2 = !₂[2, 0] := rfl; have hq20 : q.2 0 = 0 := rfl
  have hq21 : q.2 1 = 0 := rfl; have hq22 : q.2 2 = -1 := rfl
  have hadm : IsAdmissibleConicVelocity ellipticalExampleDigraph ellipticalExampleConfig q := by
    rw [isAdmissibleConicVelocity_iff]
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hq10, hq11, hq20, hq21]
    · simp [hq10, hq11, hq20, hq21]
    · simp only [hq10, hq12, hq20, hq22, ellipticalExampleConfig_zero, ellipticalExampleConfig_two,
        inner_sub_vec2, norm_sub_vec2]
      have h2 : ((-1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 2 ^ 2 := by
        calc ((-1 : ℝ) - 0) ^ 2 + (0 - √3) ^ 2 = 1 + √3 ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hsq3]; norm_num
      rw [h2, Real.sqrt_sq (by norm_num)]; ring
    · simp only [hq11, hq12, hq21, hq22, ellipticalExampleConfig_one, ellipticalExampleConfig_two,
        inner_sub_vec2, norm_sub_vec2]
      have h2 : (0 - (1 : ℝ)) ^ 2 + (√3 - 0) ^ 2 = 2 ^ 2 := by
        calc (0 - (1 : ℝ)) ^ 2 + (√3 - 0) ^ 2 = 1 + √3 ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hsq3]; norm_num
      rw [h2, Real.sqrt_sq (by norm_num)]; ring
  obtain ⟨_, c, hc⟩ := isTrivialConicVelocity_iff.mp (hall q hadm)
  linarith [hc 0, hc 2, hq20, hq22]

/-- Directed graph $\Gamma_3$ of the 4-agent rigid planar example (`article.tex` L162–163):
agents `0, 1, 2` are fully bidirected (6 arcs) together with `(0, 3)`, `(1, 3)`, and `(3, 2)`. -/
def rigidExampleDigraph : Digraph (Fin 4) where
  Adj u w := (u ≠ w ∧ u ≠ 3 ∧ w ≠ 3) ∨ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 3) ∨ (u = 3 ∧ w = 2)

/-- Definitional equation for `rigidExampleDigraph`. -/
theorem rigidExampleDigraph_def :
    rigidExampleDigraph =
      ⟨fun u w ↦ (u ≠ w ∧ u ≠ 3 ∧ w ≠ 3) ∨
        (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 3) ∨ (u = 3 ∧ w = 2)⟩ := by rfl

@[simp]
theorem rigidExampleDigraph_adj (u w : Fin 4) :
    rigidExampleDigraph.Adj u w ↔
      (u ≠ w ∧ u ≠ 3 ∧ w ≠ 3) ∨ (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 3) ∨ (u = 3 ∧ w = 2) := by rfl

/-- The digraph $\Gamma_3$ is loopless. -/
theorem isLoopless_rigidExampleDigraph : rigidExampleDigraph.IsLoopless := by
  intro v; fin_cases v <;> simp

/-- Explicit non-collinear planar configuration $p_3$ for $\Gamma_3$:
$x_0 = (-1, 0)$, $x_1 = (1, 0)$, $x_2 = (0, 2)$, $x_3 = (0, 0)$, and $\beta = 0$. -/
noncomputable def rigidExampleConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 2], 0), (!₂[0, 0], 0)]

/-- Definitional equation for `rigidExampleConfig`. -/
theorem rigidExampleConfig_def :
    rigidExampleConfig =
      ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 2], 0), (!₂[0, 0], 0)] := by rfl

@[simp] private lemma rigidExampleConfig_zero : rigidExampleConfig 0 = (!₂[-1, 0], 0) := by rfl
@[simp] private lemma rigidExampleConfig_one : rigidExampleConfig 1 = (!₂[1, 0], 0) := by rfl
@[simp] private lemma rigidExampleConfig_two : rigidExampleConfig 2 = (!₂[0, 2], 0) := by rfl
@[simp] private lemma rigidExampleConfig_three : rigidExampleConfig 3 = (!₂[0, 0], 0) := by rfl

/-- Second discrete realization $p'_3$ of $(\Gamma_3, p_3)$ (`article.tex` L162–163), placing
Agent $4$ at $(0, 12/5)$ with clock bias $-8/5 \ne 0$. -/
noncomputable def rigidExampleAltConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 2], 0), (!₂[0, 12 / 5], -8 / 5)]

/-- Definitional equation for `rigidExampleAltConfig`. -/
theorem rigidExampleAltConfig_def :
    rigidExampleAltConfig =
      ![(!₂[-1, 0], 0), (!₂[1, 0], 0), (!₂[0, 2], 0), (!₂[0, 12 / 5], -8 / 5)] := by rfl

@[simp] private lemma rigidExampleAltConfig_zero : rigidExampleAltConfig 0 = (!₂[-1, 0], 0) :=
  by rfl
@[simp] private lemma rigidExampleAltConfig_one : rigidExampleAltConfig 1 = (!₂[1, 0], 0) := by rfl
@[simp] private lemma rigidExampleAltConfig_two : rigidExampleAltConfig 2 = (!₂[0, 2], 0) := by rfl
@[simp] private lemma rigidExampleAltConfig_three :
    rigidExampleAltConfig 3 = (!₂[0, 12 / 5], -8 / 5) := by rfl

private lemma admissible_symm_arc {V : Type*} {d : ℕ} {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} {q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)}
    {u w : V} (huw : Γ.Adj u w) (hwu : Γ.Adj w u) (hne : (p u).1 ≠ (p w).1)
    (hadm : IsAdmissibleConicVelocity Γ p q) :
    ⟪(p u).1 - (p w).1, q.1 u - q.1 w⟫_ℝ = 0 ∧ q.2 u = q.2 w := by
  have h1 := isAdmissibleConicVelocity_iff.mp hadm u w huw
  have h2 := isAdmissibleConicVelocity_iff.mp hadm w u hwu
  rw [← neg_sub (p u).1 (p w).1, ← neg_sub (q.1 u) (q.1 w), inner_neg_left, inner_neg_right,
    neg_neg, norm_neg] at h2
  have hi : ⟪(p u).1 - (p w).1, q.1 u - q.1 w⟫_ℝ = 0 := by linarith
  have hpos : 0 < ‖(p u).1 - (p w).1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [hi, zero_add, mul_eq_zero] at h1
  exact ⟨hi, by linarith [h1.resolve_left hpos.ne']⟩

/-- The 4-agent framework $(\Gamma_3, p_3)$ is infinitesimally rigid (`article.tex` L162–163). -/
theorem isConicInfinitesimallyRigid_rigidExampleDigraph :
    IsConicInfinitesimallyRigid rigidExampleDigraph rigidExampleConfig := by
  rw [isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial]; intro q hadm
  have ⟨hi01, hb01⟩ := admissible_symm_arc (u := 0) (w := 1) (by simp) (by simp)
    (fun h ↦ by have := congrArg (· 0) h; norm_num at this) hadm
  have ⟨hi02, hb02⟩ := admissible_symm_arc (u := 0) (w := 2) (by simp) (by simp)
    (fun h ↦ by have := congrArg (· 0) h; norm_num at this) hadm
  have ⟨hi12, _⟩ := admissible_symm_arc (u := 1) (w := 2) (by simp) (by simp)
    (fun h ↦ by have := congrArg (· 0) h; norm_num at this) hadm
  have h03 := isAdmissibleConicVelocity_iff.mp hadm 0 3 (by simp)
  have h13 := isAdmissibleConicVelocity_iff.mp hadm 1 3 (by simp)
  have h32 := isAdmissibleConicVelocity_iff.mp hadm 3 2 (by simp)
  simp only [rigidExampleConfig_zero, rigidExampleConfig_one, rigidExampleConfig_two,
    rigidExampleConfig_three, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, norm_sub_vec2]
    at hi01 hi02 hi12 h03 h13 h32
  norm_num at hi01 hi02 hi12 h03 h13 h32
  rw [sqrt_four] at h32
  have hb03 : q.2 3 = q.2 0 := by linarith
  let ω : ℝ := (q.1 1 1 - q.1 0 1) / 2
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ !₂[-ω * x 1 + q.1 0 0, ω * x 0 + (q.1 0 1 + q.1 1 1) / 2]
  rw [isTrivialConicVelocity_iff, EuclideanGeometry.mem_trivialFlexSubmodule_iff]
  refine ⟨⟨w, fun x y ↦ ?_, funext fun u ↦ ?_⟩, q.2 0, fun u ↦ ?_⟩
  · simp only [w, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · ext i; fin_cases u <;> fin_cases i <;>
      simp only [Function.comp_apply, spatialPos_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, rigidExampleConfig_zero, rigidExampleConfig_one, rigidExampleConfig_two,
        rigidExampleConfig_three, w, ω, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  · fin_cases u <;> simp [hb01.symm, hb02.symm, hb03]

/-- Exact two-locus classification for $(\Gamma_3, p_3)$ (`article.tex` L162–163): every planar
realization preserving all nine pseudo-ranges satisfies $\beta_3 - \beta_0 \in \{0, -8/5\}$, and is
conic-congruent to $p_3$ precisely when $\beta_3 - \beta_0 = 0$. -/
theorem rigid_example_locus {q : Fin 4 → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ u w : Fin 4, rigidExampleDigraph.Adj u w →
      pseudoRange (q u) (q w) = pseudoRange (rigidExampleConfig u) (rigidExampleConfig w)) :
    ((q 3).2 - (q 0).2 = 0 ∨ (q 3).2 - (q 0).2 = -8 / 5) ∧
      ((q 3).2 - (q 0).2 = 0 ↔ AreConicCongruent q rigidExampleConfig) := by
  have hpair : ∀ (i j : Fin 4), i ≠ j → i ≠ 3 → j ≠ 3 →
      ‖(q i).1 - (q j).1‖ = ‖(rigidExampleConfig i).1 - (rigidExampleConfig j).1‖ ∧
        (q i).2 - (q j).2 = (rigidExampleConfig i).2 - (rigidExampleConfig j).2 := by
    intro i j hij hi3 hj3
    have hij' : rigidExampleDigraph.Adj i j := by simp [hij, hi3, hj3]
    have hji' : rigidExampleDigraph.Adj j i := by simp [hij.symm, hj3, hi3]
    exact ⟨by rw [norm_sub_eq_half_add_pseudoRange, norm_sub_eq_half_add_pseudoRange,
        h i j hij', h j i hji'],
      by rw [bias_sub_eq_half_sub_pseudoRange, bias_sub_eq_half_sub_pseudoRange,
        h i j hij', h j i hji']⟩
  have ⟨hd01, hb01⟩ := hpair 0 1 (by decide) (by decide) (by decide)
  have ⟨hd02, hb02⟩ := hpair 0 2 (by decide) (by decide) (by decide)
  have ⟨hd12, _⟩ := hpair 1 2 (by decide) (by decide) (by decide)
  have h03 := h 0 3 (by simp); have h13 := h 1 3 (by simp); have h32 := h 3 2 (by simp)
  simp only [rigidExampleConfig_zero, rigidExampleConfig_one, rigidExampleConfig_two,
    rigidExampleConfig_three, pseudoRange_apply, norm_sub_vec2]
    at hd01 hb01 hd02 hb02 hd12 h03 h13 h32
  norm_num at hd01 hb01 hd02 hb02 hd12 h03 h13 h32
  rw [sqrt_four] at hd01 h32
  set b : ℝ := (q 3).2 - (q 0).2 with hb_def
  have hd03 : ‖(q 0).1 - (q 3).1‖ = 1 - b := by linarith
  have hd13 : ‖(q 1).1 - (q 3).1‖ = 1 - b := by linarith
  have hd23 : ‖(q 2).1 - (q 3).1‖ = 2 + b := by rw [norm_sub_rev]; linarith
  have hsq : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ‖x - y‖ = r →
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := fun x y r hr ↦ by
    have h2 := congrArg (· ^ 2) hr
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h2
  have e01 := hsq _ _ _ hd01; have e02 := hsq _ _ _ hd02; have e12 := hsq _ _ _ hd12
  have e03 := hsq _ _ _ hd03; have e13 := hsq _ _ _ hd13; have e23 := hsq _ _ _ hd23
  rw [Real.sq_sqrt (by norm_num)] at e02 e12; norm_num at e01
  let u₀ : ℝ := ((q 1).1 0 - (q 0).1 0) / 2; let u₁ : ℝ := ((q 1).1 1 - (q 0).1 1) / 2
  let v₀ : ℝ := (q 2).1 0 - ((q 0).1 0 + (q 1).1 0) / 2
  let v₁ : ℝ := (q 2).1 1 - ((q 0).1 1 + (q 1).1 1) / 2
  let z₀ : ℝ := (q 3).1 0 - ((q 0).1 0 + (q 1).1 0) / 2
  let z₁ : ℝ := (q 3).1 1 - ((q 0).1 1 + (q 1).1 1) / 2
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by dsimp [u₀, u₁]; linear_combination e01 / 4
  have hvu : u₀ * v₀ + u₁ * v₁ = 0 := by dsimp [u₀, u₁, v₀, v₁]; linear_combination (e02 - e12) / 4
  have hv : v₀ ^ 2 + v₁ ^ 2 = 4 := by dsimp [v₀, v₁]; linear_combination (e02 + e12) / 2 - e01 / 4
  have hzu : u₀ * z₀ + u₁ * z₁ = 0 := by dsimp [u₀, u₁, z₀, z₁]; linear_combination (e03 - e13) / 4
  have hz : z₀ ^ 2 + z₁ ^ 2 = b ^ 2 - 2 * b := by
    dsimp [z₀, z₁]; linear_combination (e03 + e13) / 2 - e01 / 4
  have hvz : v₀ * z₀ + v₁ * z₁ = -3 * b := by
    dsimp [v₀, v₁, z₀, z₁]; linear_combination (e02 + e12 + e03 + e13) / 4 - e01 / 4 - e23 / 2
  have hdet :
      (u₀ ^ 2 + u₁ ^ 2) * ((v₀ * z₀ + v₁ * z₁) ^ 2 - (v₀ ^ 2 + v₁ ^ 2) * (z₀ ^ 2 + z₁ ^ 2)) =
      -((u₀ * v₀ + u₁ * v₁) * z₁ - (u₀ * z₀ + u₁ * z₁) * v₁) ^ 2 -
        ((u₀ * v₀ + u₁ * v₁) * z₀ - (u₀ * z₀ + u₁ * z₁) * v₀) ^ 2 := by ring
  rw [hu, hvu, hzu, hv, hz, hvz] at hdet
  have hb_or : b = 0 ∨ b = -8 / 5 :=
    (mul_eq_zero.mp (show b * (5 * b + 8) = 0 by linarith)).imp id fun h8 ↦ by linarith
  refine ⟨hb_or, ⟨fun hb0 ↦ ?_, fun hcong ↦ ?_⟩⟩
  · rw [hb0, sub_zero] at hd03 hd13
    rw [hb0, add_zero] at hd23
    rw [areConicCongruent_iff_dist_and_bias, EuclideanGeometry.areFrameworkCongruent_iff]
    have hlt_dist : ∀ i j : Fin 4, i < j →
        ‖(q i).1 - (q j).1‖ = ‖(rigidExampleConfig i).1 - (rigidExampleConfig j).1‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rigidExampleConfig_zero,
          rigidExampleConfig_one, rigidExampleConfig_two, rigidExampleConfig_three, norm_sub_vec2]
      · rw [hd01]; norm_num [sqrt_four]
      · rw [hd02]; norm_num
      · rw [hd03]; norm_num
      · rw [hd12]; norm_num
      · rw [hd13]; norm_num
      · rw [hd23]; norm_num [sqrt_four]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [spatialPos_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hlt_dist i j hij
      · simp
      · rw [norm_sub_rev (q i).1, norm_sub_rev (rigidExampleConfig i).1]
        exact hlt_dist j i hji
    · have hbi : ∀ k : Fin 4, clockBias q k = (q 0).2 := fun k ↦ by
        fin_cases k <;> simp only [clockBias_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue] <;> linarith [hb_def, hb0, hb01, hb02]
      have hbi0 : ∀ k : Fin 4, clockBias rigidExampleConfig k = 0 := fun k ↦ by
        fin_cases k <;> simp [clockBias_apply]
      rw [hbi i, hbi j, hbi0 i, hbi0 j, sub_self, sub_self]
  · have hb_eq := (areConicCongruent_iff_dist_and_bias.mp hcong).2 3 0
    simp only [clockBias_apply, rigidExampleConfig_zero, rigidExampleConfig_three, sub_zero]
      at hb_eq
    linarith [hb_def, hb_eq]

/-- The 4-agent framework $(\Gamma_3, p_3)$ is continuously rigid (`article.tex` L162–163). -/
theorem isConicRigid_rigidExampleDigraph :
    IsConicRigid rigidExampleDigraph rigidExampleConfig := by
  rw [isConicRigid_iff]
  rintro ⟨P, hflex⟩
  rcases isConicFlexing_iff.mp hflex with ⟨⟨p', hmot⟩, hnc⟩
  rcases isConicMotion_iff.mp hmot with ⟨h01, hcont, hpres⟩
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (P t 3).2 - (P t 0).2
  have hf_cont : Continuous f :=
    (continuous_snd.comp (hcont 3)).sub (continuous_snd.comp (hcont 0))
  have hf0 : f z₀ = 0 := by
    dsimp only [f, z₀]
    rw [(h01 3).1, (h01 0).1]
    simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hf_cont.continuousAt 1 zero_lt_one)
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have ht₀_pos : (0 : ℝ) < t₀.1 := lt_min (half_pos hδ_pos) zero_lt_one
  have ht₀_dist : dist t₀ z₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, show z₀.1 = 0 from rfl, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hlt1 : |f t₀| < 1 := by simpa [hf0] using hδ ht₀_dist
  have ⟨hor, hiff⟩ := rigid_example_locus (q := P t₀) (fun u w huw ↦ hpres u w huw t₀)
  exact hnc t₀ ht₀_pos (hiff.mp (hor.resolve_right fun h8 ↦ by
    rw [show f t₀ = -8 / 5 from h8] at hlt1; norm_num at hlt1))

/-- $(\Gamma_3, p'_3)$ preserves all nine pseudo-ranges of $(\Gamma_3, p_3)$ while having distinct
clock biases and spatial distances, so $p'_3$ and $p_3$ are not conic-congruent
(`article.tex` L162–163). -/
theorem exists_noncongruent_realization_rigidExampleDigraph :
    (∀ u w : Fin 4, rigidExampleDigraph.Adj u w →
      pseudoRange (rigidExampleAltConfig u) (rigidExampleAltConfig w) =
        pseudoRange (rigidExampleConfig u) (rigidExampleConfig w)) ∧
      ¬ AreConicCongruent rigidExampleAltConfig rigidExampleConfig := by
  refine ⟨?_, fun hcong ↦ ?_⟩
  · rintro u w (⟨hne, hu3, hw3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · fin_cases u <;> fin_cases w <;> simp_all
    · simp only [rigidExampleAltConfig_zero, rigidExampleAltConfig_three, rigidExampleConfig_zero,
        rigidExampleConfig_three, pseudoRange_apply, norm_sub_vec2]
      rw [show ((-1 : ℝ) - 0) ^ 2 + (0 - 12 / 5) ^ 2 = (13 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    · simp only [rigidExampleAltConfig_one, rigidExampleAltConfig_three, rigidExampleConfig_one,
        rigidExampleConfig_three, pseudoRange_apply, norm_sub_vec2]
      rw [show ((1 : ℝ) - 0) ^ 2 + (0 - 12 / 5) ^ 2 = (13 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    · simp only [rigidExampleAltConfig_two, rigidExampleAltConfig_three, rigidExampleConfig_two,
        rigidExampleConfig_three, pseudoRange_apply, norm_sub_vec2]
      rw [show ((0 : ℝ) - 0) ^ 2 + (12 / 5 - 2) ^ 2 = (2 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num [sqrt_four]
  · have hb := (areConicCongruent_iff_dist_and_bias.mp hcong).2 3 0
    norm_num [clockBias_apply] at hb

end PlanarExamples

/-! ### Section 3: Infinitesimal Rigidity of Unidimensional Frameworks -/

section UnidimensionalRigidity

variable {V : Type*}

/-- Undirected graph $G_+ = (V, E_+)$ induced by the increasing arcs
$E_+ = \{uw \in E \mid x_u < x_w\}$ of a unidimensional conic framework $(\Gamma, p)$
(`article.tex` L280–282). -/
def increasingGraph (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u w ↦ Γ.Adj u w ∧ (p u).1 0 < (p w).1 0

/-- Definitional equation for `increasingGraph`. -/
theorem increasingGraph_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) :
    increasingGraph Γ p = SimpleGraph.fromRel fun u w ↦ Γ.Adj u w ∧ (p u).1 0 < (p w).1 0 := by rfl

@[simp]
theorem increasingGraph_adj (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) (u w : V) :
    (increasingGraph Γ p).Adj u w ↔
      (Γ.Adj u w ∧ (p u).1 0 < (p w).1 0) ∨ (Γ.Adj w u ∧ (p w).1 0 < (p u).1 0) := by
  simp only [increasingGraph, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; rcases h with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

/-- Undirected graph $G_- = (V, E_-)$ induced by the decreasing arcs
$E_- = \{uw \in E \mid x_u > x_w\}$ of a unidimensional conic framework $(\Gamma, p)$
(`article.tex` L280–282). -/
def decreasingGraph (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u w ↦ Γ.Adj u w ∧ (p w).1 0 < (p u).1 0

/-- Definitional equation for `decreasingGraph`. -/
theorem decreasingGraph_def (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) :
    decreasingGraph Γ p = SimpleGraph.fromRel fun u w ↦ Γ.Adj u w ∧ (p w).1 0 < (p u).1 0 := by rfl

@[simp]
theorem decreasingGraph_adj (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) (u w : V) :
    (decreasingGraph Γ p).Adj u w ↔
      (Γ.Adj u w ∧ (p w).1 0 < (p u).1 0) ∨ (Γ.Adj w u ∧ (p u).1 0 < (p w).1 0) := by
  simp only [decreasingGraph, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; rcases h with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private lemma norm_sub_one (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ = |x 0 - y 0| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma inner_sub_one (x y u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪x - y, u - v⟫_ℝ = (x 0 - y 0) * (u 0 - v 0) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- In dimension $d = 1$, an instantaneous velocity $q = (v, \alpha)$ is trivial if and only if
both $v_u$ and $\alpha_u$ are constant across $V$ (`article.tex` L319–320). -/
theorem isTrivialConicVelocity_one_iff (p : V → EuclideanSpace ℝ (Fin 1) × ℝ)
    (q : (V → EuclideanSpace ℝ (Fin 1)) × (V → ℝ)) :
    IsTrivialConicVelocity p q ↔
      (∃ cv : ℝ, ∀ u : V, q.1 u 0 = cv) ∧ (∃ cα : ℝ, ∀ u : V, q.2 u = cα) := by
  rw [isTrivialConicVelocity_iff, EuclideanGeometry.mem_trivialFlexSubmodule_iff]
  refine ⟨fun ⟨⟨w, hw, hvw⟩, hα⟩ ↦ ⟨⟨w 0 0, fun u ↦ ?_⟩, hα⟩,
    fun ⟨⟨cv, hcv⟩, hα⟩ ↦ ⟨⟨fun _ ↦ !₂[cv], fun _ _ ↦ by simp, funext fun u ↦ ?_⟩, hα⟩⟩
  · have hu : q.1 u = w (p u).1 := by
      simpa only [Function.comp_apply, spatialPos_apply] using (congrFun hvw u).symm
    rw [hu]
    by_cases hx : (p u).1 0 = 0
    · rw [show (p u).1 = 0 by ext i; fin_cases i; exact hx]
    · have h0 := EuclideanGeometry.isInfinitesimalRigidMotion_iff.mp hw (p u).1 0
      rw [inner_sub_one] at h0; simp only [PiLp.zero_apply, sub_zero] at h0
      exact (mul_eq_zero.mp h0).elim (fun hw0 ↦ by linarith) fun hx0 ↦ (hx hx0).elim
  · ext i; fin_cases i; simpa using (hcv u).symm

private lemma eq_of_connected_of_adj_eq {α : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {f : V → α} (hadj : ∀ ⦃u w : V⦄, G.Adj u w → f u = f w) (u w : V) : f u = f w := by
  obtain ⟨walk⟩ := hG u w
  induction walk with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

private lemma exists_not_reachable_of_not_connected [Nonempty V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) (u₀ : V) : ∃ w₀ : V, ¬ G.Reachable u₀ w₀ := by
  by_contra! hall; exact hnc ⟨fun u w ↦ (hall u).symm.trans (hall w)⟩

/-- Theorem 3.1 (`\label{the: Unidimensional case rigidity}`, `article.tex` L314–331): a
unidimensional conic framework $(\Gamma, p)$ on a nonempty finite vertex set $V$ is infinitesimally
rigid if and only if both $G_+$ and $G_-$ are connected. -/
theorem isConicInfinitesimallyRigid_one_iff_connected [Fintype V] [Nonempty V]
    (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin 1) × ℝ) :
    IsConicInfinitesimallyRigid Γ p ↔
      (increasingGraph Γ p).Connected ∧ (decreasingGraph Γ p).Connected := by
  rw [isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial]
  refine ⟨fun hrig ↦ ?_, fun ⟨hinc, hdec⟩ q hadm ↦ ?_⟩
  · by_contra hnot
    let u₀ : V := Classical.arbitrary V
    classical
    let buildVel (G : SimpleGraph V) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (hG_adj : ∀ u w : V, Γ.Adj u w →
          ((σ = 1 ∧ (p u).1 0 < (p w).1 0) ∨ (σ = -1 ∧ (p w).1 0 < (p u).1 0)) → G.Adj u w)
        (hnc : ¬ G.Connected) : False := by
      obtain ⟨w₀, hw₀⟩ := exists_not_reachable_of_not_connected hnc u₀
      let q : (V → EuclideanSpace ℝ (Fin 1)) × (V → ℝ) :=
        (fun u ↦ if G.Reachable u₀ u then !₂[1] else 0,
          fun u ↦ if G.Reachable u₀ u then σ else 0)
      have hadm : IsAdmissibleConicVelocity Γ p q := by
        rw [isAdmissibleConicVelocity_iff]; intro u w huw
        rw [inner_sub_one, norm_sub_one]
        rcases hσ with rfl | rfl
        · by_cases hlt : (p u).1 0 < (p w).1 0
          · have hadj := hG_adj u w huw (.inl ⟨rfl, hlt⟩)
            have hiff : G.Reachable u₀ u ↔ G.Reachable u₀ w :=
              ⟨fun hu ↦ hu.trans hadj.reachable, fun hw ↦ hw.trans hadj.symm.reachable⟩
            simp [q, hiff]
          · have hd : ∀ z : V, q.1 z 0 - q.2 z = 0 := fun z ↦ by dsimp [q]; split_ifs <;> simp
            rw [abs_of_nonneg (by linarith : 0 ≤ (p u).1 0 - (p w).1 0)]
            linear_combination ((p u).1 0 - (p w).1 0) * (hd u - hd w)
        · by_cases hlt : (p w).1 0 < (p u).1 0
          · have hadj := hG_adj u w huw (.inr ⟨rfl, hlt⟩)
            have hiff : G.Reachable u₀ u ↔ G.Reachable u₀ w :=
              ⟨fun hu ↦ hu.trans hadj.reachable, fun hw ↦ hw.trans hadj.symm.reachable⟩
            simp [q, hiff]
          · have hs : ∀ z : V, q.1 z 0 + q.2 z = 0 := fun z ↦ by dsimp [q]; split_ifs <;> simp
            rw [abs_of_nonpos (by linarith : (p u).1 0 - (p w).1 0 ≤ 0)]
            linear_combination ((p w).1 0 - (p u).1 0) * (hs w - hs u)
      obtain ⟨_, cα, hcα⟩ := (isTrivialConicVelocity_one_iff p q).mp (hrig q hadm)
      have hu0 := hcα u₀; have hw0 := hcα w₀
      simp only [q, SimpleGraph.Reachable.refl, ↓reduceIte, hw₀] at hu0 hw0
      rcases hσ with rfl | rfl <;> linarith
    by_cases hinc : (increasingGraph Γ p).Connected
    · exact buildVel (decreasingGraph Γ p) (-1) (.inr rfl)
        (fun u w huw h ↦ (decreasingGraph_adj Γ p u w).mpr (.inl ⟨huw,
          h.elim (fun ⟨h1, _⟩ ↦ by norm_num at h1) And.right⟩))
        (fun hd ↦ hnot ⟨hinc, hd⟩)
    · exact buildVel (increasingGraph Γ p) 1 (.inl rfl)
        (fun u w huw h ↦ (increasingGraph_adj Γ p u w).mpr (.inl ⟨huw,
          h.elim And.right (fun ⟨h1, _⟩ ↦ by norm_num at h1)⟩)) hinc
  · rw [isTrivialConicVelocity_one_iff]
    have hinc_step : ∀ ⦃u w : V⦄, (increasingGraph Γ p).Adj u w →
        q.1 u 0 + q.2 u = q.1 w 0 + q.2 w := by
      intro u w hadj
      rcases (increasingGraph_adj Γ p u w).mp hadj with ⟨huw, hlt⟩ | ⟨hwu, hlt⟩
      · have h := isAdmissibleConicVelocity_iff.mp hadm u w huw
        rw [inner_sub_one, norm_sub_one, abs_of_neg (sub_neg.mpr hlt)] at h
        nlinarith [sub_pos.mpr hlt]
      · have h := isAdmissibleConicVelocity_iff.mp hadm w u hwu
        rw [inner_sub_one, norm_sub_one, abs_of_neg (sub_neg.mpr hlt)] at h
        nlinarith [sub_pos.mpr hlt]
    have hdec_step : ∀ ⦃u w : V⦄, (decreasingGraph Γ p).Adj u w →
        q.1 u 0 - q.2 u = q.1 w 0 - q.2 w := by
      intro u w hadj
      rcases (decreasingGraph_adj Γ p u w).mp hadj with ⟨huw, hlt⟩ | ⟨hwu, hlt⟩
      · have h := isAdmissibleConicVelocity_iff.mp hadm u w huw
        rw [inner_sub_one, norm_sub_one, abs_of_pos (sub_pos.mpr hlt)] at h
        nlinarith [sub_pos.mpr hlt]
      · have h := isAdmissibleConicVelocity_iff.mp hadm w u hwu
        rw [inner_sub_one, norm_sub_one, abs_of_pos (sub_pos.mpr hlt)] at h
        nlinarith [sub_pos.mpr hlt]
    let u₀ : V := Classical.arbitrary V
    exact ⟨⟨q.1 u₀ 0, fun u ↦ by linarith [eq_of_connected_of_adj_eq hinc hinc_step u u₀,
        eq_of_connected_of_adj_eq hdec hdec_step u u₀]⟩,
      ⟨q.2 u₀, fun u ↦ by linarith [eq_of_connected_of_adj_eq hinc hinc_step u u₀,
        eq_of_connected_of_adj_eq hdec hdec_step u u₀]⟩⟩

/-- Non-genericity of unidimensional conic infinitesimal rigidity (`article.tex` L338 & Figure 2):
there exist a loopless 3-vertex digraph $\Gamma$ and two generic 1D configurations $p, p'$ such that
$(\Gamma, p')$ is infinitesimally rigid while $(\Gamma, p)$ is not. -/
theorem exists_generic_one_rigid_and_not_rigid :
    ∃ (Γ : Digraph (Fin 3)) (p p' : Fin 3 → EuclideanSpace ℝ (Fin 1) × ℝ),
      Γ.IsLoopless ∧ IsGenericConicConfig p ∧ IsGenericConicConfig p' ∧
        IsConicInfinitesimallyRigid Γ p' ∧ ¬ IsConicInfinitesimallyRigid Γ p := by
  obtain ⟨x, hx⟩ := EuclideanGeometry.exists_isGenericConfig (Fin 3) 1
  let σ : Equiv.Perm (Fin 3) := Tuple.sort fun i : Fin 3 ↦ x i 0
  let x' : Fin 3 → EuclideanSpace ℝ (Fin 1) := x ∘ σ
  have hx' : EuclideanGeometry.IsGenericConfig x' :=
    (EuclideanGeometry.isGenericConfig_comp_equiv_iff σ x).mpr hx
  have hinj' : Function.Injective fun i : Fin 3 ↦ x' i 0 := fun i j hij ↦
    hx'.injective Nat.one_pos (by ext k; fin_cases k; exact hij)
  have hmono : Monotone ((fun i : Fin 3 ↦ x i 0) ∘ σ) := Tuple.monotone_sort _
  have h01 : x' 0 0 < x' 1 0 :=
    lt_of_le_of_ne (hmono (by decide : (0 : Fin 3) ≤ 1)) (fun h ↦ absurd (hinj' h) (by decide))
  have h12 : x' 1 0 < x' 2 0 :=
    lt_of_le_of_ne (hmono (by decide : (1 : Fin 3) ≤ 2)) (fun h ↦ absurd (hinj' h) (by decide))
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let x'' : Fin 3 → EuclideanSpace ℝ (Fin 1) := x' ∘ τ
  have hx'' : EuclideanGeometry.IsGenericConfig x'' :=
    (EuclideanGeometry.isGenericConfig_comp_equiv_iff τ x').mpr hx'
  let p : Fin 3 → EuclideanSpace ℝ (Fin 1) × ℝ := fun i ↦ (x'' i, 0)
  let p' : Fin 3 → EuclideanSpace ℝ (Fin 1) × ℝ := fun i ↦ (x' i, 0)
  have hp_gen : IsGenericConicConfig p :=
    isGenericConicConfig_iff.mpr (by simpa [funext fun u ↦ spatialPos_apply p u] using hx'')
  have hp'_gen : IsGenericConicConfig p' :=
    isGenericConicConfig_iff.mpr (by simpa [funext fun u ↦ spatialPos_apply p' u] using hx')
  refine ⟨ellipticalExampleDigraph, p, p', isLoopless_ellipticalExampleDigraph, hp_gen, hp'_gen,
    ?_, ?_⟩
  · rw [isConicInfinitesimallyRigid_one_iff_connected]
    have hi01 : (increasingGraph ellipticalExampleDigraph p').Adj 0 1 :=
      (increasingGraph_adj _ _ 0 1).mpr (.inl ⟨by simp, h01⟩)
    have hi02 : (increasingGraph ellipticalExampleDigraph p').Adj 0 2 :=
      (increasingGraph_adj _ _ 0 2).mpr (.inl ⟨by simp, h01.trans h12⟩)
    have hd10 : (decreasingGraph ellipticalExampleDigraph p').Adj 1 0 :=
      (decreasingGraph_adj _ _ 1 0).mpr (.inl ⟨by simp, h01⟩)
    have hd12 : (decreasingGraph ellipticalExampleDigraph p').Adj 1 2 :=
      (decreasingGraph_adj _ _ 1 2).mpr (.inr ⟨by simp, h12⟩)
    have hr_inc : ∀ u : Fin 3, (increasingGraph ellipticalExampleDigraph p').Reachable 0 u := by
      intro u; fin_cases u <;> [exact .refl _; exact hi01.reachable; exact hi02.reachable]
    have hr_dec : ∀ u : Fin 3, (decreasingGraph ellipticalExampleDigraph p').Reachable 1 u := by
      intro u; fin_cases u <;> [exact hd10.reachable; exact .refl _; exact hd12.reachable]
    exact ⟨⟨fun u w ↦ (hr_inc u).symm.trans (hr_inc w)⟩,
      ⟨fun u w ↦ (hr_dec u).symm.trans (hr_dec w)⟩⟩
  · rw [isConicInfinitesimallyRigid_one_iff_connected]
    rintro ⟨_, hdec⟩
    have hiso : ∀ w : Fin 3, ¬ (decreasingGraph ellipticalExampleDigraph p).Adj 2 w := by
      intro w hadj; rw [decreasingGraph_adj] at hadj
      fin_cases w <;> simp only [ellipticalExampleDigraph_adj, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, p, x'', Function.comp_apply, τ] at hadj
      · rcases hadj with ⟨h, _⟩ | ⟨_, hlt⟩
        · simp at h
        · rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
            show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide] at hlt
          exact lt_asymm h01 hlt
      · rcases hadj with ⟨_, hlt⟩ | ⟨h, _⟩
        · rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
            show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide] at hlt
          exact lt_asymm h12 hlt
        · simp at h
      · simp at hadj
    obtain ⟨walk⟩ := hdec 2 0
    cases walk with
    | cons hadj _ => exact hiso _ hadj

end UnidimensionalRigidity

/-! ### Section 5: Conjectures 5.1 & 5.2 and Unconditional One-Dimensional Proofs -/

section SectionFiveConjectures

variable {V : Type*} {d : ℕ}

/-- Deletion $\Gamma \setminus \{e\}$ of a single directed arc $e \in V \times V$ from $\Gamma$. -/
def deleteArc (Γ : Digraph V) (e : V × V) : Digraph V where
  Adj u w := Γ.Adj u w ∧ (u, w) ≠ e

/-- Definitional equation for `deleteArc`. -/
theorem deleteArc_def (Γ : Digraph V) (e : V × V) :
    deleteArc Γ e = ⟨fun u w ↦ Γ.Adj u w ∧ (u, w) ≠ e⟩ := by rfl

@[simp]
theorem deleteArc_adj (Γ : Digraph V) (e : V × V) (u w : V) :
    (deleteArc Γ e).Adj u w ↔ Γ.Adj u w ∧ (u, w) ≠ e := by rfl

/-- Framework-level minimal infinitesimal rigidity: $(\Gamma, p)$ is infinitesimally rigid and
deleting any single arc of $\Gamma$ destroys infinitesimal rigidity. -/
def IsMinimallyInfinitesimallyRigid [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  IsConicInfinitesimallyRigid Γ p ∧
    ∀ u w : V, Γ.Adj u w → ¬ IsConicInfinitesimallyRigid (deleteArc Γ (u, w)) p

/-- Definitional equation for `IsMinimallyInfinitesimallyRigid`. -/
theorem isMinimallyInfinitesimallyRigid_def [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsMinimallyInfinitesimallyRigid Γ p =
      (IsConicInfinitesimallyRigid Γ p ∧
        ∀ u w : V, Γ.Adj u w → ¬ IsConicInfinitesimallyRigid (deleteArc Γ (u, w)) p) := by rfl

/-- Unfolding characterization of `IsMinimallyInfinitesimallyRigid`. -/
theorem isMinimallyInfinitesimallyRigid_iff [Fintype V] {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsMinimallyInfinitesimallyRigid Γ p ↔
      IsConicInfinitesimallyRigid Γ p ∧
        ∀ u w : V, Γ.Adj u w → ¬ IsConicInfinitesimallyRigid (deleteArc Γ (u, w)) p := by rfl

/-- Conic Asimow--Roth implication (`article.tex` Section 5, L866–871 of `arXiv:2207.03310v1`):
every infinitesimally rigid $d$-dimensional conic framework on $V$ is continuously rigid. -/
def ConicInfinitesimalRigidityConjecture (V : Type*) [Fintype V] (d : ℕ) : Prop :=
  ∀ F : ConicFramework V d, IsConicInfinitesimallyRigid F.graph F.config →
    IsConicRigid F.graph F.config

/-- Definitional equation for `ConicInfinitesimalRigidityConjecture`. -/
theorem conicInfinitesimalRigidityConjecture_def (V : Type*) [Fintype V] (d : ℕ) :
    ConicInfinitesimalRigidityConjecture V d =
      ∀ F : ConicFramework V d, IsConicInfinitesimallyRigid F.graph F.config →
        IsConicRigid F.graph F.config := by rfl

/-- Unfolding characterization of `ConicInfinitesimalRigidityConjecture`. -/
theorem conicInfinitesimalRigidityConjecture_iff {V : Type*} [Fintype V] {d : ℕ} :
    ConicInfinitesimalRigidityConjecture V d ↔
      ∀ F : ConicFramework V d, IsConicInfinitesimallyRigid F.graph F.config →
        IsConicRigid F.graph F.config := by rfl

/-- Verbatim Conjecture 5.1 (`article.tex` L867–871 of `arXiv:2207.03310v1`): every minimally
infinitesimally rigid $d$-dimensional conic framework on $V$ is continuously rigid. -/
def ConicMinimalRigidityConjecture (V : Type*) [Fintype V] (d : ℕ) : Prop :=
  ∀ F : ConicFramework V d, IsMinimallyInfinitesimallyRigid F.graph F.config →
    IsConicRigid F.graph F.config

/-- Definitional equation for `ConicMinimalRigidityConjecture`. -/
theorem conicMinimalRigidityConjecture_def (V : Type*) [Fintype V] (d : ℕ) :
    ConicMinimalRigidityConjecture V d =
      ∀ F : ConicFramework V d, IsMinimallyInfinitesimallyRigid F.graph F.config →
        IsConicRigid F.graph F.config := by rfl

/-- Unfolding characterization of `ConicMinimalRigidityConjecture`. -/
theorem conicMinimalRigidityConjecture_iff {V : Type*} [Fintype V] {d : ℕ} :
    ConicMinimalRigidityConjecture V d ↔
      ∀ F : ConicFramework V d, IsMinimallyInfinitesimallyRigid F.graph F.config →
        IsConicRigid F.graph F.config := by rfl

/-- Intended generic Asimow--Roth equivalence (`article.tex` Section 5, L866–867 & L872–876 of
`arXiv:2207.03310v1`): for generic $d$-dimensional conic frameworks on $V$, infinitesimal rigidity
and continuous rigidity coincide. -/
def GenericConicInfinitesimalRigidityIffConjecture (V : Type*) [Fintype V] (d : ℕ) : Prop :=
  ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
    (IsConicInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config)

/-- Definitional equation for `GenericConicInfinitesimalRigidityIffConjecture`. -/
theorem genericConicInfinitesimalRigidityIffConjecture_def (V : Type*) [Fintype V] (d : ℕ) :
    GenericConicInfinitesimalRigidityIffConjecture V d =
      ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
        (IsConicInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config) := by rfl

/-- Unfolding characterization of `GenericConicInfinitesimalRigidityIffConjecture`. -/
theorem genericConicInfinitesimalRigidityIffConjecture_iff {V : Type*} [Fintype V] {d : ℕ} :
    GenericConicInfinitesimalRigidityIffConjecture V d ↔
      ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
        (IsConicInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config) := by rfl

/-- Verbatim Conjecture 5.2 (`article.tex` L872–876 of `arXiv:2207.03310v1`): for generic
$d$-dimensional conic frameworks on $V$, minimal infinitesimal rigidity and continuous rigidity
coincide. -/
def GenericConicMinimalRigidityIffConjecture (V : Type*) [Fintype V] (d : ℕ) : Prop :=
  ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
    (IsMinimallyInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config)

/-- Definitional equation for `GenericConicMinimalRigidityIffConjecture`. -/
theorem genericConicMinimalRigidityIffConjecture_def (V : Type*) [Fintype V] (d : ℕ) :
    GenericConicMinimalRigidityIffConjecture V d =
      ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
        (IsMinimallyInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config) := by rfl

/-- Unfolding characterization of `GenericConicMinimalRigidityIffConjecture`. -/
theorem genericConicMinimalRigidityIffConjecture_iff {V : Type*} [Fintype V] {d : ℕ} :
    GenericConicMinimalRigidityIffConjecture V d ↔
      ∀ F : ConicFramework V d, IsGenericConicConfig F.config →
        (IsMinimallyInfinitesimallyRigid F.graph F.config ↔ IsConicRigid F.graph F.config) := by rfl

/-- Unconditional proof of `ConicInfinitesimalRigidityConjecture` in dimension $d = 1$: every
infinitesimally rigid unidimensional conic framework is continuously rigid. -/
theorem conicInfinitesimalRigidityConjecture_one (V : Type*) [Fintype V] :
    ConicInfinitesimalRigidityConjecture V 1 := by
  intro F hrig
  rw [isConicRigid_iff]
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rintro ⟨P, hflex⟩
    exact (isConicFlexing_iff.mp hflex).2 ⟨1, ⟨zero_le_one, le_rfl⟩⟩ zero_lt_one
      (areConicCongruent_iff.mpr fun u ↦ (IsEmpty.false u).elim)
  · obtain ⟨hinc, hdec⟩ := (isConicInfinitesimallyRigid_one_iff_connected F.graph F.config).mp hrig
    rintro ⟨P, hflex⟩
    rcases isConicFlexing_iff.mp hflex with ⟨⟨p', hmot⟩, hnc⟩
    rcases isConicMotion_iff.mp hmot with ⟨h01, hcont, hpres⟩
    let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have coord_cont : ∀ u : V, Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ (P t u).1 0 := fun u ↦
      (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp (hcont u))
    have hev_pair : ∀ uw : V × V, ∀ᶠ t in 𝓝 z₀,
        (F.config uw.1).1 0 < (F.config uw.2).1 0 → (P t uw.1).1 0 < (P t uw.2).1 0 := by
      intro ⟨u, w⟩
      by_cases hlt : (F.config u).1 0 < (F.config w).1 0
      · have h0 : (P z₀ u).1 0 < (P z₀ w).1 0 := by
          dsimp only [z₀]
          rw [(h01 u).1, (h01 w).1]
          exact hlt
        have hc : ContinuousAt (fun t ↦ (P t w).1 0 - (P t u).1 0) z₀ :=
          Continuous.continuousAt ((coord_cont w).sub (coord_cont u))
        filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.mpr h0))] with t ht _
        linarith
      · exact Filter.Eventually.of_forall fun _ h ↦ (hlt h).elim
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr hev_pair)
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
    have ht₀_pos : (0 : ℝ) < t₀.1 := lt_min (half_pos hδ_pos) zero_lt_one
    have ht₀_dist : dist t₀ z₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, show z₀.1 = 0 from rfl, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hord : ∀ u w : V, (F.config u).1 0 < (F.config w).1 0 →
        (P t₀ u).1 0 < (P t₀ w).1 0 := fun u w h ↦ hδ ht₀_dist (u, w) h
    have hinc_eq : ∀ ⦃u w : V⦄, (increasingGraph F.graph F.config).Adj u w →
        ((P t₀ u).1 0 - (F.config u).1 0) + ((P t₀ u).2 - (F.config u).2) =
          ((P t₀ w).1 0 - (F.config w).1 0) + ((P t₀ w).2 - (F.config w).2) := by
      intro u w hadj
      rcases (increasingGraph_adj F.graph F.config u w).mp hadj with ⟨huw, hlt⟩ | ⟨hwu, hlt⟩
      · have hp := hpres u w huw t₀
        simp only [pseudoRange_apply, norm_sub_one, abs_of_neg (sub_neg.mpr hlt),
          abs_of_neg (sub_neg.mpr (hord u w hlt))] at hp; linarith
      · have hp := hpres w u hwu t₀
        simp only [pseudoRange_apply, norm_sub_one, abs_of_neg (sub_neg.mpr hlt),
          abs_of_neg (sub_neg.mpr (hord w u hlt))] at hp; linarith
    have hdec_eq : ∀ ⦃u w : V⦄, (decreasingGraph F.graph F.config).Adj u w →
        ((P t₀ u).1 0 - (F.config u).1 0) - ((P t₀ u).2 - (F.config u).2) =
          ((P t₀ w).1 0 - (F.config w).1 0) - ((P t₀ w).2 - (F.config w).2) := by
      intro u w hadj
      rcases (decreasingGraph_adj F.graph F.config u w).mp hadj with ⟨huw, hlt⟩ | ⟨hwu, hlt⟩
      · have hp := hpres u w huw t₀
        simp only [pseudoRange_apply, norm_sub_one, abs_of_pos (sub_pos.mpr hlt),
          abs_of_pos (sub_pos.mpr (hord w u hlt))] at hp; linarith
      · have hp := hpres w u hwu t₀
        simp only [pseudoRange_apply, norm_sub_one, abs_of_pos (sub_pos.mpr hlt),
          abs_of_pos (sub_pos.mpr (hord u w hlt))] at hp; linarith
    refine hnc t₀ ht₀_pos (areConicCongruent_iff_dist_and_bias.mpr
      ⟨EuclideanGeometry.areFrameworkCongruent_iff.mpr fun u w ↦ ?_, fun u w ↦ ?_⟩)
    · simp only [spatialPos_apply, norm_sub_one]
      have h1 := eq_of_connected_of_adj_eq hinc hinc_eq u w
      have h2 := eq_of_connected_of_adj_eq hdec hdec_eq u w
      rw [show (P t₀ u).1 0 - (P t₀ w).1 0 = (F.config u).1 0 - (F.config w).1 0 by linarith]
    · simp only [clockBias_apply]
      linarith [eq_of_connected_of_adj_eq hinc hinc_eq u w,
        eq_of_connected_of_adj_eq hdec hdec_eq u w]

/-- Unconditional proof of Conjecture 5.1 (`ConicMinimalRigidityConjecture`) for $d = 1$. -/
theorem conicMinimalRigidityConjecture_one (V : Type*) [Fintype V] :
    ConicMinimalRigidityConjecture V 1 :=
  fun F hmin ↦ conicInfinitesimalRigidityConjecture_one V F hmin.1

/-- Unconditional proof of `GenericConicInfinitesimalRigidityIffConjecture` in dimension $d = 1$:
for generic unidimensional conic frameworks, infinitesimal rigidity and continuous rigidity are
equivalent. -/
theorem genericConicInfinitesimalRigidityIffConjecture_one (V : Type*) [Fintype V] :
    GenericConicInfinitesimalRigidityIffConjecture V 1 := by
  intro F hp
  refine ⟨conicInfinitesimalRigidityConjecture_one V F, fun hrig ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [isConicInfinitesimallyRigid_iff, Fintype.card_eq_zero, conicMaxRank_zero_left,
      rank_conicRigidityMatrix_eq_finrank_range]
    have _ : Subsingleton ({e : V × V // F.graph.Adj e.1 e.2} → ℝ) := inferInstance
    exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
  · by_contra hnot
    rw [isConicInfinitesimallyRigid_one_iff_connected] at hnot
    let u₀ : V := Classical.arbitrary V
    have hinj : ∀ ⦃u w : V⦄, u ≠ w → (F.config u).1 0 ≠ (F.config w).1 0 := fun u w hne heq ↦
      hne <| (isGenericConicConfig_iff.mp hp).injective Nat.one_pos <| by
        ext i; fin_cases i; simpa [spatialPos_apply] using heq
    classical
    let stepFlex (G : SimpleGraph V) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (hG_adj : ∀ u w : V, F.graph.Adj u w →
          ((σ = 1 ∧ (F.config u).1 0 < (F.config w).1 0) ∨
            (σ = -1 ∧ (F.config w).1 0 < (F.config u).1 0)) → G.Adj u w)
        (hncG : ¬ G.Connected) : False := by
      obtain ⟨w₀, hw₀⟩ := exists_not_reachable_of_not_connected hncG u₀
      have huw₀ : u₀ ≠ w₀ := fun h ↦ hw₀ (h ▸ .refl _)
      have hoff : Finset.univ.offDiag.Nonempty :=
        ⟨(u₀, w₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huw₀⟩⟩
      let distFn : V × V → ℝ := fun uw ↦ |(F.config uw.1).1 0 - (F.config uw.2).1 0|
      let δ : ℝ := Finset.univ.offDiag.inf' hoff distFn
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hoff).mpr fun ⟨u, w⟩ huw ↦
        abs_pos.mpr (sub_ne_zero.mpr (hinj (Finset.mem_offDiag.mp huw).2.2))
      have hδ_le : ∀ ⦃u w : V⦄, u ≠ w → δ ≤ |(F.config u).1 0 - (F.config w).1 0| :=
        fun u w hne ↦ by
          have hmem : (u, w) ∈ Finset.univ.offDiag :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ w, hne⟩
          exact Finset.inf'_le distFn hmem
      let ε : ℝ := δ / 2
      let s : Set.Icc (0 : ℝ) 1 → V → ℝ := fun t u ↦ if G.Reachable u₀ u then ε * t.1 else 0
      let P : Set.Icc (0 : ℝ) 1 → V → EuclideanSpace ℝ (Fin 1) × ℝ := fun t u ↦
        (!₂[(F.config u).1 0 + s t u], (F.config u).2 + σ * s t u)
      refine (isConicRigid_iff.mp hrig) ⟨P, isConicFlexing_iff.mpr
        ⟨⟨P ⟨1, ⟨zero_le_one, le_rfl⟩⟩, isConicMotion_iff.mpr ⟨fun u ↦ ⟨?_, rfl⟩, fun u ↦ ?_,
          ?_⟩⟩, ?_⟩⟩
      · ext i
        · fin_cases i; simp [P, s]
        · simp [P, s]
      · have hs_cont : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ s t u := by
          by_cases hr : G.Reachable u₀ u <;> simp only [s, hr, ↓reduceIte] <;> fun_prop
        refine Continuous.prodMk ?_ (by fun_prop)
        have hcoord : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ (F.config u).1 0 + s t u :=
          continuous_const.add hs_cont
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i; simpa using hcoord)
      · intro u w huw t
        have hne : u ≠ w := F.isLoopless.ne_of_adj huw
        have hs_bound : ∀ z : V, 0 ≤ s t z ∧ s t z ≤ ε := fun z ↦ by
          dsimp [s]; split_ifs
          · exact ⟨mul_nonneg (half_pos hδ_pos).le t.2.1,
              mul_le_of_le_one_right (half_pos hδ_pos).le t.2.2⟩
          · exact ⟨le_rfl, (half_pos hδ_pos).le⟩
        have hgap : |s t u - s t w| < |(F.config u).1 0 - (F.config w).1 0| := by
          have hε : ε = δ / 2 := rfl
          have hsu := hs_bound u; have hsw := hs_bound w; have hd := hδ_le hne
          rw [abs_lt]; constructor <;> linarith
        simp only [P, pseudoRange_apply, norm_sub_one, Matrix.cons_val_zero]
        rcases lt_or_gt_of_ne (hinj hne) with hlt | hgt
        · rcases hσ with rfl | rfl
          · have hadj := hG_adj u w huw (.inl ⟨rfl, hlt⟩)
            have hiff : G.Reachable u₀ u ↔ G.Reachable u₀ w :=
              ⟨fun hu ↦ hu.trans hadj.reachable, fun hw ↦ hw.trans hadj.symm.reachable⟩
            rw [show s t u = s t w by simp [s, hiff]]; ring_nf
          · rw [abs_of_neg (sub_neg.mpr hlt)] at hgap ⊢
            rw [abs_of_neg (by linarith [(abs_lt.mp hgap).2] :
              (F.config u).1 0 + s t u - ((F.config w).1 0 + s t w) < 0)]; ring
        · rcases hσ with rfl | rfl
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hgap ⊢
            rw [abs_of_pos (by linarith [(abs_lt.mp hgap).1] :
              0 < (F.config u).1 0 + s t u - ((F.config w).1 0 + s t w))]; ring
          · have hadj := hG_adj u w huw (.inr ⟨rfl, hgt⟩)
            have hiff : G.Reachable u₀ u ↔ G.Reachable u₀ w :=
              ⟨fun hu ↦ hu.trans hadj.reachable, fun hw ↦ hw.trans hadj.symm.reachable⟩
            rw [show s t u = s t w by simp [s, hiff]]; ring_nf
      · intro t ht hcong
        have hb := (areConicCongruent_iff_dist_and_bias.mp hcong).2 u₀ w₀
        simp only [clockBias_apply, P, s, SimpleGraph.Reachable.refl, ↓reduceIte, hw₀, mul_zero,
          add_zero] at hb
        have hpos : 0 < ε * t.1 := mul_pos (half_pos hδ_pos) ht
        rcases hσ with rfl | rfl <;> linarith
    by_cases hinc : (increasingGraph F.graph F.config).Connected
    · exact stepFlex (decreasingGraph F.graph F.config) (-1) (.inr rfl)
        (fun u w huw h ↦ (decreasingGraph_adj _ _ u w).mpr (.inl ⟨huw,
          h.elim (fun ⟨h1, _⟩ ↦ by norm_num at h1) And.right⟩))
        (fun hd ↦ hnot ⟨hinc, hd⟩)
    · exact stepFlex (increasingGraph F.graph F.config) 1 (.inl rfl)
        (fun u w huw h ↦ (increasingGraph_adj _ _ u w).mpr (.inl ⟨huw,
          h.elim And.right (fun ⟨h1, _⟩ ↦ by norm_num at h1)⟩)) hinc

/-- Overconstrained refutation of verbatim Conjecture 5.2 on `Fin 3` in dimension $d = 1$: the
complete loopless digraph on $3$ vertices has $6 > S(3, 1) = 4$ arcs, so any generic framework on
it is continuously rigid yet not minimally infinitesimally rigid. -/
theorem not_genericConicMinimalRigidityIffConjecture_fin_three_one :
    ¬ GenericConicMinimalRigidityIffConjecture (Fin 3) 1 := by
  intro hconj
  obtain ⟨p, hp⟩ := exists_isGenericConicConfig (Fin 3) 1
  let Γ : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  let F : ConicFramework (Fin 3) 1 := ⟨Γ, Digraph.isLoopless_loopless ⊤, p⟩
  have hinj : Function.Injective fun i : Fin 3 ↦ (p i).1 0 := fun i j hij ↦
    (isGenericConicConfig_iff.mp hp).injective Nat.one_pos <| by
      ext k; fin_cases k; simpa [spatialPos_apply] using hij
  let σ : Equiv.Perm (Fin 3) := Tuple.sort fun i : Fin 3 ↦ (p i).1 0
  have hmono : Monotone ((fun i : Fin 3 ↦ (p i).1 0) ∘ σ) := Tuple.monotone_sort _
  have h01 : (p (σ 0)).1 0 < (p (σ 1)).1 0 :=
    lt_of_le_of_ne (hmono (by decide)) (fun h ↦ absurd (σ.injective (hinj h)) (by decide))
  have h12 : (p (σ 1)).1 0 < (p (σ 2)).1 0 :=
    lt_of_le_of_ne (hmono (by decide)) (fun h ↦ absurd (σ.injective (hinj h)) (by decide))
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  let Γ' : Digraph (Fin 3) := deleteArc Γ (σ 0, σ 2)
  have hrig' : IsConicInfinitesimallyRigid Γ' p := by
    rw [isConicInfinitesimallyRigid_one_iff_connected]
    have hi01 : (increasingGraph Γ' p).Adj (σ 0) (σ 1) :=
      (increasingGraph_adj _ _ _ _).mpr (.inl ⟨⟨⟨trivial, hne01⟩,
        fun h ↦ hne12 (Prod.mk.inj h).2⟩, h01⟩)
    have hi12 : (increasingGraph Γ' p).Adj (σ 1) (σ 2) :=
      (increasingGraph_adj _ _ _ _).mpr (.inl ⟨⟨⟨trivial, hne12⟩,
        fun h ↦ hne01.symm (Prod.mk.inj h).1⟩, h12⟩)
    have hd10 : (decreasingGraph Γ' p).Adj (σ 1) (σ 0) :=
      (decreasingGraph_adj _ _ _ _).mpr (.inl ⟨⟨⟨trivial, hne01.symm⟩,
        fun h ↦ hne01.symm (Prod.mk.inj h).1⟩, h01⟩)
    have hd21 : (decreasingGraph Γ' p).Adj (σ 2) (σ 1) :=
      (decreasingGraph_adj _ _ _ _).mpr (.inl ⟨⟨⟨trivial, hne12.symm⟩,
        fun h ↦ hne02.symm (Prod.mk.inj h).1⟩, h12⟩)
    have hr_inc : ∀ u : Fin 3, (increasingGraph Γ' p).Reachable (σ 1) u := fun u ↦ by
      rw [← σ.apply_symm_apply u]; generalize σ.symm u = k; fin_cases k
      · exact hi01.symm.reachable
      · exact .refl _
      · exact hi12.reachable
    have hr_dec : ∀ u : Fin 3, (decreasingGraph Γ' p).Reachable (σ 1) u := fun u ↦ by
      rw [← σ.apply_symm_apply u]; generalize σ.symm u = k; fin_cases k
      · exact hd10.reachable
      · exact .refl _
      · exact hd21.symm.reachable
    exact ⟨⟨fun u w ↦ (hr_inc u).symm.trans (hr_inc w)⟩,
      ⟨fun u w ↦ (hr_dec u).symm.trans (hr_dec w)⟩⟩
  have hle : Γ' ≤ Γ := fun _ _ h ↦ h.1
  have hrig : IsConicRigid Γ p :=
    conicInfinitesimalRigidityConjecture_one (Fin 3) F (hrig'.mono hle)
  exact ((hconj F hp).mpr hrig).2 (σ 0) (σ 2) ⟨trivial, hne02⟩ hrig'

end SectionFiveConjectures

end Papers.arxiv_2207_03310
