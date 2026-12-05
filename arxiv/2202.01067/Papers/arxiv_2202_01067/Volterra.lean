module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivu Bardhan, Cenep Ozel, Liliana Guran, "A
   generalization of Kannan and Fisher fixed point theorems with an application to Volterra type
   integral equations", arXiv:2202.01067 (v1), https://arxiv.org/abs/2202.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01067.MainResults
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Equiv

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Bielecki Metric Space and Multi-Tuple Volterra Integral Equations

This module formalizes Section 3 of Bardhan, Özel, and Guran (`arXiv:2202.01067v1`) under
standard Lean axioms. We construct the complete Bielecki weighted supremum metric space on
`C(Set.Icc a b, ℝ)`, formalize the stabilized infinite-sequence domain $\mathbb{R}^\omega_\eta$
and the multi-tuple Volterra integral operator $\mathcal{U}$, establish three counterexamples
documenting the statement discrepancies in Section 3, prove the sharp repaired generalized
$H^\alpha_\eta$-contraction and existence-uniqueness theorems for Volterra integral equations
(both under the sharp product monotonicity `MonotoneOn (fun s ↦ f s * s) (Set.Ici 0)` for general
Geraghty gauges $f \in \mathbb{G}_{1/2}$ and for parameter-free constant gauges), and exhibit
both affine and genuinely non-Lipschitz Rakotch–Geraghty Volterra kernels with non-zero unique
solutions.

## Main declarations

- `BieleckiMap`, `bieleckiDist`, `bieleckiUniformEquiv`: wrapper around `C(Set.Icc a b, ℝ)`
  carrying the Bielecki metric $\sup_{x \in [a, b]} |f(x) - g(x)| e^{-m x}$, its bi-Lipschitz
  uniform isomorphism with `C(Set.Icc a b, ℝ)`, and its `MetricSpace` and `CompleteSpace`
  instances.
- `rOmegaEta`, `volterraIntegrand`, `volterraOp`, `IsVolterraSolution`,
  `isInfFixedPoint_volterraOp_iff_isVolterraSolution`: stabilized sequence space
  $\mathbb{R}^\omega_\eta$, globally clamped continuous Volterra integrand, the Volterra
  integral operator $\mathcal{U}$ on `BieleckiMap a b m`, and equivalence between constant-tuple
  fixed points and solutions of the integral equation.
- `volterraLMixed`, `volterraLDiag`, `not_volterraLMixed_exp_bound`,
  `not_decreasing_geraghty_volterra_step`, `not_isGenHContraction_volterraOp_large_lam`:
  literal mixed-point and repaired same-point auxiliary functionals together with concrete
  counterexamples on `[0, 1]`.
- `volterraLDiag_mul_exp_le_genMInf`, `integral_exp_decay_le`, `volterraOp_isGenHContraction`,
  `volterra_existsUnique_of_monotone_geraghty`, `volterra_existsUnique_of_const_gauge`,
  `affineVolterraKernel`, `rakotchVolterraKernel`, `rakotchVolterraKernel_isGenHContraction`,
  `rakotchVolterraKernel_existsUnique_nonzero_solution`: pointwise domination by `genMInf`,
  Bielecki exponential integral bound, sharp repaired $H^\alpha_\eta$-contraction and Volterra
  existence-uniqueness theorems, and affine plus non-Lipschitz Rakotch–Geraghty witnesses.

## Source correspondence

- Source file: `main.tex` (`arXiv:2202.01067v1`)
- `main.tex:595`: `rOmegaEta`, `continuous_etaExtend`
- `main.tex:597-600`: `BieleckiMap`, `bieleckiDist`, `bieleckiUniformEquiv`,
  `instMetricSpaceBieleckiMap`, `instCompleteSpaceBieleckiMap`
- `main.tex:601-606, 625`: `volterraIntegrand`, `volterraOp`,
  `IsVolterraSolution`, `isInfFixedPoint_volterraOp_iff_isVolterraSolution`
- `main.tex:608-687`: `volterraLMixed`, `volterraLDiag`, `not_volterraLMixed_exp_bound`,
  `not_decreasing_geraghty_volterra_step`, `not_isGenHContraction_volterraOp_large_lam`,
  `volterraOp_isGenHContraction`, `volterra_existsUnique_of_monotone_geraghty`,
  `volterra_existsUnique_of_const_gauge`, `affineVolterraKernel_existsUnique_nonzero_solution`,
  `rakotchVolterraKernel_isGenHContraction`, `rakotchVolterraKernel_existsUnique_nonzero_solution`

## Formalization Notes

Section 3 (`arXiv:2202.01067v1`, `main.tex:608-687`) contains three statement/proof discrepancies
documented in `README.md#formalization-notes` and verified by concrete counterexamples on `[0, 1]`:
1. `volterraLMixed` (`main.tex:616-619`) evaluates $w_{\eta-1}, v_{\eta-1}$ at $t$ and
   $\mathcal{U}$ at $x$, failing `main.tex:642-645` (`not_volterraLMixed_exp_bound`); same-point
   `volterraLDiag` (`main.tex:652-653`) restores `volterraLDiag_mul_exp_le_genMInf`.
2. Bounding $f(s_t) \cdot s_t \le f(\mathcal{M}_{\mathcal{U}_\eta}) \cdot
   \mathcal{M}_{\mathcal{U}_\eta}$ (`main.tex:651-662`) requires
   `MonotoneOn (fun s ↦ f s * s) (Set.Ici 0)` (`not_decreasing_geraghty_volterra_step`), which
   holds for $\sup_{s \ge 0} f(s) = 1/2$ gauges such as $\frac{1}{2} \mathrm{invAddOneGeraghty}$
   (`rakotchVolterraKernel_isGenHContraction`).
3. Because $m > 0$ enters the hypothesis via $e^{-m t}$, $|\lambda| (1 - e^{-m(b - a)}) \le m$
   (`main.tex:675`) must be assumed explicitly (`not_isGenHContraction_volterraOp_large_lam`).
-/

public section

namespace Papers.arxiv_2202_01067

open Filter Set Function MeasureTheory

section BieleckiSpace

/-- Continuous real-valued functions on `[a, b]` equipped with the Bielecki exponentially weighted
supremum metric $\sup_{x \in [a, b]} |f(x) - g(x)| e^{-m x}$. -/
@[ext]
structure BieleckiMap (a b m : ℝ) where
  /-- Underlying continuous function on `[a, b]`. -/
  toContinuousMap : C(Set.Icc a b, ℝ)

/-- Constructor wrapping a continuous map on `[a, b]` as an element of `BieleckiMap a b m`. -/
def BieleckiMap.ofContinuousMap (a b m : ℝ) (f : C(Set.Icc a b, ℝ)) : BieleckiMap a b m :=
  ⟨f⟩

lemma BieleckiMap.ofContinuousMap_def (a b m : ℝ) :
    BieleckiMap.ofContinuousMap a b m = BieleckiMap.mk := by rfl

@[simp]
lemma BieleckiMap.toContinuousMap_ofContinuousMap (a b m : ℝ) (f : C(Set.Icc a b, ℝ)) :
    (BieleckiMap.ofContinuousMap a b m f).toContinuousMap = f := by rfl

@[simp]
lemma BieleckiMap.ofContinuousMap_toContinuousMap {a b m : ℝ} (f : BieleckiMap a b m) :
    BieleckiMap.ofContinuousMap a b m f.toContinuousMap = f := by rfl

/-- Pointwise evaluation of a `BieleckiMap` on `Set.Icc a b`. -/
instance instFunLikeBieleckiMap (a b m : ℝ) : FunLike (BieleckiMap a b m) (Set.Icc a b) ℝ where
  coe f := f.toContinuousMap
  coe_injective _ _ h := BieleckiMap.ext (DFunLike.ext' h)

lemma BieleckiMap.coe_toContinuousMap {a b m : ℝ} (f : BieleckiMap a b m) :
    (f.toContinuousMap : Set.Icc a b → ℝ) = f := by rfl

lemma BieleckiMap.toContinuousMap_apply {a b m : ℝ} (f : BieleckiMap a b m) (x : Set.Icc a b) :
    f.toContinuousMap x = f x := by rfl

@[simp]
lemma BieleckiMap.mk_apply {a b m : ℝ} (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    (⟨f⟩ : BieleckiMap a b m) x = f x := by rfl

@[simp]
lemma BieleckiMap.ofContinuousMap_apply (a b m : ℝ) (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    BieleckiMap.ofContinuousMap a b m f x = f x := by rfl

/-- Zero constant function in `BieleckiMap a b m`. -/
instance instZeroBieleckiMap (a b m : ℝ) : Zero (BieleckiMap a b m) :=
  ⟨⟨0⟩⟩

@[simp]
lemma BieleckiMap.toContinuousMap_zero (a b m : ℝ) :
    (0 : BieleckiMap a b m).toContinuousMap = 0 := by rfl

@[simp]
lemma BieleckiMap.zero_apply (a b m : ℝ) (x : Set.Icc a b) :
    (0 : BieleckiMap a b m) x = 0 := by rfl

/-- Unit constant function in `BieleckiMap a b m`. -/
instance instOneBieleckiMap (a b m : ℝ) : One (BieleckiMap a b m) :=
  ⟨⟨1⟩⟩

@[simp]
lemma BieleckiMap.toContinuousMap_one (a b m : ℝ) :
    (1 : BieleckiMap a b m).toContinuousMap = 1 := by rfl

@[simp]
lemma BieleckiMap.one_apply (a b m : ℝ) (x : Set.Icc a b) :
    (1 : BieleckiMap a b m) x = 1 := by rfl

/-- Default inhabitant (the zero function) of `BieleckiMap a b m`. -/
instance instInhabitedBieleckiMap (a b m : ℝ) : Inhabited (BieleckiMap a b m) :=
  ⟨0⟩

/-- Bielecki exponentially weighted distance
$\sup_{x \in [a, b]} |f(x) - g(x)| e^{-m x}$ for $a \le b$, and $0$ when $b < a$. -/
noncomputable def bieleckiDist (a b m : ℝ) (f g : BieleckiMap a b m) : ℝ :=
  if a ≤ b then
    ⨆ x : Set.Icc a b, |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))
  else 0

lemma bieleckiDist_def (a b m : ℝ) :
    bieleckiDist a b m = fun f g ↦
      if a ≤ b then
        ⨆ x : Set.Icc a b, |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))
      else 0 := by rfl

lemma bieleckiDist_apply (a b m : ℝ) (f g : BieleckiMap a b m) :
    bieleckiDist a b m f g =
      if a ≤ b then
        ⨆ x : Set.Icc a b, |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))
      else 0 := by rfl

@[simp]
lemma bieleckiDist_of_le {a b : ℝ} (hab : a ≤ b) (m : ℝ) (f g : BieleckiMap a b m) :
    bieleckiDist a b m f g =
      ⨆ x : Set.Icc a b,
        |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ)) := by
  simp [bieleckiDist_apply, hab]

@[simp]
lemma bieleckiDist_of_lt {a b : ℝ} (hba : b < a) (m : ℝ) (f g : BieleckiMap a b m) :
    bieleckiDist a b m f g = 0 := by
  simp [bieleckiDist_apply, not_le.mpr hba]

private lemma continuous_bieleckiWeight {a b m : ℝ} (f g : BieleckiMap a b m) :
    Continuous (fun x : Set.Icc a b ↦
      |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))) :=
  (f.toContinuousMap.continuous.sub g.toContinuousMap.continuous).abs.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))

private lemma bddAbove_bieleckiWeight {a b m : ℝ} (f g : BieleckiMap a b m) :
    BddAbove (Set.range fun x : Set.Icc a b ↦
      |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))) :=
  (isCompact_range (continuous_bieleckiWeight f g)).bddAbove

/-- Pointwise weighted differences are bounded above by `bieleckiDist`. -/
theorem abs_sub_mul_exp_le_bieleckiDist {a b m : ℝ} (f g : BieleckiMap a b m)
    (x : Set.Icc a b) :
    |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ)) ≤
      bieleckiDist a b m f g := by
  have hab : a ≤ b := x.2.1.trans x.2.2
  rw [bieleckiDist_of_le hab]
  exact le_ciSup (bddAbove_bieleckiWeight f g) x

/-- `bieleckiDist` is everywhere nonnegative. -/
theorem bieleckiDist_nonneg (a b m : ℝ) (f g : BieleckiMap a b m) :
    0 ≤ bieleckiDist a b m f g := by
  by_cases hab : a ≤ b
  · let x₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
    exact le_trans (by positivity) (abs_sub_mul_exp_le_bieleckiDist f g x₀)
  · rw [bieleckiDist_of_lt (not_le.mp hab)]

/-- Upper-bound characterization of `bieleckiDist` against any nonnegative constant `C`. -/
theorem bieleckiDist_le_iff {a b m : ℝ} {f g : BieleckiMap a b m} {C : ℝ} (hC : 0 ≤ C) :
    bieleckiDist a b m f g ≤ C ↔
      ∀ x : Set.Icc a b,
        |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ)) ≤ C := by
  refine ⟨fun h x ↦ (abs_sub_mul_exp_le_bieleckiDist f g x).trans h, fun h ↦ ?_⟩
  by_cases hab : a ≤ b
  · have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
    rw [bieleckiDist_of_le hab]
    exact ciSup_le h
  · rw [bieleckiDist_of_lt (not_le.mp hab)]
    exact hC

/-- Bielecki metric space structure on `BieleckiMap a b m`. -/
noncomputable instance instMetricSpaceBieleckiMap (a b m : ℝ) :
    MetricSpace (BieleckiMap a b m) where
  dist := bieleckiDist a b m
  dist_self f := by
    by_cases hab : a ≤ b
    · have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
      simp [bieleckiDist_of_le hab]
    · simp [bieleckiDist_of_lt (not_le.mp hab)]
  dist_comm f g := by
    by_cases hab : a ≤ b
    · simp only [bieleckiDist_of_le hab, abs_sub_comm]
    · simp [bieleckiDist_of_lt (not_le.mp hab)]
  dist_triangle f g h := by
    rw [bieleckiDist_le_iff (add_nonneg (bieleckiDist_nonneg a b m f g)
      (bieleckiDist_nonneg a b m g h))]
    intro x
    calc
      |f.toContinuousMap x - h.toContinuousMap x| * Real.exp (-m * (x : ℝ))
        ≤ (|f.toContinuousMap x - g.toContinuousMap x| +
            |g.toContinuousMap x - h.toContinuousMap x|) * Real.exp (-m * (x : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (abs_sub_le (f.toContinuousMap x) (g.toContinuousMap x) (h.toContinuousMap x))
            (Real.exp_nonneg _)
      _ = |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ)) +
            |g.toContinuousMap x - h.toContinuousMap x| * Real.exp (-m * (x : ℝ)) :=
          add_mul _ _ _
      _ ≤ bieleckiDist a b m f g + bieleckiDist a b m g h :=
          add_le_add (abs_sub_mul_exp_le_bieleckiDist f g x)
            (abs_sub_mul_exp_le_bieleckiDist g h x)
  eq_of_dist_eq_zero {f g} h0 := by
    ext x
    have hle : |f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ)) ≤ 0 :=
      h0 ▸ abs_sub_mul_exp_le_bieleckiDist f g x
    have hpos : 0 < Real.exp (-m * (x : ℝ)) := Real.exp_pos _
    have habs : |f.toContinuousMap x - g.toContinuousMap x| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hle hpos) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)

lemma BieleckiMap.dist_eq (a b m : ℝ) (f g : BieleckiMap a b m) :
    dist f g = bieleckiDist a b m f g := by rfl

private lemma mul_le_max_endpoints {a b : ℝ} (c : ℝ) (x : Set.Icc a b) :
    c * (x : ℝ) ≤ max (c * a) (c * b) := by
  rcases le_or_gt 0 c with hc | hc
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left x.2.2 hc)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left x.2.1 hc.le)

/-- Forgetting the Bielecki weight is Lipschitz from `BieleckiMap a b m` to
`C(Set.Icc a b, ℝ)`. -/
theorem lipschitzWith_toContinuousMap (a b m : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (max (m * a) (m * b))))
      (BieleckiMap.toContinuousMap (a := a) (b := b) (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _),
    ContinuousMap.dist_le (mul_nonneg (Real.exp_nonneg _) dist_nonneg)]
  intro x
  rw [Real.dist_eq, BieleckiMap.dist_eq]
  have hexp : Real.exp (m * (x : ℝ)) ≤ Real.exp (max (m * a) (m * b)) :=
    Real.exp_le_exp.mpr (mul_le_max_endpoints m x)
  have hcancel : Real.exp (m * (x : ℝ)) * Real.exp (-m * (x : ℝ)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    |f.toContinuousMap x - g.toContinuousMap x|
      = Real.exp (m * (x : ℝ)) *
          (|f.toContinuousMap x - g.toContinuousMap x| * Real.exp (-m * (x : ℝ))) := by
        linarith [congrArg (|f.toContinuousMap x - g.toContinuousMap x| * ·) hcancel]
    _ ≤ Real.exp (max (m * a) (m * b)) * bieleckiDist a b m f g :=
        mul_le_mul hexp (abs_sub_mul_exp_le_bieleckiDist f g x) (by positivity)
          (Real.exp_nonneg _)

/-- Wrapping a continuous map in `BieleckiMap a b m` is Lipschitz from `C(Set.Icc a b, ℝ)`. -/
theorem lipschitzWith_ofContinuousMap (a b m : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (max (-m * a) (-m * b))))
      (BieleckiMap.ofContinuousMap a b m) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), BieleckiMap.dist_eq,
    bieleckiDist_le_iff (mul_nonneg (Real.exp_nonneg _) dist_nonneg)]
  intro x
  have hexp : Real.exp (-m * (x : ℝ)) ≤ Real.exp (max (-m * a) (-m * b)) :=
    Real.exp_le_exp.mpr (mul_le_max_endpoints (-m) x)
  have hpt : |f x - g x| ≤ dist f g := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
  calc
    |f x - g x| * Real.exp (-m * (x : ℝ))
      ≤ dist f g * Real.exp (max (-m * a) (-m * b)) :=
        mul_le_mul hpt hexp (Real.exp_nonneg _) dist_nonneg
    _ = Real.exp (max (-m * a) (-m * b)) * dist f g := mul_comm _ _

/-- Canonical bi-Lipschitz uniform isomorphism between `BieleckiMap a b m` and
`C(Set.Icc a b, ℝ)`. -/
noncomputable def bieleckiUniformEquiv (a b m : ℝ) :
    BieleckiMap a b m ≃ᵤ C(Set.Icc a b, ℝ) where
  toFun := BieleckiMap.toContinuousMap
  invFun := BieleckiMap.ofContinuousMap a b m
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := (lipschitzWith_toContinuousMap a b m).uniformContinuous
  uniformContinuous_invFun := (lipschitzWith_ofContinuousMap a b m).uniformContinuous

@[simp]
lemma bieleckiUniformEquiv_apply (a b m : ℝ) (f : BieleckiMap a b m) :
    bieleckiUniformEquiv a b m f = f.toContinuousMap := by rfl

@[simp]
lemma bieleckiUniformEquiv_symm_apply (a b m : ℝ) (f : C(Set.Icc a b, ℝ)) :
    (bieleckiUniformEquiv a b m).symm f = BieleckiMap.ofContinuousMap a b m f := by rfl

/-- Completeness of `BieleckiMap a b m` inherited via `bieleckiUniformEquiv` from
`C(Set.Icc a b, ℝ)`. -/
instance instCompleteSpaceBieleckiMap (a b m : ℝ) : CompleteSpace (BieleckiMap a b m) :=
  (bieleckiUniformEquiv a b m).completeSpace_iff.mpr inferInstance

end BieleckiSpace

section VolterraOperator

/-- The subset $\mathbb{R}^\omega_\eta \subseteq \mathbb{R}^\mathbb{N}$ of real sequences
stabilizing from index `η - 1` onward, realized as the range of `etaExtend`. -/
def rOmegaEta (η : ℕ) [NeZero η] : Set (ℕ → ℝ) :=
  Set.range (etaExtend (X := ℝ) (η := η))

lemma rOmegaEta_def (η : ℕ) [NeZero η] :
    rOmegaEta η = Set.range (etaExtend (X := ℝ) (η := η)) := by rfl

@[simp, grind =]
lemma mem_rOmegaEta_iff {η : ℕ} [NeZero η] {w : ℕ → ℝ} :
    w ∈ rOmegaEta η ↔ ∃ u : Fin η → ℝ, etaExtend u = w := by rfl

lemma etaExtend_mem_rOmegaEta {η : ℕ} [NeZero η] (u : Fin η → ℝ) :
    etaExtend u ∈ rOmegaEta η :=
  ⟨u, rfl⟩

/-- `etaExtend` is continuous for the product topologies on `Fin η → X` and `ℕ → X`. -/
theorem continuous_etaExtend {X : Type*} [TopologicalSpace X] (η : ℕ) [NeZero η] :
    Continuous (etaExtend (X := X) (η := η)) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i < η
  · simpa only [etaExtend_of_lt _ hi] using continuous_apply (⟨i, hi⟩ : Fin η)
  · simpa only [etaExtend_of_ge _ (not_lt.mp hi)] using continuous_apply (etaLast η)

/-- Globally clamped Volterra integrand extending `K` to `ℝ × ℝ` along `Set.projIcc a b hab`. -/
noncomputable def volterraIntegrand (η : ℕ) [NeZero η] (a b : ℝ) {m : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : ℕ → BieleckiMap a b m) (x t : ℝ) : ℝ :=
  K (Set.projIcc a b hab x : ℝ)
    (etaExtend (fun i : Fin η ↦ (w i.val).toContinuousMap (Set.projIcc a b hab t)))

lemma volterraIntegrand_def (η : ℕ) [NeZero η] (a b : ℝ) {m : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : ℕ → BieleckiMap a b m) :
    volterraIntegrand η a b hab K w = fun x t ↦
      K (Set.projIcc a b hab x : ℝ)
        (etaExtend (fun i : Fin η ↦ (w i.val).toContinuousMap (Set.projIcc a b hab t))) := by
  rfl

lemma volterraIntegrand_apply (η : ℕ) [NeZero η] (a b : ℝ) {m : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : ℕ → BieleckiMap a b m) (x t : ℝ) :
    volterraIntegrand η a b hab K w x t =
      K (Set.projIcc a b hab x : ℝ)
        (etaExtend (fun i : Fin η ↦ (w i.val).toContinuousMap (Set.projIcc a b hab t))) := by
  rfl

@[simp]
lemma volterraIntegrand_coe (η : ℕ) [NeZero η] (a b : ℝ) {m : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : ℕ → BieleckiMap a b m) (x t : Set.Icc a b) :
    volterraIntegrand η a b hab K w (x : ℝ) (t : ℝ) =
      K (x : ℝ) (etaExtend (fun i : Fin η ↦ (w i.val).toContinuousMap t)) := by
  simp [volterraIntegrand_apply]

/-- For `x ∈ [a, b]` and `t ∈ [a, x]`, `volterraIntegrand` evaluates `K` directly without
clamping distortion. -/
lemma volterraIntegrand_eq_of_mem_Icc (η : ℕ) [NeZero η] {a b m : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : ℕ → BieleckiMap a b m) (x : Set.Icc a b) {t : ℝ}
    (ht : t ∈ Set.Icc a (x : ℝ)) :
    volterraIntegrand η a b hab K w (x : ℝ) t =
      K (x : ℝ) (etaExtend (fun i : Fin η ↦
        (w i.val).toContinuousMap ⟨t, ht.1, ht.2.trans x.2.2⟩)) := by
  have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans x.2.2⟩
  simp [volterraIntegrand_apply, Set.projIcc_of_mem hab ht_ab]

/-- Joint continuity on `ℝ × ℝ` of the clamped Volterra integrand whenever `K` is continuous on
`[a, b] × ℝ^ω_η`. -/
theorem continuous_volterraIntegrand (η : ℕ) [NeZero η] (a b : ℝ) {m : ℝ} (hab : a ≤ b)
    {K : ℝ → (ℕ → ℝ) → ℝ} (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (w : ℕ → BieleckiMap a b m) :
    Continuous (Function.uncurry (volterraIntegrand η a b hab K w)) := by
  let Φ : ℝ × ℝ → ℝ × (ℕ → ℝ) := fun p ↦
    ((Set.projIcc a b hab p.1 : ℝ),
      etaExtend (fun i : Fin η ↦ (w i.val).toContinuousMap (Set.projIcc a b hab p.2)))
  have hΦ_cont : Continuous Φ :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      ((continuous_etaExtend η).comp
        (continuous_pi fun i ↦
          (w i.val).toContinuousMap.continuous.comp
            (continuous_projIcc.comp continuous_snd)))
  have hΦ_mem : ∀ p : ℝ × ℝ, Φ p ∈ Set.Icc a b ×ˢ rOmegaEta η :=
    fun p ↦ ⟨(Set.projIcc a b hab p.1).2, etaExtend_mem_rOmegaEta _⟩
  exact hK.comp_continuous hΦ_cont hΦ_mem

/-- Parametric continuity of the variable-upper-limit integral `x ↦ ∫ t in a..x, g x t` for any
jointly continuous `g : ℝ → ℝ → ℝ`. -/
theorem continuous_intervalIntegral_diag {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (a : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ t in a..x, g x t) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let R : ℝ := max (|a| + 1) (|x| + 2)
  let S : Set ℝ := Set.Icc (-R) R
  have haS : a ∈ S := by
    refine ⟨?_, ?_⟩
    · have : |a| ≤ R := le_trans (by linarith) (le_max_left _ _)
      linarith [neg_abs_le a]
    · exact le_trans (le_abs_self a) (le_trans (by linarith) (le_max_left _ _))
  have hxS : x ∈ S := by
    refine ⟨?_, ?_⟩
    · have : |x| ≤ R := le_trans (by linarith) (le_max_right _ _)
      linarith [neg_abs_le x]
    · exact le_trans (le_abs_self x) (le_trans (by linarith) (le_max_right _ _))
  have hK_cpt : IsCompact (S ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hK_cpt.image hg.norm).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ y ∈ S, ∀ t ∈ S, ‖g y t‖ ≤ M := fun y hy t ht ↦
    le_trans (hM₀ ⟨(y, t), ⟨hy, ht⟩, rfl⟩) (le_max_left _ _)
  have huc := Metric.uniformContinuousOn_iff.mp (hK_cpt.uniformContinuousOn_of_continuous
    hg.continuousOn)
  have hden_pos : 0 < 2 * (|x - a| + 1) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (2 * (|x - a| + 1))) (div_pos hε hden_pos)
  refine ⟨min 1 (min δ₁ (ε / (2 * M))),
    lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hε (by positivity))), fun y hyx ↦ ?_⟩
  have hyx1 : dist y x < 1 := lt_of_lt_of_le hyx (min_le_left _ _)
  have hyxδ₁ : dist y x < δ₁ :=
    lt_of_lt_of_le hyx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hyxM : |y - x| < ε / (2 * M) := by
    simpa only [Real.dist_eq] using
      lt_of_lt_of_le hyx (le_trans (min_le_right _ _) (min_le_right _ _))
  have hyS : y ∈ S := by
    rw [Real.dist_eq] at hyx1
    have hR : |x| + 2 ≤ R := le_max_right _ _
    exact ⟨by linarith [abs_sub_lt_iff.mp hyx1, neg_abs_le x],
      by linarith [abs_sub_lt_iff.mp hyx1, le_abs_self x]⟩
  have hcont_slice : ∀ z : ℝ, Continuous (fun t ↦ g z t) :=
    fun z ↦ hg.comp (continuous_const.prodMk continuous_id)
  have hsplit : (∫ t in a..y, g y t) - (∫ t in a..x, g x t) =
      (∫ t in a..x, (g y t - g x t)) + ∫ t in x..y, g y t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_slice y).intervalIntegrable (μ := volume) a x)
      ((hcont_slice y).intervalIntegrable (μ := volume) x y)
    have hsub := intervalIntegral.integral_sub
      ((hcont_slice y).intervalIntegrable (μ := volume) a x)
      ((hcont_slice x).intervalIntegrable (μ := volume) a x)
    linarith
  have hI1 : ‖∫ t in a..x, (g y t - g x t)‖ < ε / 2 := by
    have hpt : ∀ t ∈ Set.uIoc a x, ‖g y t - g x t‖ ≤ ε / (2 * (|x - a| + 1)) := by
      intro t ht
      have htS : t ∈ S :=
        Set.uIcc_subset_Icc haS hxS (Set.uIoc_subset_uIcc ht)
      have hd : dist (y, t) (x, t) < δ₁ := by
        simpa [Prod.dist_eq] using hyxδ₁
      rw [← dist_eq_norm]
      exact (hδ₁ (y, t) ⟨hyS, htS⟩ (x, t) ⟨hxS, htS⟩ hd).le
    calc
      ‖∫ t in a..x, (g y t - g x t)‖
        ≤ (ε / (2 * (|x - a| + 1))) * |x - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ < (ε / (2 * (|x - a| + 1))) * (|x - a| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε / 2 := by field_simp
  have hI2 : ‖∫ t in x..y, g y t‖ < ε / 2 := by
    have hpt : ∀ t ∈ Set.uIoc x y, ‖g y t‖ ≤ M := fun t ht ↦
      hM_bound y hyS t (Set.uIcc_subset_Icc hxS hyS (Set.uIoc_subset_uIcc ht))
    calc
      ‖∫ t in x..y, g y t‖ ≤ M * |y - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hyxM hM_pos
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, hsplit]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Multi-tuple Volterra integral operator $\mathcal{U}$ on `BieleckiMap a b m` sending `w` to
$x \mapsto \lambda \int_a^x K(x, (w_{i,\widehat{\eta}})(t)) \, dt$. -/
noncomputable def volterraOp (η : ℕ) [NeZero η] (a b m lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (w : ℕ → BieleckiMap a b m) : BieleckiMap a b m :=
  ⟨⟨fun x : Set.Icc a b ↦ lam * ∫ t in a..(x : ℝ), volterraIntegrand η a b hab K w (x : ℝ) t,
    continuous_const.mul
      ((continuous_intervalIntegral_diag (continuous_volterraIntegrand η a b hab hK w) a).comp
        continuous_subtype_val)⟩⟩

lemma volterraOp_def (η : ℕ) [NeZero η] (a b m lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η)) :
    volterraOp η a b m lam hab K hK = fun w ↦
      ⟨⟨fun x : Set.Icc a b ↦
          lam * ∫ t in a..(x : ℝ), volterraIntegrand η a b hab K w (x : ℝ) t,
        continuous_const.mul
          ((continuous_intervalIntegral_diag
            (continuous_volterraIntegrand η a b hab hK w) a).comp
            continuous_subtype_val)⟩⟩ := by
  rfl

@[simp]
lemma volterraOp_apply (η : ℕ) [NeZero η] (a b m lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (w : ℕ → BieleckiMap a b m) (x : Set.Icc a b) :
    volterraOp η a b m lam hab K hK w x =
      lam * ∫ t in a..(x : ℝ), volterraIntegrand η a b hab K w (x : ℝ) t := by
  rfl

@[simp]
lemma toContinuousMap_volterraOp (η : ℕ) [NeZero η] (a b m lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (w : ℕ → BieleckiMap a b m) (x : Set.Icc a b) :
    (volterraOp η a b m lam hab K hK w).toContinuousMap x =
      lam * ∫ t in a..(x : ℝ), volterraIntegrand η a b hab K w (x : ℝ) t := by
  rfl

/-- Solution predicate for the stabilized multi-tuple Volterra integral equation on `[a, b]`:
$w(x) = \lambda \int_a^x K(x, (w(t), \dots, w(t))) \, dt$ for all $x \in [a, b]$. -/
def IsVolterraSolution (η : ℕ) [NeZero η] (a b lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : C(Set.Icc a b, ℝ)) : Prop :=
  ∀ x : Set.Icc a b,
    w x = lam * ∫ t in a..(x : ℝ),
      K (x : ℝ) (etaExtend (η := η) (fun _ : Fin η ↦ w (Set.projIcc a b hab t)))

lemma isVolterraSolution_def (η : ℕ) [NeZero η] (a b lam : ℝ) (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : C(Set.Icc a b, ℝ)) :
    IsVolterraSolution η a b lam hab K w =
      (∀ x : Set.Icc a b,
        w x = lam * ∫ t in a..(x : ℝ),
          K (x : ℝ) (etaExtend (η := η) (fun _ : Fin η ↦ w (Set.projIcc a b hab t)))) := by
  rfl

@[simp, grind =]
lemma isVolterraSolution_iff {η : ℕ} [NeZero η] {a b lam : ℝ} {hab : a ≤ b}
    {K : ℝ → (ℕ → ℝ) → ℝ} {w : C(Set.Icc a b, ℝ)} :
    IsVolterraSolution η a b lam hab K w ↔
      ∀ x : Set.Icc a b,
        w x = lam * ∫ t in a..(x : ℝ),
          K (x : ℝ) (etaExtend (η := η) (fun _ : Fin η ↦ w (Set.projIcc a b hab t))) := by
  rfl

/-- On `[a, x]`, the clamped integrand in `IsVolterraSolution` agrees with direct evaluation of
`w` on `Set.Icc a b`. -/
theorem isVolterraSolution_integrand_eq_on_Icc (η : ℕ) [NeZero η] {a b : ℝ} (hab : a ≤ b)
    (K : ℝ → (ℕ → ℝ) → ℝ) (w : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) {t : ℝ}
    (ht : t ∈ Set.Icc a (x : ℝ)) :
    K (x : ℝ) (etaExtend (η := η) (fun _ : Fin η ↦ w (Set.projIcc a b hab t))) =
      K (x : ℝ) (etaExtend (η := η) (fun _ : Fin η ↦ w ⟨t, ht.1, ht.2.trans x.2.2⟩)) := by
  rw [Set.projIcc_of_mem hab ⟨ht.1, ht.2.trans x.2.2⟩]

/-- Constant-tuple fixed points of `volterraOp` on `BieleckiMap a b m` correspond bijectively to
solutions of the Volterra integral equation on `C(Set.Icc a b, ℝ)`. -/
theorem isInfFixedPoint_volterraOp_iff_isVolterraSolution (η : ℕ) [NeZero η]
    (a b m lam : ℝ) (hab : a ≤ b) (K : ℝ → (ℕ → ℝ) → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (w : C(Set.Icc a b, ℝ)) :
    IsInfFixedPoint (volterraOp η a b m lam hab K hK) ⟨w⟩ ↔
      IsVolterraSolution η a b lam hab K w := by
  rw [isInfFixedPoint_iff, BieleckiMap.ext_iff, ContinuousMap.ext_iff, isVolterraSolution_iff]
  refine forall_congr' fun x ↦ ?_
  rw [eq_comm]
  simp [volterraIntegrand_apply]

end VolterraOperator

section AuxFunctionalsAndCounterexamples

/-- Literal mixed-point Volterra auxiliary functional combining `w (η - 1)` and `v (η - 1)` at
`t` with operator values `U w` and `U v` at `x`. -/
noncomputable def volterraLMixed (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (x t : Set.Icc a b) : ℝ :=
  α * (|w (η - 1) t - U w x| + |v (η - 1) t - U v x|) +
    (1 - α) * (|w (η - 1) t - U v x| + |v (η - 1) t - U w x|)

lemma volterraLMixed_def (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m) :
    volterraLMixed η α U = fun w v x t ↦
      α * (|w (η - 1) t - U w x| + |v (η - 1) t - U v x|) +
        (1 - α) * (|w (η - 1) t - U v x| + |v (η - 1) t - U w x|) := by
  rfl

@[simp]
lemma volterraLMixed_apply (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (x t : Set.Icc a b) :
    volterraLMixed η α U w v x t =
      α * (|w (η - 1) t - U w x| + |v (η - 1) t - U v x|) +
        (1 - α) * (|w (η - 1) t - U v x| + |v (η - 1) t - U w x|) := by
  rfl

/-- Same-point diagonal Volterra auxiliary functional evaluating both `w (η - 1), v (η - 1)` and
`U w, U v` at `t`. -/
noncomputable def volterraLDiag (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (t : Set.Icc a b) : ℝ :=
  α * (|w (η - 1) t - U w t| + |v (η - 1) t - U v t|) +
    (1 - α) * (|w (η - 1) t - U v t| + |v (η - 1) t - U w t|)

lemma volterraLDiag_def (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m) :
    volterraLDiag η α U = fun w v t ↦
      α * (|w (η - 1) t - U w t| + |v (η - 1) t - U v t|) +
        (1 - α) * (|w (η - 1) t - U v t| + |v (η - 1) t - U w t|) := by
  rfl

@[simp]
lemma volterraLDiag_apply (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (t : Set.Icc a b) :
    volterraLDiag η α U w v t =
      α * (|w (η - 1) t - U w t| + |v (η - 1) t - U v t|) +
        (1 - α) * (|w (η - 1) t - U v t| + |v (η - 1) t - U w t|) := by
  rfl

lemma volterraLDiag_eq_volterraLMixed (η : ℕ) {a b m : ℝ} (α : ℝ)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (t : Set.Icc a b) :
    volterraLDiag η α U w v t = volterraLMixed η α U w v t t := by
  rfl

lemma volterraLDiag_nonneg (η : ℕ) {a b m α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (w v : ℕ → BieleckiMap a b m) (t : Set.Icc a b) :
    0 ≤ volterraLDiag η α U w v t := by
  rw [volterraLDiag_apply]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  positivity

private lemma abs_sub_le_half_sum (p q P Q : ℝ) :
    |p - q| ≤ (1 / 2) * (|p - P| + |q - Q|) + (1 - 1 / 2) * (|p - Q| + |q - P|) := by
  have h1 : |p - q| ≤ |p - P| + |P - q| := abs_sub_le p P q
  have h2 : |p - q| ≤ |p - Q| + |Q - q| := abs_sub_le p Q q
  rw [abs_sub_comm P q] at h1
  rw [abs_sub_comm Q q] at h2
  linarith

/-- Counterexample on `[0, 1]` showing that the mixed-point functional `volterraLMixed` is not
dominated by `genMInf` weighted by `exp (-m * (x - t))`: for the constant kernel `K = 1` and its
exact fixed point `w(s) = s`, `genMInf` vanishes whereas `volterraLMixed` at `(x, t) = (1, 0)`
equals `2`. -/
theorem not_volterraLMixed_exp_bound :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    let hK1 : ContinuousOn (Function.uncurry (fun (_ : ℝ) (_ : ℕ → ℝ) ↦ (1 : ℝ)))
      (Set.Icc 0 1 ×ˢ rOmegaEta 1) := continuousOn_const
    let U := volterraOp 1 0 1 1 1 hab (fun _ _ ↦ 1) hK1
    let w₀ : BieleckiMap 0 1 1 := ⟨⟨fun s : Set.Icc (0 : ℝ) 1 ↦ (s : ℝ), continuous_subtype_val⟩⟩
    let u : Fin 1 → BieleckiMap 0 1 1 := fun _ ↦ w₀
    let x : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let t : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    genMInf 1 1 U (etaExtend u) (etaExtend u) = 0 ∧
      ¬ (volterraLMixed 1 1 U (etaExtend u) (etaExtend u) x t * Real.exp (-1 * (x : ℝ)) ≤
          genMInf 1 1 U (etaExtend u) (etaExtend u) * Real.exp (-1 * ((x : ℝ) - (t : ℝ)))) := by
  intro hab hK1 U w₀ u x t
  have hUw : U (etaExtend u) = w₀ := by
    ext s
    dsimp [U]
    rw [toContinuousMap_volterraOp]
    simp [w₀, volterraIntegrand_apply]
  have hM : genMInf 1 1 U (etaExtend u) (etaExtend u) = 0 := by
    rw [genMInf_apply, kannanInf_apply, fisherInf_apply, hUw]
    simp [u]
  refine ⟨hM, ?_⟩
  rw [hM, zero_mul, not_le]
  have hL : volterraLMixed 1 1 U (etaExtend u) (etaExtend u) x t = 2 := by
    rw [volterraLMixed_apply, hUw]
    simp only [Nat.sub_self, etaExtend_of_lt _ Nat.zero_lt_one, u, w₀, x, t,
      BieleckiMap.mk_apply, ContinuousMap.coe_mk]
    norm_num
  rw [hL]
  have hexp : 0 < Real.exp (-1 * (x : ℝ)) := Real.exp_pos _
  linarith

/-- The rescaled zero-clamped exponential map `s ↦ (1 / 2) * expGeraghty s` belongs to
$\mathbb{G}_{1/2}$. -/
theorem isGeraghtyGen_half_expGeraghty :
    IsGeraghtyGen (1 / 2) (fun s ↦ (1 / 2) * expGeraghty s) := by
  rw [isGeraghtyGen_iff_isGeraghtyFunction_div (by norm_num) (by norm_num)]
  have heq : (fun t : ℝ ↦ (1 / 2) * expGeraghty t / (1 / 2)) = expGeraghty := by
    ext t
    ring
  rw [heq]
  exact isGeraghtyFunction_expGeraghty

/-- Counterexample on `[0, 1]` showing that membership `f ∈ 𝔾_{1/2}` without product monotonicity
`MonotoneOn (fun s ↦ f s * s) (Set.Ici 0)` fails both `f s_t ≤ f M` and `f s_t * s_t ≤ f M * M`
for `s_t = volterraLDiag ... t * exp (-m * t)` and `M = genMInf ...`, even when
`|lam| * (1 - exp (-m * (b - a))) ≤ m` and `K = 0`. -/
theorem not_decreasing_geraghty_volterra_step :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    let f : ℝ → ℝ := fun s ↦ (1 / 2) * expGeraghty s
    let hK0 : ContinuousOn (Function.uncurry (fun (_ : ℝ) (_ : ℕ → ℝ) ↦ (0 : ℝ)))
      (Set.Icc 0 1 ×ˢ rOmegaEta 1) := continuousOn_const
    let U := volterraOp 1 0 1 1 1 hab (fun _ _ ↦ 0) hK0
    let w₀ : BieleckiMap 0 1 1 :=
      ⟨⟨fun s : Set.Icc (0 : ℝ) 1 ↦ 4 * (s : ℝ) * Real.exp (s : ℝ),
        (continuous_const.mul continuous_subtype_val).mul
          (Real.continuous_exp.comp continuous_subtype_val)⟩⟩
    let u : Fin 1 → BieleckiMap 0 1 1 := fun _ ↦ w₀
    let v : Fin 1 → BieleckiMap 0 1 1 := fun _ ↦ 0
    let t : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
    let s₁ : ℝ := volterraLDiag 1 1 U (etaExtend u) (etaExtend v) t * Real.exp (-1 * (t : ℝ))
    let s₂ : ℝ := genMInf 1 1 U (etaExtend u) (etaExtend v)
    IsGeraghtyGen (1 / 2) f ∧
      |(1 : ℝ)| * (1 - Real.exp (-1 * (1 - 0))) ≤ 1 ∧
      ¬ (f s₁ ≤ f s₂) ∧
      ¬ (f s₁ * s₁ ≤ f s₂ * s₂) := by
  intro hab f hK0 U w₀ u v t s₁ s₂
  have hUu : U (etaExtend u) = 0 := by
    ext s; dsimp [U]; rw [toContinuousMap_volterraOp]; simp [volterraIntegrand_apply]
  have hUv : U (etaExtend v) = 0 := by
    ext s; dsimp [U]; rw [toContinuousMap_volterraOp]; simp [volterraIntegrand_apply]
  have hs₁_val : s₁ = 1 := by
    dsimp [s₁]; rw [volterraLDiag_apply, hUu, hUv]
    simp only [Nat.sub_self, etaExtend_of_lt _ Nat.zero_lt_one, u, v, w₀, t,
      BieleckiMap.mk_apply, ContinuousMap.coe_mk, BieleckiMap.zero_apply, sub_zero,
      abs_zero, add_zero, sub_self, zero_mul, one_mul]
    rw [abs_of_nonneg (by positivity)]
    calc
      4 * (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) * Real.exp (-1 * (1 / 4 : ℝ))
        = Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by ring_nf
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hs₂_val : s₂ = 4 := by
    have hd : s₂ = bieleckiDist 0 1 1 0 w₀ := by
      dsimp [s₂]; rw [genMInf_apply, kannanInf_apply, fisherInf_apply, hUu, hUv]
      simp [u, v, BieleckiMap.dist_eq]
    rw [hd]; apply le_antisymm
    · rw [bieleckiDist_le_iff (by norm_num)]; intro s
      simp only [BieleckiMap.toContinuousMap_zero, ContinuousMap.zero_apply, w₀,
        ContinuousMap.coe_mk, zero_sub, abs_neg]
      have hs_nn : 0 ≤ 4 * (s : ℝ) * Real.exp (s : ℝ) := by have := s.2.1; positivity
      rw [abs_of_nonneg hs_nn]
      have hexp_cancel : Real.exp (s : ℝ) * Real.exp (-1 * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc
        4 * (s : ℝ) * Real.exp (s : ℝ) * Real.exp (-1 * (s : ℝ))
          = 4 * (s : ℝ) * (Real.exp (s : ℝ) * Real.exp (-1 * (s : ℝ))) := by ring
        _ = 4 * (s : ℝ) := by rw [hexp_cancel, mul_one]
        _ ≤ 4 := by linarith [s.2.2]
    · have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      have hpt := abs_sub_mul_exp_le_bieleckiDist (0 : BieleckiMap 0 1 1) w₀ ⟨1, hx1⟩
      have hval : |(0 : BieleckiMap 0 1 1).toContinuousMap ⟨1, hx1⟩ -
          w₀.toContinuousMap ⟨1, hx1⟩| * Real.exp (-1 * (1 : ℝ)) = 4 := by
        simp only [BieleckiMap.toContinuousMap_zero, ContinuousMap.zero_apply, w₀,
          ContinuousMap.coe_mk, zero_sub, abs_neg, mul_one]
        rw [abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]; norm_num
      exact hval ▸ hpt
  refine ⟨isGeraghtyGen_half_expGeraghty, ?_, ?_, ?_⟩
  · have := Real.exp_nonneg (-1 * (1 - 0 : ℝ)); rw [abs_one, one_mul]; linarith
  · rw [hs₁_val, hs₂_val, not_le]; dsimp [f]
    rw [expGeraghty_of_pos (by norm_num), expGeraghty_of_pos (by norm_num)]
    have hexp_lt : Real.exp (-4 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · rw [hs₁_val, hs₂_val, not_le]; dsimp [f]
    rw [expGeraghty_of_pos (by norm_num), expGeraghty_of_pos (by norm_num)]
    have h32 : (5 / 2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
    have hsq : (25 / 4 : ℝ) ≤ Real.exp 3 := by
      calc
        (25 / 4 : ℝ) = (5 / 2 : ℝ) * (5 / 2 : ℝ) := by norm_num
        _ ≤ Real.exp (3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) := by nlinarith
        _ = Real.exp 3 := by rw [← Real.exp_add]; ring_nf
    have hprod : 2 * Real.exp (-4 : ℝ) * Real.exp 4 = 2 := by
      rw [mul_assoc, ← Real.exp_add]; norm_num
    have hprod2 : (1 / 2 : ℝ) * Real.exp (-1 : ℝ) * 1 * Real.exp 4 =
        (1 / 2 : ℝ) * Real.exp 3 := by
      rw [mul_one, mul_assoc, ← Real.exp_add]; ring_nf
    exact lt_of_mul_lt_mul_right (by linarith) (Real.exp_nonneg 4)

/-- Counterexample on `[0, 1]` showing that without the parameter compatibility bound
`|lam| * (1 - exp (-m * (b - a))) ≤ m`, a continuous linear kernel `K(x, u) = (1 / 4) * u 0` can
satisfy both the literal `volterraLMixed` and repaired `volterraLDiag` kernel inequalities for
`α = 1 / 2` and `f = 1 / 4 ∈ 𝔾_{1/2}` while `volterraOp` for `m = 1, lam = 10` fails to be an
`H^{1/2}_1`-contraction for every `β ∈ 𝔾_{1/2}`. -/
theorem not_isGenHContraction_volterraOp_large_lam :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    let K : ℝ → (ℕ → ℝ) → ℝ := fun _ u ↦ (1 / 4) * u 0
    let hK : ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ rOmegaEta 1) :=
      (continuous_const.mul ((continuous_apply 0).comp continuous_snd)).continuousOn
    let U := volterraOp 1 0 1 1 10 hab K hK
    let f : ℝ → ℝ := fun _ ↦ 1 / 4
    IsGeraghtyGen (1 / 2) f ∧
      MonotoneOn f (Set.Ici 0) ∧
      (∀ (u v : Fin 1 → BieleckiMap 0 1 1) (x t : Set.Icc (0 : ℝ) 1),
        |K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (u i).toContinuousMap t)) -
            K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (v i).toContinuousMap t))| ≤
          f (volterraLMixed 1 (1 / 2) U (etaExtend u) (etaExtend v) x t *
              Real.exp (-1 * (t : ℝ))) *
            volterraLMixed 1 (1 / 2) U (etaExtend u) (etaExtend v) x t) ∧
      (∀ (u v : Fin 1 → BieleckiMap 0 1 1) (x t : Set.Icc (0 : ℝ) 1),
        |K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (u i).toContinuousMap t)) -
            K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (v i).toContinuousMap t))| ≤
          f (volterraLDiag 1 (1 / 2) U (etaExtend u) (etaExtend v) t *
              Real.exp (-1 * (t : ℝ))) *
            volterraLDiag 1 (1 / 2) U (etaExtend u) (etaExtend v) t) ∧
      ∀ β : ℝ → ℝ, IsGeraghtyGen (1 / 2) β → ¬ IsGenHContraction 1 (1 / 2) β U := by
  intro hab K hK U f
  refine ⟨isGeraghtyGen_const (by norm_num) (by norm_num) (by norm_num), monotoneOn_const,
    ?_, ?_, ?_⟩
  · intro u v x t
    have hle := abs_sub_le_half_sum (u 0 t) (v 0 t) (U (etaExtend u) x) (U (etaExtend v) x)
    have hKdiff :
        |K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (u i).toContinuousMap t)) -
            K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (v i).toContinuousMap t))| =
          (1 / 4) * |u 0 t - v 0 t| := by
      simp [K, ← mul_sub, abs_mul, BieleckiMap.toContinuousMap_apply]
    rw [hKdiff, volterraLMixed_apply]; simp only [Nat.sub_self, etaExtend_of_lt _ Nat.zero_lt_one]
    change (1 / 4) * |u 0 t - v 0 t| ≤
      (1 / 4) * ((1 / 2) * (|u 0 t - U (etaExtend u) x| + |v 0 t - U (etaExtend v) x|) +
        (1 - 1 / 2) * (|u 0 t - U (etaExtend v) x| + |v 0 t - U (etaExtend u) x|))
    linarith
  · intro u v x t
    have hle := abs_sub_le_half_sum (u 0 t) (v 0 t) (U (etaExtend u) t) (U (etaExtend v) t)
    have hKdiff :
        |K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (u i).toContinuousMap t)) -
            K (x : ℝ) (etaExtend (fun i : Fin 1 ↦ (v i).toContinuousMap t))| =
          (1 / 4) * |u 0 t - v 0 t| := by
      simp [K, ← mul_sub, abs_mul, BieleckiMap.toContinuousMap_apply]
    rw [hKdiff, volterraLDiag_apply]; simp only [Nat.sub_self, etaExtend_of_lt _ Nat.zero_lt_one]
    change (1 / 4) * |u 0 t - v 0 t| ≤
      (1 / 4) * ((1 / 2) * (|u 0 t - U (etaExtend u) t| + |v 0 t - U (etaExtend v) t|) +
        (1 - 1 / 2) * (|u 0 t - U (etaExtend v) t| + |v 0 t - U (etaExtend u) t|))
    linarith
  · intro β hβ hcontr
    let u : Fin 1 → BieleckiMap 0 1 1 := fun _ ↦ 1
    let v : Fin 1 → BieleckiMap 0 1 1 := fun _ ↦ 0
    have hUu_val : ∀ s : Set.Icc (0 : ℝ) 1, U (etaExtend u) s = (5 / 2) * (s : ℝ) := by
      intro s; dsimp [U]; rw [volterraOp_apply]
      simp only [volterraIntegrand_apply, K, u, etaExtend_const, BieleckiMap.toContinuousMap_one,
        ContinuousMap.one_apply, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hUv : U (etaExtend v) = 0 := by ext s; simp [U, K, v, volterraIntegrand_apply]
    have hdist_UV : (5 / 2) * Real.exp (-1) ≤ dist (U (etaExtend u)) (U (etaExtend v)) := by
      have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      have hpt := abs_sub_mul_exp_le_bieleckiDist (U (etaExtend u)) (U (etaExtend v)) ⟨1, hx1⟩
      rw [BieleckiMap.dist_eq]
      have hval :
          |(U (etaExtend u)).toContinuousMap ⟨1, hx1⟩ -
              (U (etaExtend v)).toContinuousMap ⟨1, hx1⟩| *
            Real.exp (-1 * (⟨1, hx1⟩ : Set.Icc (0 : ℝ) 1)) = (5 / 2) * Real.exp (-1) := by
        rw [BieleckiMap.toContinuousMap_apply, BieleckiMap.toContinuousMap_apply,
          hUu_val ⟨1, hx1⟩, hUv, BieleckiMap.zero_apply]; norm_num
      rwa [hval] at hpt
    have hd1 : dist (U (etaExtend u)) (etaExtend u 0) ≤ 1 := by
      rw [BieleckiMap.dist_eq, bieleckiDist_le_iff zero_le_one]; intro s
      rw [etaExtend_of_lt _ Nat.zero_lt_one, BieleckiMap.toContinuousMap_apply,
        BieleckiMap.toContinuousMap_apply, hUu_val s]
      simp only [u, BieleckiMap.one_apply]
      have habs : |(5 / 2) * (s : ℝ) - 1| ≤ (s : ℝ) + 1 :=
        abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      have hexp : |(5 / 2) * (s : ℝ) - 1| ≤ Real.exp (s : ℝ) :=
        le_trans habs (Real.add_one_le_exp (s : ℝ))
      calc
        |(5 / 2) * (s : ℝ) - 1| * Real.exp (-1 * (s : ℝ))
          ≤ Real.exp (s : ℝ) * Real.exp (-1 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hd2 : dist (U (etaExtend v)) (etaExtend v 0) = 0 := by
      rw [hUv, etaExtend_of_lt _ Nat.zero_lt_one]; simp [v]
    have hd3 : dist (U (etaExtend u)) (etaExtend v 0) ≤ (5 / 2) * Real.exp (-1) := by
      rw [BieleckiMap.dist_eq, bieleckiDist_le_iff (by positivity)]; intro s
      rw [etaExtend_of_lt _ Nat.zero_lt_one, BieleckiMap.toContinuousMap_apply,
        BieleckiMap.toContinuousMap_apply, hUu_val s]
      simp only [v, BieleckiMap.zero_apply, sub_zero]
      rw [abs_of_nonneg (by linarith [s.2.1])]
      have hs_exp : (s : ℝ) ≤ Real.exp ((s : ℝ) - 1) := by
        linarith [Real.add_one_le_exp ((s : ℝ) - 1)]
      have hprod : (s : ℝ) * Real.exp (-1 * (s : ℝ)) ≤ Real.exp (-1) := by
        calc
          (s : ℝ) * Real.exp (-1 * (s : ℝ))
            ≤ Real.exp ((s : ℝ) - 1) * Real.exp (-1 * (s : ℝ)) :=
              mul_le_mul_of_nonneg_right hs_exp (Real.exp_nonneg _)
          _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      linarith
    have hd4 : dist (U (etaExtend v)) (etaExtend u 0) ≤ 1 := by
      rw [hUv, etaExtend_of_lt _ Nat.zero_lt_one, BieleckiMap.dist_eq,
        bieleckiDist_le_iff zero_le_one]; intro s
      simp only [u, BieleckiMap.toContinuousMap_zero, ContinuousMap.zero_apply,
        BieleckiMap.toContinuousMap_one, ContinuousMap.one_apply, zero_sub, abs_neg, abs_one,
        one_mul]
      exact Real.exp_le_one_iff.mpr (by linarith [s.2.1])
    let M : ℝ := genMInf 1 (1 / 2) U (etaExtend u) (etaExtend v)
    have hM_nn : 0 ≤ M := by
      dsimp [M]; rw [genMInf_apply]
      linarith [kannanInf_nonneg 1 U (etaExtend u) (etaExtend v),
        fisherInf_nonneg 1 U (etaExtend u) (etaExtend v)]
    have hM_le : M ≤ 1 + (5 / 4) * Real.exp (-1) := by
      dsimp [M]; rw [genMInf_apply, kannanInf_apply, fisherInf_apply]; simp only [Nat.sub_self]
      linarith
    have hstep : dist (U (etaExtend u)) (U (etaExtend v)) ≤ β M * M :=
      (isGenHContraction_iff.mp hcontr).2.2.2 u v
    have hβM : β M * M ≤ (1 / 2) * M :=
      mul_le_mul_of_nonneg_right (hβ.lt_bound hM_nn).le hM_nn
    have hineq : (15 / 8) * Real.exp (-1) ≤ 1 / 2 := by linarith
    have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hineq (by positivity : 0 ≤ 8 * Real.exp 1)
    have h15 : (15 : ℝ) ≤ 4 * Real.exp 1 := by
      calc
        (15 : ℝ) = ((15 / 8) * Real.exp (-1)) * (8 * Real.exp 1) := by
          linear_combination -15 * hexp_inv
        _ ≤ (1 / 2) * (8 * Real.exp 1) := hmul
        _ = 4 * Real.exp 1 := by ring
    linarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)]

end AuxFunctionalsAndCounterexamples

section RepairedContractionTheorem

/-- Pointwise weighted bound dominating the same-point diagonal functional `volterraLDiag` by
`genMInf` on `BieleckiMap a b m`. -/
theorem volterraLDiag_mul_exp_le_genMInf (η : ℕ) [NeZero η] {a b m α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : (ℕ → BieleckiMap a b m) → BieleckiMap a b m)
    (u v : Fin η → BieleckiMap a b m) (t : Set.Icc a b) :
    volterraLDiag η α U (etaExtend u) (etaExtend v) t * Real.exp (-m * (t : ℝ)) ≤
      genMInf η α U (etaExtend u) (etaExtend v) := by
  rw [volterraLDiag_apply, genMInf_apply, kannanInf_apply, fisherInf_apply]
  have h1 : |(etaExtend u (η - 1)) t - U (etaExtend u) t| * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend u)) (etaExtend u (η - 1)) := by
    rw [abs_sub_comm, BieleckiMap.dist_eq]
    exact abs_sub_mul_exp_le_bieleckiDist (U (etaExtend u)) (etaExtend u (η - 1)) t
  have h2 : |(etaExtend v (η - 1)) t - U (etaExtend v) t| * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend v)) (etaExtend v (η - 1)) := by
    rw [abs_sub_comm, BieleckiMap.dist_eq]
    exact abs_sub_mul_exp_le_bieleckiDist (U (etaExtend v)) (etaExtend v (η - 1)) t
  have h3 : |(etaExtend u (η - 1)) t - U (etaExtend v) t| * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend v)) (etaExtend u (η - 1)) := by
    rw [abs_sub_comm, BieleckiMap.dist_eq]
    exact abs_sub_mul_exp_le_bieleckiDist (U (etaExtend v)) (etaExtend u (η - 1)) t
  have h4 : |(etaExtend v (η - 1)) t - U (etaExtend u) t| * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend u)) (etaExtend v (η - 1)) := by
    rw [abs_sub_comm, BieleckiMap.dist_eq]
    exact abs_sub_mul_exp_le_bieleckiDist (U (etaExtend u)) (etaExtend v (η - 1)) t
  have hK : (|(etaExtend u (η - 1)) t - U (etaExtend u) t| +
        |(etaExtend v (η - 1)) t - U (etaExtend v) t|) * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend u)) (etaExtend u (η - 1)) +
        dist (U (etaExtend v)) (etaExtend v (η - 1)) := by linarith
  have hF : (|(etaExtend u (η - 1)) t - U (etaExtend v) t| +
        |(etaExtend v (η - 1)) t - U (etaExtend u) t|) * Real.exp (-m * (t : ℝ)) ≤
      dist (U (etaExtend u)) (etaExtend v (η - 1)) +
        dist (U (etaExtend v)) (etaExtend u (η - 1)) := by linarith
  calc
    (α * (|(etaExtend u (η - 1)) t - U (etaExtend u) t| +
          |(etaExtend v (η - 1)) t - U (etaExtend v) t|) +
        (1 - α) * (|(etaExtend u (η - 1)) t - U (etaExtend v) t| +
          |(etaExtend v (η - 1)) t - U (etaExtend u) t|)) * Real.exp (-m * (t : ℝ))
      = α * ((|(etaExtend u (η - 1)) t - U (etaExtend u) t| +
            |(etaExtend v (η - 1)) t - U (etaExtend v) t|) * Real.exp (-m * (t : ℝ))) +
          (1 - α) * ((|(etaExtend u (η - 1)) t - U (etaExtend v) t| +
            |(etaExtend v (η - 1)) t - U (etaExtend u) t|) * Real.exp (-m * (t : ℝ))) := by ring
    _ ≤ α * (dist (U (etaExtend u)) (etaExtend u (η - 1)) +
            dist (U (etaExtend v)) (etaExtend v (η - 1))) +
          (1 - α) * (dist (U (etaExtend u)) (etaExtend v (η - 1)) +
            dist (U (etaExtend v)) (etaExtend u (η - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hK hα0)
          (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hα1))

/-- Bielecki exponential convolution bound: for `m > 0` and `x ∈ [a, b]`,
$\int_a^x e^{-m (x - t)} \, dt \le (1 - e^{-m (b - a)}) / m$. -/
theorem integral_exp_decay_le {a b m : ℝ} (hm : 0 < m) (x : Set.Icc a b) :
    (∫ t in a..(x : ℝ), Real.exp (-m * ((x : ℝ) - t))) ≤
      (1 - Real.exp (-m * (b - a))) / m := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-m * ((x : ℝ) - t)) / m
  have hderiv : ∀ t ∈ Set.uIcc a (x : ℝ),
      HasDerivAt F (Real.exp (-m * ((x : ℝ) - t))) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ (x : ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const t (x : ℝ)).sub (hasDerivAt_id t)
    have hd3 : HasDerivAt F (Real.exp (-m * ((x : ℝ) - t)) * (-m * (0 - 1)) / m) t :=
      (hd1.const_mul (-m)).exp.div_const m
    have hsimp : Real.exp (-m * ((x : ℝ) - t)) * (-m * (0 - 1)) / m =
        Real.exp (-m * ((x : ℝ) - t)) := by field_simp [hm.ne']; ring
    rwa [hsimp] at hd3
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-m * ((x : ℝ) - t))) volume a (x : ℝ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable a (x : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, ← sub_div]
  have hexp_le : Real.exp (-m * (b - a)) ≤ Real.exp (-m * ((x : ℝ) - a)) :=
    Real.exp_le_exp.mpr (by nlinarith [x.2.2])
  exact div_le_div_of_nonneg_right (by linarith) hm.le

/-- Any nonnegative function `f` that is nondecreasing on `[0, ∞)` also has a nondecreasing
product `s ↦ f s * s` on `[0, ∞)`. -/
lemma monotoneOn_mul_id_of_monotoneOn {f : ℝ → ℝ} (hf0 : ∀ s ≥ 0, 0 ≤ f s)
    (hmono : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (fun s ↦ f s * s) (Set.Ici 0) :=
  fun _ hs₁ _ hs₂ hle ↦ mul_le_mul (hmono hs₁ hs₂ hle) hle hs₁ (hf0 _ hs₂)

/-- **Repaired Multi-Tuple Volterra Contraction Theorem**: if `K` is continuous on
`[a, b] × ℝ^ω_η`, `f ∈ 𝔾_{1/2}` has `s ↦ f s * s` nondecreasing on `[0, ∞)`,
`|lam| * (1 - e^{-m(b-a)}) ≤ m` with `m > 0`, and `K` satisfies the pointwise
Geraghty–Kannan–Fisher bound with respect to `volterraLDiag`, then `volterraOp` is a generalized
$H^\alpha_\eta$-contraction on `BieleckiMap a b m`. -/
theorem volterraOp_isGenHContraction (η : ℕ) [NeZero η] {a b m lam α : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hlam : |lam| * (1 - Real.exp (-m * (b - a))) ≤ m)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : ℝ → ℝ} (hf : IsGeraghtyGen (1 / 2) f)
    (hmono : MonotoneOn (fun s ↦ f s * s) (Set.Ici 0)) {K : ℝ → (ℕ → ℝ) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (hcontr : ∀ (u v : Fin η → BieleckiMap a b m) (x t : Set.Icc a b),
      |K (x : ℝ) (etaExtend (fun i : Fin η ↦ (u i).toContinuousMap t)) -
          K (x : ℝ) (etaExtend (fun i : Fin η ↦ (v i).toContinuousMap t))| ≤
        f (volterraLDiag η α (volterraOp η a b m lam hab K hK) (etaExtend u) (etaExtend v) t *
            Real.exp (-m * (t : ℝ))) *
          volterraLDiag η α (volterraOp η a b m lam hab K hK) (etaExtend u) (etaExtend v) t) :
    IsGenHContraction η α f (volterraOp η a b m lam hab K hK) := by
  let U := volterraOp η a b m lam hab K hK
  rw [isGenHContraction_iff]
  refine ⟨hα0, hα1, hf, fun u v ↦ ?_⟩
  let M : ℝ := genMInf η α U (etaExtend u) (etaExtend v)
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    rw [genMInf_apply]
    have hk := kannanInf_nonneg η U (etaExtend u) (etaExtend v)
    have hfi := fisherInf_nonneg η U (etaExtend u) (etaExtend v)
    have hα1' : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    positivity
  have hfM_nn : 0 ≤ f M := hf.nonneg hM_nn
  have hprod_nn : 0 ≤ f M * M := mul_nonneg hfM_nn hM_nn
  rw [BieleckiMap.dist_eq, bieleckiDist_le_iff hprod_nn]
  intro x
  let g₁ : ℝ → ℝ := volterraIntegrand η a b hab K (etaExtend u) (x : ℝ)
  let g₂ : ℝ → ℝ := volterraIntegrand η a b hab K (etaExtend v) (x : ℝ)
  have hg₁_cont : Continuous g₁ :=
    (continuous_volterraIntegrand η a b hab hK (etaExtend u)).comp
      (continuous_const.prodMk continuous_id)
  have hg₂_cont : Continuous g₂ :=
    (continuous_volterraIntegrand η a b hab hK (etaExtend v)).comp
      (continuous_const.prodMk continuous_id)
  have hdiff : (U (etaExtend u)).toContinuousMap x - (U (etaExtend v)).toContinuousMap x =
      lam * ∫ t in a..(x : ℝ), (g₁ t - g₂ t) := by
    rw [BieleckiMap.toContinuousMap_apply, BieleckiMap.toContinuousMap_apply,
      volterraOp_apply, volterraOp_apply, ← mul_sub,
      ← intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable a (x : ℝ))
        (hg₂_cont.intervalIntegrable a (x : ℝ))]
  have hpt : ∀ t ∈ Set.Icc a (x : ℝ),
      ‖g₁ t - g₂ t‖ * Real.exp (-m * (x : ℝ)) ≤
        (f M * M) * Real.exp (-m * ((x : ℝ) - t)) := by
    intro t ht
    let t' : Set.Icc a b := ⟨t, ht.1, ht.2.trans x.2.2⟩
    have hg₁_eq : g₁ t = K (x : ℝ) (etaExtend (fun i : Fin η ↦ (u i).toContinuousMap t')) := by
      dsimp [g₁]
      rw [volterraIntegrand_eq_of_mem_Icc η hab K (etaExtend u) x ht]
      congr 2; ext i; rw [etaExtend_coe_fin]
    have hg₂_eq : g₂ t = K (x : ℝ) (etaExtend (fun i : Fin η ↦ (v i).toContinuousMap t')) := by
      dsimp [g₂]
      rw [volterraIntegrand_eq_of_mem_Icc η hab K (etaExtend v) x ht]
      congr 2; ext i; rw [etaExtend_coe_fin]
    let L : ℝ := volterraLDiag η α U (etaExtend u) (etaExtend v) t'
    have hL_nn : 0 ≤ L := volterraLDiag_nonneg η hα0 hα1 U (etaExtend u) (etaExtend v) t'
    have hL_exp_nn : 0 ≤ L * Real.exp (-m * t) := mul_nonneg hL_nn (Real.exp_nonneg _)
    have hL_le_M : L * Real.exp (-m * t) ≤ M :=
      volterraLDiag_mul_exp_le_genMInf η hα0 hα1 U u v t'
    have hfs_le : f (L * Real.exp (-m * t)) * (L * Real.exp (-m * t)) ≤ f M * M :=
      hmono hL_exp_nn hM_nn hL_le_M
    have hK_le : ‖g₁ t - g₂ t‖ ≤ f (L * Real.exp (-m * t)) * L := by
      rw [Real.norm_eq_abs, hg₁_eq, hg₂_eq]
      exact hcontr u v x t'
    have hprod_le :
        (f (L * Real.exp (-m * t)) * L) * Real.exp (-m * (x : ℝ)) ≤
          (f M * M) * Real.exp (-m * ((x : ℝ) - t)) := by
      have hexp_split : Real.exp (-m * (x : ℝ)) =
          Real.exp (-m * t) * Real.exp (-m * ((x : ℝ) - t)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_split, ← mul_assoc, mul_assoc (f (L * Real.exp (-m * t))) L (Real.exp (-m * t))]
      exact mul_le_mul_of_nonneg_right hfs_le (Real.exp_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _)) hprod_le
  have hint_lhs : IntervalIntegrable
      (fun t ↦ ‖g₁ t - g₂ t‖ * Real.exp (-m * (x : ℝ))) volume a (x : ℝ) :=
    (((hg₁_cont.sub hg₂_cont).norm).mul continuous_const).intervalIntegrable a (x : ℝ)
  have hint_rhs : IntervalIntegrable
      (fun t ↦ (f M * M) * Real.exp (-m * ((x : ℝ) - t))) volume a (x : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable a (x : ℝ)
  have hint_le : (∫ t in a..(x : ℝ), ‖g₁ t - g₂ t‖ * Real.exp (-m * (x : ℝ))) ≤
      (f M * M) * ((1 - Real.exp (-m * (b - a))) / m) := by
    calc
      (∫ t in a..(x : ℝ), ‖g₁ t - g₂ t‖ * Real.exp (-m * (x : ℝ)))
        ≤ ∫ t in a..(x : ℝ), (f M * M) * Real.exp (-m * ((x : ℝ) - t)) :=
          intervalIntegral.integral_mono_on x.2.1 hint_lhs hint_rhs hpt
      _ = (f M * M) * ∫ t in a..(x : ℝ), Real.exp (-m * ((x : ℝ) - t)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (f M * M) * ((1 - Real.exp (-m * (b - a))) / m) :=
          mul_le_mul_of_nonneg_left (integral_exp_decay_le hm x) hprod_nn
  have hnorm_int : ‖∫ t in a..(x : ℝ), (g₁ t - g₂ t)‖ * Real.exp (-m * (x : ℝ)) ≤
      ∫ t in a..(x : ℝ), ‖g₁ t - g₂ t‖ * Real.exp (-m * (x : ℝ)) := by
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (intervalIntegral.norm_integral_le_integral_norm x.2.1) (Real.exp_nonneg _)
  have hfactor : |lam| * ((1 - Real.exp (-m * (b - a))) / m) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hm]
    exact hlam
  rw [hdiff, abs_mul, ← Real.norm_eq_abs (∫ t in a..(x : ℝ), (g₁ t - g₂ t)), mul_assoc]
  calc
    |lam| * (‖∫ t in a..(x : ℝ), (g₁ t - g₂ t)‖ * Real.exp (-m * (x : ℝ)))
      ≤ |lam| * ((f M * M) * ((1 - Real.exp (-m * (b - a))) / m)) :=
        mul_le_mul_of_nonneg_left (le_trans hnorm_int hint_le) (abs_nonneg lam)
    _ = (f M * M) * (|lam| * ((1 - Real.exp (-m * (b - a))) / m)) := by ring
    _ ≤ (f M * M) * 1 := mul_le_mul_of_nonneg_left hfactor hprod_nn
    _ = f M * M := mul_one _

/-- **Existence and Uniqueness for Multi-Tuple Volterra Integral Equations**: if `K` is continuous
on `[a, b] × ℝ^ω_η`, `f ∈ 𝔾_{1/2}` has `s ↦ f s * s` nondecreasing on `[0, ∞)`, `m > 0` satisfies
`|lam| * (1 - e^{-m(b-a)}) ≤ m`, and `K` obeys the pointwise Geraghty–Kannan–Fisher bound with
respect to `volterraLDiag`, then the Volterra integral equation admits a unique continuous
solution `w : C(Set.Icc a b, ℝ)`. -/
theorem volterra_existsUnique_of_monotone_geraghty (η : ℕ) [NeZero η] {a b m lam α : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hlam : |lam| * (1 - Real.exp (-m * (b - a))) ≤ m)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {f : ℝ → ℝ} (hf : IsGeraghtyGen (1 / 2) f)
    (hmono : MonotoneOn (fun s ↦ f s * s) (Set.Ici 0)) {K : ℝ → (ℕ → ℝ) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (hcontr : ∀ (u v : Fin η → BieleckiMap a b m) (x t : Set.Icc a b),
      |K (x : ℝ) (etaExtend (fun i : Fin η ↦ (u i).toContinuousMap t)) -
          K (x : ℝ) (etaExtend (fun i : Fin η ↦ (v i).toContinuousMap t))| ≤
        f (volterraLDiag η α (volterraOp η a b m lam hab K hK) (etaExtend u) (etaExtend v) t *
            Real.exp (-m * (t : ℝ))) *
          volterraLDiag η α (volterraOp η a b m lam hab K hK) (etaExtend u) (etaExtend v) t) :
    ∃! w : C(Set.Icc a b, ℝ), IsVolterraSolution η a b lam hab K w := by
  have hH := volterraOp_isGenHContraction η hab hm hlam hα0 hα1 hf hmono hK hcontr
  obtain ⟨wB, hwB, huniq⟩ := hH.existsUnique_fixedPoint
  refine ⟨wB.toContinuousMap,
    (isInfFixedPoint_volterraOp_iff_isVolterraSolution η a b m lam hab K hK
      wB.toContinuousMap).mp hwB, fun v hv ↦ ?_⟩
  have hvB : IsInfFixedPoint (volterraOp η a b m lam hab K hK) ⟨v⟩ :=
    (isInfFixedPoint_volterraOp_iff_isVolterraSolution η a b m lam hab K hK v).mpr hv
  exact congrArg BieleckiMap.toContinuousMap (huniq ⟨v⟩ hvB)

/-- **Parameter-Free Volterra Existence and Uniqueness for Constant Gauges**: for any `a ≤ b`,
arbitrary `lam : ℝ` (without smallness restrictions), `α ∈ [0, 1]`, and `c ∈ [0, 1 / 2)`, if `K`
is continuous on `[a, b] × ℝ^ω_η` and satisfies the pointwise Kannan–Fisher Volterra inequality
with constant `c`, then the Volterra integral equation admits a unique solution in
`C(Set.Icc a b, ℝ)`. -/
theorem volterra_existsUnique_of_const_gauge (η : ℕ) [NeZero η] {a b lam α c : ℝ}
    (hab : a ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1 / 2)
    {K : ℝ → (ℕ → ℝ) → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ rOmegaEta η))
    (hcontr : ∀ (u v : Fin η → C(Set.Icc a b, ℝ)) (x t : Set.Icc a b),
      let Iu := lam * ∫ s in a..(t : ℝ),
        K (t : ℝ) (etaExtend (fun i : Fin η ↦ u i (Set.projIcc a b hab s)))
      let Iv := lam * ∫ s in a..(t : ℝ),
        K (t : ℝ) (etaExtend (fun i : Fin η ↦ v i (Set.projIcc a b hab s)))
      |K (x : ℝ) (etaExtend (fun i : Fin η ↦ u i t)) -
          K (x : ℝ) (etaExtend (fun i : Fin η ↦ v i t))| ≤
        c * (α * (|u (etaLast η) t - Iu| + |v (etaLast η) t - Iv|) +
          (1 - α) * (|u (etaLast η) t - Iv| + |v (etaLast η) t - Iu|))) :
    ∃! w : C(Set.Icc a b, ℝ), IsVolterraSolution η a b lam hab K w := by
  let m : ℝ := max |lam| 1
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlam : |lam| * (1 - Real.exp (-m * (b - a))) ≤ m := by
    have hexp_pos : 0 < Real.exp (-m * (b - a)) := Real.exp_pos _
    calc
      |lam| * (1 - Real.exp (-m * (b - a)))
        ≤ |lam| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg lam)
      _ = |lam| := mul_one _
      _ ≤ m := le_max_left _ _
  refine volterra_existsUnique_of_monotone_geraghty η hab hm hlam hα0 hα1
    (isGeraghtyGen_const (by norm_num) hc0 hc1)
    (monotoneOn_mul_id_of_monotoneOn (fun _ _ ↦ hc0) monotoneOn_const) hK (fun uB vB x t ↦ ?_)
  have hval : ∀ wB : Fin η → BieleckiMap a b m,
      volterraOp η a b m lam hab K hK (etaExtend wB) t =
        lam * ∫ s in a..(t : ℝ),
          K (t : ℝ) (etaExtend (fun i : Fin η ↦
            (wB i).toContinuousMap (Set.projIcc a b hab s))) := by
    intro wB
    rw [volterraOp_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [volterraIntegrand_apply, Set.projIcc_val hab t]
    congr 2; ext i; rw [etaExtend_coe_fin]
  have hspec := hcontr (fun i ↦ (uB i).toContinuousMap) (fun i ↦ (vB i).toContinuousMap) x t
  dsimp only at hspec
  rw [volterraLDiag_apply, etaExtend_sub_one, etaExtend_sub_one, hval uB, hval vB,
    ← BieleckiMap.toContinuousMap_apply (uB (etaLast η)) t,
    ← BieleckiMap.toContinuousMap_apply (vB (etaLast η)) t]
  exact hspec

/-- Concrete affine Volterra kernel `K(x, w) = c * w(η - 1) + g(projIcc a b hab x)` witnessing
joint satisfiability for constant gauges. -/
noncomputable def affineVolterraKernel (η : ℕ) {a b : ℝ} (c : ℝ)
    (g : C(Set.Icc a b, ℝ)) (hab : a ≤ b) (x : ℝ) (w : ℕ → ℝ) : ℝ :=
  c * w (η - 1) + g (Set.projIcc a b hab x)

lemma affineVolterraKernel_def (η : ℕ) {a b : ℝ} (c : ℝ)
    (g : C(Set.Icc a b, ℝ)) (hab : a ≤ b) :
    affineVolterraKernel η c g hab =
      fun x w ↦ c * w (η - 1) + g (Set.projIcc a b hab x) := by rfl

@[simp]
lemma affineVolterraKernel_apply (η : ℕ) {a b : ℝ} (c : ℝ)
    (g : C(Set.Icc a b, ℝ)) (hab : a ≤ b) (x : ℝ) (w : ℕ → ℝ) :
    affineVolterraKernel η c g hab x w = c * w (η - 1) + g (Set.projIcc a b hab x) := by rfl

/-- `affineVolterraKernel` is continuous on `[a, b] × ℝ^ω_η`. -/
theorem continuousOn_affineVolterraKernel (η : ℕ) [NeZero η] {a b : ℝ} (c : ℝ)
    (g : C(Set.Icc a b, ℝ)) (hab : a ≤ b) :
    ContinuousOn (Function.uncurry (affineVolterraKernel η c g hab))
      (Set.Icc a b ×ˢ rOmegaEta η) :=
  ((continuous_const.mul ((continuous_apply (η - 1)).comp continuous_snd)).add
    (g.continuous.comp (continuous_projIcc.comp continuous_fst))).continuousOn

/-- Constant-gauge witness: for any `a ≤ b`, `lam : ℝ`, `g ∈ C(Set.Icc a b, ℝ)`, and
`c ∈ [0, 1 / 2)`, `affineVolterraKernel` satisfies `volterraOp_isGenHContraction` with
`α = 1 / 2`, `f = fun _ ↦ c`, and `m = max |lam| 1`. -/
theorem affineVolterraKernel_isGenHContraction (η : ℕ) [NeZero η] {a b lam c : ℝ}
    (hab : a ≤ b) (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) (g : C(Set.Icc a b, ℝ)) :
    IsGenHContraction η (1 / 2) (fun _ ↦ c)
      (volterraOp η a b (max |lam| 1) lam hab (affineVolterraKernel η c g hab)
        (continuousOn_affineVolterraKernel η c g hab)) := by
  let m : ℝ := max |lam| 1
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlam : |lam| * (1 - Real.exp (-m * (b - a))) ≤ m := by
    have hexp_pos : 0 < Real.exp (-m * (b - a)) := Real.exp_pos _
    calc
      |lam| * (1 - Real.exp (-m * (b - a)))
        ≤ |lam| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg lam)
      _ = |lam| := mul_one _
      _ ≤ m := le_max_left _ _
  refine volterraOp_isGenHContraction η hab hm hlam (by norm_num) (by norm_num)
    (isGeraghtyGen_const (by norm_num) hc0 hc1)
    (monotoneOn_mul_id_of_monotoneOn (fun _ _ ↦ hc0) monotoneOn_const)
    (continuousOn_affineVolterraKernel η c g hab) (fun u v x t ↦ ?_)
  let U := volterraOp η a b m lam hab (affineVolterraKernel η c g hab)
    (continuousOn_affineVolterraKernel η c g hab)
  have hdiff :
      |affineVolterraKernel η c g hab (x : ℝ)
            (etaExtend (fun i : Fin η ↦ (u i).toContinuousMap t)) -
          affineVolterraKernel η c g hab (x : ℝ)
            (etaExtend (fun i : Fin η ↦ (v i).toContinuousMap t))| =
        c * |u (etaLast η) t - v (etaLast η) t| := by
    rw [affineVolterraKernel_apply, affineVolterraKernel_apply, add_sub_add_right_eq_sub,
      etaExtend_sub_one, etaExtend_sub_one, ← mul_sub, abs_mul, abs_of_nonneg hc0,
      BieleckiMap.toContinuousMap_apply, BieleckiMap.toContinuousMap_apply]
  rw [hdiff, volterraLDiag_apply, etaExtend_sub_one, etaExtend_sub_one]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_le_half_sum (u (etaLast η) t) (v (etaLast η) t) (U (etaExtend u) t)
      (U (etaExtend v) t)) hc0

/-- Existence and uniqueness of a continuous solution for `affineVolterraKernel`. -/
theorem affineVolterraKernel_existsUnique_solution (η : ℕ) [NeZero η] {a b lam c : ℝ}
    (hab : a ≤ b) (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) (g : C(Set.Icc a b, ℝ)) :
    ∃! w : C(Set.Icc a b, ℝ),
      IsVolterraSolution η a b lam hab (affineVolterraKernel η c g hab) w := by
  refine volterra_existsUnique_of_const_gauge η hab (α := 1 / 2) (by norm_num) (by norm_num)
    hc0 hc1 (continuousOn_affineVolterraKernel η c g hab) (fun u v x t ↦ ?_)
  dsimp only
  have hdiff :
      |affineVolterraKernel η c g hab (x : ℝ) (etaExtend (fun i : Fin η ↦ u i t)) -
          affineVolterraKernel η c g hab (x : ℝ) (etaExtend (fun i : Fin η ↦ v i t))| =
        c * |u (etaLast η) t - v (etaLast η) t| := by
    rw [affineVolterraKernel_apply, affineVolterraKernel_apply, add_sub_add_right_eq_sub,
      etaExtend_sub_one, etaExtend_sub_one, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_half_sum _ _ _ _) hc0

/-- Non-triviality witness on `[0, 1]` for `affineVolterraKernel`. -/
theorem affineVolterraKernel_existsUnique_nonzero_solution (η : ℕ) [NeZero η] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    (∃! w : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsVolterraSolution η 0 1 1 hab (affineVolterraKernel η c 1 hab) w) ∧
      ∀ w : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsVolterraSolution η 0 1 1 hab (affineVolterraKernel η c 1 hab) w → w ≠ 0 := by
  intro hab
  refine ⟨affineVolterraKernel_existsUnique_solution η hab hc0 hc1 1, ?_⟩
  rintro w hw rfl
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 := isVolterraSolution_iff.mp hw ⟨1, hx1⟩
  simp only [ContinuousMap.zero_apply, etaExtend_const, affineVolterraKernel_apply, mul_zero,
    zero_add, ContinuousMap.one_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at h1
  norm_num at h1

/-- The rescaled Rakotch–Geraghty map `s ↦ (1 / 2) * invAddOneGeraghty s` belongs to
$\mathbb{G}_{1/2}$. -/
theorem isGeraghtyGen_half_invAddOneGeraghty :
    IsGeraghtyGen (1 / 2) (fun s ↦ (1 / 2) * invAddOneGeraghty s) := by
  rw [isGeraghtyGen_iff_isGeraghtyFunction_div (by norm_num) (by norm_num)]
  have heq : (fun t : ℝ ↦ (1 / 2) * invAddOneGeraghty t / (1 / 2)) = invAddOneGeraghty := by
    ext t; ring
  rw [heq]
  exact isGeraghtyFunction_invAddOneGeraghty

private lemma half_invAddOneGeraghty_mul_eq {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2) * invAddOneGeraghty s * s = s / (2 * (s + 1)) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · rw [invAddOneGeraghty_of_pos hpos]
    have hne : s + 1 ≠ 0 := by linarith
    field_simp [hne]

/-- On `[0, ∞)`, `s ↦ ((1 / 2) * invAddOneGeraghty s) * s = s / (2 * (s + 1))` is monotone
nondecreasing, while `(1 / 2) * invAddOneGeraghty (1 / (n + 1)) → 1 / 2`. -/
theorem monotoneOn_mul_id_half_invAddOneGeraghty :
    MonotoneOn (fun s ↦ (1 / 2) * invAddOneGeraghty s * s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  dsimp only
  rw [half_invAddOneGeraghty_mul_eq hs₁, half_invAddOneGeraghty_mul_eq hs₂]
  have hd₁ : 0 < 2 * (s₁ + 1) := by linarith [Set.mem_Ici.mp hs₁]
  have hd₂ : 0 < 2 * (s₂ + 1) := by linarith [Set.mem_Ici.mp hs₂]
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Non-Lipschitz Rakotch–Geraghty Volterra kernel
`K(x, w) = |w(η - 1)| / (2 * (1 + |w(η - 1)|)) + 1`, whose slope at `0` equals `1 / 2` so no
uniform constant `c < 1 / 2` suffices. -/
noncomputable def rakotchVolterraKernel (η : ℕ) (_ : ℝ) (w : ℕ → ℝ) : ℝ :=
  |w (η - 1)| / (2 * (1 + |w (η - 1)|)) + 1

lemma rakotchVolterraKernel_def (η : ℕ) :
    rakotchVolterraKernel η = fun _ w ↦ |w (η - 1)| / (2 * (1 + |w (η - 1)|)) + 1 := by rfl

@[simp]
lemma rakotchVolterraKernel_apply (η : ℕ) (x : ℝ) (w : ℕ → ℝ) :
    rakotchVolterraKernel η x w = |w (η - 1)| / (2 * (1 + |w (η - 1)|)) + 1 := by rfl

/-- `rakotchVolterraKernel` is continuous on `[a, b] × ℝ^ω_η`. -/
theorem continuousOn_rakotchVolterraKernel (η : ℕ) [NeZero η] {a b : ℝ} :
    ContinuousOn (Function.uncurry (rakotchVolterraKernel η)) (Set.Icc a b ×ˢ rOmegaEta η) := by
  have hnum : Continuous (fun p : ℝ × (ℕ → ℝ) ↦ |p.2 (η - 1)|) :=
    ((continuous_apply (η - 1)).comp continuous_snd).abs
  have hden : Continuous (fun p : ℝ × (ℕ → ℝ) ↦ 2 * (1 + |p.2 (η - 1)|)) :=
    continuous_const.mul (continuous_const.add hnum)
  exact ((hnum.div hden fun p ↦ by positivity).add continuous_const).continuousOn

/-- `rakotchVolterraKernel` is not bounded by `c * |u(η - 1)|` near `0` for any `c < 1 / 2`. -/
theorem not_const_lt_half_rakotchVolterraKernel (η : ℕ) [NeZero η] {c : ℝ} (hc : c < 1 / 2) :
    ¬ ∀ u : Fin η → ℝ,
      |rakotchVolterraKernel η 0 (etaExtend u) - rakotchVolterraKernel η 0 0| ≤
        c * |u (etaLast η)| := by
  intro h
  set δ : ℝ := 1 / 2 - c with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  have hspec := h (fun _ ↦ δ)
  simp only [rakotchVolterraKernel_apply, etaExtend_sub_one, Pi.zero_apply, abs_zero, add_zero,
    mul_one, zero_div, zero_add, add_sub_cancel_right, abs_of_pos hδ] at hspec
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)] at hspec
  have hprod : 0 < δ * ((1 - 2 * c) * (1 - c)) :=
    mul_pos hδ (mul_pos (by linarith) (by linarith))
  nlinarith [hδ_def, hprod]

private lemma abs_rakotch_sub_le (p q : ℝ) :
    |(|p| / (2 * (1 + |p|)) - |q| / (2 * (1 + |q|)))| ≤
      |p - q| / (2 * (1 + |p - q|)) := by
  have hp : 0 < 2 * (1 + |p|) := by positivity
  have hq : 0 < 2 * (1 + |q|) := by positivity
  have hpq : 0 < 2 * (1 + |p - q|) := by positivity
  have hsub : |p| / (2 * (1 + |p|)) - |q| / (2 * (1 + |q|)) =
      (|p| - |q|) / (2 * (1 + |p|) * (1 + |q|)) := by
    field_simp [hp.ne', hq.ne']; ring
  rw [hsub, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + |p|) * (1 + |q|)),
    div_le_div_iff₀ (by positivity) hpq]
  have hnum : |(|p| - |q|)| ≤ |p - q| := abs_abs_sub_abs_le_abs_sub p q
  have htri : |p - q| ≤ |p| + |q| := by simpa [sub_eq_add_neg] using abs_add_le p (-q)
  have hmul : 0 ≤ |p| * |q| := by positivity
  exact mul_le_mul hnum (by nlinarith) hpq.le (abs_nonneg _)

/-- Genuine $\sup_{s \ge 0} f(s) = 1 / 2$ Geraghty witness on `[0, 1]`: `rakotchVolterraKernel`
satisfies `volterraOp_isGenHContraction` with `f = fun s ↦ (1 / 2) * invAddOneGeraghty s`. -/
theorem rakotchVolterraKernel_isGenHContraction (η : ℕ) [NeZero η] :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    IsGenHContraction η (1 / 2) (fun s ↦ (1 / 2) * invAddOneGeraghty s)
      (volterraOp η 0 1 1 1 hab (rakotchVolterraKernel η)
        (continuousOn_rakotchVolterraKernel η)) := by
  intro hab
  have hlam : |(1 : ℝ)| * (1 - Real.exp (-1 * (1 - 0))) ≤ 1 := by
    have := Real.exp_nonneg (-1 * (1 - 0 : ℝ)); rw [abs_one, one_mul]; linarith
  refine volterraOp_isGenHContraction η hab zero_lt_one hlam (by norm_num) (by norm_num)
    isGeraghtyGen_half_invAddOneGeraghty monotoneOn_mul_id_half_invAddOneGeraghty
    (continuousOn_rakotchVolterraKernel η) (fun u v x t ↦ ?_)
  let U := volterraOp η 0 1 1 1 hab (rakotchVolterraKernel η)
    (continuousOn_rakotchVolterraKernel η)
  let p : ℝ := u (etaLast η) t
  let q : ℝ := v (etaLast η) t
  let L : ℝ := volterraLDiag η (1 / 2) U (etaExtend u) (etaExtend v) t
  have hdL : |p - q| ≤ L := by
    dsimp [L]; rw [volterraLDiag_apply, etaExtend_sub_one, etaExtend_sub_one]
    exact abs_sub_le_half_sum p q (U (etaExtend u) t) (U (etaExtend v) t)
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) hdL
  have hstep1 : |rakotchVolterraKernel η (x : ℝ)
        (etaExtend (fun i : Fin η ↦ (u i).toContinuousMap t)) -
      rakotchVolterraKernel η (x : ℝ)
        (etaExtend (fun i : Fin η ↦ (v i).toContinuousMap t))| ≤
      |p - q| / (2 * (1 + |p - q|)) := by
    simp only [rakotchVolterraKernel_apply, add_sub_add_right_eq_sub, etaExtend_sub_one,
      BieleckiMap.toContinuousMap_apply]
    exact abs_rakotch_sub_le p q
  have hstep2 : |p - q| / (2 * (1 + |p - q|)) ≤ L / (2 * (L + 1)) := by
    rw [add_comm 1 |p - q|, ← half_invAddOneGeraghty_mul_eq (abs_nonneg _),
      ← half_invAddOneGeraghty_mul_eq hL_nn]
    exact monotoneOn_mul_id_half_invAddOneGeraghty (abs_nonneg _) hL_nn hdL
  have hstep3 : L / (2 * (L + 1)) ≤
      (1 / 2) * invAddOneGeraghty (L * Real.exp (-1 * (t : ℝ))) * L := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · simp [← hL0]
    · have hexp_pos : 0 < Real.exp (-1 * (t : ℝ)) := Real.exp_pos _
      have hexp_le : Real.exp (-1 * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [t.2.1])
      rw [invAddOneGeraghty_of_pos (mul_pos hL_pos hexp_pos)]
      have heq : (1 / 2 : ℝ) * (1 / (L * Real.exp (-1 * (t : ℝ)) + 1)) * L =
          L / (2 * (L * Real.exp (-1 * (t : ℝ)) + 1)) := by
        have hne : L * Real.exp (-1 * (t : ℝ)) + 1 ≠ 0 := by positivity
        field_simp [hne]
      rw [heq]
      exact div_le_div_of_nonneg_left hL_pos.le (by positivity) (by nlinarith)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Joint non-vacuity and unique non-zero solution on `[0, 1]` for the non-Lipschitz
Rakotch–Geraghty Volterra equation with `f(s) = (1 / 2) * invAddOneGeraghty s` (including explicit
verification that `f(u_n) → 1 / 2` along `u_n = 1 / (n + 1)`). -/
theorem rakotchVolterraKernel_existsUnique_nonzero_solution (η : ℕ) [NeZero η] :
    let hab : (0 : ℝ) ≤ 1 := by norm_num
    let f : ℝ → ℝ := fun s ↦ (1 / 2) * invAddOneGeraghty s
    (∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ Tendsto (fun n ↦ f (u n)) atTop (nhds (1 / 2))) ∧
      (∃! w : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsVolterraSolution η 0 1 1 hab (rakotchVolterraKernel η) w) ∧
      ∀ w : C(Set.Icc (0 : ℝ) 1, ℝ),
        IsVolterraSolution η 0 1 1 hab (rakotchVolterraKernel η) w → w ≠ 0 := by
  intro hab f
  refine ⟨⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity, ?_⟩, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (1 / ((n : ℝ) + 1) + 1)) := by
      ext n; dsimp [f]; rw [invAddOneGeraghty_of_pos (by positivity)]
    rw [heq]
    have hcont : ContinuousAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 / (s + 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        (by norm_num))
    simpa [Function.comp_def] using hcont.tendsto.comp hlim
  · obtain ⟨wB, hwB, huniq⟩ := (rakotchVolterraKernel_isGenHContraction η).existsUnique_fixedPoint
    refine ⟨wB.toContinuousMap,
      (isInfFixedPoint_volterraOp_iff_isVolterraSolution η 0 1 1 1 hab (rakotchVolterraKernel η)
        (continuousOn_rakotchVolterraKernel η) wB.toContinuousMap).mp hwB, fun v hv ↦ ?_⟩
    exact congrArg BieleckiMap.toContinuousMap (huniq ⟨v⟩
      ((isInfFixedPoint_volterraOp_iff_isVolterraSolution η 0 1 1 1 hab (rakotchVolterraKernel η)
        (continuousOn_rakotchVolterraKernel η) v).mpr hv))
  · rintro w hw rfl
    have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h1 := isVolterraSolution_iff.mp hw ⟨1, hx1⟩
    simp only [ContinuousMap.zero_apply, etaExtend_const, rakotchVolterraKernel_apply, abs_zero,
      add_zero, mul_one, zero_div, zero_add, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at h1
    norm_num at h1

end RepairedContractionTheorem

end Papers.arxiv_2202_01067
