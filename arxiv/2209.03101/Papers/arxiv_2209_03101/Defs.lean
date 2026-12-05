module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Concrete Sequence and Function-Space Carriers (`arXiv:2209.03101v1`)

This module constructs the underlying linear metric carriers for Examples 4.3 and 4.4 of
Jitender Singh and T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
spaces* (`arXiv:2209.03101v1`):

1. **Fréchet sequence space `FrechetRealSeq`** ($\mathbb{R}^\omega$): equips
   $\mathbb{N} \to \mathbb{R}$ with the translation-invariant Fréchet metric
   $D(x, y) = \sum_{n=0}^\infty 2^{-(n+1)} \frac{|x_n - y_n|}{1 + |x_n - y_n|}$,
   proving series summability, coordinate bounds, translation invariance, and nontriviality.
2. **Sub-unit-exponent Lebesgue space `LpSubOneUnitInterval p`** ($L^p[0, 1]$, $0 < p < 1$):
   equips `MeasureTheory.Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure` with the translation-invariant
   metric $d(f, g) = \int_{[0, 1]} |f(t) - g(t)|^p \, dt = \|f - g\|_{L^p}^p$, providing unit
   interval measure helpers and integrability lemmas.

## Main declarations

- `Papers.«arxiv-2209.03101».FrechetRealSeq`,
  `Papers.«arxiv-2209.03101».FrechetRealSeq.linearEquiv`,
  `Papers.«arxiv-2209.03101».FrechetRealSeq.instMetricSpace`,
  `Papers.«arxiv-2209.03101».summable_frechetRealSeq_term`,
  `Papers.«arxiv-2209.03101».coord_lt_of_dist_lt_frechetRealSeq`.
- `Papers.«arxiv-2209.03101».unitIntervalMeasure`,
  `Papers.«arxiv-2209.03101».unitIntervalMeasure_def`,
  `Papers.«arxiv-2209.03101».unitIntervalMeasure_ne_top`,
  `Papers.«arxiv-2209.03101».unitIntervalMeasure_real_univ`,
  `Papers.«arxiv-2209.03101».unitIntervalMeasure_real_Icc`,
  `Papers.«arxiv-2209.03101».unitIntervalMeasure_real_Ioc`.
- `Papers.«arxiv-2209.03101».LpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».LpSubOneUnitInterval.linearEquiv`,
  `Papers.«arxiv-2209.03101».LpSubOneUnitInterval.instMetricSpace`,
  `Papers.«arxiv-2209.03101».LpSubOneUnitInterval.dist_eq_eLpNorm_rpow`,
  `Papers.«arxiv-2209.03101».integrable_abs_rpow_lpSubOne`,
  `Papers.«arxiv-2209.03101».integrableOn_abs_rpow_unitInterval`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 4
  (`\label{sec3}`): carrier definitions and metrics for Example 4.3 (lines 417--432) and
  Example 4.4 (lines 433--450).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_03101

/-! ### 1. Fréchet Sequence Space $(\mathbb{R}^\omega, D)$ -/

/-- The sequence space $\mathbb{R}^\omega = (\mathbb{N} \to \mathbb{R})$ with the Fréchet metric
$D(x, y) = \sum_{n=0}^\infty 2^{-(n+1)} \frac{|x_n - y_n|}{1 + |x_n - y_n|}$. -/
@[ext] structure FrechetRealSeq : Type where
  /-- Wrap a real sequence `ℕ → ℝ` as a point of `FrechetRealSeq`. -/ ofSeq ::
  /-- Underlying real sequence `ℕ → ℝ` of a point in `FrechetRealSeq`. -/ toSeq : ℕ → ℝ

namespace FrechetRealSeq

/-- Function coercion evaluating a point of `FrechetRealSeq` at a coordinate `n : ℕ`. -/
instance instCoeFun : CoeFun FrechetRealSeq (fun _ ↦ ℕ → ℝ) := ⟨toSeq⟩
@[simp] theorem toSeq_ofSeq (f : ℕ → ℝ) : (ofSeq f).toSeq = f := rfl
theorem ofSeq_toSeq (x : FrechetRealSeq) : ofSeq x.toSeq = x := rfl
@[simp] theorem ofSeq_apply (f : ℕ → ℝ) (n : ℕ) : ofSeq f n = f n := rfl

/-- Zero sequence in `FrechetRealSeq`. -/
instance instZero : Zero FrechetRealSeq := ⟨⟨0⟩⟩
/-- Coordinatewise addition on `FrechetRealSeq`. -/
instance instAdd : Add FrechetRealSeq := ⟨fun x y ↦ ⟨x.toSeq + y.toSeq⟩⟩
/-- Coordinatewise negation on `FrechetRealSeq`. -/
instance instNeg : Neg FrechetRealSeq := ⟨fun x ↦ ⟨-x.toSeq⟩⟩
/-- Coordinatewise subtraction on `FrechetRealSeq`. -/
instance instSub : Sub FrechetRealSeq := ⟨fun x y ↦ ⟨x.toSeq - y.toSeq⟩⟩
/-- Natural scalar multiplication on `FrechetRealSeq`. -/
instance instSMulNat : SMul ℕ FrechetRealSeq := ⟨fun n x ↦ ⟨n • x.toSeq⟩⟩
/-- Integer scalar multiplication on `FrechetRealSeq`. -/
instance instSMulInt : SMul ℤ FrechetRealSeq := ⟨fun z x ↦ ⟨z • x.toSeq⟩⟩
/-- Real scalar multiplication on `FrechetRealSeq`. -/
instance instSMulReal : SMul ℝ FrechetRealSeq := ⟨fun r x ↦ ⟨r • x.toSeq⟩⟩

/-- Coordinatewise additive commutative group structure on `FrechetRealSeq`. -/
instance instAddCommGroup : AddCommGroup FrechetRealSeq :=
  Function.Injective.addCommGroup toSeq (fun _ _ ↦ FrechetRealSeq.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem toSeq_zero : (0 : FrechetRealSeq).toSeq = 0 := rfl
@[simp, grind =] theorem toSeq_add (x y : FrechetRealSeq) : (x + y).toSeq = x.toSeq + y.toSeq := rfl
@[simp, grind =] theorem toSeq_neg (x : FrechetRealSeq) : (-x).toSeq = -x.toSeq := rfl
@[simp, grind =] theorem toSeq_sub (x y : FrechetRealSeq) : (x - y).toSeq = x.toSeq - y.toSeq := rfl
@[simp] theorem zero_apply (n : ℕ) : (0 : FrechetRealSeq) n = 0 := rfl
@[simp] theorem add_apply (x y : FrechetRealSeq) (n : ℕ) : (x + y) n = x n + y n := rfl
@[simp] theorem neg_apply (x : FrechetRealSeq) (n : ℕ) : (-x) n = -x n := rfl
@[simp] theorem sub_apply (x y : FrechetRealSeq) (n : ℕ) : (x - y) n = x n - y n := rfl

/-- Coordinatewise real module structure on `FrechetRealSeq`. -/
instance instModule : Module ℝ FrechetRealSeq :=
  Function.Injective.module ℝ ⟨⟨toSeq, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ FrechetRealSeq.ext)
    fun _ _ ↦ rfl

@[simp, grind =] theorem toSeq_smul (r : ℝ) (x : FrechetRealSeq) :
    (r • x).toSeq = r • x.toSeq := rfl
@[simp] theorem smul_apply (r : ℝ) (x : FrechetRealSeq) (n : ℕ) : (r • x) n = r * x n := rfl

/-- Canonical `ℝ`-linear equivalence between `FrechetRealSeq` and `ℕ → ℝ`. -/
def linearEquiv : FrechetRealSeq ≃ₗ[ℝ] (ℕ → ℝ) :=
  { toFun := toSeq, invFun := ofSeq, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem linearEquiv_apply (x : FrechetRealSeq) : linearEquiv x = x.toSeq := rfl
@[simp, grind =] theorem linearEquiv_symm_apply (f : ℕ → ℝ) : linearEquiv.symm f = ofSeq f := rfl

/-- `FrechetRealSeq` contains at least two distinct sequences. -/
instance instNontrivial : Nontrivial FrechetRealSeq :=
  ⟨0, ofSeq 1, fun h ↦ zero_ne_one (congrFun (congrArg toSeq h) 0)⟩

end FrechetRealSeq

section FrechetMetricHelpers

private lemma frac_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u / (1 + u) := div_nonneg hu (by linarith)
private lemma frac_le_one {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)
private lemma frac_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : u / (1 + u) ≤ v / (1 + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
private lemma frac_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) / (1 + (u + v)) ≤ u / (1 + u) + v / (1 + v) := by
  rw [add_div]; exact add_le_add (div_le_div_of_nonneg_left hu (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hv (by linarith) (by linarith))

/-- Summability of $\sum_{n=0}^\infty 2^{-(n+1)} \frac{|x_n - y_n|}{1 + |x_n - y_n|}$ on
`FrechetRealSeq`. -/
theorem summable_frechetRealSeq_term (x y : FrechetRealSeq) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (|x n - y n| / (1 + |x n - y n|))) := by
  have hpow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
      ext n; ring) ▸ summable_geometric_two.mul_left (1 / 2)
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (frac_nonneg (abs_nonneg _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (frac_le_one (abs_nonneg _))) hpow

/-- Fréchet metric $D(x, y) = \sum_{n=0}^\infty 2^{-(n+1)} \frac{|x_n - y_n|}{1 + |x_n - y_n|}$. -/
noncomputable instance FrechetRealSeq.instMetricSpace : MetricSpace FrechetRealSeq where
  dist x y := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (|x n - y n| / (1 + |x n - y n|))
  dist_self _ := by simp
  dist_comm _ _ := by simp only [abs_sub_comm]
  dist_triangle x y z := by
    refine ((summable_frechetRealSeq_term x z).tsum_le_tsum (fun n ↦ ?_)
      ((summable_frechetRealSeq_term x y).add (summable_frechetRealSeq_term y z))).trans_eq
      ((summable_frechetRealSeq_term x y).tsum_add (summable_frechetRealSeq_term y z))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((frac_mono (abs_nonneg _) (abs_sub_le (x n) (y n) (z n))).trans
      (frac_add_le (abs_nonneg _) (abs_nonneg _))) (by positivity)
  eq_of_dist_eq_zero {x y} h := by
    ext n
    have hterm := h ▸ (summable_frechetRealSeq_term x y).le_tsum n
      fun _ _ ↦ mul_nonneg (by positivity) (frac_nonneg (abs_nonneg _))
    have hdiv : |x n - y n| / (1 + |x n - y n|) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hterm (by positivity)) (frac_nonneg (abs_nonneg _))
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((div_eq_zero_iff.mp hdiv).resolve_right (by linarith [abs_nonneg (x n - y n)])))

end FrechetMetricHelpers

namespace FrechetRealSeq

theorem dist_def (x y : FrechetRealSeq) :
    dist x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (|x n - y n| / (1 + |x n - y n|)) := rfl
@[simp, grind =] theorem dist_eq (x y : FrechetRealSeq) :
    dist x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (|x n - y n| / (1 + |x n - y n|)) := rfl

/-- Translation invariance of the Fréchet sequence metric on `FrechetRealSeq`. -/
instance instIsIsometricVAdd : IsIsometricVAdd FrechetRealSeq FrechetRealSeq :=
  ⟨fun _ ↦ Isometry.of_dist_eq fun _ _ ↦ by
    simp only [vadd_eq_add, dist_eq, add_apply, add_sub_add_left_eq_sub]⟩

end FrechetRealSeq

/-- Coordinate deviation bound from the Fréchet sequence distance on `FrechetRealSeq`. -/
theorem coord_lt_of_dist_lt_frechetRealSeq {x y : FrechetRealSeq} {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hd : dist x y < (1 / 2 : ℝ) ^ (m + 1) * (ε / (1 + ε))) : |x m - y m| < ε := by
  have hle := (summable_frechetRealSeq_term x y).le_tsum m
    fun _ _ ↦ mul_nonneg (by positivity) (frac_nonneg (abs_nonneg _))
  have hfrac := lt_of_mul_lt_mul_left (hle.trans_lt hd) (by positivity)
  by_contra! hge; exact hfrac.not_ge (frac_mono hε.le hge)

/-! ### 2. Sub-Unit-Exponent Function Space $L^p[0, 1]$ ($0 < p < 1$) -/

/-- Lebesgue measure restricted to the closed unit interval $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ := Measure.restrict volume (Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.restrict volume (Icc (0 : ℝ) 1) := rfl

/-- `unitIntervalMeasure` is a finite measure on all measurable subsets (in fact on every set). -/
theorem unitIntervalMeasure_ne_top (s : Set ℝ) : unitIntervalMeasure s ≠ ∞ :=
  measure_ne_top _ s

/-- Total real mass of `unitIntervalMeasure` equals `1`. -/
theorem unitIntervalMeasure_real_univ : unitIntervalMeasure.real univ = 1 := by
  rw [unitIntervalMeasure_def, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Real measure of `[a, b]` inside `[0, 1]` under `unitIntervalMeasure` for `0 ≤ a ≤ b ≤ 1`. -/
theorem unitIntervalMeasure_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Icc a b) = b - a := by
  rw [unitIntervalMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc ha hb), Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Real measure of `(a, b]` inside `[0, 1]` under `unitIntervalMeasure` for `0 ≤ a ≤ b ≤ 1`. -/
theorem unitIntervalMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Ioc a b) = b - a := by
  rw [unitIntervalMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Integrability of $|h(t)|^p$ on `[0, 1]` for $h \in L^p[0, 1]$ ($p > 0$). -/
theorem integrable_abs_rpow_lpSubOne {p : ℝ} (hp : 0 < p)
    (h : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) :
    Integrable (fun t : ℝ ↦ |h t| ^ p) unitIntervalMeasure := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hmem1 := (Lp.memLp h).norm_rpow hp_ne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le, memLp_one_iff_integrable] at hmem1
  exact hmem1.congr (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs])

/-- `IntegrableOn` formulation of `integrable_abs_rpow_lpSubOne` on `[0, 1]`. -/
theorem integrableOn_abs_rpow_unitInterval {p : ℝ} (hp : 0 < p)
    (h : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) :
    IntegrableOn (fun t : ℝ ↦ |h t| ^ p) (Icc (0 : ℝ) 1) volume :=
  integrable_abs_rpow_lpSubOne hp h

/-- The real function space $L^p[0, 1]$, modeled on Mathlib's
`MeasureTheory.Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure` with metric
$d(f, g) = \int_{[0, 1]} |f(t) - g(t)|^p \, dt$ for $0 < p < 1$. -/
@[ext] structure LpSubOneUnitInterval (p : ℝ) : Type where
  /-- Wrap an element of `MeasureTheory.Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure`. -/ ofLp ::
  /-- Underlying `MeasureTheory.Lp` equivalence class on $[0, 1]$. -/
  toLp : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure

namespace LpSubOneUnitInterval

section Algebra
variable {p : ℝ}

@[simp] theorem toLp_ofLp (f : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) :
    (ofLp f).toLp = f := rfl
theorem ofLp_toLp (f : LpSubOneUnitInterval p) : ofLp f.toLp = f := rfl

/-- Zero element of `LpSubOneUnitInterval p`. -/
noncomputable instance instZero : Zero (LpSubOneUnitInterval p) := ⟨⟨0⟩⟩
/-- Addition on `LpSubOneUnitInterval p`. -/
noncomputable instance instAdd : Add (LpSubOneUnitInterval p) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
/-- Negation on `LpSubOneUnitInterval p`. -/
noncomputable instance instNeg : Neg (LpSubOneUnitInterval p) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
/-- Subtraction on `LpSubOneUnitInterval p`. -/
noncomputable instance instSub : Sub (LpSubOneUnitInterval p) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
/-- Natural scalar multiplication on `LpSubOneUnitInterval p`. -/
noncomputable instance instSMulNat : SMul ℕ (LpSubOneUnitInterval p) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
/-- Integer scalar multiplication on `LpSubOneUnitInterval p`. -/
noncomputable instance instSMulInt : SMul ℤ (LpSubOneUnitInterval p) := ⟨fun z f ↦ ⟨z • f.toLp⟩⟩
/-- Real scalar multiplication on `LpSubOneUnitInterval p`. -/
noncomputable instance instSMulReal : SMul ℝ (LpSubOneUnitInterval p) := ⟨fun r f ↦ ⟨r • f.toLp⟩⟩

/-- Additive commutative group structure on `LpSubOneUnitInterval p`. -/
noncomputable instance instAddCommGroup : AddCommGroup (LpSubOneUnitInterval p) :=
  Function.Injective.addCommGroup toLp (fun _ _ ↦ LpSubOneUnitInterval.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem toLp_zero : (0 : LpSubOneUnitInterval p).toLp = 0 := rfl
@[simp, grind =] theorem toLp_add (f g : LpSubOneUnitInterval p) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp, grind =] theorem toLp_neg (f : LpSubOneUnitInterval p) : (-f).toLp = -f.toLp := rfl
@[simp, grind =] theorem toLp_sub (f g : LpSubOneUnitInterval p) :
    (f - g).toLp = f.toLp - g.toLp := rfl

/-- Real module structure on `LpSubOneUnitInterval p`. -/
noncomputable instance instModule : Module ℝ (LpSubOneUnitInterval p) :=
  Function.Injective.module ℝ ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ LpSubOneUnitInterval.ext)
    fun _ _ ↦ rfl
@[simp, grind =] theorem toLp_smul (r : ℝ) (f : LpSubOneUnitInterval p) :
    (r • f).toLp = r • f.toLp := rfl

/-- Canonical `ℝ`-linear equivalence between `LpSubOneUnitInterval p` and
`MeasureTheory.Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure`. -/
noncomputable def linearEquiv (p : ℝ) :
    LpSubOneUnitInterval p ≃ₗ[ℝ] Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure :=
  { toFun := toLp, invFun := ofLp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem linearEquiv_apply (f : LpSubOneUnitInterval p) :
    linearEquiv p f = f.toLp := rfl
@[simp, grind =] theorem linearEquiv_symm_apply
    (g : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) : (linearEquiv p).symm g = ofLp g := rfl

/-- `LpSubOneUnitInterval p` contains at least two distinct elements whenever $0 < p$. -/
instance instNontrivial [hp₀ : Fact (0 < p)] : Nontrivial (LpSubOneUnitInterval p) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀.out).ne'
  refine ⟨0, ofLp (indicatorConstLp (ENNReal.ofReal p) MeasurableSet.univ
    (unitIntervalMeasure_ne_top univ) (1 : ℝ)), fun h ↦ ?_⟩
  have hnorm := congrArg Norm.norm (congrArg toLp h)
  rw [toLp_zero, Lp.norm_zero, toLp_ofLp, norm_indicatorConstLp hp_ne ENNReal.ofReal_ne_top,
    unitIntervalMeasure_real_univ, Real.one_rpow, norm_one, mul_one] at hnorm
  exact zero_ne_one hnorm

end Algebra

section MetricAndBridge
variable {p : ℝ}

private lemma ofReal_ne_zero_of_pos (hp : 0 < p) : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hp).ne'
private lemma ofReal_le_one_of_lt_one (hp : p < 1) : ENNReal.ofReal p ≤ 1 :=
  ENNReal.ofReal_le_one.mpr hp.le

private lemma integral_abs_sub_rpow_eq_inhmg (hp₀ : 0 < p) (hp₁ : p < 1)
    (f g : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) :
    (∫ t in Icc (0 : ℝ) 1, |f t - g t| ^ p) =
      (inhmgELpNorm (⇑(f - g)) (ENNReal.ofReal p) unitIntervalMeasure).toReal := by
  have hsub_ae : (fun t : ℝ ↦ |f t - g t| ^ p) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ |(f - g) t| ^ p :=
    (Lp.coeFn_sub f g).mono fun t ht ↦ by dsimp only; rw [ht, Pi.sub_apply]
  have hint := integrable_abs_rpow_lpSubOne hp₀ (f - g)
  change (∫ t, |f t - g t| ^ p ∂unitIntervalMeasure) = _
  rw [integral_congr_ae hsub_ae,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint.aestronglyMeasurable,
    inhmgELpNorm_eq_lintegral (ofReal_le_one_of_lt_one hp₁) (ofReal_ne_zero_of_pos hp₀)
      (Lp.aestronglyMeasurable (f - g)), ENNReal.toReal_ofReal hp₀.le]
  congr 1; refine lintegral_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le, Real.eNorm_eq_ofReal_abs]

private lemma inhmg_ne_top_of_lp (hp₀ : 0 < p) (hp₁ : p < 1)
    (h : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) :
    inhmgELpNorm (⇑h) (ENNReal.ofReal p) unitIntervalMeasure ≠ ∞ := by
  rw [inhmgELpNorm_eq_eLpNorm_pow (ofReal_le_one_of_lt_one hp₁) (ofReal_ne_zero_of_pos hp₀),
    ENNReal.toReal_ofReal hp₀.le]
  exact (ENNReal.rpow_lt_top_of_nonneg hp₀.le (Lp.eLpNorm_ne_top h)).ne

/-- Paper metric $d(f, g) = \int_{[0, 1]} |f(t) - g(t)|^p \, dt$ on `LpSubOneUnitInterval p`. -/
noncomputable instance instMetricSpace [hp₀ : Fact (0 < p)] [hp₁ : Fact (p < 1)] :
    MetricSpace (LpSubOneUnitInterval p) where
  dist f g := ∫ t in Icc (0 : ℝ) 1, |f.toLp t - g.toLp t| ^ p
  dist_self _ := by simp [Real.zero_rpow hp₀.out.ne']
  dist_comm _ _ := by simp only [abs_sub_comm]
  dist_triangle f g h := by
    rw [integral_abs_sub_rpow_eq_inhmg hp₀.out hp₁.out f.toLp h.toLp,
      integral_abs_sub_rpow_eq_inhmg hp₀.out hp₁.out f.toLp g.toLp,
      integral_abs_sub_rpow_eq_inhmg hp₀.out hp₁.out g.toLp h.toLp]
    have hfin1 := inhmg_ne_top_of_lp hp₀.out hp₁.out (f.toLp - g.toLp)
    have hfin2 := inhmg_ne_top_of_lp hp₀.out hp₁.out (g.toLp - h.toLp)
    have hae : ⇑(f.toLp - h.toLp) =ᵐ[unitIntervalMeasure]
        ⇑(f.toLp - g.toLp) + ⇑(g.toLp - h.toLp) :=
      (sub_add_sub_cancel f.toLp g.toLp h.toLp).symm ▸
        Lp.coeFn_add (f.toLp - g.toLp) (g.toLp - h.toLp)
    have heq : inhmgELpNorm (⇑(f.toLp - h.toLp)) (ENNReal.ofReal p) unitIntervalMeasure =
        inhmgELpNorm (⇑(f.toLp - g.toLp) + ⇑(g.toLp - h.toLp))
          (ENNReal.ofReal p) unitIntervalMeasure := by
      rw [inhmgELpNorm_eq_eLpNorm_pow (ofReal_le_one_of_lt_one hp₁.out)
          (ofReal_ne_zero_of_pos hp₀.out),
        inhmgELpNorm_eq_eLpNorm_pow (ofReal_le_one_of_lt_one hp₁.out)
          (ofReal_ne_zero_of_pos hp₀.out), eLpNorm_congr_ae hae]
    rw [← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (heq.trans_le inhmgELpNorm_add_le)
  eq_of_dist_eq_zero {f g} hd := by
    rw [integral_abs_sub_rpow_eq_inhmg hp₀.out hp₁.out f.toLp g.toLp] at hd
    have hzero := (ENNReal.toReal_eq_zero_iff _).mp hd |>.resolve_right
      (inhmg_ne_top_of_lp hp₀.out hp₁.out (f.toLp - g.toLp))
    rw [inhmgELpNorm_eq_eLpNorm_pow (ofReal_le_one_of_lt_one hp₁.out)
        (ofReal_ne_zero_of_pos hp₀.out),
      ENNReal.toReal_ofReal hp₀.out.le, ENNReal.rpow_eq_zero_iff] at hzero
    have hp_pos : 0 < p := hp₀.out
    have heLp := hzero.elim And.left fun ⟨_, hneg⟩ ↦ absurd hneg hp_pos.not_gt
    exact LpSubOneUnitInterval.ext (sub_eq_zero.mp (Lp.eq_zero_iff_ae_eq_zero.mpr
      ((eLpNorm_eq_zero_iff (ofReal_ne_zero_of_pos hp_pos)).mp heLp)))

section WithFacts
variable [hp₀ : Fact (0 < p)] [hp₁ : Fact (p < 1)]

theorem dist_def (f g : LpSubOneUnitInterval p) :
    dist f g = ∫ t in Icc (0 : ℝ) 1, |f.toLp t - g.toLp t| ^ p := rfl
@[simp, grind =] theorem dist_eq (f g : LpSubOneUnitInterval p) :
    dist f g = ∫ t in Icc (0 : ℝ) 1, |f.toLp t - g.toLp t| ^ p := rfl

/-- Bridge expressing the paper integral distance on `LpSubOneUnitInterval p` as the $p$-th power
of Mathlib's `MeasureTheory.eLpNorm`. -/
theorem dist_eq_eLpNorm_rpow (f g : LpSubOneUnitInterval p) :
    dist f g =
      (eLpNorm (⇑(f.toLp - g.toLp)) (ENNReal.ofReal p) unitIntervalMeasure).toReal ^ p := by
  rw [dist_eq, integral_abs_sub_rpow_eq_inhmg hp₀.out hp₁.out f.toLp g.toLp,
    inhmgELpNorm_eq_eLpNorm_pow (ofReal_le_one_of_lt_one hp₁.out) (ofReal_ne_zero_of_pos hp₀.out),
    ENNReal.toReal_ofReal hp₀.out.le, ENNReal.toReal_rpow]

/-- Translation invariance of the metric $d$ on `LpSubOneUnitInterval p`. -/
instance instIsIsometricVAdd : IsIsometricVAdd (LpSubOneUnitInterval p) (LpSubOneUnitInterval p) :=
  ⟨fun _ ↦ Isometry.of_dist_eq fun _ _ ↦ by
    simp only [vadd_eq_add, dist_eq_eLpNorm_rpow, toLp_add, add_sub_add_left_eq_sub]⟩

end WithFacts
end MetricAndBridge
end LpSubOneUnitInterval

end Papers.arxiv_2209_03101
