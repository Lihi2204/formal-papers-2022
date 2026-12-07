module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.BoundedVariation
public import Papers.arxiv_2204_03622.AlphaFractal

import Mathlib.Topology.Order.ProjIcc
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bounded-Variation Banach Spaces and Graph Dimensions of Complex `α`-Fractal Functions

Formalizes the Banach space `(BV(J, ℂ), ‖·‖_{BV})` on `J = [a, b]`, proves that every
metric-space-valued function of bounded variation on `[a, b]` (`a < b`) has graph Hausdorff, exact
box-counting, and packing dimension `1`, and establishes bounded-variation stability and exact graph
dimension `1` for complex and real `α`-fractal functions under `‖α‖_{BV} < 1 / (2 M)` from Section 3
of Verma, Priyadarshi, and Verma (`arXiv:2204.03622v1`).

## Main declarations

- `totalVariationIcc`, `bvNormIcc`, `norm_le_bvNormIcc`, `supNormOn_le_bvNormIcc`: total variation
  `V(g, [a, b])` and norm `‖g a‖ + V(g, [a, b])` on `Set.Icc a b`, with pointwise/supremum bounds.
- `BVFunctionIcc`, `BVFunctionIcc.variation`, `BVFunctionIcc.instNormedAddCommGroup`,
  `BVFunctionIcc.instNormedSpace`, `BVFunctionIcc.instCompleteSpace`,
  `BVFunctionIcc.isClosed_continuous`, `BVFunctionIcc.instCompleteSpaceContinuous`: Banach space
  `(BV([a, b], ℂ), ‖·‖_{BV})` and closedness/completeness of `{g : BVFunctionIcc a b |
  Continuous g}`.
- `Metric.antilipschitzOnWith_graphVariationProj`,
  `Metric.dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn`: variation-arc-length antilipschitz
  projection and `dimH = HasBoxDim = packingDim = 1` for `BoundedVariationOn` graphs (`a < b`).
- `Dynamics.alphaBVNorm`, `Dynamics.alphaBVNorm_nonneg`, `Dynamics.bvNormIcc_le_alphaBVNorm`,
  `Dynamics.alphaSupNorm_le_alphaBVNorm`, `Dynamics.isAlphaFractalData_of_alphaBVNorm_lt`:
  scaling-vector norm `‖α‖_{BV}` and strict vertical contractivity under `‖α‖_{BV} < 1 / (2 M)`.
- `Dynamics.boundedVariationOn_alphaFractal`, `Dynamics.boundedVariationOn_and_dim_alphaFractal`,
  `Dynamics.boundedVariationOn_and_dim_alphaFractal_of_alphaBVNorm_lt`,
  `Dynamics.boundedVariationOn_and_dim_real_alphaFractal`,
  `Dynamics.exists_alphaFractal_bv_witness`: bounded-variation stability and graph dimension `1` of
  complex and real `α`-fractal functions, plus a non-degenerate complex witness on `[0, 1]`.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, lines 539–609):
- Section 3, Definition 3.12 (`main.tex`, lines 539–544): `totalVariationIcc`, `bvNormIcc`,
  `BVFunctionIcc`, `BVFunctionIcc.instNormedAddCommGroup`, `BVFunctionIcc.instNormedSpace`,
  `BVFunctionIcc.instCompleteSpace`, `BVFunctionIcc.isClosed_continuous`, `Dynamics.alphaBVNorm`,
  `Dynamics.alphaSupNorm_le_alphaBVNorm`.
- Section 3, Theorem 3.13 (`main.tex`, lines 601–606):
  `Metric.dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn`,
  `Dynamics.isAlphaFractalData_of_alphaBVNorm_lt`, `Dynamics.boundedVariationOn_alphaFractal`,
  `Dynamics.boundedVariationOn_and_dim_alphaFractal`,
  `Dynamics.boundedVariationOn_and_dim_alphaFractal_of_alphaBVNorm_lt`,
  `Dynamics.exists_alphaFractal_bv_witness`.
- Section 3, Remark 3.14 (`main.tex`, lines 607–609):
  `Dynamics.boundedVariationOn_and_dim_real_alphaFractal`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

/-! ### 1. Total Variation, `‖·‖_{BV}` Norm, and the Banach Space `BV([a, b], ℂ)` -/

section BoundedVariationSpace

/-- Real-valued total variation `V(g, [a, b]) := (eVariationOn g (Set.Icc a b)).toReal` of
`g : ℝ → ℂ` over `Set.Icc a b` (taking value `0` when the extended variation is `⊤`, so
quantitative bounds guard `g` with `BoundedVariationOn g (Set.Icc a b)`). -/
@[expose] noncomputable def totalVariationIcc (a b : ℝ) (g : ℝ → ℂ) : ℝ :=
  (eVariationOn g (Icc a b)).toReal
theorem totalVariationIcc_def (a b : ℝ) (g : ℝ → ℂ) :
    totalVariationIcc a b g = (eVariationOn g (Icc a b)).toReal := rfl
/-- `totalVariationIcc a b g` is always nonnegative. -/
theorem totalVariationIcc_nonneg (a b : ℝ) (g : ℝ → ℂ) : 0 ≤ totalVariationIcc a b g :=
  ENNReal.toReal_nonneg
@[simp, grind =] theorem ofReal_totalVariationIcc {a b : ℝ} {g : ℝ → ℂ}
    (hg : BoundedVariationOn g (Icc a b)) :
    ENNReal.ofReal (totalVariationIcc a b g) = eVariationOn g (Icc a b) := ENNReal.ofReal_toReal hg
/-- Pairwise increment bound `‖g s - g t‖ ≤ totalVariationIcc a b g` on `Set.Icc a b`. -/
theorem norm_sub_le_totalVariationIcc {a b : ℝ} {g : ℝ → ℂ} (hg : BoundedVariationOn g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ‖g s - g t‖ ≤ totalVariationIcc a b g := by
  rw [← dist_eq_norm, totalVariationIcc_def]; exact hg.dist_le hs ht
/-- Bounded-variation norm `‖g‖_{BV} := ‖g a‖ + V(g, [a, b])` of `g : ℝ → ℂ` on `Set.Icc a b`. -/
@[expose] noncomputable def bvNormIcc (a b : ℝ) (g : ℝ → ℂ) : ℝ := ‖g a‖ + totalVariationIcc a b g
theorem bvNormIcc_def (a b : ℝ) (g : ℝ → ℂ) : bvNormIcc a b g = ‖g a‖ + totalVariationIcc a b g :=
  rfl
/-- `bvNormIcc a b g` is always nonnegative. -/
theorem bvNormIcc_nonneg (a b : ℝ) (g : ℝ → ℂ) : 0 ≤ bvNormIcc a b g :=
  add_nonneg (norm_nonneg _) (totalVariationIcc_nonneg a b g)
/-- The total variation `totalVariationIcc a b g` is bounded above by `bvNormIcc a b g`. -/
theorem totalVariationIcc_le_bvNormIcc (a b : ℝ) (g : ℝ → ℂ) :
    totalVariationIcc a b g ≤ bvNormIcc a b g := le_add_of_nonneg_left (norm_nonneg _)
/-- Pointwise bound `‖g t‖ ≤ bvNormIcc a b g` on `Set.Icc a b` under `BoundedVariationOn`. -/
theorem norm_le_bvNormIcc {a b : ℝ} {g : ℝ → ℂ} (hg : BoundedVariationOn g (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖g t‖ ≤ bvNormIcc a b g := by
  calc ‖g t‖ = ‖g a + (g t - g a)‖ := by abel_nf
    _ ≤ ‖g a‖ + ‖g t - g a‖ := norm_add_le _ _
    _ ≤ ‖g a‖ + totalVariationIcc a b g :=
      add_le_add le_rfl (norm_sub_le_totalVariationIcc hg ht ⟨le_rfl, ht.1.trans ht.2⟩)
/-- Uniform supremum bound `Dynamics.supNormOn [a, b] g ≤ bvNormIcc a b g` on `[a, b]` (`a ≤ b`). -/
theorem supNormOn_le_bvNormIcc {a b : ℝ} {g : ℝ → ℂ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bv : BoundedVariationOn g (Icc a b)) :
    Dynamics.supNormOn (Icc a b) g ≤ bvNormIcc a b g :=
  (Dynamics.supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr hab) hg_cont).mpr
    fun _ ht ↦ norm_le_bvNormIcc hg_bv ht

/-- Bundled Banach space `BV([a, b], ℂ)` of complex-valued functions of bounded variation on
`Set.Icc a b`, equipped with `‖g ⟨a, _⟩‖ + V(g, [a, b])` when `a ≤ b` (and `0` otherwise). -/
structure BVFunctionIcc (a b : ℝ) where
  /-- Underlying complex-valued function on `Set.Icc a b`. -/
  toFun : Icc a b → ℂ
  /-- Finiteness of the total variation on `Set.Icc a b`. -/
  boundedVariationOn' : BoundedVariationOn toFun univ

namespace BVFunctionIcc

variable {a b : ℝ}

/-- Coercion of `BVFunctionIcc a b` to functions `Set.Icc a b → ℂ`. -/
instance instFunLike : DFunLike (BVFunctionIcc a b) (Icc a b) (fun _ ↦ ℂ) where
  coe := BVFunctionIcc.toFun
  coe_injective f g h := by cases f; cases g; congr
@[ext] theorem ext {f g : BVFunctionIcc a b} (h : ∀ t, f t = g t) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem mk_apply (f : Icc a b → ℂ) (hf : BoundedVariationOn f univ)
    (t : Icc a b) : (⟨f, hf⟩ : BVFunctionIcc a b) t = f t := rfl
/-- Every `g : BVFunctionIcc a b` has bounded variation on `Set.univ`. -/
theorem boundedVariationOn (g : BVFunctionIcc a b) : BoundedVariationOn g univ :=
  g.boundedVariationOn'
/-- Real-valued total variation `(eVariationOn g Set.univ).toReal` of `g : BVFunctionIcc a b`. -/
@[expose] noncomputable def variation (g : BVFunctionIcc a b) : ℝ := (eVariationOn g univ).toReal
theorem variation_def (g : BVFunctionIcc a b) : g.variation = (eVariationOn g univ).toReal := rfl
/-- `g.variation` is always nonnegative. -/
theorem variation_nonneg (g : BVFunctionIcc a b) : 0 ≤ g.variation := ENNReal.toReal_nonneg
@[simp, grind =] theorem ofReal_variation (g : BVFunctionIcc a b) :
    ENNReal.ofReal g.variation = eVariationOn g univ := ENNReal.ofReal_toReal g.boundedVariationOn
/-- Increment bound `‖g s - g t‖ ≤ g.variation` for `s, t : Set.Icc a b`. -/
theorem norm_sub_apply_le_variation (g : BVFunctionIcc a b) (s t : Icc a b) :
    ‖g s - g t‖ ≤ g.variation := by
  rw [← dist_eq_norm, variation_def]; exact g.boundedVariationOn.dist_le (mem_univ s) (mem_univ t)
/-- Restricting `g : ℝ → ℂ` to `Set.Icc a b` preserves `eVariationOn` identically. -/
theorem eVariationOn_domRestrict_eq (a b : ℝ) (g : ℝ → ℂ) :
    eVariationOn ((Icc a b).domRestrict g) univ = eVariationOn g (Icc a b) := by
  rw [show (Icc a b).domRestrict g = g ∘ (Subtype.val : Icc a b → ℝ) from rfl,
    eVariationOn.comp_eq_of_monotoneOn g Subtype.val (fun _ _ _ _ h ↦ h), Subtype.coe_image_univ]
/-- Restricts `g : ℝ → ℂ` with `BoundedVariationOn g (Set.Icc a b)` to `BVFunctionIcc a b`. -/
@[expose] noncomputable def ofFunction (g : ℝ → ℂ) (hg : BoundedVariationOn g (Icc a b)) :
    BVFunctionIcc a b :=
  ⟨(Icc a b).domRestrict g, by rw [BoundedVariationOn, eVariationOn_domRestrict_eq]; exact hg⟩
@[simp, grind =] theorem ofFunction_apply (g : ℝ → ℂ) (hg : BoundedVariationOn g (Icc a b))
    (t : Icc a b) : ofFunction g hg t = g t.1 := rfl
@[simp, grind =] theorem variation_ofFunction (g : ℝ → ℂ) (hg : BoundedVariationOn g (Icc a b)) :
    (ofFunction g hg).variation = totalVariationIcc a b g :=
  congrArg ENNReal.toReal (eVariationOn_domRestrict_eq a b g)

private lemma eVariationOn_const_bv {α : Type*} [LinearOrder α] (c : ℂ) :
    eVariationOn (fun _ : α ↦ c) univ = 0 :=
  eVariationOn.constant_on (subsingleton_of_forall_eq c (by rintro _ ⟨_, _, rfl⟩; rfl))
private lemma eVariationOn_const_smul_le {α : Type*} [LinearOrder α] (c : ℝ) (f : α → ℂ) :
    eVariationOn (c • f) univ ≤ ENNReal.ofReal ‖c‖ * eVariationOn f univ := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i))
      = ENNReal.ofReal ‖c‖ * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Pi.smul_apply, Pi.smul_apply,
          ← smul_sub, norm_smul, ENNReal.ofReal_mul (norm_nonneg c)]
    _ ≤ ENNReal.ofReal ‖c‖ * eVariationOn f univ := by gcongr; exact eVariationOn.sum_le hu hus

/-- Zero element of `BVFunctionIcc a b`. -/
instance instZero : Zero (BVFunctionIcc a b) where
  zero := ⟨0, by change eVariationOn (fun _ : Icc a b ↦ (0 : ℂ)) univ ≠ ⊤
                 rw [eVariationOn_const_bv]; exact ENNReal.zero_ne_top⟩
/-- Pointwise addition on `BVFunctionIcc a b`. -/
instance instAdd : Add (BVFunctionIcc a b) where
  add f g := ⟨⇑f + ⇑g, by
    exact _root_.BoundedVariationOn.add f.boundedVariationOn g.boundedVariationOn⟩
/-- Pointwise negation on `BVFunctionIcc a b`. -/
instance instNeg : Neg (BVFunctionIcc a b) where
  neg f := ⟨-⇑f, by rw [BoundedVariationOn, eVariationOn.neg]; exact f.boundedVariationOn⟩
/-- Pointwise subtraction on `BVFunctionIcc a b`. -/
instance instSub : Sub (BVFunctionIcc a b) where
  sub f g := ⟨⇑f - ⇑g, by
    exact _root_.BoundedVariationOn.sub f.boundedVariationOn g.boundedVariationOn⟩
/-- Pointwise real scalar multiplication on `BVFunctionIcc a b`. -/
noncomputable instance instSMulReal : SMul ℝ (BVFunctionIcc a b) where
  smul c f := ⟨c • ⇑f, by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn)
      (eVariationOn_const_smul_le c f)⟩

private lemma boundedVariationOn_nsmul (n : ℕ) (f : BVFunctionIcc a b) :
    BoundedVariationOn (n • ⇑f) univ := by
  induction n with
  | zero => rw [zero_smul]; exact (0 : BVFunctionIcc a b).boundedVariationOn
  | succ k ih => rw [succ_nsmul]; exact _root_.BoundedVariationOn.add ih f.boundedVariationOn
private lemma boundedVariationOn_zsmul (n : ℤ) (f : BVFunctionIcc a b) :
    BoundedVariationOn (n • ⇑f) univ := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using boundedVariationOn_nsmul k f
  | negSucc k =>
    rw [negSucc_zsmul, BoundedVariationOn, eVariationOn.neg]
    exact boundedVariationOn_nsmul (k + 1) f

/-- Pointwise `ℕ`-scalar multiplication on `BVFunctionIcc a b`. -/
instance instNSMul : SMul ℕ (BVFunctionIcc a b) where
  smul n f := ⟨n • ⇑f, by exact boundedVariationOn_nsmul n f⟩
/-- Pointwise `ℤ`-scalar multiplication on `BVFunctionIcc a b`. -/
instance instZSMul : SMul ℤ (BVFunctionIcc a b) where
  smul n f := ⟨n • ⇑f, by exact boundedVariationOn_zsmul n f⟩

@[simp, grind =] theorem zero_apply (t : Icc a b) : (0 : BVFunctionIcc a b) t = 0 := (rfl)
@[simp, grind =] theorem add_apply (f g : BVFunctionIcc a b) (t : Icc a b) :
    (f + g) t = f t + g t := (rfl)
@[simp, grind =] theorem neg_apply (f : BVFunctionIcc a b) (t : Icc a b) : (-f) t = -f t := (rfl)
@[simp, grind =] theorem sub_apply (f g : BVFunctionIcc a b) (t : Icc a b) :
    (f - g) t = f t - g t := (rfl)
@[simp, grind =] theorem smul_apply (c : ℝ) (f : BVFunctionIcc a b) (t : Icc a b) :
    (c • f) t = c • f t := (rfl)
theorem coe_add (f g : BVFunctionIcc a b) : ⇑(f + g) = ⇑f + ⇑g := (rfl)
theorem coe_neg (f : BVFunctionIcc a b) : ⇑(-f) = -⇑f := (rfl)
theorem coe_smul (c : ℝ) (f : BVFunctionIcc a b) : ⇑(c • f) = c • ⇑f := (rfl)

/-- Pointwise additive commutative group structure on `BVFunctionIcc a b`. -/
instance instAddCommGroup : AddCommGroup (BVFunctionIcc a b) :=
  DFunLike.coe_injective.addCommGroup _ (rfl) (fun _ _ ↦ (rfl)) (fun _ ↦ (rfl)) (fun _ _ ↦ (rfl))
    (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl))
/-- Real vector space structure on `BVFunctionIcc a b`. -/
noncomputable instance instModuleReal : Module ℝ (BVFunctionIcc a b) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := (rfl), map_add' := fun _ _ ↦ (rfl) } (fun _ _ ↦ (rfl))

@[simp, grind =] theorem variation_zero : (0 : BVFunctionIcc a b).variation = 0 := by
  change (eVariationOn (fun _ : Icc a b ↦ (0 : ℂ)) univ).toReal = 0
  rw [eVariationOn_const_bv, ENNReal.toReal_zero]
@[simp, grind =] theorem variation_neg (f : BVFunctionIcc a b) : (-f).variation = f.variation := by
  rw [variation_def, variation_def, coe_neg, eVariationOn.neg]
private lemma variation_add_le (f g : BVFunctionIcc a b) :
    (f + g).variation ≤ f.variation + g.variation := by
  rw [variation_def, variation_def, variation_def, coe_add,
    ← ENNReal.toReal_add f.boundedVariationOn g.boundedVariationOn]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.boundedVariationOn, g.boundedVariationOn⟩)
    eVariationOn.add_le
private lemma variation_smul_le (c : ℝ) (f : BVFunctionIcc a b) :
    (c • f).variation ≤ ‖c‖ * f.variation := by
  rw [variation_def, coe_smul]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn) (eVariationOn_const_smul_le c f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c), ← variation_def] at htr

/-- Norm `‖g‖_{BV} := ‖g ⟨a, _⟩‖ + g.variation` for `a ≤ b` (`0` otherwise). -/
noncomputable instance instNorm : Norm (BVFunctionIcc a b) where
  norm g := if hab : a ≤ b then ‖g ⟨a, left_mem_Icc.mpr hab⟩‖ + g.variation else 0
/-- Metric distance `dist f g := ‖f - g‖` on `BVFunctionIcc a b`. -/
noncomputable instance instDist : Dist (BVFunctionIcc a b) where dist f g := ‖f - g‖
theorem norm_eq_of_le (hab : a ≤ b) (g : BVFunctionIcc a b) :
    ‖g‖ = ‖g ⟨a, left_mem_Icc.mpr hab⟩‖ + g.variation := dite_eq_left hab
theorem norm_eq_zero_of_not_le (hab : ¬ a ≤ b) (g : BVFunctionIcc a b) : ‖g‖ = 0 :=
  dite_eq_right hab

/-- `BVFunctionIcc a b` is a normed additive commutative group under `‖·‖_{BV}`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BVFunctionIcc a b) where
  dist f g := ‖f - g‖
  dist_self f := by
    by_cases hab : a ≤ b <;> [simp [sub_self, norm_eq_of_le hab];
      exact norm_eq_zero_of_not_le hab (f - f)]
  dist_comm f g := by
    rw [← neg_sub g f]
    by_cases hab : a ≤ b <;> [rw [norm_eq_of_le hab, norm_eq_of_le hab, variation_neg, neg_apply,
      norm_neg]; rw [norm_eq_zero_of_not_le hab, norm_eq_zero_of_not_le hab]]
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel]
    by_cases hab : a ≤ b
    · simp only [norm_eq_of_le hab, add_apply]
      linarith [norm_add_le ((f - g) ⟨a, left_mem_Icc.mpr hab⟩)
        ((g - h) ⟨a, left_mem_Icc.mpr hab⟩), variation_add_le (f - g) (g - h)]
    · simp [norm_eq_zero_of_not_le hab]
  eq_of_dist_eq_zero {f g} h0 := by
    ext t; have hab : a ≤ b := t.2.1.trans t.2.2; let p₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
    rw [norm_eq_of_le hab] at h0; refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    calc ‖(f - g) t‖ = ‖(f - g) p₀ + ((f - g) t - (f - g) p₀)‖ := by abel_nf
      _ ≤ ‖(f - g) p₀‖ + ‖(f - g) t - (f - g) p₀‖ := norm_add_le _ _
      _ ≤ 0 := by linarith [(f - g).norm_sub_apply_le_variation t p₀, (f - g).variation_nonneg,
        norm_nonneg ((f - g) p₀)]
  dist_eq f g := by
    rw [show -f + g = -(f - g) by abel]
    by_cases hab : a ≤ b <;> [rw [norm_eq_of_le hab, norm_eq_of_le hab, variation_neg, neg_apply,
      norm_neg]; rw [norm_eq_zero_of_not_le hab, norm_eq_zero_of_not_le hab]]

/-- `BVFunctionIcc a b` is a real normed vector space under `‖·‖_{BV}`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BVFunctionIcc a b) where
  norm_smul_le c f := by
    by_cases hab : a ≤ b
    · rw [norm_eq_of_le hab, norm_eq_of_le hab, smul_apply, norm_smul, mul_add]
      exact add_le_add le_rfl (variation_smul_le c f)
    · simp [norm_eq_zero_of_not_le hab]

/-- For `a ≤ b`, the norm of `ofFunction g hg` agrees identically with `bvNormIcc a b g`. -/
theorem norm_ofFunction (hab : a ≤ b) (g : ℝ → ℂ) (hg : BoundedVariationOn g (Icc a b)) :
    ‖ofFunction g hg‖ = bvNormIcc a b g := by
  rw [norm_eq_of_le hab, ofFunction_apply, variation_ofFunction, bvNormIcc_def]
/-- Pointwise evaluation `‖g t‖` is bounded above by `‖g‖` for all `t : Set.Icc a b`. -/
theorem norm_apply_le_norm (g : BVFunctionIcc a b) (t : Icc a b) : ‖g t‖ ≤ ‖g‖ := by
  have hab : a ≤ b := t.2.1.trans t.2.2; let p₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  rw [norm_eq_of_le hab]
  calc ‖g t‖ = ‖g p₀ + (g t - g p₀)‖ := by abel_nf
    _ ≤ ‖g p₀‖ + ‖g t - g p₀‖ := norm_add_le _ _
    _ ≤ ‖g p₀‖ + g.variation := add_le_add le_rfl (g.norm_sub_apply_le_variation t p₀)
/-- Total variation `g.variation` is bounded above by `‖g‖` when `a ≤ b`. -/
theorem variation_le_norm (hab : a ≤ b) (g : BVFunctionIcc a b) : g.variation ≤ ‖g‖ := by
  rw [norm_eq_of_le hab]; exact le_add_of_nonneg_left (norm_nonneg _)

private lemma eVariationOn_sub_limit_le {u : ℕ → BVFunctionIcc a b} {F : Icc a b → ℂ}
    (hab : a ≤ b) (hF : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (F t))) (N m : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, ‖u n - u m‖ ≤ C) : eVariationOn (F - ⇑(u m)) univ ≤ ENNReal.ofReal C := by
  have hev : ∀ᶠ n in atTop, eVariationOn (⇑(u n) - ⇑(u m)) univ ≤ ENNReal.ofReal C := by
    filter_upwards [eventually_ge_atTop N] with n hn
    change eVariationOn ⇑(u n - u m) univ ≤ ENNReal.ofReal C; rw [← ofReal_variation]
    exact ENNReal.ofReal_le_ofReal ((variation_le_norm hab (u n - u m)).trans (hbound n hn))
  simpa only [liminf_const] using TauCeti.eVariationOn_le_liminf_of_eventually_le
    (f := F - ⇑(u m)) (F := fun n ↦ ⇑(u n) - ⇑(u m)) (u := fun _ : ℕ ↦ ENNReal.ofReal C) hev
    (fun t _ ↦ (hF t).sub tendsto_const_nhds)

/-- `(BVFunctionIcc a b, ‖·‖_{BV})` is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (BVFunctionIcc a b) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    by_cases hab : a ≤ b
    · have hpt : ∀ t : Icc a b, ∃ z : ℂ, Tendsto (fun n ↦ u n t) atTop (𝓝 z) := fun t ↦ by
        have hlip : LipschitzWith 1 (fun g : BVFunctionIcc a b ↦ g t) :=
          LipschitzWith.of_dist_le_mul fun f g ↦ by
            simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_apply] using
              (f - g).norm_apply_le_norm t
        exact cauchySeq_tendsto_of_complete (hlip.uniformContinuous.comp_cauchySeq hu)
      choose F hF using hpt; obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
      let f : BVFunctionIcc a b := ⟨F, by
        rw [show F = (F - ⇑(u N₀)) + ⇑(u N₀) from funext fun t ↦ (sub_add_cancel _ _).symm]
        exact _root_.BoundedVariationOn.add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (eVariationOn_sub_limit_le hab hF N₀ N₀ fun n hn ↦ by
            simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le)) (u N₀).boundedVariationOn⟩
      refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hbound : ∀ m ≥ N, ‖u m - u n‖ ≤ ε / 4 := fun m hm ↦ by
        simpa only [dist_eq_norm] using (hN m hm n hn).le
      have hvar : (f - u n).variation ≤ ε / 4 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (eVariationOn_sub_limit_le hab hF N n hbound)
      let p₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
      have heval : ‖(f - u n) p₀‖ ≤ ε / 4 :=
        le_of_tendsto (((hF p₀).sub tendsto_const_nhds).norm) ((eventually_ge_atTop N).mono
          fun m hm ↦ by
            rw [← sub_apply]; exact ((u m - u n).norm_apply_le_norm p₀).trans (hbound m hm))
      rw [dist_comm, dist_eq_norm, norm_eq_of_le hab]; linarith
    · exact ⟨0, tendsto_const_nhds.congr fun _ ↦ ext fun t ↦ False.elim (hab (t.2.1.trans t.2.2))⟩

/-- The subspace `{g : BVFunctionIcc a b | Continuous g}` of continuous bounded-variation functions
is closed in `(BVFunctionIcc a b, ‖·‖_{BV})`. -/
theorem isClosed_continuous (a b : ℝ) : IsClosed {g : BVFunctionIcc a b | Continuous g} :=
  IsSeqClosed.isClosed fun u g hu hg ↦
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hg ε hε).mono fun n hn t ↦
      (by simpa only [dist_eq_norm, sub_apply] using (g - u n).norm_apply_le_norm t :
        dist (g t) (u n t) ≤ dist g (u n)).trans_lt (by simpa only [dist_comm] using hn)).continuous
      ((Eventually.of_forall fun n ↦ hu n).frequently)

/-- Completeness of `{g : BVFunctionIcc a b | Continuous g}` under `‖·‖_{BV}`. -/
instance instCompleteSpaceContinuous (a b : ℝ) :
    CompleteSpace {g : BVFunctionIcc a b | Continuous g} :=
  (isClosed_continuous a b).completeSpace_coe

end BVFunctionIcc

end BoundedVariationSpace

/-! ### 2. Exact Graph Dimensions `dim_H = dim_B = dim_P = 1` for Bounded-Variation Functions -/

namespace Metric

open _root_.Metric

section BoundedVariationGraphDimension

/-- Variation-arc-length coordinate `p ↦ (p.1 - a) + variationOnFromTo g (Set.Icc a b) a p.1` is
`1`-antilipschitz on `Set.graphOn g (Set.Icc a b)` for any metric-space-valued function `g` of
bounded variation on `Set.Icc a b` (`a ≤ b`). -/
theorem antilipschitzOnWith_graphVariationProj {Y : Type*} [MetricSpace Y] {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Y} (hg : BoundedVariationOn g (Icc a b)) :
    AntilipschitzOnWith 1 (fun p : ℝ × Y ↦ (p.1 - a) + variationOnFromTo g (Icc a b) a p.1)
      (Set.graphOn g (Icc a b)) := by
  have hle_ordered {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht : t₁ ≤ t₂) :
      dist (t₁, g t₁) (t₂, g t₂) ≤ dist ((t₁ - a) + variationOnFromTo g (Icc a b) a t₁)
        ((t₂ - a) + variationOnFromTo g (Icc a b) a t₂) := by
    have hdiff : ((t₂ - a) + variationOnFromTo g (Icc a b) a t₂) -
        ((t₁ - a) + variationOnFromTo g (Icc a b) a t₁) =
        (t₂ - t₁) + variationOnFromTo g (Icc a b) t₁ t₂ := by
      linarith [variationOnFromTo.sub_right hg.locallyBoundedVariationOn
        (left_mem_Icc.mpr hab) ht₂ ht₁]
    have hvar_nn := variationOnFromTo.nonneg_of_le g (Icc a b) ht
    have hg_dist : dist (g t₁) (g t₂) ≤ variationOnFromTo g (Icc a b) t₁ t₂ := by
      rw [variationOnFromTo.eq_of_le g (Icc a b) ht]
      exact (hg.mono inter_subset_left).dist_le ⟨ht₁, le_rfl, ht⟩ ⟨ht₂, ht, le_rfl⟩
    rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr ht),
      dist_comm ((t₁ - a) + _), Real.dist_eq, hdiff,
      abs_of_nonneg (add_nonneg (sub_nonneg.mpr ht) hvar_nn)]
    exact max_le (by linarith) (by linarith)
  refine AntilipschitzOnWith.of_le_mul_dist fun p₁ ⟨t₁, ht₁, hp₁⟩ p₂ ⟨t₂, ht₂, hp₂⟩ ↦ ?_
  subst hp₁ hp₂; rw [NNReal.coe_one, one_mul]
  rcases le_total t₁ t₂ with ht | ht
  · exact hle_ordered ht₁ ht₂ ht
  · rw [dist_comm (t₁, g t₁), dist_comm ((t₁ - a) + _)]; exact hle_ordered ht₂ ht₁ ht

/-- Every function `g : ℝ → Y` of bounded variation on a non-degenerate closed interval `[a, b]`
(`a < b`) into a metric space `Y` has graph Hausdorff dimension `1`, exact box-counting dimension
`1`, and packing dimension `1`. -/
theorem dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn {Y : Type*} [MetricSpace Y]
    {a b : ℝ} (hab : a < b) {g : ℝ → Y} (hg : BoundedVariationOn g (Icc a b)) :
    dimH (Set.graphOn g (Icc a b)) = 1 ∧ HasBoxDim (Set.graphOn g (Icc a b)) 1 ∧
      packingDim (Set.graphOn g (Icc a b)) = 1 := by
  classical
  let J := Icc a b; let G := Set.graphOn g J
  let φ : ℝ × Y → ℝ := fun p ↦ (p.1 - a) + variationOnFromTo g J a p.1
  let S := φ '' G; let L : ℝ := (b - a) + variationOnFromTo g J a b
  have hanti : AntilipschitzOnWith 1 φ G := antilipschitzOnWith_graphVariationProj hab.le hg
  let ψ : ℝ → ℝ × Y := fun r ↦ if hr : r ∈ S then hr.choose else (a, g a)
  have hψ_mem {r : ℝ} (hr : r ∈ S) : ψ r ∈ G := by
    simp only [ψ, dite_eq_left hr]; exact hr.choose_spec.1
  have hφψ {r : ℝ} (hr : r ∈ S) : φ (ψ r) = r := by
    simp only [ψ, dite_eq_left hr]; exact hr.choose_spec.2
  have hψ_lip : LipschitzOnWith 1 ψ S := LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ by
    simpa only [hφψ hr₁, hφψ hr₂] using hanti.le_mul_dist (hψ_mem hr₁) (hψ_mem hr₂)
  have hψ_img : ψ '' S = G := Subset.antisymm (by rintro _ ⟨r, hr, rfl⟩; exact hψ_mem hr)
    fun p hp ↦ ⟨φ p, mem_image_of_mem φ hp, dist_le_zero.mp (by
      simpa only [NNReal.coe_one, one_mul, hφψ (mem_image_of_mem φ hp), dist_self] using
        hanti.le_mul_dist (hψ_mem (mem_image_of_mem φ hp)) hp)⟩
  have hS_sub : S ⊆ Icc 0 L := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨add_nonneg (sub_nonneg.mpr ht.1) (variationOnFromTo.nonneg_of_le g J ht.1),
      add_le_add (sub_le_sub_right ht.2 a) (variationOnFromTo.monotoneOn
        hg.locallyBoundedVariationOn (left_mem_Icc.mpr hab.le) ht (right_mem_Icc.mpr hab.le) ht.2)⟩
  have hupper_le : upperBoxDim G ≤ 1 :=
    (hψ_img ▸ LipschitzOnWith.upperBoxDim_image_le hψ_lip).trans
      ((upperBoxDim_mono hS_sub).trans_eq (upperBoxDim_Icc_eq_one
      (add_pos_of_pos_of_nonneg (sub_pos.mpr hab) (variationOnFromTo.nonneg_of_le g J hab.le))))
  have h1 : 1 ≤ dimH G := one_le_dimH_graphOn_Icc hab g
  have h2 : dimH G ≤ lowerBoxDim G := dimH_le_lowerBoxDim G
  have h3 : lowerBoxDim G ≤ upperBoxDim G := lowerBoxDim_le_upperBoxDim G
  exact ⟨le_antisymm ((h2.trans h3).trans hupper_le) h1,
    ⟨le_antisymm (h3.trans hupper_le) (h1.trans h2),
      le_antisymm hupper_le ((h1.trans h2).trans h3)⟩,
    le_antisymm ((packingDim_le_upperBoxDim G).trans hupper_le) (h1.trans (dimH_le_packingDim G))⟩

end BoundedVariationGraphDimension

end Metric

/-! ### 3. Bounded-Variation Stability and Graph Dimension `1` of `f^α` -/

namespace Dynamics

open _root_.Dynamics

section AlphaBVNorm

/-- Maximum scaling bounded-variation norm `‖α‖_{BV} := max_{k ∈ Fin M} ‖α_k‖_{BV}` over
`[x₀, x_M]`. -/
@[expose] noncomputable def alphaBVNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) : ℝ :=
  ↑(Finset.univ.sup fun k : Fin M ↦ Real.toNNReal (bvNormIcc (x 0) (x (Fin.last M)) (α k)))
theorem alphaBVNorm_def {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) :
    alphaBVNorm x α = ↑(Finset.univ.sup fun k : Fin M ↦
      Real.toNNReal (bvNormIcc (x 0) (x (Fin.last M)) (α k))) := rfl
/-- `Dynamics.alphaBVNorm` is always nonnegative. -/
theorem alphaBVNorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) :
    0 ≤ alphaBVNorm x α := NNReal.coe_nonneg _
/-- Each component norm `bvNormIcc (x 0) (x (Fin.last M)) (α k)` is bounded by `alphaBVNorm x α`. -/
theorem bvNormIcc_le_alphaBVNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) (k : Fin M) :
    bvNormIcc (x 0) (x (Fin.last M)) (α k) ≤ alphaBVNorm x α := by
  rw [alphaBVNorm_def]
  have hle := Finset.le_sup (f := fun j : Fin M ↦
    Real.toNNReal (bvNormIcc (x 0) (x (Fin.last M)) (α j))) (Finset.mem_univ k)
  exact (le_max_left _ 0).trans ((Real.coe_toNNReal' _).symm.trans_le (NNReal.coe_le_coe.mpr hle))
/-- Pointwise bound `‖α k t‖ ≤ alphaBVNorm x α` on `[x₀, x_M]` under `BoundedVariationOn`. -/
theorem norm_alpha_le_alphaBVNorm {M : ℕ} {x : Fin (M + 1) → ℝ} {α : Fin M → ℝ → ℂ}
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M)))) (k : Fin M)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) : ‖α k t‖ ≤ alphaBVNorm x α :=
  (norm_le_bvNormIcc (hαbv k) ht).trans (bvNormIcc_le_alphaBVNorm x α k)
/-- For strictly increasing nodes `x` and continuous bounded-variation scaling functions `α k`,
`alphaSupNorm x α ≤ alphaBVNorm x α`. -/
theorem alphaSupNorm_le_alphaBVNorm {M : ℕ} {x : Fin (M + 1) → ℝ} {α : Fin M → ℝ → ℂ}
    (hx : StrictMono x) (hαc : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M)))) :
    alphaSupNorm x α ≤ alphaBVNorm x α := by
  rw [alphaSupNorm_def, alphaBVNorm_def, NNReal.coe_le_coe]
  exact Finset.sup_mono_fun fun k _ ↦
    Real.toNNReal_mono (supNormOn_le_bvNormIcc (hx.monotone (Fin.zero_le _)) (hαc k) (hαbv k))
/-- Smallness `alphaBVNorm x α < 1 / (2 * M)` (`[NeZero M]`) automatically implies strict vertical
contractivity `‖α k t‖ < 1` on `[x₀, x_M]`, constructing `Dynamics.IsAlphaFractalData`. -/
theorem isAlphaFractalData_of_alphaBVNorm_lt {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (hx : StrictMono x)
    (hf_cont : ContinuousOn f (Icc (x 0) (x (Fin.last M))))
    (hb_cont : ContinuousOn b (Icc (x 0) (x (Fin.last M))))
    (hb0 : b (x 0) = f (x 0)) (hbM : b (x (Fin.last M)) = f (x (Fin.last M)))
    (hαc : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x α < 1 / (2 * (M : ℝ))) : IsAlphaFractalData x f b α := by
  refine ⟨hx, hf_cont, hb_cont, hb0, hbM, hαc, fun k t ht ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  exact ((norm_alpha_le_alphaBVNorm hαbv k ht).trans_lt hαn).trans
    (by rw [div_lt_one (by positivity)]; linarith)

end AlphaBVNorm

section AlphaFractalBoundedVariation

private lemma eVariationOn_subinterval_sum {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : Monotone x)
    (u : ℝ → ℂ) : (∑ k : Fin M, eVariationOn u (Icc (x k.castSucc) (x k.succ))) =
      eVariationOn u (Icc (x 0) (x (Fin.last M))) := by
  let I : ℕ → ℝ := fun i ↦ x ⟨min i M, Nat.lt_succ_of_le (min_le_right i M)⟩
  have hI : Monotone I := fun i j hij ↦ hx (Fin.mk_le_mk.mpr (min_le_min_right M hij))
  have h0 : I 0 = x 0 := congrArg x (Fin.ext (Nat.zero_min M))
  have hM : I M = x (Fin.last M) := congrArg x (Fin.ext (min_self M))
  have hcongr : (∑ k : Fin M, eVariationOn u (Icc (x k.castSucc) (x k.succ))) =
      ∑ k : Fin M, eVariationOn u (Icc (I k.1) (I (k.1 + 1))) := Finset.sum_congr rfl fun k _ ↦ by
    have hk0 : I k.1 = x k.castSucc := congrArg x (Fin.ext (min_eq_left k.isLt.le))
    have hk1 : I (k.1 + 1) = x k.succ :=
      congrArg x (Fin.ext (min_eq_left (Nat.succ_le_of_lt k.isLt)))
    rw [hk0, hk1]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ eVariationOn u (Icc (I i) (I (i + 1)))),
    eVariationOn.sum' u hI, h0, hM]

private lemma eVariationOn_comp_fifSubInvMap {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (k : Fin M) (w : ℝ → ℂ) :
    eVariationOn (w ∘ fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ)) =
      eVariationOn w (Icc (x 0) (x (Fin.last M))) := by
  have hmono : MonotoneOn (fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ)) := fun s _ t _ hst ↦ by
    rw [fifSubInvMap_apply, fifSubInvMap_apply]
    exact add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hst _) (fifScaleCoeff_pos hx k).le) _
  rw [eVariationOn.comp_eq_of_monotoneOn w (fifSubInvMap x k) hmono, ← image_fifSubMap_Icc hx k,
    ← image_comp, fifSubInvMap_comp_fifSubMap hx k, image_id]

private lemma eVariationOn_mul_le_of_norm_le_complex {u v : ℝ → ℂ} {s : Set ℝ} {Cu Cv : ℝ}
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hu : ∀ t ∈ s, ‖u t‖ ≤ Cu) (hv : ∀ t ∈ s, ‖v t‖ ≤ Cv) :
    eVariationOn (u * v) s ≤
      ENNReal.ofReal Cu * eVariationOn v s + ENNReal.ofReal Cv * eVariationOn u s := by
  refine iSup_le fun ⟨n, p, hp_mono, hp_mem⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist ((u * v) (p (i + 1))) ((u * v) (p i)) ≤
        ∑ i ∈ Finset.range n, (ENNReal.ofReal Cu * edist (v (p (i + 1))) (v (p i)) +
          ENNReal.ofReal Cv * edist (u (p (i + 1))) (u (p i))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_mul hCu, ← ENNReal.ofReal_mul hCv,
        ← ENNReal.ofReal_add (mul_nonneg hCu dist_nonneg) (mul_nonneg hCv dist_nonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Pi.mul_apply, Pi.mul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show u (p (i + 1)) * v (p (i + 1)) - u (p i) * v (p i) =
          u (p (i + 1)) * (v (p (i + 1)) - v (p i)) + (u (p (i + 1)) - u (p i)) * v (p i) by ring]
      refine ((norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hu _ (hp_mem _)) (norm_nonneg _)) ?_)
      rw [mul_comm Cv]; exact mul_le_mul_of_nonneg_left (hv _ (hp_mem _)) (norm_nonneg _)
    _ ≤ ENNReal.ofReal Cu * eVariationOn v s + ENNReal.ofReal Cv * eVariationOn u s := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      gcongr <;> exact eVariationOn.sum_le hp_mono hp_mem

private def bvEndpointInterpSet {M : ℕ} (x : Fin (M + 1) → ℝ) (hx : StrictMono x) (f : ℝ → ℂ) :
    Set (BVFunctionIcc (x 0) (x (Fin.last M))) :=
  {g | Continuous g ∧ g ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ = f (x 0) ∧
    g ⟨x (Fin.last M), right_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ = f (x (Fin.last M))}

private instance completeSpace_bvEndpointInterpSet {M : ℕ} (x : Fin (M + 1) → ℝ)
    (hx : StrictMono x) (f : ℝ → ℂ) : CompleteSpace (bvEndpointInterpSet x hx f) := by
  have heval (p : Icc (x 0) (x (Fin.last M))) :
      Continuous (fun g : BVFunctionIcc (x 0) (x (Fin.last M)) ↦ g p) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← BVFunctionIcc.sub_apply] using
        (g₁ - g₂).norm_apply_le_norm p).continuous
  exact ((BVFunctionIcc.isClosed_continuous _ _).inter
    ((isClosed_eq (heval _) continuous_const).inter
      (isClosed_eq (heval _) continuous_const))).completeSpace_coe

private noncomputable def bvExtend {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) (t : ℝ) : ℂ :=
  g.1 (projIcc (x 0) (x (Fin.last M)) (h.strictMono.monotone (Fin.zero_le _)) t)
private lemma bvExtend_of_mem {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ}
    (h : IsAlphaFractalData x f b α) (g : bvEndpointInterpSet x h.strictMono f) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) : bvExtend h g t = g.1 ⟨t, ht⟩ := by
  simp only [bvExtend, projIcc_of_mem _ ht]
private lemma continuous_bvExtend {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) : Continuous (bvExtend h g) :=
  g.2.1.comp continuous_projIcc
private lemma boundedVariationOn_bvExtend {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) :
    BoundedVariationOn (bvExtend h g) (Icc (x 0) (x (Fin.last M))) := by
  rw [BoundedVariationOn, ← BVFunctionIcc.eVariationOn_domRestrict_eq,
    show (Icc (x 0) (x (Fin.last M))).domRestrict (bvExtend h g) = ⇑g.1 from
      funext fun t ↦ bvExtend_of_mem h g t.2]
  exact g.1.boundedVariationOn

private noncomputable def alphaBVBranch {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) (k : Fin M) (u : ℝ) : ℂ :=
  f u + α k (fifSubInvMap x k u) * (bvExtend h g (fifSubInvMap x k u) - b (fifSubInvMap x k u))
private lemma alphaBVBranch_castSucc {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) (k : Fin M) :
    alphaBVBranch h g k (x k.castSucc) = f (x k.castSucc) := by
  simp only [alphaBVBranch, fifSubInvMap_castSucc,
    bvExtend_of_mem h g (left_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))),
    g.2.2.1, h.base_first, sub_self, mul_zero, add_zero]
private lemma alphaBVBranch_succ {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) (k : Fin M) :
    alphaBVBranch h g k (x k.succ) = f (x k.succ) := by
  simp only [alphaBVBranch, fifSubInvMap_succ h.strictMono k,
    bvExtend_of_mem h g (right_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))),
    g.2.2.2, h.base_last, sub_self, mul_zero, add_zero]
private lemma alphaBVBranch_overlap {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) {i j : Fin M} {u : ℝ}
    (hi : u ∈ Icc (x i.castSucc) (x i.succ)) (hj : u ∈ Icc (x j.castSucc) (x j.succ)) :
    alphaBVBranch h g i u = alphaBVBranch h g j u := by
  have hlt {p q : Fin M} (hpq : p < q) (hp : u ∈ Icc (x p.castSucc) (x p.succ))
      (hq : u ∈ Icc (x q.castSucc) (x q.succ)) :
      alphaBVBranch h g p u = alphaBVBranch h g q u := by
    have hxp_le : x p.succ ≤ x q.castSucc := h.strictMono.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hpq
    have hup : u = x p.succ := le_antisymm hp.2 (hxp_le.trans hq.1)
    have huq : u = x q.castSucc := le_antisymm (hp.2.trans hxp_le) hq.1
    rw [hup, alphaBVBranch_succ, hup.symm.trans huq, ← alphaBVBranch_castSucc h g q, ← huq]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

private lemma continuousOn_alphaBVBranch {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) (k : Fin M) :
    ContinuousOn (alphaBVBranch h g k) (Icc (x k.castSucc) (x k.succ)) := by
  have hsub : Icc (x k.castSucc) (x k.succ) ⊆ Icc (x 0) (x (Fin.last M)) :=
    Icc_subset_Icc (h.strictMono.monotone (Fin.zero_le _)) (h.strictMono.monotone (Fin.le_last _))
  have hpinv : ContinuousOn (fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ)) :=
    (continuous_fifSubInvMap x k).continuousOn
  have hmaps : MapsTo (fifSubInvMap x k) (Icc (x k.castSucc) (x k.succ))
      (Icc (x 0) (x (Fin.last M))) := fun u hu ↦ by
    rw [← image_fifSubMap_Icc h.strictMono k] at hu; rcases hu with ⟨t, ht, rfl⟩
    rwa [fifSubInvMap_fifSubMap h.strictMono k t]
  exact (h.continuousOn_germ.mono hsub).add
    (((h.continuousOn_scale k).comp hpinv hmaps).mul
      (((continuous_bvExtend h g).comp_continuousOn hpinv).sub
        (h.continuousOn_base.comp hpinv hmaps)))

private lemma boundedVariationOn_alphaBVBranch {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (g : bvEndpointInterpSet x h.strictMono f) (k : Fin M) :
    BoundedVariationOn (alphaBVBranch h g k) (Icc (x k.castSucc) (x k.succ)) := by
  have hsub : Icc (x k.castSucc) (x k.succ) ⊆ Icc (x 0) (x (Fin.last M)) :=
    Icc_subset_Icc (h.strictMono.monotone (Fin.zero_le _)) (h.strictMono.monotone (Fin.le_last _))
  refine _root_.BoundedVariationOn.add (hf_bv.mono hsub) ?_
  change BoundedVariationOn ((α k * (bvExtend h g - b)) ∘ fifSubInvMap x k) _
  rw [BoundedVariationOn, eVariationOn_comp_fifSubInvMap h.strictMono k]
  exact _root_.BoundedVariationOn.smul (hαbv k)
    (_root_.BoundedVariationOn.sub (boundedVariationOn_bvExtend h g) hb_bv)

private noncomputable def alphaBVGlued {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) : ℝ → ℂ :=
  Set.piecewiseCover (fun k : Fin M ↦ Icc (x k.castSucc) (x k.succ)) (alphaBVBranch h g) f
private lemma alphaBVGlued_of_mem {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (g : bvEndpointInterpSet x h.strictMono f) {k : Fin M} {u : ℝ}
    (hu : u ∈ Icc (x k.castSucc) (x k.succ)) : alphaBVGlued h g u = alphaBVBranch h g k u :=
  Set.piecewiseCover_of_mem (fun _ _ _ hi hj ↦ alphaBVBranch_overlap h g hi hj) hu

private noncomputable def alphaBVOpr {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (g : bvEndpointInterpSet x h.strictMono f) : bvEndpointInterpSet x h.strictMono f := by
  have hcont : ContinuousOn (alphaBVGlued h g) (Icc (x 0) (x (Fin.last M))) := by
    rw [← iUnion_Icc_eq_Icc h.strictMono.monotone]
    exact Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc)
      (fun _ _ _ hi hj ↦ alphaBVBranch_overlap h g hi hj) (continuousOn_alphaBVBranch h g)
  have hbv : BoundedVariationOn (alphaBVGlued h g) (Icc (x 0) (x (Fin.last M))) := by
    rw [BoundedVariationOn, ← eVariationOn_subinterval_sum h.strictMono.monotone]
    have hcongr : (∑ k : Fin M, eVariationOn (alphaBVGlued h g) (Icc (x k.castSucc) (x k.succ))) =
        ∑ k : Fin M, eVariationOn (alphaBVBranch h g k) (Icc (x k.castSucc) (x k.succ)) :=
      Finset.sum_congr rfl fun k _ ↦ eVariationOn.eq_of_eqOn fun _ hu ↦ alphaBVGlued_of_mem h g hu
    rw [hcongr]
    exact (ENNReal.sum_lt_top.mpr fun k _ ↦
      (boundedVariationOn_alphaBVBranch h hf_bv hb_bv hαbv g k).lt_top).ne
  let k₀ : Fin M := ⟨0, NeZero.pos M⟩; have hk₀ : k₀.castSucc = 0 := rfl
  have hgl0 : alphaBVGlued h g (x 0) = f (x 0) :=
    (alphaBVGlued_of_mem h g (k := k₀) ⟨by rw [hk₀], (h.strictMono k₀.castSucc_lt_succ).le⟩).trans
      (by rw [← hk₀, alphaBVBranch_castSucc])
  let kL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
  have hkL : kL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
  have hglM : alphaBVGlued h g (x (Fin.last M)) = f (x (Fin.last M)) :=
    (alphaBVGlued_of_mem h g (k := kL) ⟨hkL ▸ (h.strictMono kL.castSucc_lt_succ).le,
      by rw [hkL]⟩).trans (by rw [← hkL, alphaBVBranch_succ])
  exact ⟨BVFunctionIcc.ofFunction (alphaBVGlued h g) hbv,
    continuousOn_iff_continuous_domRestrict.mp hcont, hgl0, hglM⟩

private lemma contractingWith_alphaBVOpr {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x α < 1 / (2 * (M : ℝ))) :
    ContractingWith (Real.toNNReal (2 * (M : ℝ) * alphaBVNorm x α))
      (alphaBVOpr h hf_bv hb_bv hαbv) := by
  let J := Icc (x 0) (x (Fin.last M))
  have hle : x 0 ≤ x (Fin.last M) := h.strictMono.monotone (Fin.zero_le _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK_lt : 2 * (M : ℝ) * alphaBVNorm x α < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))).mp hαn]
  refine ⟨Real.toNNReal_lt_one.mpr hK_lt, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (mul_nonneg (by positivity) (alphaBVNorm_nonneg x α))]
  let dExt : ℝ → ℂ := bvExtend h g₁ - bvExtend h g₂
  have hd_var_enn : eVariationOn dExt J = eVariationOn (g₁.1 - g₂.1) univ := by
    rw [← BVFunctionIcc.eVariationOn_domRestrict_eq, show J.domRestrict dExt = ⇑(g₁.1 - g₂.1) from
      funext fun ⟨t, ht⟩ ↦ by simp only [dExt, Set.domRestrict_apply, Pi.sub_apply,
        bvExtend_of_mem h g₁ ht, bvExtend_of_mem h g₂ ht, BVFunctionIcc.sub_apply]]
  have hd_bv : BoundedVariationOn dExt J := by
    rw [BoundedVariationOn, hd_var_enn]; exact (g₁.1 - g₂.1).boundedVariationOn
  have hd_dist : dist g₁ g₂ = (g₁.1 - g₂.1).variation := by
    rw [Subtype.dist_eq, dist_eq_norm, BVFunctionIcc.norm_eq_of_le hle, BVFunctionIcc.sub_apply,
      g₁.2.2.1, g₂.2.2.1, sub_self, norm_zero, zero_add]
  have hd_norm {t : ℝ} (ht : t ∈ J) : ‖dExt t‖ ≤ dist g₁ g₂ := by
    rw [show dExt t = (g₁.1 - g₂.1) ⟨t, ht⟩ by simp only [dExt, Pi.sub_apply,
      bvExtend_of_mem h g₁ ht, bvExtend_of_mem h g₂ ht, BVFunctionIcc.sub_apply],
      Subtype.dist_eq, dist_eq_norm]
    exact (g₁.1 - g₂.1).norm_apply_le_norm ⟨t, ht⟩
  let T₁ := alphaBVOpr h hf_bv hb_bv hαbv g₁; let T₂ := alphaBVOpr h hf_bv hb_bv hαbv g₂
  have hT_dist : dist T₁ T₂ = (eVariationOn (alphaBVGlued h g₁ - alphaBVGlued h g₂) J).toReal := by
    rw [Subtype.dist_eq, dist_eq_norm, BVFunctionIcc.norm_eq_of_le hle, BVFunctionIcc.sub_apply,
      T₁.2.2.1, T₂.2.2.1, sub_self, norm_zero, zero_add, BVFunctionIcc.variation_def,
      ← show J.domRestrict (alphaBVGlued h g₁ - alphaBVGlued h g₂) = ⇑(T₁.1 - T₂.1) from rfl,
      BVFunctionIcc.eVariationOn_domRestrict_eq]
  have hsum_eq : eVariationOn (alphaBVGlued h g₁ - alphaBVGlued h g₂) J =
      ∑ k : Fin M, eVariationOn (α k * dExt) J := by
    rw [← eVariationOn_subinterval_sum h.strictMono.monotone]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eVariationOn.eq_of_eqOn (f' := (α k * dExt) ∘ fifSubInvMap x k) fun u hu ↦ by
      simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply, alphaBVGlued_of_mem h g₁ hu,
        alphaBVGlued_of_mem h g₂ hu, alphaBVBranch, dExt]; ring,
      eVariationOn_comp_fifSubInvMap h.strictMono k]
  have hterm_ne_top (k : Fin M) : eVariationOn (α k * dExt) J ≠ ⊤ :=
    _root_.BoundedVariationOn.smul (hαbv k) hd_bv
  have hterm_le (k : Fin M) :
      (eVariationOn (α k * dExt) J).toReal ≤ (2 * alphaBVNorm x α) * dist g₁ g₂ := by
    have h1 : ENNReal.ofReal (alphaBVNorm x α) * eVariationOn dExt J ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd_bv
    have h2 : ENNReal.ofReal (dist g₁ g₂) * eVariationOn (α k) J ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hαbv k)
    have hmul : eVariationOn (α k * dExt) J ≤ ENNReal.ofReal (alphaBVNorm x α) *
        eVariationOn dExt J + ENNReal.ofReal (dist g₁ g₂) * eVariationOn (α k) J :=
      eVariationOn_mul_le_of_norm_le_complex (alphaBVNorm_nonneg x α) dist_nonneg
        (fun t ht ↦ norm_alpha_le_alphaBVNorm hαbv k ht) (fun t ht ↦ hd_norm ht)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hmul
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (alphaBVNorm_nonneg x α), ENNReal.toReal_ofReal dist_nonneg,
      hd_var_enn, ← BVFunctionIcc.variation_def, ← hd_dist,
      show (eVariationOn (α k) J).toReal = totalVariationIcc (x 0) (x (Fin.last M)) (α k) from rfl]
        at htr
    linarith [mul_le_mul_of_nonneg_left ((totalVariationIcc_le_bvNormIcc _ _ _).trans
      (bvNormIcc_le_alphaBVNorm x α k)) (dist_nonneg (x := g₁) (y := g₂))]
  rw [hT_dist, hsum_eq, ENNReal.toReal_sum fun k _ ↦ hterm_ne_top k]
  calc (∑ k : Fin M, (eVariationOn (α k * dExt) J).toReal)
      ≤ ∑ _ : Fin M, (2 * alphaBVNorm x α) * dist g₁ g₂ := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = 2 * (M : ℝ) * alphaBVNorm x α * dist g₁ g₂ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Bounded-variation stability of `Dynamics.alphaFractal`: if `f`, `b`, and every scaling function
`α k` have bounded variation on `J = [x₀, x_M]` and `alphaBVNorm x α < 1 / (2 * M)`, then
`alphaFractal h` has bounded variation on `J`. -/
theorem boundedVariationOn_alphaFractal {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x α < 1 / (2 * (M : ℝ))) :
    BoundedVariationOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) := by
  let : Nonempty (bvEndpointInterpSet x h.strictMono f) :=
    ⟨⟨BVFunctionIcc.ofFunction f hf_bv,
      continuousOn_iff_continuous_domRestrict.mp h.continuousOn_germ, rfl, rfl⟩⟩
  have hcontr := contractingWith_alphaBVOpr h hf_bv hb_bv hαbv hαn
  let gFix := ContractingWith.fixedPoint (alphaBVOpr h hf_bv hb_bv hαbv) hcontr
  have hfix : alphaBVOpr h hf_bv hb_bv hαbv gFix = gFix :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  refine (boundedVariationOn_bvExtend h gFix).congr
    ((eqOn_alphaFractal_iff h (continuous_bvExtend h gFix).continuousOn).mpr fun k t ht ↦ ?_)
  have hmem_sub : fifSubMap x k t ∈ Icc (x k.castSucc) (x k.succ) :=
    (image_fifSubMap_Icc h.strictMono k) ▸ mem_image_of_mem _ ht
  have hmem_J : fifSubMap x k t ∈ Icc (x 0) (x (Fin.last M)) :=
    ⟨(h.strictMono.monotone (Fin.zero_le _)).trans hmem_sub.1,
      hmem_sub.2.trans (h.strictMono.monotone (Fin.le_last _))⟩
  have hpt : alphaBVGlued h gFix (fifSubMap x k t) = gFix.1 ⟨fifSubMap x k t, hmem_J⟩ :=
    congrArg (fun w : bvEndpointInterpSet x h.strictMono f ↦ w.1 ⟨fifSubMap x k t, hmem_J⟩) hfix
  rw [bvExtend_of_mem h gFix hmem_J, ← hpt, alphaBVGlued_of_mem h gFix hmem_sub, alphaBVBranch,
    fifSubInvMap_fifSubMap h.strictMono k t]

/-- If `f, b ∈ C(J, ℂ) ∩ BV(J, ℂ)` and `α k ∈ C(J, ℂ) ∩ BV(J, ℂ)` satisfy
`alphaBVNorm x α < 1 / (2 * M)` on `J = [x₀, x_M]` (`[NeZero M]`), then `f^α ∈ C(J, ℂ) ∩ BV(J, ℂ)`
and its graph over `J` has Hausdorff dimension `1`, exact box-counting dimension `1`, and packing
dimension `1`. -/
theorem boundedVariationOn_and_dim_alphaFractal {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ}
    {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x α < 1 / (2 * (M : ℝ))) :
    (ContinuousOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) ∧
        BoundedVariationOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) ∧
      dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) = 1 ∧
      Metric.HasBoxDim (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) 1 ∧
      Metric.packingDim (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) = 1 := by
  have hbv := boundedVariationOn_alphaFractal h hf_bv hb_bv hαbv hαn
  exact ⟨⟨continuousOn_alphaFractal h, hbv⟩,
    Metric.dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn
      (h.strictMono (Fin.lt_def.mpr (NeZero.pos M))) hbv⟩

/-- Direct formulation constructing `Dynamics.IsAlphaFractalData` from `alphaBVNorm x α < 1 / (2 M)`
without requiring a separate pointwise `‖α k t‖ < 1` hypothesis. -/
theorem boundedVariationOn_and_dim_alphaFractal_of_alphaBVNorm_lt {M : ℕ} [NeZero M]
    {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (hx : StrictMono x)
    (hf_cont : ContinuousOn f (Icc (x 0) (x (Fin.last M))))
    (hb_cont : ContinuousOn b (Icc (x 0) (x (Fin.last M))))
    (hb0 : b (x 0) = f (x 0)) (hbM : b (x (Fin.last M)) = f (x (Fin.last M)))
    (hαc : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x α < 1 / (2 * (M : ℝ))) :
    let h := isAlphaFractalData_of_alphaBVNorm_lt hx hf_cont hb_cont hb0 hbM hαc hαbv hαn
    (ContinuousOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) ∧
        BoundedVariationOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) ∧
      dimH (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) = 1 ∧
      Metric.HasBoxDim (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) 1 ∧
      Metric.packingDim (Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) = 1 :=
  boundedVariationOn_and_dim_alphaFractal
    (isAlphaFractalData_of_alphaBVNorm_lt hx hf_cont hb_cont hb0 hbM hαc hαbv hαn)
    hf_bv hb_bv hαbv hαn

/-- Real-valued reduction: when `f, b : ℝ → ℝ` and `α : Fin M → ℝ → ℝ` are real-valued continuous
functions of bounded variation on `J = [x₀, x_M]` with `b(x₀) = f(x₀)`, `b(x_M) = f(x_M)`, and
`alphaBVNorm x (fun k t ↦ (α k t : ℂ)) < 1 / (2 * M)`, the complex `α`-fractal function `f^α` is
real-valued on `J`, its real part belongs to `C(J, ℝ) ∩ BV(J, ℝ)`, and its planar graph in `ℝ × ℝ`
has Hausdorff, exact box-counting, and packing dimension `1`. -/
theorem boundedVariationOn_and_dim_real_alphaFractal {M : ℕ} [NeZero M]
    {x : Fin (M + 1) → ℝ} {f b : ℝ → ℝ} {α : Fin M → ℝ → ℝ} (hx : StrictMono x)
    (hf_cont : ContinuousOn f (Icc (x 0) (x (Fin.last M))))
    (hb_cont : ContinuousOn b (Icc (x 0) (x (Fin.last M))))
    (hb0 : b (x 0) = f (x 0)) (hbM : b (x (Fin.last M)) = f (x (Fin.last M)))
    (hαc : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hf_bv : BoundedVariationOn f (Icc (x 0) (x (Fin.last M))))
    (hb_bv : BoundedVariationOn b (Icc (x 0) (x (Fin.last M))))
    (hαbv : ∀ k : Fin M, BoundedVariationOn (α k) (Icc (x 0) (x (Fin.last M))))
    (hαn : alphaBVNorm x (fun k t ↦ (α k t : ℂ)) < 1 / (2 * (M : ℝ))) :
    let h := isAlphaFractalData_of_alphaBVNorm_lt hx
      (Complex.continuous_ofReal.comp_continuousOn hf_cont)
      (Complex.continuous_ofReal.comp_continuousOn hb_cont)
      (congrArg Complex.ofReal hb0) (congrArg Complex.ofReal hbM)
      (fun k ↦ Complex.continuous_ofReal.comp_continuousOn (hαc k))
      (fun k ↦ Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn (hαbv k)) hαn
    (∀ t ∈ Icc (x 0) (x (Fin.last M)), (alphaFractal h t).im = 0) ∧
      ContinuousOn (fun t ↦ (alphaFractal h t).re) (Icc (x 0) (x (Fin.last M))) ∧
      BoundedVariationOn (fun t ↦ (alphaFractal h t).re) (Icc (x 0) (x (Fin.last M))) ∧
      dimH (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc (x 0) (x (Fin.last M)))) = 1 ∧
      Metric.HasBoxDim
        (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc (x 0) (x (Fin.last M)))) 1 ∧
      Metric.packingDim
        (Set.graphOn (fun t ↦ (alphaFractal h t).re) (Icc (x 0) (x (Fin.last M)))) = 1 := by
  let J := Icc (x 0) (x (Fin.last M))
  have hfC_bv : BoundedVariationOn (fun t ↦ (f t : ℂ)) J :=
    Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hf_bv
  have hbC_bv : BoundedVariationOn (fun t ↦ (b t : ℂ)) J :=
    Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hb_bv
  have hαCbv : ∀ k : Fin M, BoundedVariationOn (fun t ↦ (α k t : ℂ)) J :=
    fun k ↦ Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn (hαbv k)
  let h := isAlphaFractalData_of_alphaBVNorm_lt hx
    (Complex.continuous_ofReal.comp_continuousOn hf_cont)
    (Complex.continuous_ofReal.comp_continuousOn hb_cont)
    (congrArg Complex.ofReal hb0) (congrArg Complex.ofReal hbM)
    (fun k ↦ Complex.continuous_ofReal.comp_continuousOn (hαc k)) hαCbv hαn
  have hre_eq : EqOn (fun t ↦ ((alphaFractal h t).re : ℂ)) (alphaFractal h) J :=
    (eqOn_alphaFractal_iff h (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_alphaFractal h))).continuousOn).mpr fun k t ht ↦ by
      have heq := congrArg Complex.re (alphaFractal_fifSubMap h k ht)
      simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero] at heq
      dsimp only [Function.comp_apply]; rw [heq]; push_cast; ring
  have hre_bv : BoundedVariationOn (fun t ↦ (alphaFractal h t).re) J :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm (z₁ - z₂)).comp_boundedVariationOn
        (boundedVariationOn_alphaFractal h hfC_bv hbC_bv hαCbv hαn)
  rcases Metric.dimH_and_hasBoxDim_graphOn_Icc_of_boundedVariationOn
      (h.strictMono (Fin.lt_def.mpr (NeZero.pos M))) hre_bv with ⟨hdimH, hbox, hpack⟩
  exact ⟨fun t ht ↦ by simpa only [Complex.ofReal_im] using congrArg Complex.im (hre_eq ht).symm,
    (Complex.continuous_re.comp (continuous_alphaFractal h)).continuousOn, hre_bv, hdimH, hbox,
    hpack⟩

/-- Non-degenerate two-subinterval complex witness on `[0, 1]` (`M = 2`) with `b ≠ f`, non-constant
complex-valued scaling functions `α`, `alphaBVNorm x α < 1 / 4`, `alphaFractal h ≠ f`, bounded
variation of `alphaFractal h` on `[0, 1]`, and exact graph dimension `1`. -/
theorem exists_alphaFractal_bv_witness :
    ∃ (x : Fin 3 → ℝ) (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ) (h : IsAlphaFractalData x f b α),
      x 0 = 0 ∧ x (Fin.last 2) = 1 ∧
        BoundedVariationOn f (Icc 0 1) ∧ BoundedVariationOn b (Icc 0 1) ∧
        (∀ k : Fin 2, BoundedVariationOn (α k) (Icc 0 1)) ∧
        alphaBVNorm x α < 1 / (2 * (2 : ℝ)) ∧ ¬ EqOn b f (Icc 0 1) ∧
        (∃ t ∈ Icc (0 : ℝ) 1, (α 0 t).im ≠ 0) ∧
        ¬ EqOn (alphaFractal h) f (Icc 0 1) ∧ alphaFractal h ≠ f ∧
        BoundedVariationOn (alphaFractal h) (Icc 0 1) ∧
        dimH (Set.graphOn (alphaFractal h) (Icc 0 1)) = 1 ∧
        Metric.HasBoxDim (Set.graphOn (alphaFractal h) (Icc 0 1)) 1 := by
  let x : Fin 3 → ℝ := fun n ↦ (n : ℝ) / 2
  let f : ℝ → ℂ := fun t ↦ (t : ℂ)
  let b : ℝ → ℂ := fun t ↦ ((t ^ 2 : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I
  let α : Fin 2 → ℝ → ℂ := fun _ t ↦ (1 / 16 : ℂ) + ((t / 16 : ℝ) : ℂ) * Complex.I
  have hx : StrictMono x := fun i j hij ↦ by
    dsimp [x]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx2 : x (Fin.last 2) = 1 := by norm_num [x, Fin.last]
  have hJ_eq : Icc (x 0) (x (Fin.last 2)) = Icc 0 1 := by rw [hx0, hx2]
  have hf_bv01 : BoundedVariationOn f (Icc 0 1) :=
    Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn (BoundedVariationOn.id_Icc 0 1)
  have hsq_bv : BoundedVariationOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1) :=
    (show MonotoneOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1) from fun s hs t ht hst ↦ by
      nlinarith [hs.1, ht.1]).boundedVariationOn (C := 1) fun t ht ↦ by
        rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  have hb_bv01 : BoundedVariationOn b (Icc 0 1) := by
    have hquad_bv : BoundedVariationOn (fun t : ℝ ↦ ((t * (1 - t) : ℝ) : ℂ)) (Icc 0 1) := by
      rw [show (fun t : ℝ ↦ ((t * (1 - t) : ℝ) : ℂ)) = Complex.ofReal ∘
        ((id : ℝ → ℝ) - fun t : ℝ ↦ t ^ 2) from funext fun t ↦ by simp; ring]
      exact Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn
        (_root_.BoundedVariationOn.sub (BoundedVariationOn.id_Icc 0 1) hsq_bv)
    exact _root_.BoundedVariationOn.add
      (Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hsq_bv)
      (_root_.BoundedVariationOn.smul hquad_bv (by
        rw [BoundedVariationOn, eVariationOn.constant_on
          (subsingleton_of_forall_eq Complex.I (by rintro _ ⟨_, _, rfl⟩; rfl))]
        exact ENNReal.zero_ne_top))
  have hα_evar (k : Fin 2) : eVariationOn (α k) (Icc 0 1) ≤ ENNReal.ofReal (1 / 16) := by
    have hlip : LipschitzOnWith (1 / 16 : ℝ≥0) (α k) (Icc 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
        rw [dist_eq_norm, show α k s - α k t = (((s - t) / 16 : ℝ) : ℂ) * Complex.I by
          dsimp [α]; push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_div, Real.dist_eq]; norm_num; linarith
    simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hlip.comp_eVariationOn_le (g := id) (mapsTo_id (Icc 0 1))
  have hα_bv01 (k : Fin 2) : BoundedVariationOn (α k) (Icc 0 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hα_evar k)
  have hα_norm : alphaBVNorm x α < 1 / (2 * (2 : ℝ)) := by
    rw [alphaBVNorm_def]
    refine (NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff (by norm_num : (0 : ℝ≥0) < 1 / 4)).mpr
      fun k _ ↦ ?_)).trans_eq (by norm_num)
    rw [hx0, hx2, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (bvNormIcc_nonneg 0 1 (α k)),
      bvNormIcc_def, totalVariationIcc_def]
    have ha0 : ‖α k 0‖ = 1 / 16 := by norm_num [α]
    have htv := ENNReal.toReal_le_of_le_ofReal (by norm_num) (hα_evar k); push_cast; linarith
  have hdata : IsAlphaFractalData x f b α :=
    isAlphaFractalData_of_alphaBVNorm_lt hx (by fun_prop) (by fun_prop) (by norm_num [f, b, x])
      (by norm_num [f, b, x, Fin.last]) (fun _ ↦ by dsimp [α]; fun_prop) (hJ_eq ▸ hα_bv01) hα_norm
  rcases boundedVariationOn_and_dim_alphaFractal hdata (hJ_eq ▸ hf_bv01) (hJ_eq ▸ hb_bv01)
      (hJ_eq ▸ hα_bv01) hα_norm with ⟨⟨_, hbv_af⟩, hdimH_af, hbox_af, _⟩
  rw [hJ_eq] at hbv_af hdimH_af hbox_af
  have hmem_half : (1 / 2 : ℝ) ∈ Icc (x 0) (x (Fin.last 2)) := by rw [hJ_eq]; norm_num
  have hsub_quarter : fifSubMap x 0 (1 / 2) = 1 / 4 := by
    rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]; norm_num [x, Fin.last]
  refine ⟨x, f, b, α, hdata, hx0, hx2, hf_bv01, hb_bv01, hα_bv01, hα_norm,
    fun hbf ↦ ?_, ⟨1, by norm_num, by norm_num [α]⟩, fun haf ↦ ?_, fun heq ↦ ?_,
    hbv_af, hdimH_af, hbox_af⟩
  · have hhalf := congrArg Complex.re (hbf (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num))
    norm_num [f, b] at hhalf
  · have heval := alphaFractal_fifSubMap hdata 0 hmem_half
    have hnode1 : alphaFractal hdata (1 / 2) = f (1 / 2) := by
      simpa [show x 1 = 1 / 2 by norm_num [x]] using alphaFractal_node hdata 1
    rw [hsub_quarter, hnode1, haf (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num)] at heval
    have him := congrArg Complex.im heval; norm_num [f, b, α] at him
  · have heval := alphaFractal_fifSubMap hdata 0 hmem_half
    rw [heq, hsub_quarter] at heval
    have him := congrArg Complex.im heval; norm_num [f, b, α] at him

end AlphaFractalBoundedVariation

end Dynamics

end Papers.arxiv_2204_03622

end
