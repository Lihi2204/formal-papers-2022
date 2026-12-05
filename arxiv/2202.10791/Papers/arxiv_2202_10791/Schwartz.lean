module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Papers.arxiv_2202_10791.Defs

import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Schwartz Spaces and Tempered Distributions on $\mathbb{Z}^n$ and Phase Space

This module defines the discrete Schwartz space $\mathcal{S}(\mathbb{Z}^n)$ and its topological
dual $\mathcal{S}'(\mathbb{Z}^n)$ equipped with the canonical seminorm topology
$p_j(g) = \sup_{k \in \mathbb{Z}^n} (1 + |k|)^j |g(k)|$, as well as the phase-space Schwartz space
$\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ and its dual
$\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$.

## Main declarations

* `Papers.arxiv_2202_10791.SchwartzSeq`: $\mathcal{S}(\mathbb{Z}^n)$ with locally convex
  seminorm topology `schwartzSeminormFamily` (`WithSeminorms`).
* `Papers.arxiv_2202_10791.SchwartzDual`: tempered distributions.
* `Papers.arxiv_2202_10791.stdWindow`: standard Kronecker window $\delta_0$.
* `Papers.arxiv_2202_10791.SchwartzSeq.toEllP`, `Papers.arxiv_2202_10791.SchwartzDual.ofEllP`,
  `Papers.arxiv_2202_10791.SchwartzSeq.transCLM`, `Papers.arxiv_2202_10791.SchwartzSeq.modCLM`,
  `Papers.arxiv_2202_10791.SchwartzSeq.conjCLM`: canonical continuous embeddings and operators.
* `Papers.arxiv_2202_10791.SchwartzPhase`, `Papers.arxiv_2202_10791.SchwartzPhaseDual`,
  `Papers.arxiv_2202_10791.stdPhaseWindow`: phase-space Schwartz space, dual, and standard
  window $\delta_0 \otimes 1$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 2 (`main.tex:164-169`): $\mathcal{S}(\mathbb{Z}^n)$, seminorms $p_j$,
    $\mathcal{S}'(\mathbb{Z}^n)$.
  * Sections 3--4 (`main.tex:327, 504, 580`): $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$
    windows.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2202_10791

/-! ### 1. Summability Helper on $\mathbb{Z}^n$ -/

section LatticeDecay

private lemma one_add_l1NormReal_pos {n : ℕ} (k : Lat n) : 0 < 1 + l1NormReal k := by
  linarith [l1NormReal_nonneg k]

theorem summable_inv_one_add_l1NormReal_pow (n : ℕ) :
    Summable fun k : Lat n ↦ ((1 + l1NormReal k) ^ (n + 1))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have hk := one_add_l1NormReal_pos k; positivity) (fun k ↦ ?_)
    (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n))
  rw [Fintype.card_fin]
  have hk := one_add_l1NormReal_pos k
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
  have hle : ‖k‖ ≤ l1NormReal k := by
    rw [pi_norm_le_iff_of_nonneg (l1NormReal_nonneg k)]
    intro i
    rw [Int.norm_eq_abs, l1NormReal_def]
    exact Finset.single_le_sum (f := fun j ↦ |(k j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  linarith

private lemma one_add_l1NormReal_le_prod {n : ℕ} (k m : Lat n) :
    1 + l1NormReal (k + m) ≤ (1 + l1NormReal k) * (1 + l1NormReal m) := by
  have hk := l1NormReal_nonneg k
  have hm := l1NormReal_nonneg m
  have hadd := l1NormReal_add_le k m
  nlinarith

end LatticeDecay

/-! ### 2. Discrete Schwartz Space and Tempered Distributions -/

/-- The discrete Schwartz space $\mathcal{S}(\mathbb{Z}^n)$ of rapidly decreasing sequences
$\mathbb{Z}^n \to \mathbb{C}$. -/
structure SchwartzSeq (n : ℕ) where
  /-- Underlying rapidly decreasing sequence $\mathbb{Z}^n \to \mathbb{C}$. -/
  toFun : Lat n → ℂ
  decay' : ∀ j : ℕ, ∃ C : ℝ, ∀ k : Lat n, (1 + l1NormReal k) ^ j * ‖toFun k‖ ≤ C

instance instFunLike_schwartzSeq (n : ℕ) : FunLike (SchwartzSeq n) (Lat n) ℂ where
  coe := SchwartzSeq.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem SchwartzSeq.ext {n : ℕ} {f g : SchwartzSeq n} (h : ∀ k : Lat n, f k = g k) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem SchwartzSeq.coe_mk {n : ℕ} (f : Lat n → ℂ)
    (hf : ∀ j : ℕ, ∃ C : ℝ, ∀ k : Lat n, (1 + l1NormReal k) ^ j * ‖f k‖ ≤ C) (k : Lat n) :
    (⟨f, hf⟩ : SchwartzSeq n) k = f k := rfl

theorem SchwartzSeq.decay {n : ℕ} (g : SchwartzSeq n) (j : ℕ) :
    ∃ C : ℝ, ∀ k : Lat n, (1 + l1NormReal k) ^ j * ‖g k‖ ≤ C :=
  g.decay' j

private lemma schwartzSeq_bddAbove {n : ℕ} (g : SchwartzSeq n) (j : ℕ) :
    BddAbove (Set.range fun k : Lat n ↦ (1 + l1NormReal k) ^ j * ‖g k‖) := by
  obtain ⟨C, hC⟩ := g.decay j
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

instance instZero_schwartzSeq (n : ℕ) : Zero (SchwartzSeq n) where
  zero := ⟨0, fun _ ↦ ⟨0, fun k ↦ by simp⟩⟩

@[simp]
theorem SchwartzSeq.zero_apply {n : ℕ} (k : Lat n) : (0 : SchwartzSeq n) k = 0 := by
  change (0 : SchwartzSeq n).toFun k = 0
  rw [show (0 : SchwartzSeq n) = ⟨0, fun _ ↦ ⟨0, fun m ↦ by simp⟩⟩ from rfl]
  rfl

instance instAdd_schwartzSeq (n : ℕ) : Add (SchwartzSeq n) where
  add f g := ⟨⇑f + ⇑g, fun j ↦ by
    obtain ⟨C₁, hC₁⟩ := f.decay j
    obtain ⟨C₂, hC₂⟩ := g.decay j
    refine ⟨C₁ + C₂, fun k ↦ ?_⟩
    have h1 := pow_nonneg (one_add_l1NormReal_pos k).le j
    calc (1 + l1NormReal k) ^ j * ‖f k + g k‖
        ≤ (1 + l1NormReal k) ^ j * (‖f k‖ + ‖g k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) h1
      _ = (1 + l1NormReal k) ^ j * ‖f k‖ + (1 + l1NormReal k) ^ j * ‖g k‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ k) (hC₂ k)⟩

@[simp]
theorem SchwartzSeq.add_apply {n : ℕ} (f g : SchwartzSeq n) (k : Lat n) :
    (f + g) k = f k + g k := by
  change (f + g).toFun k = f k + g k
  rw [HAdd.hAdd, instHAdd, Add.add, instAdd_schwartzSeq]
  rfl

instance instNeg_schwartzSeq (n : ℕ) : Neg (SchwartzSeq n) where
  neg f := ⟨-⇑f, fun j ↦ by
    obtain ⟨C, hC⟩ := f.decay j
    exact ⟨C, fun k ↦ by simpa using hC k⟩⟩

@[simp]
theorem SchwartzSeq.neg_apply {n : ℕ} (f : SchwartzSeq n) (k : Lat n) : (-f) k = -f k := by
  change (-f).toFun k = -f k
  rw [Neg.neg, instNeg_schwartzSeq]
  rfl

instance instSub_schwartzSeq (n : ℕ) : Sub (SchwartzSeq n) where
  sub f g := ⟨⇑f - ⇑g, fun j ↦ by
    obtain ⟨C₁, hC₁⟩ := f.decay j
    obtain ⟨C₂, hC₂⟩ := g.decay j
    refine ⟨C₁ + C₂, fun k ↦ ?_⟩
    have h1 := pow_nonneg (one_add_l1NormReal_pos k).le j
    calc (1 + l1NormReal k) ^ j * ‖f k - g k‖
        ≤ (1 + l1NormReal k) ^ j * (‖f k‖ + ‖g k‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) h1
      _ = (1 + l1NormReal k) ^ j * ‖f k‖ + (1 + l1NormReal k) ^ j * ‖g k‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ k) (hC₂ k)⟩

@[simp]
theorem SchwartzSeq.sub_apply {n : ℕ} (f g : SchwartzSeq n) (k : Lat n) :
    (f - g) k = f k - g k := by
  change (f - g).toFun k = f k - g k
  rw [HSub.hSub, instHSub, Sub.sub, instSub_schwartzSeq]
  rfl

instance instSMul_schwartzSeq (n : ℕ) : SMul ℂ (SchwartzSeq n) where
  smul c f := ⟨c • ⇑f, fun j ↦ by
    obtain ⟨C, hC⟩ := f.decay j
    refine ⟨‖c‖ * C, fun k ↦ ?_⟩
    calc (1 + l1NormReal k) ^ j * ‖c • f k‖
        = ‖c‖ * ((1 + l1NormReal k) ^ j * ‖f k‖) := by rw [smul_eq_mul, norm_mul]; ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC k) (norm_nonneg c)⟩

@[simp]
theorem SchwartzSeq.smul_apply {n : ℕ} (c : ℂ) (f : SchwartzSeq n) (k : Lat n) :
    (c • f) k = c * f k := by
  change (c • f).toFun k = c * f k
  rw [HSMul.hSMul, instHSMul, SMul.smul, instSMul_schwartzSeq]
  rfl

instance instAddCommGroup_schwartzSeq (n : ℕ) : AddCommGroup (SchwartzSeq n) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; simp
  add_comm a b := by ext k; simp [add_comm]
  sub_eq_add_neg a b := by ext k; simp [sub_eq_add_neg]

instance instModule_schwartzSeq (n : ℕ) : Module ℂ (SchwartzSeq n) where
  one_smul a := by ext k; simp
  mul_smul c d a := by ext k; simp [mul_assoc]
  smul_zero c := by ext k; simp
  smul_add c a b := by ext k; simp [mul_add]
  add_smul c d a := by ext k; simp [add_mul]
  zero_smul a := by ext k; simp

/-- The $j$-th Schwartz seminorm $p_j(g) = \sup_{k \in \mathbb{Z}^n} (1 + |k|)^j |g(k)|$ on
$\mathcal{S}(\mathbb{Z}^n)$. -/
def schwartzSeminorm (n j : ℕ) : Seminorm ℂ (SchwartzSeq n) where
  toFun g := ⨆ k : Lat n, (1 + l1NormReal k) ^ j * ‖g k‖
  map_zero' := by simp
  add_le' f g := by
    refine ciSup_le fun k ↦ ?_
    have h1 : 0 ≤ (1 + l1NormReal k) ^ j := pow_nonneg (one_add_l1NormReal_pos k).le j
    calc (1 + l1NormReal k) ^ j * ‖(f + g) k‖
        ≤ (1 + l1NormReal k) ^ j * (‖f k‖ + ‖g k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) h1
      _ = (1 + l1NormReal k) ^ j * ‖f k‖ + (1 + l1NormReal k) ^ j * ‖g k‖ := mul_add _ _ _
      _ ≤ (⨆ m : Lat n, (1 + l1NormReal m) ^ j * ‖f m‖) +
            ⨆ m : Lat n, (1 + l1NormReal m) ^ j * ‖g m‖ :=
          add_le_add (le_ciSup (schwartzSeq_bddAbove f j) k)
            (le_ciSup (schwartzSeq_bddAbove g j) k)
  neg' f := by simp
  smul' c f := by
    change (⨆ k : Lat n, (1 + l1NormReal k) ^ j * ‖c * f k‖) =
      ‖c‖ * ⨆ k : Lat n, (1 + l1NormReal k) ^ j * ‖f k‖
    simp_rw [norm_mul, mul_left_comm ((1 + l1NormReal _) ^ j) ‖c‖ ‖f _‖]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

theorem schwartzSeminorm_apply {n j : ℕ} (g : SchwartzSeq n) :
    schwartzSeminorm n j g = ⨆ k : Lat n, (1 + l1NormReal k) ^ j * ‖g k‖ := by
  rw [schwartzSeminorm]; rfl

theorem le_schwartzSeminorm {n : ℕ} (j : ℕ) (g : SchwartzSeq n) (k : Lat n) :
    (1 + l1NormReal k) ^ j * ‖g k‖ ≤ schwartzSeminorm n j g := by
  rw [schwartzSeminorm_apply]
  exact le_ciSup (schwartzSeq_bddAbove g j) k

theorem schwartzSeminorm_mono {n : ℕ} {i j : ℕ} (hij : i ≤ j) (g : SchwartzSeq n) :
    schwartzSeminorm n i g ≤ schwartzSeminorm n j g := by
  rw [schwartzSeminorm_apply]
  refine ciSup_le fun k ↦ ?_
  have hk : 1 ≤ 1 + l1NormReal k := by linarith [l1NormReal_nonneg k]
  calc (1 + l1NormReal k) ^ i * ‖g k‖
      ≤ (1 + l1NormReal k) ^ j * ‖g k‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hij) (norm_nonneg _)
    _ ≤ schwartzSeminorm n j g := le_schwartzSeminorm j g k

/-- The countable family of seminorms generating the topology on $\mathcal{S}(\mathbb{Z}^n)$. -/
def schwartzSeminormFamily (n : ℕ) : SeminormFamily ℂ (SchwartzSeq n) ℕ :=
  fun j ↦ schwartzSeminorm n j

theorem schwartzSeminormFamily_apply (n j : ℕ) :
    schwartzSeminormFamily n j = schwartzSeminorm n j := by
  rw [schwartzSeminormFamily]

instance instTopologicalSpace_schwartzSeq (n : ℕ) : TopologicalSpace (SchwartzSeq n) :=
  (schwartzSeminormFamily n).moduleFilterBasis.topology

theorem withSeminorms_schwartzSeq (n : ℕ) : WithSeminorms (schwartzSeminormFamily n) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup_schwartzSeq (n : ℕ) : IsTopologicalAddGroup (SchwartzSeq n) :=
  (withSeminorms_schwartzSeq n).isTopologicalAddGroup

instance instContinuousSMul_schwartzSeq (n : ℕ) : ContinuousSMul ℂ (SchwartzSeq n) :=
  (withSeminorms_schwartzSeq n).continuousSMul

instance instT1Space_schwartzSeq (n : ℕ) : T1Space (SchwartzSeq n) := by
  refine (withSeminorms_schwartzSeq n).T1_of_separating fun g hg ↦ ?_
  have hne : ∃ k : Lat n, g k ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (SchwartzSeq.ext h)
  obtain ⟨k, hk⟩ := hne
  refine ⟨0, ne_of_gt ?_⟩
  have hpos : 0 < ‖g k‖ := norm_pos_iff.mpr hk
  have hle : ‖g k‖ ≤ schwartzSeminormFamily n 0 g := by
    rw [schwartzSeminormFamily_apply]
    simpa using le_schwartzSeminorm 0 g k
  exact hpos.trans_le hle

/-- The space $\mathcal{S}'(\mathbb{Z}^n)$ of tempered distributions on $\mathbb{Z}^n$, defined
as continuous linear functionals on $\mathcal{S}(\mathbb{Z}^n)$. -/
abbrev SchwartzDual (n : ℕ) : Type := SchwartzSeq n →L[ℂ] ℂ

section SchwartzOperators

/-- Point-supported Schwartz sequence $c \cdot \delta_k \in \mathcal{S}(\mathbb{Z}^n)$. -/
def SchwartzSeq.single {n : ℕ} (k : Lat n) (c : ℂ) : SchwartzSeq n where
  toFun m := if m = k then c else 0
  decay' j := ⟨(1 + l1NormReal k) ^ j * ‖c‖, fun m ↦ by
    have hk := one_add_l1NormReal_pos k
    by_cases hm : m = k
    · subst hm; simp
    · simp only [hm, ↓reduceIte, norm_zero, mul_zero]; positivity⟩

@[simp]
theorem SchwartzSeq.single_apply {n : ℕ} (k m : Lat n) (c : ℂ) :
    SchwartzSeq.single k c m = if m = k then c else 0 := by
  change (SchwartzSeq.single k c).toFun m = _
  rw [SchwartzSeq.single]

theorem SchwartzSeq.single_self {n : ℕ} (k : Lat n) (c : ℂ) :
    SchwartzSeq.single k c k = c := by simp

/-- Standard non-zero window $\delta_0 \in \mathcal{S}(\mathbb{Z}^n)$. -/
def stdWindow (n : ℕ) : SchwartzSeq n := SchwartzSeq.single (0 : Lat n) 1

@[simp]
theorem stdWindow_apply {n : ℕ} (k : Lat n) :
    stdWindow n k = if k = 0 then 1 else 0 := by
  rw [stdWindow, SchwartzSeq.single_apply]

theorem stdWindow_ne_zero (n : ℕ) : stdWindow n ≠ 0 := by
  intro h
  have := congrArg (fun g : SchwartzSeq n ↦ g 0) h
  simp at this

theorem SchwartzSeq.summable_weighted {n : ℕ} (g : SchwartzSeq n) (j : ℕ) :
    Summable fun k : Lat n ↦ (1 + l1NormReal k) ^ j * ‖g k‖ := by
  obtain ⟨C, hC⟩ := g.decay (j + (n + 1))
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have hk := one_add_l1NormReal_pos k; positivity) (fun k ↦ ?_)
    ((summable_inv_one_add_l1NormReal_pow n).mul_left C)
  have hkpos := one_add_l1NormReal_pos k
  calc (1 + l1NormReal k) ^ j * ‖g k‖
      = ((1 + l1NormReal k) ^ (j + (n + 1)) * ‖g k‖) * ((1 + l1NormReal k) ^ (n + 1))⁻¹ := by
        rw [pow_add]; field_simp [hkpos.ne']
    _ ≤ C * ((1 + l1NormReal k) ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (hC k) (by positivity)

theorem SchwartzSeq.summable_norm {n : ℕ} (g : SchwartzSeq n) :
    Summable fun k : Lat n ↦ ‖g k‖ := by
  simpa using g.summable_weighted 0

theorem SchwartzSeq.summable {n : ℕ} (g : SchwartzSeq n) : Summable (⇑g) :=
  g.summable_norm.of_norm

theorem SchwartzSeq.tsum_norm_le {n : ℕ} (g : SchwartzSeq n) :
    ∑' k : Lat n, ‖g k‖ ≤
      (∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹) * schwartzSeminorm n (n + 1) g := by
  rw [← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) g.summable_norm
    ((summable_inv_one_add_l1NormReal_pow n).mul_right _)
  have hkpos := one_add_l1NormReal_pos k
  calc ‖g k‖ = ((1 + l1NormReal k) ^ (n + 1) * ‖g k‖) * ((1 + l1NormReal k) ^ (n + 1))⁻¹ := by
        field_simp [hkpos.ne']
    _ ≤ schwartzSeminorm n (n + 1) g * ((1 + l1NormReal k) ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_schwartzSeminorm (n + 1) g k) (by positivity)
    _ = ((1 + l1NormReal k) ^ (n + 1))⁻¹ * schwartzSeminorm n (n + 1) g := mul_comm _ _

theorem SchwartzSeq.memℓp {n : ℕ} (g : SchwartzSeq n) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Memℓp (⇑g) p := by
  have h1 : Memℓp (⇑g) 1 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using g.summable_norm
  exact h1.of_exponent_ge hp

private lemma norm_toEllP_le_tsum_norm {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (g : SchwartzSeq n) :
    ‖(⟨⇑g, g.memℓp hp⟩ : ellP n p)‖ ≤ ∑' k : Lat n, ‖g k‖ := by
  let S : ℝ := ∑' k : Lat n, ‖g k‖
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hle_S : ∀ k : Lat n, ‖g k‖ ≤ S :=
    fun k ↦ g.summable_norm.le_tsum k fun _ _ ↦ norm_nonneg _
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lp.norm_eq_ciSup]
    exact ciSup_le hle_S
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hpr1 : 1 ≤ p.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    rw [lp.norm_eq_tsum_rpow hpr]
    rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
    · have hzero : ∀ k : Lat n, ‖g k‖ = 0 := fun k ↦
        le_antisymm ((hle_S k).trans_eq hS_eq.symm) (norm_nonneg _)
      simp only [hzero, Real.zero_rpow hpr.ne', tsum_zero, one_div]
      rw [Real.zero_rpow (inv_pos.mpr hpr).ne']
    · have hterm : ∀ k : Lat n, ‖g k‖ ^ p.toReal ≤ S ^ (p.toReal - 1) * ‖g k‖ := by
        intro k
        have hk : ‖g k‖ / S ≤ 1 := (div_le_one hS_pos).mpr (hle_S k)
        have hrpow := Real.rpow_le_self_of_le_one (div_nonneg (norm_nonneg _) hS_pos.le) hk hpr1
        rw [Real.div_rpow (norm_nonneg _) hS_pos.le,
          div_le_div_iff₀ (by positivity) hS_pos] at hrpow
        have hpow_mul : ‖g k‖ ^ p.toReal * S ≤ ‖g k‖ * S ^ p.toReal := hrpow
        have hSsub : S ^ p.toReal = S ^ (p.toReal - 1) * S := by
          rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
        rw [hSsub, mul_comm ‖g k‖] at hpow_mul
        rw [mul_right_comm (S ^ (p.toReal - 1)) S] at hpow_mul
        exact (mul_le_mul_iff_left₀ hS_pos).mp hpow_mul
      have hsum_rpow : Summable fun k : Lat n ↦ ‖g k‖ ^ p.toReal :=
        (g.memℓp hp).summable hpr
      have htsum : ∑' k : Lat n, ‖g k‖ ^ p.toReal ≤ S ^ p.toReal := by
        calc ∑' k : Lat n, ‖g k‖ ^ p.toReal
            ≤ ∑' k : Lat n, S ^ (p.toReal - 1) * ‖g k‖ :=
              Summable.tsum_le_tsum hterm hsum_rpow (g.summable_norm.mul_left _)
          _ = S ^ (p.toReal - 1) * S := tsum_mul_left
          _ = S ^ p.toReal := by rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
      calc (∑' k : Lat n, ‖g k‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (S ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum (by positivity)
        _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- Continuous embedding $\mathcal{S}(\mathbb{Z}^n) \hookrightarrow \ell^p(\mathbb{Z}^n)$
for $1 \le p \le \infty$. -/
def SchwartzSeq.toEllP (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SchwartzSeq n →L[ℂ] ellP n p where
  toFun g := ⟨⇑g, g.memℓp Fact.out⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  cont := by
    let L : SchwartzSeq n →ₗ[ℂ] ellP n p :=
      { toFun := fun g ↦ ⟨⇑g, g.memℓp Fact.out⟩
        map_add' := fun _ _ ↦ by ext k; rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
    change Continuous L
    let C0 : ℝ := ∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹
    have hC0 : 0 ≤ C0 := tsum_nonneg fun k ↦ by
      have hk := one_add_l1NormReal_pos k; positivity
    refine (withSeminorms_schwartzSeq n).continuous_normedSpace_rng (ellP n p) L
      ⟨{n + 1}, ⟨C0, hC0⟩, fun g ↦ ?_⟩
    calc ‖L g‖ ≤ ∑' k : Lat n, ‖g k‖ := norm_toEllP_le_tsum_norm Fact.out g
      _ ≤ C0 * schwartzSeminorm n (n + 1) g := g.tsum_norm_le
      _ = (⟨C0, hC0⟩ : ℝ≥0) • ({n + 1} : Finset ℕ).sup (schwartzSeminormFamily n) g := by
          simp [schwartzSeminormFamily_apply, C0]

@[simp]
theorem SchwartzSeq.toEllP_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : SchwartzSeq n)
    (k : Lat n) : SchwartzSeq.toEllP n (p := p) g k = g k := by
  rw [SchwartzSeq.toEllP]
  rfl

private lemma trans_decay {n : ℕ} (k : Lat n) (g : SchwartzSeq n) (j : ℕ) :
    ∃ C : ℝ, ∀ m : Lat n, (1 + l1NormReal m) ^ j * ‖transFun k (⇑g) m‖ ≤ C := by
  obtain ⟨C, hC⟩ := g.decay j
  have hk := one_add_l1NormReal_pos k
  refine ⟨(1 + l1NormReal k) ^ j * C, fun m ↦ ?_⟩
  have htri : 1 + l1NormReal m ≤ (1 + l1NormReal k) * (1 + l1NormReal (m - k)) := by
    have hm : m = k + (m - k) := by abel
    conv_lhs => rw [hm]
    exact one_add_l1NormReal_le_prod k (m - k)
  have hpow : (1 + l1NormReal m) ^ j ≤ (1 + l1NormReal k) ^ j * (1 + l1NormReal (m - k)) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (one_add_l1NormReal_pos m).le htri j
  calc (1 + l1NormReal m) ^ j * ‖transFun k (⇑g) m‖
      = (1 + l1NormReal m) ^ j * ‖g (m - k)‖ := by rw [transFun_apply]
    _ ≤ (1 + l1NormReal k) ^ j * ((1 + l1NormReal (m - k)) ^ j * ‖g (m - k)‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (1 + l1NormReal k) ^ j * C := mul_le_mul_of_nonneg_left (hC (m - k)) (by positivity)

/-- Translation operator $T_k$ as a continuous linear map on $\mathcal{S}(\mathbb{Z}^n)$. -/
def SchwartzSeq.transCLM {n : ℕ} (k : Lat n) : SchwartzSeq n →L[ℂ] SchwartzSeq n where
  toFun g := ⟨transFun k (⇑g), trans_decay k g⟩
  map_add' _ _ := by ext m; simp [transFun_apply]
  map_smul' _ _ := by ext m; simp [transFun_apply]
  cont := by
    let L : SchwartzSeq n →ₗ[ℂ] SchwartzSeq n :=
      { toFun := fun g ↦ ⟨transFun k (⇑g), trans_decay k g⟩
        map_add' := fun _ _ ↦ by ext m; simp [transFun_apply]
        map_smul' := fun _ _ ↦ by ext m; simp [transFun_apply] }
    change Continuous L
    refine (withSeminorms_schwartzSeq n).continuous_of_isBounded (withSeminorms_schwartzSeq n) L
      (Seminorm.IsBounded.of_real fun j ↦ ⟨{j}, (1 + l1NormReal k) ^ j, fun g ↦ ?_⟩)
    simp only [schwartzSeminormFamily_apply, Finset.sup_singleton]
    rw [schwartzSeminorm_apply]
    refine ciSup_le fun m ↦ ?_
    have hk := one_add_l1NormReal_pos k
    have htri : 1 + l1NormReal m ≤ (1 + l1NormReal k) * (1 + l1NormReal (m - k)) := by
      have hm : m = k + (m - k) := by abel
      conv_lhs => rw [hm]
      exact one_add_l1NormReal_le_prod k (m - k)
    have hpow : (1 + l1NormReal m) ^ j ≤ (1 + l1NormReal k) ^ j * (1 + l1NormReal (m - k)) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (one_add_l1NormReal_pos m).le htri j
    have hm_eq : L g m = g (m - k) := by
      change (⟨transFun k (⇑g), trans_decay k g⟩ : SchwartzSeq n) m = _
      rw [SchwartzSeq.coe_mk, transFun_apply]
    rw [hm_eq]
    calc (1 + l1NormReal m) ^ j * ‖g (m - k)‖
        ≤ (1 + l1NormReal k) ^ j * ((1 + l1NormReal (m - k)) ^ j * ‖g (m - k)‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (1 + l1NormReal k) ^ j * schwartzSeminorm n j g :=
          mul_le_mul_of_nonneg_left (le_schwartzSeminorm j g (m - k)) (by positivity)

@[simp]
theorem SchwartzSeq.transCLM_apply {n : ℕ} (k : Lat n) (g : SchwartzSeq n) (m : Lat n) :
    SchwartzSeq.transCLM k g m = g (m - k) := by
  change (SchwartzSeq.transCLM k g).toFun m = g (m - k)
  rw [SchwartzSeq.transCLM]
  exact transFun_apply k (⇑g) m

private lemma mod_decay {n : ℕ} (w : Torus n) (g : SchwartzSeq n) (j : ℕ) :
    ∃ C : ℝ, ∀ m : Lat n, (1 + l1NormReal m) ^ j * ‖modFun w (⇑g) m‖ ≤ C := by
  obtain ⟨C, hC⟩ := g.decay j
  refine ⟨C, fun m ↦ ?_⟩
  simpa [modFun_apply, norm_mul, UnitAddTorus.norm_mFourier_apply] using hC m

/-- Modulation operator $M_w$ as a continuous linear map on $\mathcal{S}(\mathbb{Z}^n)$. -/
def SchwartzSeq.modCLM {n : ℕ} (w : Torus n) : SchwartzSeq n →L[ℂ] SchwartzSeq n where
  toFun g := ⟨modFun w (⇑g), mod_decay w g⟩
  map_add' _ _ := by ext m; simp [modFun_apply, mul_add]
  map_smul' _ _ := by ext m; simp [modFun_apply]; ring
  cont := by
    let L : SchwartzSeq n →ₗ[ℂ] SchwartzSeq n :=
      { toFun := fun g ↦ ⟨modFun w (⇑g), mod_decay w g⟩
        map_add' := fun _ _ ↦ by ext m; simp [modFun_apply, mul_add]
        map_smul' := fun _ _ ↦ by ext m; simp [modFun_apply]; ring }
    change Continuous L
    refine (withSeminorms_schwartzSeq n).continuous_of_isBounded (withSeminorms_schwartzSeq n) L
      (Seminorm.IsBounded.of_real fun j ↦ ⟨{j}, 1, fun g ↦ ?_⟩)
    simp only [schwartzSeminormFamily_apply, Finset.sup_singleton, one_mul]
    rw [schwartzSeminorm_apply]
    refine ciSup_le fun m ↦ ?_
    have hm_eq : L g m = UnitAddTorus.mFourier m w * g m := by
      change (⟨modFun w (⇑g), mod_decay w g⟩ : SchwartzSeq n) m = _
      rw [SchwartzSeq.coe_mk, modFun_apply]
    rw [hm_eq, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
    exact le_schwartzSeminorm j g m

@[simp]
theorem SchwartzSeq.modCLM_apply {n : ℕ} (w : Torus n) (g : SchwartzSeq n) (m : Lat n) :
    SchwartzSeq.modCLM w g m = UnitAddTorus.mFourier m w * g m := by
  change (SchwartzSeq.modCLM w g).toFun m = _
  rw [SchwartzSeq.modCLM]
  exact modFun_apply w (⇑g) m

private lemma conj_decay {n : ℕ} (g : SchwartzSeq n) (j : ℕ) :
    ∃ C : ℝ, ∀ k : Lat n, (1 + l1NormReal k) ^ j * ‖conj (g k)‖ ≤ C := by
  obtain ⟨C, hC⟩ := g.decay j
  exact ⟨C, fun k ↦ by simpa using hC k⟩

/-- Pointwise complex conjugation as a continuous conjugate-linear map on
$\mathcal{S}(\mathbb{Z}^n)$. -/
def SchwartzSeq.conjCLM (n : ℕ) : SchwartzSeq n →L⋆[ℂ] SchwartzSeq n where
  toFun g := ⟨fun k ↦ conj (g k), conj_decay g⟩
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  cont := by
    let L : SchwartzSeq n →ₗ⋆[ℂ] SchwartzSeq n :=
      { toFun := fun g ↦ ⟨fun k ↦ conj (g k), conj_decay g⟩
        map_add' := fun _ _ ↦ by ext k; simp
        map_smul' := fun _ _ ↦ by ext k; simp }
    change Continuous L
    refine (withSeminorms_schwartzSeq n).continuous_of_isBounded (withSeminorms_schwartzSeq n) L
      (Seminorm.IsBounded.of_real fun j ↦ ⟨{j}, 1, fun g ↦ ?_⟩)
    simp only [schwartzSeminormFamily_apply, Finset.sup_singleton, one_mul]
    rw [schwartzSeminorm_apply]
    refine ciSup_le fun m ↦ ?_
    have hm_eq : L g m = conj (g m) := by
      change (⟨fun k ↦ conj (g k), conj_decay g⟩ : SchwartzSeq n) m = _
      rfl
    rw [hm_eq, Complex.norm_conj]
    exact le_schwartzSeminorm j g m

@[simp]
theorem SchwartzSeq.conjCLM_apply {n : ℕ} (g : SchwartzSeq n) (k : Lat n) :
    SchwartzSeq.conjCLM n g k = conj (g k) := by
  change (SchwartzSeq.conjCLM n g).toFun k = _
  rw [SchwartzSeq.conjCLM]
  rfl

theorem SchwartzSeq.toEll2_modCLM_transCLM {n : ℕ} (w : Torus n) (m : Lat n) (g : SchwartzSeq n) :
    SchwartzSeq.toEllP n (p := 2) (SchwartzSeq.modCLM w (SchwartzSeq.transCLM m g)) =
      modOp w (transOp m (SchwartzSeq.toEllP n (p := 2) g)) := by
  ext k; simp

theorem SchwartzSeq.tendsto_finset_sum_single {n : ℕ} (g : SchwartzSeq n) :
    Tendsto (fun s : Finset (Lat n) ↦ ∑ k ∈ s, g k • SchwartzSeq.single k 1)
      atTop (𝓝 g) := by
  rw [(withSeminorms_schwartzSeq n).tendsto_nhds]
  intro j ε hε
  obtain ⟨C, hC⟩ := g.decay (j + 1)
  have hC0 : 0 ≤ C := by
    have h := hC 0
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    have hnn : 0 ≤ (1 + l1NormReal (0 : Lat n)) ^ (j + 1) * ‖g 0‖ := by positivity
    exact hnn.trans h
  let R : ℕ := ⌊C / ε⌋₊
  let s₀ : Finset (Lat n) := (finite_l1Norm_le n R).toFinset
  rw [Filter.eventually_atTop]
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [schwartzSeminormFamily_apply]
  have hbound : schwartzSeminorm n j (∑ k ∈ s, g k • SchwartzSeq.single k 1 - g) ≤
      C / (1 + (R + 1 : ℝ)) := by
    rw [schwartzSeminorm_apply]
    refine ciSup_le fun m ↦ ?_
    have heval : (∑ k ∈ s, g k • SchwartzSeq.single k 1 - g) m =
        if m ∈ s then 0 else -g m := by
      have hsum : (∑ k ∈ s, g k • SchwartzSeq.single k 1) m = if m ∈ s then g m else 0 := by
        classical
        clear hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, SchwartzSeq.add_apply, SchwartzSeq.smul_apply,
            SchwartzSeq.single_apply, ih]
          by_cases hm : m = a
          · subst hm; simp [ha]
          · simp [hm]
      rw [SchwartzSeq.sub_apply, hsum]
      split_ifs <;> simp
    rw [heval]
    split_ifs with hm
    · simp only [norm_zero, mul_zero]
      exact div_nonneg hC0 (by positivity)
    · have hm0 : m ∉ s₀ := fun h ↦ hm (hs h)
      have hmR : R < l1Norm m := by
        by_contra hle
        rw [not_lt] at hle
        exact hm0 ((finite_l1Norm_le n R).mem_toFinset.mpr hle)
      have hR1 : (R + 1 : ℝ) ≤ l1NormReal m := by
        rw [l1NormReal_eq_natCast, ← Nat.cast_add_one]
        exact Nat.cast_le.mpr hmR
      have hmpos := one_add_l1NormReal_pos m
      calc (1 + l1NormReal m) ^ j * ‖-g m‖
          = ((1 + l1NormReal m) ^ (j + 1) * ‖g m‖) / (1 + l1NormReal m) := by
            rw [norm_neg, pow_succ]; field_simp [hmpos.ne']
        _ ≤ C / (1 + l1NormReal m) := div_le_div_of_nonneg_right (hC m) hmpos.le
        _ ≤ C / (1 + (R + 1 : ℝ)) := div_le_div_of_nonneg_left hC0 (by positivity) (by linarith)
  refine hbound.trans_lt ?_
  have hlt : C / ε < (R + 1 : ℝ) := Nat.lt_floor_add_one (C / ε)
  have hden : 0 < 1 + (R + 1 : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  have h1 : C < (R + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  nlinarith

theorem SchwartzDual.eq_tsum_single {n : ℕ} (T : SchwartzDual n) (g : SchwartzSeq n) :
    HasSum (fun k : Lat n ↦ g k * T (SchwartzSeq.single k 1)) (T g) := by
  have ht := T.continuous.continuousAt.tendsto.comp g.tendsto_finset_sum_single
  rw [HasSum]
  refine ht.congr fun s ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]

/-- Embed $\ell^p(\mathbb{Z}^n)$ into $\mathcal{S}'(\mathbb{Z}^n)$ via
$T_f(g) = \sum_{k \in \mathbb{Z}^n} f(k) g(k)$. -/
def SchwartzDual.ofEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) : SchwartzDual n where
  toFun g := ∑' k : Lat n, f k * g k
  map_add' g₁ g₂ := by
    have hs₁ : Summable fun k : Lat n ↦ f k * g₁ k := by
      refine Summable.of_norm_bounded (g₁.summable_norm.mul_left ‖f‖) fun k ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
        (norm_nonneg _)
    have hs₂ : Summable fun k : Lat n ↦ f k * g₂ k := by
      refine Summable.of_norm_bounded (g₂.summable_norm.mul_left ‖f‖) fun k ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
        (norm_nonneg _)
    simpa [mul_add] using hs₁.tsum_add hs₂
  map_smul' c g := by
    simp only [RingHom.id_apply, SchwartzSeq.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (f _) c (g _)]
    rw [tsum_mul_left]
  cont := by
    let L : SchwartzSeq n →ₗ[ℂ] ℂ :=
      { toFun := fun g ↦ ∑' k : Lat n, f k * g k
        map_add' := fun g₁ g₂ ↦ by
          have hs₁ : Summable fun k : Lat n ↦ f k * g₁ k :=
            Summable.of_norm_bounded (g₁.summable_norm.mul_left ‖f‖) fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
                (norm_nonneg _)
          have hs₂ : Summable fun k : Lat n ↦ f k * g₂ k :=
            Summable.of_norm_bounded (g₂.summable_norm.mul_left ‖f‖) fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
                (norm_nonneg _)
          simpa [mul_add] using hs₁.tsum_add hs₂
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply, SchwartzSeq.smul_apply, smul_eq_mul]
          simp_rw [mul_left_comm (f _) c (g _)]
          rw [tsum_mul_left] }
    change Continuous L
    let C0 : ℝ := ‖f‖ * ∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹
    have hC0 : 0 ≤ C0 := mul_nonneg (norm_nonneg f) (tsum_nonneg fun k ↦ by
      have hk := one_add_l1NormReal_pos k; positivity)
    refine (withSeminorms_schwartzSeq n).continuous_normedSpace_rng ℂ L
      ⟨{n + 1}, ⟨C0, hC0⟩, fun g ↦ ?_⟩
    have hs : Summable fun k : Lat n ↦ ‖f k * g k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (g.summable_norm.mul_left ‖f‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
        (norm_nonneg _)
    calc ‖L g‖ = ‖∑' k : Lat n, f k * g k‖ := rfl
      _ ≤ ∑' k : Lat n, ‖f k * g k‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' k : Lat n, ‖f‖ * ‖g k‖ := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hs (g.summable_norm.mul_left _)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f k)
            (norm_nonneg _)
      _ = ‖f‖ * ∑' k : Lat n, ‖g k‖ := tsum_mul_left
      _ ≤ ‖f‖ * ((∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹) *
            schwartzSeminorm n (n + 1) g) :=
          mul_le_mul_of_nonneg_left g.tsum_norm_le (norm_nonneg f)
      _ = (⟨C0, hC0⟩ : ℝ≥0) • ({n + 1} : Finset ℕ).sup (schwartzSeminormFamily n) g := by
          simp [C0, schwartzSeminormFamily_apply, mul_assoc]

@[simp]
theorem SchwartzDual.ofEllP_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p)
    (g : SchwartzSeq n) : SchwartzDual.ofEllP f g = ∑' k : Lat n, f k * g k := by
  change (SchwartzDual.ofEllP f).toFun g = _
  rw [SchwartzDual.ofEllP]

end SchwartzOperators

/-! ### 3. Phase-Space Schwartz Space $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ -/

/-- The phase-space Schwartz space $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ of functions
$F : \mathbb{Z}^n \times \mathbb{T}^n \to \mathbb{C}$ whose torus lifts are $C^\infty$ and decay
rapidly on $\mathbb{Z}^n$ uniformly in all derivatives on $\mathbb{T}^n$. -/
structure SchwartzPhase (n : ℕ) where
  /-- Underlying rapidly decreasing smooth phase-space function $\mathbb{Z}^n \to \mathbb{T}^n \to
  \mathbb{C}$. -/
  toFun : Lat n → Torus n → ℂ
  contDiff' : ∀ m : Lat n, ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ toFun m fun i ↦ (x i : UnitAddCircle)
  decay' : ∀ j k : ℕ, ∃ C : ℝ, ∀ (m : Lat n) (x : Fin n → ℝ),
    (1 + l1NormReal m) ^ j *
      ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦ toFun m fun i ↦ (y i : UnitAddCircle)) x‖ ≤ C

instance instFunLike_schwartzPhase (n : ℕ) : FunLike (SchwartzPhase n) (Lat n) (Torus n → ℂ) where
  coe := SchwartzPhase.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem SchwartzPhase.ext {n : ℕ} {f g : SchwartzPhase n}
    (h : ∀ (m : Lat n) (w : Torus n), f m w = g m w) : f = g :=
  DFunLike.ext f g fun m ↦ funext (h m)

theorem SchwartzPhase.contDiff {n : ℕ} (F : SchwartzPhase n) (m : Lat n) :
    ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ F m fun i ↦ (x i : UnitAddCircle) :=
  F.contDiff' m

theorem SchwartzPhase.decay {n : ℕ} (F : SchwartzPhase n) (j k : ℕ) :
    ∃ C : ℝ, ∀ (m : Lat n) (x : Fin n → ℝ),
      (1 + l1NormReal m) ^ j *
        ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ ≤ C :=
  F.decay' j k

theorem SchwartzPhase.continuous_slice {n : ℕ} (F : SchwartzPhase n) (m : Lat n) :
    Continuous (F m) :=
  (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin n)).isQuotientMap.continuous_iff.2
    (F.contDiff m).continuous

theorem schwartzPhase_bddAbove {n : ℕ} (F : SchwartzPhase n) (j k : ℕ) :
    BddAbove (Set.range fun p : Lat n × (Fin n → ℝ) ↦
      (1 + l1NormReal p.1) ^ j *
        ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖) := by
  obtain ⟨C, hC⟩ := F.decay j k
  exact ⟨C, Set.forall_mem_range.mpr fun p ↦ hC p.1 p.2⟩

instance instZero_schwartzPhase (n : ℕ) : Zero (SchwartzPhase n) where
  zero :=
    { toFun := fun _ _ ↦ 0
      contDiff' := fun _ ↦ contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩ }

@[simp]
theorem SchwartzPhase.zero_apply {n : ℕ} (m : Lat n) (w : Torus n) :
    (0 : SchwartzPhase n) m w = 0 := by
  change (0 : SchwartzPhase n).toFun m w = 0
  rw [show (0 : SchwartzPhase n) =
    { toFun := fun _ _ ↦ 0
      contDiff' := fun _ ↦ contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩ } from rfl]

instance instAdd_schwartzPhase (n : ℕ) : Add (SchwartzPhase n) where
  add F G :=
    { toFun := fun m w ↦ F m w + G m w
      contDiff' := fun m ↦ (F.contDiff m).add (G.contDiff m)
      decay' := fun j k ↦ by
        obtain ⟨C₁, hC₁⟩ := F.decay j k
        obtain ⟨C₂, hC₂⟩ := G.decay j k
        refine ⟨C₁ + C₂, fun m x ↦ ?_⟩
        have h1 : 0 ≤ (1 + l1NormReal m) ^ j := pow_nonneg (one_add_l1NormReal_pos m).le j
        have hadd : iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ F m (fun i ↦ (y i : UnitAddCircle)) +
              G m (fun i ↦ (y i : UnitAddCircle))) x =
            iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x +
              iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x := by
          have hF := ((F.contDiff m).contDiffAt (x := x)).of_le
            (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          have hG := ((G.contDiff m).contDiffAt (x := x)).of_le
            (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          exact iteratedFDeriv_add_apply hF hG
        calc (1 + l1NormReal m) ^ j * ‖iteratedFDeriv ℝ k _ x‖
            ≤ (1 + l1NormReal m) ^ j *
                (‖iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ +
                  ‖iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖) := by
              rw [hadd]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h1
          _ = (1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ +
                (1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖ :=
              mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ m x) (hC₂ m x) }

@[simp]
theorem SchwartzPhase.add_apply {n : ℕ} (F G : SchwartzPhase n) (m : Lat n) (w : Torus n) :
    (F + G) m w = F m w + G m w := by
  change (F + G).toFun m w = F m w + G m w
  rw [HAdd.hAdd, instHAdd, Add.add, instAdd_schwartzPhase]

instance instNeg_schwartzPhase (n : ℕ) : Neg (SchwartzPhase n) where
  neg F :=
    { toFun := fun m w ↦ -F m w
      contDiff' := fun m ↦ (F.contDiff m).neg
      decay' := fun j k ↦ by
        obtain ⟨C, hC⟩ := F.decay j k
        refine ⟨C, fun m x ↦ ?_⟩
        have hneg : iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ -(F m fun i ↦ (y i : UnitAddCircle))) x =
            -iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x :=
          iteratedFDeriv_neg_apply
        change (1 + l1NormReal m) ^ j *
          ‖iteratedFDeriv ℝ k (fun y ↦ -(F m fun i ↦ (y i : UnitAddCircle))) x‖ ≤ C
        rw [hneg, norm_neg]
        exact hC m x }

@[simp]
theorem SchwartzPhase.neg_apply {n : ℕ} (F : SchwartzPhase n) (m : Lat n) (w : Torus n) :
    (-F) m w = -F m w := by
  change (-F).toFun m w = -F m w
  rw [Neg.neg, instNeg_schwartzPhase]

instance instSub_schwartzPhase (n : ℕ) : Sub (SchwartzPhase n) where
  sub F G :=
    { toFun := fun m w ↦ F m w - G m w
      contDiff' := fun m ↦ (F.contDiff m).sub (G.contDiff m)
      decay' := fun j k ↦ by
        obtain ⟨C₁, hC₁⟩ := F.decay j k
        obtain ⟨C₂, hC₂⟩ := G.decay j k
        refine ⟨C₁ + C₂, fun m x ↦ ?_⟩
        have h1 : 0 ≤ (1 + l1NormReal m) ^ j := pow_nonneg (one_add_l1NormReal_pos m).le j
        have hsub : iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ F m (fun i ↦ (y i : UnitAddCircle)) -
              G m (fun i ↦ (y i : UnitAddCircle))) x =
            iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x -
              iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x := by
          have hF := ((F.contDiff m).contDiffAt (x := x)).of_le
            (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          have hG := ((G.contDiff m).contDiffAt (x := x)).of_le
            (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          exact iteratedFDeriv_sub_apply hF hG
        calc (1 + l1NormReal m) ^ j * ‖iteratedFDeriv ℝ k _ x‖
            ≤ (1 + l1NormReal m) ^ j *
                (‖iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ +
                  ‖iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖) := by
              rw [hsub]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) h1
          _ = (1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ +
                (1 + l1NormReal m) ^ j *
                  ‖iteratedFDeriv ℝ k (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖ :=
              mul_add _ _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ m x) (hC₂ m x) }

@[simp]
theorem SchwartzPhase.sub_apply {n : ℕ} (F G : SchwartzPhase n) (m : Lat n) (w : Torus n) :
    (F - G) m w = F m w - G m w := by
  change (F - G).toFun m w = F m w - G m w
  rw [HSub.hSub, instHSub, Sub.sub, instSub_schwartzPhase]

instance instSMul_schwartzPhase (n : ℕ) : SMul ℂ (SchwartzPhase n) where
  smul c F :=
    { toFun := fun m w ↦ c * F m w
      contDiff' := fun m ↦ contDiff_const.mul (F.contDiff m)
      decay' := fun j k ↦ by
        obtain ⟨C, hC⟩ := F.decay j k
        refine ⟨‖c‖ * C, fun m x ↦ ?_⟩
        have hsmul : iteratedFDeriv ℝ k
            (fun y : Fin n → ℝ ↦ c • F m (fun i ↦ (y i : UnitAddCircle))) x =
            c • iteratedFDeriv ℝ k (fun y ↦ F m fun i ↦ (y i : UnitAddCircle)) x :=
          iteratedFDeriv_const_smul_apply'
            ((F.contDiff m).contDiffAt.of_le (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
        have hfn : (fun y : Fin n → ℝ ↦ c * F m fun i ↦ (y i : UnitAddCircle)) =
            (fun y : Fin n → ℝ ↦ c • F m fun i ↦ (y i : UnitAddCircle)) := by
          funext y; simp [smul_eq_mul]
        rw [hfn, hsmul, norm_smul]
        calc (1 + l1NormReal m) ^ j * (‖c‖ * ‖iteratedFDeriv ℝ k _ x‖)
            = ‖c‖ * ((1 + l1NormReal m) ^ j * ‖iteratedFDeriv ℝ k _ x‖) := by ring
          _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC m x) (norm_nonneg c) }

@[simp]
theorem SchwartzPhase.smul_apply {n : ℕ} (c : ℂ) (F : SchwartzPhase n) (m : Lat n) (w : Torus n) :
    (c • F) m w = c * F m w := by
  change (c • F).toFun m w = c * F m w
  rw [HSMul.hSMul, instHSMul, SMul.smul, instSMul_schwartzPhase]

instance instAddCommGroup_schwartzPhase (n : ℕ) : AddCommGroup (SchwartzPhase n) where
  add_assoc a b c := by ext m w; simp [add_assoc]
  zero_add a := by ext m w; simp
  add_zero a := by ext m w; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext m w; simp
  add_comm a b := by ext m w; simp [add_comm]
  sub_eq_add_neg a b := by ext m w; simp [sub_eq_add_neg]

instance instModule_schwartzPhase (n : ℕ) : Module ℂ (SchwartzPhase n) where
  one_smul a := by ext m w; simp
  mul_smul c d a := by ext m w; simp [mul_assoc]
  smul_zero c := by ext m w; simp
  smul_add c a b := by ext m w; simp [mul_add]
  add_smul c d a := by ext m w; simp [add_mul]
  zero_smul a := by ext m w; simp

/-- The $(j, k)$-th seminorm on $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def schwartzPhaseSeminorm (n : ℕ) (jk : ℕ × ℕ) : Seminorm ℂ (SchwartzPhase n) where
  toFun F := ⨆ p : Lat n × (Fin n → ℝ), (1 + l1NormReal p.1) ^ jk.1 *
    ‖iteratedFDeriv ℝ jk.2 (fun y : Fin n → ℝ ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖
  map_zero' := by
    have h0 : ∀ p : Lat n × (Fin n → ℝ),
        (1 + l1NormReal p.1) ^ jk.1 *
          ‖iteratedFDeriv ℝ jk.2 (fun y : Fin n → ℝ ↦ (0 : SchwartzPhase n) p.1 fun i ↦
            (y i : UnitAddCircle)) p.2‖ = 0 := fun p ↦ by
      simp [SchwartzPhase.zero_apply]
    simp_rw [h0]
    simp
  add_le' F G := by
    refine ciSup_le fun p ↦ ?_
    have h1 : 0 ≤ (1 + l1NormReal p.1) ^ jk.1 :=
      pow_nonneg (one_add_l1NormReal_pos p.1).le jk.1
    have hadd : iteratedFDeriv ℝ jk.2
        (fun y : Fin n → ℝ ↦ (F + G) p.1 fun i ↦ (y i : UnitAddCircle)) p.2 =
        iteratedFDeriv ℝ jk.2 (fun y ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2 +
          iteratedFDeriv ℝ jk.2 (fun y ↦ G p.1 fun i ↦ (y i : UnitAddCircle)) p.2 := by
      have hF := ((F.contDiff p.1).contDiffAt (x := p.2)).of_le
        (mod_cast le_top : (jk.2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      have hG := ((G.contDiff p.1).contDiffAt (x := p.2)).of_le
        (mod_cast le_top : (jk.2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      have hfn : (fun y : Fin n → ℝ ↦ (F + G) p.1 fun i ↦ (y i : UnitAddCircle)) =
          (fun y : Fin n → ℝ ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) +
            fun y : Fin n → ℝ ↦ G p.1 fun i ↦ (y i : UnitAddCircle) := by
        funext y; simp [SchwartzPhase.add_apply]
      rw [hfn]
      exact iteratedFDeriv_add_apply hF hG
    calc (1 + l1NormReal p.1) ^ jk.1 * ‖iteratedFDeriv ℝ jk.2 _ p.2‖
        ≤ (1 + l1NormReal p.1) ^ jk.1 *
            (‖iteratedFDeriv ℝ jk.2 (fun y ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖ +
              ‖iteratedFDeriv ℝ jk.2 (fun y ↦ G p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖) := by
          rw [hadd]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h1
      _ = (1 + l1NormReal p.1) ^ jk.1 *
              ‖iteratedFDeriv ℝ jk.2 (fun y ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖ +
            (1 + l1NormReal p.1) ^ jk.1 *
              ‖iteratedFDeriv ℝ jk.2 (fun y ↦ G p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖ :=
          mul_add _ _ _
      _ ≤ (⨆ q, _) + (⨆ q, _) :=
          add_le_add (le_ciSup (schwartzPhase_bddAbove F jk.1 jk.2) p)
            (le_ciSup (schwartzPhase_bddAbove G jk.1 jk.2) p)
  neg' F := by
    refine congrArg iSup (funext fun p ↦ ?_)
    have hfn : (fun y : Fin n → ℝ ↦ (-F) p.1 fun i ↦ (y i : UnitAddCircle)) =
        -(fun y : Fin n → ℝ ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) := by
      funext y; simp [SchwartzPhase.neg_apply]
    rw [hfn, iteratedFDeriv_neg_apply, norm_neg]
  smul' c F := by
    have hfn : ∀ p : Lat n × (Fin n → ℝ),
        (1 + l1NormReal p.1) ^ jk.1 *
          ‖iteratedFDeriv ℝ jk.2 (fun y : Fin n → ℝ ↦ (c • F) p.1 fun i ↦ (y i : UnitAddCircle))
            p.2‖ =
        ‖c‖ * ((1 + l1NormReal p.1) ^ jk.1 *
          ‖iteratedFDeriv ℝ jk.2 (fun y ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖) := by
      intro p
      have hsmul : iteratedFDeriv ℝ jk.2
          (fun y : Fin n → ℝ ↦ c • F p.1 fun i ↦ (y i : UnitAddCircle)) p.2 =
          c • iteratedFDeriv ℝ jk.2 (fun y ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2 :=
        iteratedFDeriv_const_smul_apply'
          ((F.contDiff p.1).contDiffAt.of_le (mod_cast le_top : (jk.2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      have heq : (fun y : Fin n → ℝ ↦ (c • F) p.1 fun i ↦ (y i : UnitAddCircle)) =
          (fun y : Fin n → ℝ ↦ c • F p.1 fun i ↦ (y i : UnitAddCircle)) := by
        funext y; simp [SchwartzPhase.smul_apply, smul_eq_mul]
      rw [heq, hsmul, norm_smul]
      ring
    simp_rw [hfn]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

theorem schwartzPhaseSeminorm_apply {n : ℕ} (jk : ℕ × ℕ) (F : SchwartzPhase n) :
    schwartzPhaseSeminorm n jk F = ⨆ p : Lat n × (Fin n → ℝ), (1 + l1NormReal p.1) ^ jk.1 *
      ‖iteratedFDeriv ℝ jk.2 (fun y : Fin n → ℝ ↦ F p.1 fun i ↦ (y i : UnitAddCircle)) p.2‖ :=
  by rw [schwartzPhaseSeminorm]; rfl

theorem le_schwartzPhaseSeminorm {n : ℕ} (jk : ℕ × ℕ) (F : SchwartzPhase n)
    (m : Lat n) (x : Fin n → ℝ) :
    (1 + l1NormReal m) ^ jk.1 *
      ‖iteratedFDeriv ℝ jk.2 (fun y : Fin n → ℝ ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
      schwartzPhaseSeminorm n jk F := by
  rw [schwartzPhaseSeminorm_apply]
  exact le_ciSup (schwartzPhase_bddAbove F jk.1 jk.2) (m, x)

/-- The countable family of seminorms generating the topology on
$\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def schwartzPhaseSeminormFamily (n : ℕ) : SeminormFamily ℂ (SchwartzPhase n) (ℕ × ℕ) :=
  fun jk ↦ schwartzPhaseSeminorm n jk

theorem schwartzPhaseSeminormFamily_apply (n : ℕ) (jk : ℕ × ℕ) :
    schwartzPhaseSeminormFamily n jk = schwartzPhaseSeminorm n jk := by
  rw [schwartzPhaseSeminormFamily]

instance instTopologicalSpace_schwartzPhase (n : ℕ) : TopologicalSpace (SchwartzPhase n) :=
  (schwartzPhaseSeminormFamily n).moduleFilterBasis.topology

theorem withSeminorms_schwartzPhase (n : ℕ) : WithSeminorms (schwartzPhaseSeminormFamily n) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup_schwartzPhase (n : ℕ) :
    IsTopologicalAddGroup (SchwartzPhase n) :=
  (withSeminorms_schwartzPhase n).isTopologicalAddGroup

instance instContinuousSMul_schwartzPhase (n : ℕ) : ContinuousSMul ℂ (SchwartzPhase n) :=
  (withSeminorms_schwartzPhase n).continuousSMul

instance instT1Space_schwartzPhase (n : ℕ) : T1Space (SchwartzPhase n) := by
  refine (withSeminorms_schwartzPhase n).T1_of_separating fun F hF ↦ ?_
  have hne : ∃ m w, F m w ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (SchwartzPhase.ext h)
  obtain ⟨m, w, hmw⟩ := hne
  obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe w
  refine ⟨(0, 0), ne_of_gt ?_⟩
  have hpos : 0 < ‖F m w‖ := norm_pos_iff.mpr hmw
  have hle : ‖F m w‖ ≤ schwartzPhaseSeminormFamily n (0, 0) F := by
    have hpt : ‖F m w‖ = (1 + l1NormReal m) ^ 0 *
        ‖iteratedFDeriv ℝ 0 (fun y : Fin n → ℝ ↦ F m fun i ↦ (y i : UnitAddCircle)) x‖ := by
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      have harg : (fun i : Fin n ↦ (x i : UnitAddCircle)) = w := hx
      rw [harg]
    rw [hpt, schwartzPhaseSeminormFamily_apply, schwartzPhaseSeminorm]
    exact le_ciSup (schwartzPhase_bddAbove F 0 0) (m, x)
  exact hpos.trans_le hle

/-- Tempered distributions $\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
abbrev SchwartzPhaseDual (n : ℕ) : Type := SchwartzPhase n →L[ℂ] ℂ

/-- Standard window $\delta_0 \otimes 1 \in \mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def stdPhaseWindow (n : ℕ) : SchwartzPhase n where
  toFun m _ := if m = 0 then 1 else 0
  contDiff' m := by split_ifs <;> exact contDiff_const
  decay' j k := ⟨1, fun m x ↦ by
    by_cases hm : m = 0
    · subst hm
      simp only [l1NormReal_zero, add_zero, one_pow, one_mul, ↓reduceIte]
      rcases k with _ | k
      · simp [norm_iteratedFDeriv_zero]
      · simp [iteratedFDeriv_succ_const]
    · have hmnn := (one_add_l1NormReal_pos m).le
      simp [hm]⟩

@[simp]
theorem stdPhaseWindow_apply {n : ℕ} (m : Lat n) (w : Torus n) :
    stdPhaseWindow n m w = if m = 0 then 1 else 0 := by
  change (stdPhaseWindow n).toFun m w = _
  rw [stdPhaseWindow]

theorem stdPhaseWindow_ne_zero (n : ℕ) : stdPhaseWindow n ≠ 0 := by
  intro h
  have := congrArg (fun F : SchwartzPhase n ↦ F 0 0) h
  simp at this

theorem SchwartzPhase.summable_mFourierCoeff {n : ℕ} (G : SchwartzPhase n) :
    Summable fun p : Lat n × Lat n ↦ ‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ := by
  obtain ⟨C, hC⟩ := G.decay (n + 1) (n + 1)
  obtain ⟨C₀, hC₀⟩ := G.decay (n + 1) 0
  have hC0 : 0 ≤ C := by
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC 0 0)
  have hC₀0 : 0 ≤ C₀ := by
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC₀ 0 0)
  let M : ℝ := max C₀ (C / (2 * Real.pi) ^ (n + 1))
  let C' : ℝ := 2 ^ (n + 1) * M
  have hM0 : 0 ≤ M := le_max_of_le_left hC₀0
  have hC'0 : 0 ≤ C' := by positivity
  let a : Lat n → ℝ := fun m ↦ ((1 + l1NormReal m) ^ (n + 1))⁻¹
  let b : Lat n → ℝ := fun l ↦ ((1 + ‖l‖) ^ (n + 1))⁻¹
  have ha : Summable (fun m ↦ C' * a m) := (summable_inv_one_add_l1NormReal_pow n).mul_left C'
  have hb : Summable b := by
    simpa [b] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
  have hprod : Summable fun p : Lat n × Lat n ↦ (C' * a p.1) * b p.2 :=
    Summable.mul_of_nonneg ha hb
      (fun m ↦ by have hm := one_add_l1NormReal_pos m; positivity)
      (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, l⟩ ↦ ?_) hprod
  have hm_pos := one_add_l1NormReal_pos m
  have ha_nonneg : 0 ≤ a m := by simp only [a]; positivity
  have hkm : ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ (n + 1) (fun y : Fin n → ℝ ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
        C / (1 + l1NormReal m) ^ (n + 1) := by
    intro x
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hC m x
  have hsup0 : ∀ w : Torus n, ‖G m w‖ ≤ C₀ / (1 + l1NormReal m) ^ (n + 1) := by
    intro w
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
    have h0 := hC₀ m x
    simp only [norm_iteratedFDeriv_zero] at h0
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h0
  by_cases hl : l = 0
  · subst hl
    have hb0 : b (0 : Lat n) = 1 := by simp [b]
    have h0 := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hsup0 (0 : Lat n)
    rw [hb0, mul_one]
    calc ‖UnitAddTorus.mFourierCoeff (G m) 0‖
        ≤ C₀ * a m := by simpa [a, div_eq_mul_inv] using h0
      _ ≤ M * a m := mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nonneg
      _ ≤ (2 ^ (n + 1) * M) * a m := by
          refine mul_le_mul_of_nonneg_right ?_ ha_nonneg
          exact le_mul_of_one_le_left hM0 (one_le_pow₀ (by norm_num))
  · have hl1 : 1 ≤ ‖l‖ := by
      have hne : ∃ i : Fin n, l i ≠ 0 := by
        by_contra h
        push Not at h
        exact hl (funext h)
      obtain ⟨i, hi⟩ := hne
      have h1 : (1 : ℝ) ≤ |(l i : ℝ)| := by
        have hi' : (1 : ℤ) ≤ |l i| := Int.one_le_abs hi
        exact_mod_cast hi'
      calc (1 : ℝ) ≤ |(l i : ℝ)| := h1
        _ = ‖l i‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖l‖ := norm_le_pi_norm l i
    have h2 : 1 + ‖l‖ ≤ 2 * ‖l‖ := by linarith
    have hdecay := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
      ((G.contDiff m).of_le (mod_cast le_top)) hkm l
    have hpi : (2 * Real.pi * ‖l‖) ^ (n + 1) = (2 * Real.pi) ^ (n + 1) * ‖l‖ ^ (n + 1) := by
      rw [mul_pow]
    have hlpos : 0 < ‖l‖ := by linarith
    have hnorm_le : ‖l‖ ^ (n + 1) * ‖UnitAddTorus.mFourierCoeff (G m) l‖ ≤
        (C / (2 * Real.pi) ^ (n + 1)) * a m := by
      have hppos : (0 : ℝ) < (2 * Real.pi) ^ (n + 1) := by positivity
      rw [hpi, mul_assoc, mul_comm ((2 * Real.pi) ^ (n + 1))] at hdecay
      have hdiv := (le_div_iff₀ hppos).mpr hdecay
      calc ‖l‖ ^ (n + 1) * ‖UnitAddTorus.mFourierCoeff (G m) l‖
          ≤ (C / (1 + l1NormReal m) ^ (n + 1)) / (2 * Real.pi) ^ (n + 1) := hdiv
        _ = (C / (2 * Real.pi) ^ (n + 1)) * a m := by simp [a, div_eq_mul_inv]; ring
    have h1l : (2 ^ (n + 1) * ‖l‖ ^ (n + 1))⁻¹ ≤ b l := by
      refine inv_anti₀ (by positivity) ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 _
    calc ‖UnitAddTorus.mFourierCoeff (G m) l‖
        = (‖l‖ ^ (n + 1) * ‖UnitAddTorus.mFourierCoeff (G m) l‖) * (‖l‖ ^ (n + 1))⁻¹ := by
          field_simp [hlpos.ne']
      _ ≤ ((C / (2 * Real.pi) ^ (n + 1)) * a m) * (‖l‖ ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hnorm_le (by positivity)
      _ ≤ (M * a m) * (‖l‖ ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nonneg) (by positivity)
      _ = (C' * a m) * (2 ^ (n + 1) * ‖l‖ ^ (n + 1))⁻¹ := by
          simp only [C']; field_simp
      _ ≤ (C' * a m) * b l := mul_le_mul_of_nonneg_left h1l (by positivity)

theorem SchwartzPhase.continuous_uncurry {n : ℕ} (G : SchwartzPhase n) :
    Continuous (fun z : Lat n × Torus n ↦ G z.1 z.2) :=
  continuous_iff_continuousAt.mpr fun ⟨m, w⟩ ↦ by
    have hm : {m} ∈ 𝓝 m := isOpen_discrete {m} |>.mem_nhds rfl
    have hcont : ContinuousAt (fun z : Lat n × Torus n ↦ G m z.2) (m, w) :=
      ((G.continuous_slice m).comp continuous_snd).continuousAt
    refine hcont.congr ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds hm] with z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [hz]

theorem SchwartzPhase.memLp {n : ℕ} (G : SchwartzPhase n) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fun z : Lat n × Torus n ↦ G z.1 z.2) p (phaseMeas n) := by
  obtain ⟨C₀, hC₀⟩ := G.decay (n + 1) 0
  have hC₀0 : 0 ≤ C₀ := by
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC₀ 0 0)
  have hbound : ∀ (m : Lat n) (w : Torus n), ‖G m w‖ ≤ C₀ * ((1 + l1NormReal m) ^ (n + 1))⁻¹ := by
    intro m w
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
    have h0 := hC₀ m x
    simp only [norm_iteratedFDeriv_zero] at h0
    have hkpos := one_add_l1NormReal_pos m
    calc ‖G m (fun i ↦ (x i : UnitAddCircle))‖
        = ((1 + l1NormReal m) ^ (n + 1) *
            ‖G m fun i ↦ (x i : UnitAddCircle)‖) * ((1 + l1NormReal m) ^ (n + 1))⁻¹ := by
          field_simp [hkpos.ne']
      _ ≤ C₀ * ((1 + l1NormReal m) ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
  have hmeas : AEStronglyMeasurable (fun z : Lat n × Torus n ↦ G z.1 z.2) (phaseMeas n) :=
    G.continuous_uncurry.aestronglyMeasurable
  have hle1 : ∀ (m : Lat n) (w : Torus n), ‖G m w‖ ≤ C₀ := fun m w ↦ by
    have hm_ge : 1 ≤ 1 + l1NormReal m := by linarith [l1NormReal_nonneg m]
    refine (hbound m w).trans (mul_le_of_le_one_right hC₀0 ?_)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hm_ge)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact memLp_top_of_bound hmeas C₀ (Eventually.of_forall fun ⟨m, w⟩ ↦ hle1 m w)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hpr1 : 1 ≤ p.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    rw [MemLp, eLpNorm_phaseMeas_eq hmeas hp0 hp_top,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr)]
    have hle_sum : (∑' m : Lat n, ∫⁻ w : Torus n, ‖G m w‖ₑ ^ p.toReal) ≤
        ∑' m : Lat n, ENNReal.ofReal (C₀ ^ p.toReal * ((1 + l1NormReal m) ^ (n + 1))⁻¹) := by
      refine tsum_le_tsum fun m ↦ ?_
      have hm_pos := one_add_l1NormReal_pos m
      have hm_ge : 1 ≤ 1 + l1NormReal m := by linarith [l1NormReal_nonneg m]
      have hinv_le : ((1 + l1NormReal m) ^ (n + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hm_ge)
      have hrpow_inv : (((1 + l1NormReal m) ^ (n + 1))⁻¹) ^ p.toReal ≤
          ((1 + l1NormReal m) ^ (n + 1))⁻¹ :=
        Real.rpow_le_self_of_le_one (by positivity) hinv_le hpr1
      calc (∫⁻ w : Torus n, ‖G m w‖ₑ ^ p.toReal)
          ≤ ∫⁻ _w : Torus n,
              ENNReal.ofReal (C₀ ^ p.toReal * ((1 + l1NormReal m) ^ (n + 1))⁻¹) := by
            refine lintegral_mono fun w ↦ ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖G m w‖ ^ p.toReal
                ≤ (C₀ * ((1 + l1NormReal m) ^ (n + 1))⁻¹) ^ p.toReal :=
                  Real.rpow_le_rpow (norm_nonneg _) (hbound m w) hpr.le
              _ = C₀ ^ p.toReal * (((1 + l1NormReal m) ^ (n + 1))⁻¹) ^ p.toReal :=
                  Real.mul_rpow hC₀0 (by positivity)
              _ ≤ C₀ ^ p.toReal * ((1 + l1NormReal m) ^ (n + 1))⁻¹ :=
                  mul_le_mul_of_nonneg_left hrpow_inv (by positivity)
        _ = ENNReal.ofReal (C₀ ^ p.toReal * ((1 + l1NormReal m) ^ (n + 1))⁻¹) := by
            simp [MeasureTheory.measure_univ]
    have hs : Summable fun m : Lat n ↦ C₀ ^ p.toReal * ((1 + l1NormReal m) ^ (n + 1))⁻¹ :=
      (summable_inv_one_add_l1NormReal_pow n).mul_left (C₀ ^ p.toReal)
    exact hle_sum.trans_lt hs.tsum_ofReal_lt_top

end Papers.arxiv_2202_10791

end
