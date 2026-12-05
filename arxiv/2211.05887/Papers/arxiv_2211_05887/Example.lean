module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Slodkowski, "Compact pseudoconcave
   sets", arXiv:2211.05887, https://arxiv.org/abs/2211.05887v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05887.FiberConclusion
public import Papers.arxiv_2211_05887.Pseudoconcave
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

/-!
# Example 2.3: Distinct Core and Nucleus on `OnePoint ℂ × ℂ` (`arXiv:2211.05887`)

Formalizes Example 2.3 from Zbigniew Slodkowski, *On compact pseudoconcave sets*
(`arXiv:2211.05887v1`), answering Shcherbina's Question 5.1 (`[Sh21, Question 5.1]`) on
`OnePoint ℂ × ℂ`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05887.exampleSet`,
  `Papers.arxiv_2211_05887.isCompact_exampleSet`: the compact set
  `K = (OnePoint ℂ × S¹) ∪ ({0} × closedBall 0 2) ⊂ OnePoint ℂ × ℂ`.
* `Papers.arxiv_2211_05887.exampleU`,
  `Papers.arxiv_2211_05887.exampleV`,
  `Papers.arxiv_2211_05887.exampleFiber`: the pluriharmonic coordinate functions
  `u(z, w) = Re w`, `v(z, w) = Im w` and their level sets `Y_{a,b} ⊆ K`.
* `Papers.arxiv_2211_05887.pshFiber_exampleSet_eq_of_sq_add_sq_eq_one`,
  `Papers.arxiv_2211_05887.pshFiber_exampleSet_eq_singleton_of_ne_one`,
  `Papers.arxiv_2211_05887.pshCore_exampleSet`: computation of all `C^k`-plurisubharmonic
  fibers and the core `pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet = univ ×ˢ sphere (0 : ℂ) 1`.
* `Papers.arxiv_2211_05887.exampleNucleusCandidate`,
  `Papers.arxiv_2211_05887.isLocalMaximumSet_singleton_prod_ball`,
  `Papers.arxiv_2211_05887.isPseudoconcaveSet_exampleNucleusCandidate`,
  `Papers.arxiv_2211_05887.pshNucleus_exampleSet`,
  `Papers.arxiv_2211_05887.pshCore_ssubset_pshNucleus_exampleSet`,
  `Papers.arxiv_2211_05887.example_2_3`: computation of the nucleus
  `pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet = (univ ×ˢ sphere 0 1) ∪ ({0} ×ˢ ball 0 1)`
  and strict inclusion `pshCore ⊂ pshNucleus`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Papers.arxiv_2211_05887

noncomputable section

/-! ### The compact set `exampleSet`, coordinate functions `exampleU`, `exampleV`, and fibers -/

section ExampleSetup

/-- The compact subset `K = (OnePoint ℂ × S¹) ∪ ({0} × closedBall 0 2) ⊂ OnePoint ℂ × ℂ` of
Example 2.3. -/
def exampleSet : Set (OnePoint ℂ × ℂ) :=
  ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) ∪
    ({((0 : ℂ) : OnePoint ℂ)} ×ˢ closedBall (0 : ℂ) 2)

/-- Definitional unfolding of `exampleSet`. -/
theorem exampleSet_def :
    exampleSet =
      ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) ∪
        ({((0 : ℂ) : OnePoint ℂ)} ×ˢ closedBall (0 : ℂ) 2) := by
  rfl

/-- Membership characterization of `exampleSet`. -/
theorem mem_exampleSet_iff {p : OnePoint ℂ × ℂ} :
    p ∈ exampleSet ↔
      p.2 ∈ sphere (0 : ℂ) 1 ∨ (p.1 = ((0 : ℂ) : OnePoint ℂ) ∧ p.2 ∈ closedBall (0 : ℂ) 2) := by
  simp [exampleSet]

/-- The compact set `exampleSet` is compact in `OnePoint ℂ × ℂ`. -/
theorem isCompact_exampleSet : IsCompact exampleSet :=
  (isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).union
    (isCompact_singleton.prod (isCompact_closedBall (0 : ℂ) 2))

/-- The set `exampleSet` is closed in `OnePoint ℂ × ℂ`. -/
theorem isClosed_exampleSet : IsClosed exampleSet :=
  isCompact_exampleSet.isClosed

/-- The set `exampleSet` is nonempty. -/
theorem exampleSet_nonempty : exampleSet.Nonempty :=
  ⟨(((0 : ℂ) : OnePoint ℂ), (0 : ℂ)), Or.inr ⟨rfl, mem_closedBall_self (by norm_num)⟩⟩

/-- The real-part function `u(z, w) = Re w` on `OnePoint ℂ × ℂ` (Example 2.3). -/
def exampleU (p : OnePoint ℂ × ℂ) : ℝ := p.2.re

/-- Definitional unfolding of `exampleU`. -/
theorem exampleU_def : exampleU = fun p : OnePoint ℂ × ℂ ↦ p.2.re := by rfl

/-- Evaluation of `exampleU`. -/
@[simp]
theorem exampleU_apply (p : OnePoint ℂ × ℂ) : exampleU p = p.2.re := by rfl

/-- The imaginary-part function `v(z, w) = Im w` on `OnePoint ℂ × ℂ` (Example 2.3). -/
def exampleV (p : OnePoint ℂ × ℂ) : ℝ := p.2.im

/-- Definitional unfolding of `exampleV`. -/
theorem exampleV_def : exampleV = fun p : OnePoint ℂ × ℂ ↦ p.2.im := by rfl

/-- Evaluation of `exampleV`. -/
@[simp]
theorem exampleV_apply (p : OnePoint ℂ × ℂ) : exampleV p = p.2.im := by rfl

private lemma isSmoothPshOn_re_mul_snd (k : ℕ∞) (c : ℂ) :
    IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) k (fun p : OnePoint ℂ × ℂ ↦ (c * p.2).re) univ := by
  rw [isSmoothPshOn_iff]
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hL_eq : (fun w : ℂ ↦ (c * w).re) = L := by
    ext w
    simp [L, smul_eq_mul]
  have hL_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ (c * w).re) := by
    rw [hL_eq]
    exact L.contDiff
  have hmd : ContMDiff ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) 𝓘(ℝ) ω
      (fun p : OnePoint ℂ × ℂ ↦ (c * p.2).re) := by
    have hsnd : ContMDiff ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) (𝓘(ℂ).restrictScalars ℝ) ω
        (Prod.snd : OnePoint ℂ × ℂ → ℂ) := by
      rw [ModelWithCorners.restrictScalars_prod]
      exact contMDiff_snd
    rw [modelWithCornersSelf_restrictScalars] at hsnd
    have hL_w : ContDiff ℝ ω (fun w : ℂ ↦ (c * w).re) := by
      rw [hL_eq]
      exact L.contDiff
    exact hL_w.contMDiff.comp hsnd
  refine ⟨isOpen_univ, (hmd.of_le le_top).contMDiffOn, ?_⟩
  have hlevi : ∀ w : ℂ, TauCeti.leviForm (fun z : ℂ ↦ (c * z).re) w = 0 := fun w ↦
    TauCeti.leviForm_re_eq_zero ((contDiff_const.mul contDiff_id).contDiffAt)
  have hpsh_ℂ : Complex.IsPlurisubharmonicOn (fun w : ℂ ↦ (((c * w).re : ℝ) : EReal)) univ :=
    (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
      (hL_cd.of_le (by simp)).contDiffOn).2 fun w _ v ↦ by
        rw [hlevi w]
        simp
  have hpsh_mfd : Complex.IsManifoldPlurisubharmonicOn 𝓘(ℂ)
      (fun w : ℂ ↦ (((c * w).re : ℝ) : EReal)) univ :=
    Complex.isManifoldPlurisubharmonicOn_modelSpace_iff.2 hpsh_ℂ
  have hsnd_md : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (Prod.snd : OnePoint ℂ × ℂ → ℂ) :=
    mdifferentiable_snd
  have hcomp := hpsh_mfd.comp_mdifferentiableOn (I := 𝓘(ℂ).prod 𝓘(ℂ))
    (isOpen_univ : IsOpen (univ : Set (OnePoint ℂ × ℂ))) (isOpen_univ : IsOpen (univ : Set ℂ))
    hsnd_md.mdifferentiableOn (mapsTo_univ _ _)
  exact hcomp

/-- `exampleU` is globally `C^k`-plurisubharmonic on `OnePoint ℂ × ℂ`. -/
theorem isSmoothPshOn_exampleU (k : ℕ∞) :
    IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) k exampleU univ := by
  have heq : exampleU = fun p : OnePoint ℂ × ℂ ↦ ((1 : ℂ) * p.2).re := by
    ext p; simp
  rw [heq]
  exact isSmoothPshOn_re_mul_snd k 1

/-- `-exampleU` is globally `C^k`-plurisubharmonic on `OnePoint ℂ × ℂ`. -/
theorem isSmoothPshOn_neg_exampleU (k : ℕ∞) :
    IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) k (fun p ↦ -exampleU p) univ := by
  have heq : (fun p : OnePoint ℂ × ℂ ↦ -exampleU p) = fun p ↦ ((-1 : ℂ) * p.2).re := by
    ext p; simp
  rw [heq]
  exact isSmoothPshOn_re_mul_snd k (-1)

/-- `exampleV` is globally `C^k`-plurisubharmonic on `OnePoint ℂ × ℂ`. -/
theorem isSmoothPshOn_exampleV (k : ℕ∞) :
    IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) k exampleV univ := by
  have heq : exampleV = fun p : OnePoint ℂ × ℂ ↦ ((-Complex.I) * p.2).re := by
    ext p; simp
  rw [heq]
  exact isSmoothPshOn_re_mul_snd k (-Complex.I)

/-- `-exampleV` is globally `C^k`-plurisubharmonic on `OnePoint ℂ × ℂ`. -/
theorem isSmoothPshOn_neg_exampleV (k : ℕ∞) :
    IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) k (fun p ↦ -exampleV p) univ := by
  have heq : (fun p : OnePoint ℂ × ℂ ↦ -exampleV p) = fun p ↦ (Complex.I * p.2).re := by
    ext p; simp
  rw [heq]
  exact isSmoothPshOn_re_mul_snd k Complex.I

/-- The level set `Y_{a,b} = {(z, w) ∈ exampleSet | u(z, w) = a ∧ v(z, w) = b}` of Example 2.3. -/
def exampleFiber (a b : ℝ) : Set (OnePoint ℂ × ℂ) :=
  {p ∈ exampleSet | exampleU p = a ∧ exampleV p = b}

/-- Definitional unfolding of `exampleFiber`. -/
theorem exampleFiber_def (a b : ℝ) :
    exampleFiber a b = {p ∈ exampleSet | exampleU p = a ∧ exampleV p = b} := by
  rfl

/-- Membership characterization of `exampleFiber`. -/
theorem mem_exampleFiber_iff {a b : ℝ} {p : OnePoint ℂ × ℂ} :
    p ∈ exampleFiber a b ↔ p ∈ exampleSet ∧ p.2 = (a : ℂ) + (b : ℂ) * Complex.I := by
  simp only [exampleFiber_def, mem_ofPred_eq, exampleU_apply, exampleV_apply]
  constructor
  · rintro ⟨hp, ha, hb⟩
    exact ⟨hp, Complex.ext (by simpa using ha) (by simpa using hb)⟩
  · rintro ⟨hp, hw⟩
    refine ⟨hp, ?_, ?_⟩
    · simp [hw]
    · simp [hw]

private lemma norm_sq_add_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma mem_sphere_zero_one_iff_sq_add_sq {a b : ℝ} :
    ((a : ℂ) + (b : ℂ) * Complex.I) ∈ sphere (0 : ℂ) 1 ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    rw [← norm_sq_add_mul_I a b, h, one_pow]
  · intro h
    have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_add_mul_I, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

private lemma mem_closedBall_zero_two_iff_sq_add_sq {a b : ℝ} :
    ((a : ℂ) + (b : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 2 ↔ a ^ 2 + b ^ 2 ≤ 4 := by
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    rw [← norm_sq_add_mul_I a b]
    nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]
  · intro h
    have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_add_mul_I]
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- When `a ^ 2 + b ^ 2 = 1`, `exampleFiber a b = univ ×ˢ {a + b * I}`. -/
theorem exampleFiber_eq_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    exampleFiber a b = (univ : Set (OnePoint ℂ)) ×ˢ {(a : ℂ) + (b : ℂ) * Complex.I} := by
  ext p
  simp only [mem_exampleFiber_iff, mem_prod, mem_univ, true_and, mem_singleton_iff]
  constructor
  · exact fun ⟨_, hp⟩ ↦ hp
  · intro hp
    refine ⟨mem_exampleSet_iff.2 (Or.inl ?_), hp⟩
    rw [hp]
    exact mem_sphere_zero_one_iff_sq_add_sq.2 hab

/-- When `a ^ 2 + b ^ 2 ≠ 1` and `a ^ 2 + b ^ 2 ≤ 4`, `exampleFiber a b = {((0 : ℂ), a + b * I)}`.
-/
theorem exampleFiber_eq_singleton_of_ne_one {a b : ℝ} (hne : a ^ 2 + b ^ 2 ≠ 1)
    (hle : a ^ 2 + b ^ 2 ≤ 4) :
    exampleFiber a b = {(((0 : ℂ) : OnePoint ℂ), (a : ℂ) + (b : ℂ) * Complex.I)} := by
  ext p
  rw [mem_exampleFiber_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hw⟩
    rcases mem_exampleSet_iff.1 hp with hs | ⟨hz, _⟩
    · rw [hw] at hs
      exact absurd (mem_sphere_zero_one_iff_sq_add_sq.1 hs) hne
    · exact Prod.ext hz hw
  · rintro rfl
    refine ⟨mem_exampleSet_iff.2 (Or.inr ⟨rfl, ?_⟩), rfl⟩
    exact mem_closedBall_zero_two_iff_sq_add_sq.2 hle

end ExampleSetup

/-! ### Liouville slices, `pshFiber`, and `pshCore` of `exampleSet` -/

section CoreCalculation

/-- Every horizontal slice `OnePoint ℂ × {c}` is compact in `OnePoint ℂ × ℂ`. -/
theorem isCompact_onePoint_prod_singleton (c : ℂ) :
    IsCompact ((univ : Set (OnePoint ℂ)) ×ˢ {c}) :=
  isCompact_univ.prod isCompact_singleton

/-- Every horizontal slice `OnePoint ℂ × {c}` is a `C^k`-Liouville set in `OnePoint ℂ × ℂ`. -/
theorem isLiouvilleSet_onePoint_prod_singleton (k : ℕ∞) (c : ℂ) :
    IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {c}) := by
  rw [isLiouvilleSet_iff]
  refine ⟨(isCompact_onePoint_prod_singleton c).isClosed, ?_, fun u hu_set _ x hx y hy ↦ ?_⟩
  · refine ⟨(((0 : ℂ) : OnePoint ℂ), c), ⟨mem_univ _, rfl⟩,
        (OnePoint.infty, c), ⟨mem_univ _, rfl⟩, fun heq ↦ ?_⟩
    exact OnePoint.coe_ne_infty (0 : ℂ) (congrArg Prod.fst heq)
  · obtain ⟨U, hU_open, hSU, hu_sm⟩ := (isSmoothPshOnSet_iff _).1 hu_set
    let f : OnePoint ℂ → OnePoint ℂ × ℂ := fun z ↦ (z, c)
    have hf_diff : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) f :=
      (mdifferentiable_id (I := 𝓘(ℂ))).prodMk (mdifferentiable_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)))
    have hf_maps : MapsTo f univ U := fun z _ ↦ hSU ⟨mem_univ z, rfl⟩
    have hcomp_psh : Complex.IsManifoldPlurisubharmonicOn 𝓘(ℂ)
        ((fun w ↦ (u w : EReal)) ∘ f) univ :=
      (hu_sm.isManifoldPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))).comp_mdifferentiableOn
        𝓘(ℂ) isOpen_univ hU_open hf_diff.mdifferentiableOn hf_maps
    have hconst := Complex.onePoint_eq_const_of_isManifoldPlurisubharmonicOn hcomp_psh x.1 y.1
    rw [Function.comp_apply, Function.comp_apply, EReal.coe_eq_coe_iff] at hconst
    rcases hx with ⟨_, hxc⟩
    rcases hy with ⟨_, hyc⟩
    rw [mem_singleton_iff] at hxc hyc
    have hx_eq : f x.1 = x := Prod.ext rfl hxc.symm
    have hy_eq : f y.1 = y := Prod.ext rfl hyc.symm
    rwa [hx_eq, hy_eq] at hconst

/-- When `a ^ 2 + b ^ 2 = 1`, `exampleFiber a b` is compact. -/
theorem isCompact_exampleFiber_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsCompact (exampleFiber a b) := by
  rw [exampleFiber_eq_of_sq_add_sq_eq_one hab]
  exact isCompact_onePoint_prod_singleton _

/-- When `a ^ 2 + b ^ 2 = 1`, `exampleFiber a b` is a `C^k`-Liouville set. -/
theorem isLiouvilleSet_exampleFiber_of_sq_add_sq_eq_one (k : ℕ∞) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k (exampleFiber a b) := by
  rw [exampleFiber_eq_of_sq_add_sq_eq_one hab]
  exact isLiouvilleSet_onePoint_prod_singleton k _

/-- For `a ^ 2 + b ^ 2 = 1` and any `z : OnePoint ℂ`, the `C^k`-plurisubharmonic fiber of
`(z, a + b * I)` in `exampleSet` is `univ ×ˢ {a + b * I}` (= `exampleFiber a b`). -/
theorem pshFiber_exampleSet_eq_of_sq_add_sq_eq_one (k : ℕ∞) (z : OnePoint ℂ) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    pshFiber (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet (z, (a : ℂ) + (b : ℂ) * Complex.I) =
      (univ : Set (OnePoint ℂ)) ×ˢ {(a : ℂ) + (b : ℂ) * Complex.I} := by
  let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hS_sub : (univ : Set (OnePoint ℂ)) ×ˢ {w} ⊆ exampleSet := fun q ⟨_, hq⟩ ↦
    mem_exampleSet_iff.2 (Or.inl (by
      rw [mem_singleton_iff.1 hq]
      exact mem_sphere_zero_one_iff_sq_add_sq.2 hab))
  have hS_comp : IsCompact ((univ : Set (OnePoint ℂ)) ×ˢ {w}) :=
    isCompact_onePoint_prod_singleton w
  have hS_liou : IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {w}) :=
    isLiouvilleSet_onePoint_prod_singleton k w
  ext q
  simp only [mem_pshFiber_iff, mem_prod, mem_univ, true_and, mem_singleton_iff]
  constructor
  · rintro ⟨_, hq_eq⟩
    have hu_set : IsSmoothPshOnSet (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet exampleU :=
      (isSmoothPshOnSet_iff _).2 ⟨univ, isOpen_univ, subset_univ _, isSmoothPshOn_exampleU k⟩
    have hv_set : IsSmoothPshOnSet (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet exampleV :=
      (isSmoothPshOnSet_iff _).2 ⟨univ, isOpen_univ, subset_univ _, isSmoothPshOn_exampleV k⟩
    have hre := hq_eq exampleU hu_set
    have him := hq_eq exampleV hv_set
    exact Complex.ext (by simpa using hre) (by simpa using him)
  · intro hqw
    refine ⟨hS_sub ⟨mem_univ _, hqw⟩, fun u hu_set ↦ ?_⟩
    obtain ⟨U, hU_open, hKU, hu_sm⟩ := (isSmoothPshOnSet_iff _).1 hu_set
    have hu_S : IsSmoothPshOnSet (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {w}) u :=
      (isSmoothPshOnSet_iff _).2 ⟨U, hU_open, hS_sub.trans hKU, hu_sm⟩
    have hbdd : BddAbove (u '' ((univ : Set (OnePoint ℂ)) ×ˢ {w})) :=
      (hS_comp.image_of_continuousOn
        ((hu_sm.continuousOn (𝓘(ℂ).prod 𝓘(ℂ))).mono (hS_sub.trans hKU))).bddAbove
    exact hS_liou.eq_on (𝓘(ℂ).prod 𝓘(ℂ)) hu_S hbdd q ⟨mem_univ _, hqw⟩ (z, w)
      ⟨mem_univ _, rfl⟩

/-- When `a ^ 2 + b ^ 2 ≠ 1` and `a ^ 2 + b ^ 2 ≤ 4`, the `C^k`-plurisubharmonic fiber of
`((0 : ℂ), a + b * I)` in `exampleSet` is the singleton `{((0 : ℂ), a + b * I)}`. -/
theorem pshFiber_exampleSet_eq_singleton_of_ne_one (k : ℕ∞) {a b : ℝ}
    (hne : a ^ 2 + b ^ 2 ≠ 1) (hle : a ^ 2 + b ^ 2 ≤ 4) :
    pshFiber (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet
        (((0 : ℂ) : OnePoint ℂ), (a : ℂ) + (b : ℂ) * Complex.I) =
      {(((0 : ℂ) : OnePoint ℂ), (a : ℂ) + (b : ℂ) * Complex.I)} := by
  let p : OnePoint ℂ × ℂ := (((0 : ℂ) : OnePoint ℂ), (a : ℂ) + (b : ℂ) * Complex.I)
  have hp_K : p ∈ exampleSet :=
    mem_exampleSet_iff.2 (Or.inr ⟨rfl, mem_closedBall_zero_two_iff_sq_add_sq.2 hle⟩)
  ext q
  rw [mem_pshFiber_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hq_K, hq_eq⟩
    have hu_set : IsSmoothPshOnSet (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet exampleU :=
      (isSmoothPshOnSet_iff _).2 ⟨univ, isOpen_univ, subset_univ _, isSmoothPshOn_exampleU k⟩
    have hv_set : IsSmoothPshOnSet (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet exampleV :=
      (isSmoothPshOnSet_iff _).2 ⟨univ, isOpen_univ, subset_univ _, isSmoothPshOn_exampleV k⟩
    have hre := hq_eq exampleU hu_set
    have him := hq_eq exampleV hv_set
    have hq_mem : q ∈ exampleFiber a b :=
      (mem_exampleFiber_iff).2 ⟨hq_K, Complex.ext (by simpa using hre) (by simpa using him)⟩
    rwa [exampleFiber_eq_singleton_of_ne_one hne hle, mem_singleton_iff] at hq_mem
  · rintro rfl
    exact ⟨hp_K, fun _ _ ↦ rfl⟩

/-- In Example 2.3, the `C^k`-core of `exampleSet` is `OnePoint ℂ × S¹` for every `k : ℕ∞`. -/
theorem pshCore_exampleSet (k : ℕ∞) :
    pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet = (univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1 := by
  ext p
  constructor
  · intro hp_core
    have hp_K : p ∈ exampleSet := pshCore_subset (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet hp_core
    rcases mem_exampleSet_iff.1 hp_K with hs | ⟨hz, hcb⟩
    · exact ⟨mem_univ _, hs⟩
    · by_contra hnot
      have hs : p.2 ∉ sphere (0 : ℂ) 1 := fun h ↦ hnot ⟨mem_univ _, h⟩
      have hp_eq : p = (((0 : ℂ) : OnePoint ℂ), (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I) :=
        Prod.ext hz (Complex.re_add_im p.2).symm
      have hne : p.2.re ^ 2 + p.2.im ^ 2 ≠ 1 := by
        intro heq
        apply hs
        rw [← Complex.re_add_im p.2]
        exact mem_sphere_zero_one_iff_sq_add_sq.2 heq
      have hle : p.2.re ^ 2 + p.2.im ^ 2 ≤ 4 := by
        rw [← mem_closedBall_zero_two_iff_sq_add_sq, Complex.re_add_im]
        exact hcb
      have hfib : pshFiber (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet p = {p} := by
        rw [hp_eq]
        exact pshFiber_exampleSet_eq_singleton_of_ne_one k hne hle
      exact thm_2_1_a (𝓘(ℂ).prod 𝓘(ℂ)) isCompact_exampleSet hp_K hfib hp_core
  · intro ⟨_, hp_sph⟩
    have hS_sub : (univ : Set (OnePoint ℂ)) ×ˢ {p.2} ⊆ exampleSet := fun q ⟨_, hq⟩ ↦
      mem_exampleSet_iff.2 (Or.inl (by rwa [mem_singleton_iff.1 hq]))
    have hS_liou := isLiouvilleSet_onePoint_prod_singleton k p.2
    exact hS_liou.subset_pshCore (𝓘(ℂ).prod 𝓘(ℂ)) isCompact_exampleSet hS_sub ⟨mem_univ _, rfl⟩

end CoreCalculation

/-! ### Nucleus candidate, strict plurisubharmonic annulus barrier, and `pshCore ⊂ pshNucleus` -/

section NucleusCalculation

/-- The nucleus candidate `K₁ = (OnePoint ℂ × S¹) ∪ ({0} × D(0, 1))` of Example 2.3. -/
def exampleNucleusCandidate : Set (OnePoint ℂ × ℂ) :=
  ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) ∪
    ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1)

/-- Definitional unfolding of `exampleNucleusCandidate`. -/
theorem exampleNucleusCandidate_def :
    exampleNucleusCandidate =
      ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) ∪
        ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) := by
  rfl

/-- Membership characterization of `exampleNucleusCandidate`. -/
theorem mem_exampleNucleusCandidate_iff {p : OnePoint ℂ × ℂ} :
    p ∈ exampleNucleusCandidate ↔
      p.2 ∈ sphere (0 : ℂ) 1 ∨ (p.1 = ((0 : ℂ) : OnePoint ℂ) ∧ p.2 ∈ ball (0 : ℂ) 1) := by
  simp [exampleNucleusCandidate]

/-- Alternative closed-ball decomposition of `exampleNucleusCandidate`. -/
theorem exampleNucleusCandidate_eq_union_closedBall :
    exampleNucleusCandidate =
      ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) ∪
        ({((0 : ℂ) : OnePoint ℂ)} ×ˢ closedBall (0 : ℂ) 1) := by
  ext p
  simp only [mem_exampleNucleusCandidate_iff, mem_union, mem_prod, mem_univ, true_and,
    mem_singleton_iff, mem_sphere_zero_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2.le⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · rcases lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inr ⟨h1, hlt⟩
      · exact Or.inl heq

/-- `exampleNucleusCandidate` equals `pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet ∪ ({0} × D(0, 1))`.
-/
theorem exampleNucleusCandidate_eq_pshCore_union (k : ℕ∞) :
    exampleNucleusCandidate =
      pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet ∪ ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) := by
  rw [pshCore_exampleSet k, exampleNucleusCandidate_def]

/-- `exampleNucleusCandidate` is closed in `OnePoint ℂ × ℂ`. -/
theorem isClosed_exampleNucleusCandidate : IsClosed exampleNucleusCandidate := by
  rw [exampleNucleusCandidate_eq_union_closedBall]
  exact (isClosed_univ.prod isClosed_sphere).union (isClosed_singleton.prod isClosed_closedBall)

/-- `exampleNucleusCandidate` is a subset of `exampleSet`. -/
theorem exampleNucleusCandidate_subset_exampleSet : exampleNucleusCandidate ⊆ exampleSet := by
  intro p hp
  rcases mem_exampleNucleusCandidate_iff.1 hp with hs | ⟨hz, hb⟩
  · exact mem_exampleSet_iff.2 (Or.inl hs)
  · exact mem_exampleSet_iff.2 (Or.inr ⟨hz, ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)) hb⟩)

/-- `exampleNucleusCandidate` is compact in `OnePoint ℂ × ℂ`. -/
theorem isCompact_exampleNucleusCandidate : IsCompact exampleNucleusCandidate :=
  isCompact_exampleSet.of_isClosed_subset isClosed_exampleNucleusCandidate
    exampleNucleusCandidate_subset_exampleSet

/-- The core slice `OnePoint ℂ × S¹` is pseudoconcave in `OnePoint ℂ × ℂ`. -/
theorem isPseudoconcaveSet_onePoint_prod_sphere :
    IsPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ)) ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) := by
  let ℱ : Set (Set (OnePoint ℂ × ℂ)) :=
    {X | ∃ w ∈ sphere (0 : ℂ) 1, X = (univ : Set (OnePoint ℂ)) ×ˢ {w}}
  have hU_eq : ⋃₀ ℱ = (univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1 := by
    ext p
    simp only [mem_sUnion, mem_ofPred_eq, mem_prod, mem_univ, true_and, ℱ]
    constructor
    · rintro ⟨X, ⟨w, hw, rfl⟩, _, hpw⟩
      rwa [mem_singleton_iff.1 hpw]
    · intro hp
      exact ⟨_, ⟨p.2, hp, rfl⟩, mem_univ _, rfl⟩
  have hclosed : IsClosed (⋃₀ ℱ) := by
    rw [hU_eq]
    exact isClosed_univ.prod isClosed_sphere
  have hloc : ∀ X ∈ ℱ, IsLocalMaximumSet (𝓘(ℂ).prod 𝓘(ℂ)) X := by
    rintro _ ⟨w, _, rfl⟩
    exact ((isLiouvilleSet_onePoint_prod_singleton ⊤ w).isPseudoconcaveSet
      (𝓘(ℂ).prod 𝓘(ℂ))).isLocalMaximumSet
  rw [← hU_eq]
  exact isPseudoconcaveSet_sUnion (𝓘(ℂ).prod 𝓘(ℂ)) hclosed hloc

/-- The core slice `OnePoint ℂ × S¹` is a local maximum set in `OnePoint ℂ × ℂ`. -/
theorem isLocalMaximumSet_onePoint_prod_sphere :
    IsLocalMaximumSet (𝓘(ℂ).prod 𝓘(ℂ)) ((univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1) :=
  isPseudoconcaveSet_onePoint_prod_sphere.isLocalMaximumSet

/-- The open disc fiber `{((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1` is a non-closed local
maximum set in `OnePoint ℂ × ℂ`. -/
theorem isLocalMaximumSet_singleton_prod_ball :
    IsLocalMaximumSet (𝓘(ℂ).prod 𝓘(ℂ)) ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) := by
  rw [isLocalMaximumSet_iff]
  have hloc_cl : IsLocallyClosed ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) := by
    have heq : ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1 : Set (OnePoint ℂ × ℂ)) =
        ({((0 : ℂ) : OnePoint ℂ)} ×ˢ (univ : Set ℂ)) ∩
          ((univ : Set (OnePoint ℂ)) ×ˢ ball 0 1) := by
      ext p; simp
    rw [heq]
    exact (isClosed_singleton.prod isClosed_univ).isLocallyClosed.inter
      (isOpen_univ.prod isOpen_ball).isLocallyClosed
  refine ⟨hloc_cl, ?_⟩
  rintro ⟨p, V, v, hp_mem, hV_open, hpV, hv_sm, _, hmax⟩
  rcases hp_mem with ⟨hp_z, hp_w⟩
  rw [mem_singleton_iff] at hp_z
  let ι : ℂ → OnePoint ℂ × ℂ := fun ζ ↦ (((0 : ℂ) : OnePoint ℂ), ζ)
  have hι_diff : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ι :=
    (mdifferentiable_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))).prodMk (mdifferentiable_id (I := 𝓘(ℂ)))
  have hΩ_open : IsOpen (ι ⁻¹' V ∩ ball (0 : ℂ) 1) :=
    (hV_open.preimage hι_diff.continuous).inter isOpen_ball
  have hp₂_mem : p.2 ∈ ι ⁻¹' V ∩ ball (0 : ℂ) 1 := by
    refine ⟨?_, hp_w⟩
    rw [Set.mem_preimage]
    change (((0 : ℂ) : OnePoint ℂ), p.2) ∈ V
    rwa [← hp_z, Prod.mk.eta]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ_open p.2 hp₂_mem
  have hball_conn : IsConnected (ball p.2 r) :=
    (convex_ball p.2 r).isConnected (nonempty_ball.2 hr_pos)
  have hmaps : MapsTo ι (ball p.2 r) V := fun ζ hζ ↦ (hr_sub hζ).1
  have hcomp_psh : Complex.IsManifoldPlurisubharmonicOn 𝓘(ℂ)
      ((fun q ↦ (v q : EReal)) ∘ ι) (ball p.2 r) :=
    (hv_sm.isManifoldPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))).comp_mdifferentiableOn
      𝓘(ℂ) isOpen_ball hV_open hι_diff.mdifferentiableOn hmaps
  have hp_eq : ι p.2 = p := Prod.ext hp_z.symm rfl
  have hle : ∀ ζ ∈ ball p.2 r,
      ((fun q ↦ (v q : EReal)) ∘ ι) ζ ≤ ((fun q ↦ (v q : EReal)) ∘ ι) p.2 := by
    intro ζ hζ
    dsimp only [Function.comp_apply]
    rw [EReal.coe_le_coe_iff, hp_eq]
    by_cases hζ_eq : ζ = p.2
    · rw [hζ_eq, ← hp_eq]
    · have hι_mem : ι ζ ∈ V ∩ ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) :=
        ⟨(hr_sub hζ).1, mem_singleton _, (hr_sub hζ).2⟩
      have hι_ne : ι ζ ≠ p := fun heq ↦ hζ_eq (congrArg Prod.snd heq)
      exact (hmax (ι ζ) hι_mem hι_ne).le
  have hconst := hcomp_psh.eq_of_le_of_isConnected 𝓘(ℂ) isOpen_ball hball_conn
    (mem_ball_self hr_pos) hle
  let ζ₁ : ℂ := p.2 + ((r / 2 : ℝ) : ℂ)
  have hζ₁_ball : ζ₁ ∈ ball p.2 r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hζ₁_ne : ζ₁ ≠ p.2 := by
    intro heq
    have hzero : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [ζ₁] using heq
    have hr0 : r / 2 = 0 := Complex.ofReal_eq_zero.1 hzero
    linarith
  have hveq : v (ι ζ₁) = v (ι p.2) := by
    have h1 := hconst ζ₁ hζ₁_ball
    dsimp only [Function.comp_apply] at h1
    exact EReal.coe_eq_coe_iff.1 h1
  have hι₁_mem : ι ζ₁ ∈ V ∩ ({((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1) :=
    ⟨(hr_sub hζ₁_ball).1, mem_singleton _, (hr_sub hζ₁_ball).2⟩
  have hι₁_ne : ι ζ₁ ≠ p := fun heq ↦ hζ₁_ne (congrArg Prod.snd heq)
  have hlt : v (ι ζ₁) < v p := hmax (ι ζ₁) hι₁_mem hι₁_ne
  rw [hp_eq] at hveq
  linarith

/-- `exampleNucleusCandidate` is pseudoconcave in `OnePoint ℂ × ℂ` (by Proposition 1.2(a)). -/
theorem isPseudoconcaveSet_exampleNucleusCandidate :
    IsPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ)) exampleNucleusCandidate := by
  let ℱ : Set (Set (OnePoint ℂ × ℂ)) :=
    {(univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1,
      {((0 : ℂ) : OnePoint ℂ)} ×ˢ ball (0 : ℂ) 1}
  have hU_eq : ⋃₀ ℱ = exampleNucleusCandidate := by
    rw [sUnion_pair, exampleNucleusCandidate_def]
  have hclosed : IsClosed (⋃₀ ℱ) := by
    rw [hU_eq]
    exact isClosed_exampleNucleusCandidate
  have hloc : ∀ X ∈ ℱ, IsLocalMaximumSet (𝓘(ℂ).prod 𝓘(ℂ)) X := by
    intro X hX
    rcases hX with rfl | rfl
    · exact isLocalMaximumSet_onePoint_prod_sphere
    · exact isLocalMaximumSet_singleton_prod_ball
  rw [← hU_eq]
  exact isPseudoconcaveSet_sUnion (𝓘(ℂ).prod 𝓘(ℂ)) hclosed hloc

/-- `exampleNucleusCandidate ⊆ pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet`. -/
theorem exampleNucleusCandidate_subset_pshNucleus :
    exampleNucleusCandidate ⊆ pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet :=
  subset_pshNucleus_of_isPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ))
    isPseudoconcaveSet_exampleNucleusCandidate exampleNucleusCandidate_subset_exampleSet

private lemma extChartAt_prod_coe_symm (z₀ w : ℂ) :
    (extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) (((z₀ : ℂ) : OnePoint ℂ), w)).symm =
      fun y : ℂ × ℂ ↦ ((y.1 : OnePoint ℂ), y.2) := by
  rw [extChartAt_prod]
  ext y
  · simp [extChartAt, OnePoint.chartAt_coe, OnePoint.affineChart_symm_apply]
  · simp [extChartAt]

private lemma extChartAt_prod_coe_apply (z₀ w : ℂ) (q : OnePoint ℂ × ℂ) :
    extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) (((z₀ : ℂ) : OnePoint ℂ), w) q =
      (OnePoint.affineChart q.1, q.2) := by
  rw [extChartAt_prod]
  ext <;> simp [extChartAt, OnePoint.chartAt_coe]

private lemma isSmoothStrictlyPshOn_annulus_barrier (w₁ : ℂ) :
    let V : Set (OnePoint ℂ × ℂ) := OnePoint.affineChart.source ×ˢ {w : ℂ | 1 < ‖w‖}
    let v : OnePoint ℂ × ℂ → ℝ := fun q ↦
      ‖OnePoint.affineChart q.1‖ ^ 2 + (1 / 2 : ℝ) * ‖q.2‖ ^ 2 + (q.2 * star w₁).re
    IsOpen V ∧
      IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) ⊤ v V ∧
      Complex.IsManifoldStrictlyPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))
        (fun q ↦ (v q : EReal)) V := by
  let V : Set (OnePoint ℂ × ℂ) := OnePoint.affineChart.source ×ˢ {w : ℂ | 1 < ‖w‖}
  let v : OnePoint ℂ × ℂ → ℝ := fun q ↦
    ‖OnePoint.affineChart q.1‖ ^ 2 + (1 / 2 : ℝ) * ‖q.2‖ ^ 2 + (q.2 * star w₁).re
  let v_coord : ℂ × ℂ → ℝ := fun y ↦
    ‖y.1‖ ^ 2 + (1 / 2 : ℝ) * ‖y.2‖ ^ 2 + (y.2 * star w₁).re
  have hV_open : IsOpen V :=
    OnePoint.affineChart.open_source.prod (isOpen_Ioi.preimage continuous_norm)
  have hV_ne : V.Nonempty :=
    ⟨(((0 : ℂ) : OnePoint ℂ), (2 : ℂ)),
      by simp [OnePoint.affineChart_source], by simp⟩
  let fstR : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
  let sndR : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ
  let linW : ℂ × ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp
      (((star w₁ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp sndR)
  have hlinW_eq : (fun y : ℂ × ℂ ↦ (y.2 * star w₁).re) = linW := by
    ext y
    simp [linW, sndR, smul_eq_mul, mul_comm]
  have hv_coord_cd : ContDiff ℝ ∞ v_coord := by
    have h1 : ContDiff ℝ ∞ (fun y : ℂ × ℂ ↦ ‖y.1‖ ^ 2) :=
      (contDiff_norm_sq ℂ).comp fstR.contDiff
    have h2 : ContDiff ℝ ∞ (fun y : ℂ × ℂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2) :=
      contDiff_const.mul ((contDiff_norm_sq ℂ).comp sndR.contDiff)
    have h3 : ContDiff ℝ ∞ (fun y : ℂ × ℂ ↦ (y.2 * star w₁).re) := by
      rw [hlinW_eq]
      exact linW.contDiff
    exact (h1.add h2).add h3
  have hv_md : ContMDiffOn ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) 𝓘(ℝ)
      ((⊤ : ℕ∞) : ℕ∞ω) v V := by
    intro p hp
    have hp_ne : p.1 ≠ OnePoint.infty := by
      simpa [OnePoint.affineChart_source] using hp.1
    obtain ⟨z₀, hz₀⟩ := OnePoint.ne_infty_iff_exists.1 hp_ne
    have hp_eq : p = (((z₀ : ℂ) : OnePoint ℂ), p.2) := Prod.ext hz₀.symm rfl
    have : IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ((⊤ : ℕ∞) : ℕ∞ω) (OnePoint ℂ × ℂ) :=
      IsManifold.of_le (n := ω) le_top
    have : IsManifold ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) ((⊤ : ℕ∞) : ℕ∞ω)
        (OnePoint ℂ × ℂ) :=
      TauCeti.ComplexManifold.isManifold_restrictScalars_real
    have hsrc_mem : p ∈ (chartAt (ModelProd ℂ ℂ) p).source := mem_chart_source _ p
    have he_md : ContMDiffAt ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) 𝓘(ℝ, ℂ × ℂ)
        ((⊤ : ℕ∞) : ℕ∞ω) (extChartAt ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) p) p :=
      contMDiffAt_extChartAt' hsrc_mem
    have he_eq : extChartAt ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) p =
        extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p := by
      ext y <;> simp [extChartAt, OpenPartialHomeomorph.extend]
    rw [he_eq] at he_md
    have hv_coord_cd' : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) v_coord := hv_coord_cd
    have hcomp_md : ContMDiffAt ((𝓘(ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) 𝓘(ℝ)
        ((⊤ : ℕ∞) : ℕ∞ω) (fun q ↦ v_coord (extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p q)) p :=
      hv_coord_cd'.contDiffAt.contMDiffAt.comp p he_md
    have hev : v =ᶠ[𝓝 p] fun q ↦ v_coord (extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p q) := by
      have hsrc_nhds : (extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p).source ∈ 𝓝 p :=
        extChartAt_source_mem_nhds p
      filter_upwards [hsrc_nhds] with q _
      rw [hp_eq, extChartAt_prod_coe_apply]
    exact (hcomp_md.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hv_coord_strict : ∀ y : ℂ × ℂ, TauCeti.IsStrictlyPlurisubharmonicAt v_coord y := by
    intro y
    refine TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun u hu ↦ ?_
    let f₁ : ℂ × ℂ → ℝ := fun z ↦ ‖z.1‖ ^ 2
    let f₂ : ℂ × ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
    let f₃ : ℂ × ℂ → ℝ := fun z ↦ (z.2 * star w₁).re
    have h2le : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    have hf₁_cd : ContDiffAt ℝ 2 f₁ y :=
      ((contDiff_norm_sq ℂ).comp fstR.contDiff).contDiffAt.of_le h2le
    have hf₂_cd : ContDiffAt ℝ 2 f₂ y :=
      (contDiff_const.mul ((contDiff_norm_sq ℂ).comp sndR.contDiff)).contDiffAt.of_le h2le
    have hf₃_cd : ContDiffAt ℝ 2 f₃ y := by
      have hlin : ContDiff ℝ 2 f₃ := by
        change ContDiff ℝ 2 (fun z : ℂ × ℂ ↦ (z.2 * star w₁).re)
        rw [hlinW_eq]
        exact linW.contDiff.of_le h2le
      exact hlin.contDiffAt
    have hf₁₂_cd : ContDiffAt ℝ 2 (f₁ + f₂) y := hf₁_cd.add hf₂_cd
    have hv_eq : v_coord = (f₁ + f₂) + f₃ := by
      ext z
      simp [v_coord, f₁, f₂, f₃]
    have hlevi_f₁ : (((TauCeti.leviForm f₁ y) u) u).re = ‖u.1‖ ^ 2 := by
      have heq : f₁ = fun z : ℂ × ℂ ↦ ‖ContinuousLinearMap.fst ℂ ℂ ℂ z - 0‖ ^ 2 := by
        ext z; simp [f₁]
      rw [heq, TauCeti.re_leviForm_norm_sq_sub_comp_apply_self
        (ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contDiffAt, ContinuousLinearMap.fderiv]
      rfl
    have hlevi_f₂ : (((TauCeti.leviForm f₂ y) u) u).re = (1 / 2 : ℝ) * ‖u.2‖ ^ 2 := by
      have hsm : f₂ = (1 / 2 : ℝ) • fun z : ℂ × ℂ ↦
          ‖ContinuousLinearMap.snd ℂ ℂ ℂ z - 0‖ ^ 2 := by
        ext z; simp [f₂]
      have hbase : (((TauCeti.leviForm (fun z : ℂ × ℂ ↦
          ‖ContinuousLinearMap.snd ℂ ℂ ℂ z‖ ^ 2) y) u) u).re = ‖u.2‖ ^ 2 := by
        have hsub := TauCeti.re_leviForm_norm_sq_sub_comp_apply_self (a := (0 : ℂ)) (x := y)
          (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contDiffAt u
        simp only [sub_zero, ContinuousLinearMap.fderiv] at hsub
        exact hsub
      rw [hsm, TauCeti.leviForm_smul]
      simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hbase]
    have hlevi_f₃ : TauCeti.leviForm f₃ y = 0 := by
      have hg_hol : ContDiffAt ℂ 2 (fun z : ℂ × ℂ ↦ z.2 * star w₁) y :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.mul contDiff_const).contDiffAt.of_le h2le
      exact TauCeti.leviForm_re_eq_zero hg_hol
    rw [hv_eq, TauCeti.leviForm_add hf₁₂_cd hf₃_cd,
      TauCeti.leviForm_add hf₁_cd hf₂_cd, hlevi_f₃, add_zero]
    simp only [LinearMap.add_apply, Complex.add_re, hlevi_f₁, hlevi_f₂]
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext hu1 h2)
      have hpos : 0 < ‖u.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu2)
      have hnonneg : 0 ≤ ‖u.1‖ ^ 2 := sq_nonneg _
      linarith
    · have hpos : 0 < ‖u.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu1)
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖u.2‖ ^ 2 := by positivity
      linarith
  have hv_near : ∀ p ∈ V,
      Complex.IsManifoldStrictlyPlurisubharmonicNear (𝓘(ℂ).prod 𝓘(ℂ))
        (fun q ↦ (v q : EReal)) V p := by
    intro p hp
    rw [Complex.isManifoldStrictlyPlurisubharmonicNear_coe_iff_chart (𝓘(ℂ).prod 𝓘(ℂ))
      hV_open (hv_md.of_le (WithTop.coe_le_coe.mpr (by simp))) hp]
    have hp_ne : p.1 ≠ OnePoint.infty := by
      simpa [OnePoint.affineChart_source] using hp.1
    obtain ⟨z₀, hz₀⟩ := OnePoint.ne_infty_iff_exists.1 hp_ne
    have hp_eq : p = (((z₀ : ℂ) : OnePoint ℂ), p.2) := Prod.ext hz₀.symm rfl
    have hcomp_eq : v ∘ (extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p).symm = v_coord := by
      ext y
      rw [Function.comp_apply, hp_eq, extChartAt_prod_coe_symm]
      simp [v, v_coord, OnePoint.affineChart_coe]
    rw [hcomp_eq]
    exact hv_coord_strict _
  have hv_strict :
      Complex.IsManifoldStrictlyPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))
        (fun q ↦ (v q : EReal)) V :=
    Complex.isManifoldStrictlyPlurisubharmonicOn_of_forall_near (𝓘(ℂ).prod 𝓘(ℂ))
      hV_open hV_ne hv_near
  have hv_smooth : IsSmoothPshOn (𝓘(ℂ).prod 𝓘(ℂ)) ⊤ v V :=
    (isSmoothPshOn_iff (𝓘(ℂ).prod 𝓘(ℂ))).2
      ⟨hV_open, hv_md, hv_strict.isManifoldPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))⟩
  exact ⟨hV_open, hv_smooth, hv_strict⟩

/-- In Example 2.3, the nucleus of `exampleSet` equals `exampleNucleusCandidate`, i.e.,
`(OnePoint ℂ × S¹) ∪ ({0} × D(0, 1))`. -/
theorem pshNucleus_exampleSet :
    pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet = exampleNucleusCandidate := by
  refine Subset.antisymm ?_ exampleNucleusCandidate_subset_pshNucleus
  by_contra hnot
  obtain ⟨p₀, hp₀_nuc, hp₀_not⟩ := not_subset.1 hnot
  let X : Set (OnePoint ℂ × ℂ) := pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet
  have hX_psh : IsPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ)) X :=
    isPseudoconcaveSet_pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) isClosed_exampleSet
  let D : Set (OnePoint ℂ × ℂ) := X \ exampleNucleusCandidate
  have hD_loc : IsLocalMaximumSet (𝓘(ℂ).prod 𝓘(ℂ)) D :=
    hX_psh.isLocalMaximumSet.sdiff_of_isClosed (𝓘(ℂ).prod 𝓘(ℂ))
      isClosed_exampleNucleusCandidate
  have hD_sub : ∀ q ∈ D,
      q.1 = ((0 : ℂ) : OnePoint ℂ) ∧ 1 < ‖q.2‖ ∧ ‖q.2‖ ≤ 2 := by
    intro q ⟨hq_X, hq_not⟩
    have hq_K : q ∈ exampleSet := pshNucleus_subset (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet hq_X
    rcases mem_exampleSet_iff.1 hq_K with hs | ⟨hz, hcb⟩
    · exact absurd (mem_exampleNucleusCandidate_iff.2 (Or.inl hs)) hq_not
    · refine ⟨hz, ?_, mem_closedBall_zero_iff.1 hcb⟩
      have hnot_ball : q.2 ∉ ball (0 : ℂ) 1 := fun hb ↦
        hq_not (mem_exampleNucleusCandidate_iff.2 (Or.inr ⟨hz, hb⟩))
      have hnot_sph : q.2 ∉ sphere (0 : ℂ) 1 := fun hs ↦
        hq_not (mem_exampleNucleusCandidate_iff.2 (Or.inl hs))
      rw [mem_ball_zero_iff, not_lt] at hnot_ball
      rw [mem_sphere_zero_iff_norm] at hnot_sph
      exact lt_of_le_of_ne hnot_ball (Ne.symm hnot_sph)
  have hp₀_D : p₀ ∈ D := ⟨hp₀_nuc, hp₀_not⟩
  have hp₀_norm : 1 < ‖p₀.2‖ := (hD_sub p₀ hp₀_D).2.1
  let S : Set (OnePoint ℂ × ℂ) := X ∩ ((univ : Set (OnePoint ℂ)) ×ˢ {w : ℂ | ‖p₀.2‖ ≤ ‖w‖})
  have hS_closed : IsClosed S :=
    hX_psh.isClosed.inter (isClosed_univ.prod (isClosed_Ici.preimage continuous_norm))
  have hS_comp : IsCompact S :=
    isCompact_exampleSet.of_isClosed_subset hS_closed
      (inter_subset_left.trans (pshNucleus_subset (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet))
  have hS_ne : S.Nonempty := ⟨p₀, hp₀_nuc, mem_univ _, show ‖p₀.2‖ ≤ ‖p₀.2‖ from le_rfl⟩
  have hS_sub_D : S ⊆ D := by
    intro q ⟨hq_X, _, hq_le⟩
    change ‖p₀.2‖ ≤ ‖q.2‖ at hq_le
    refine ⟨hq_X, fun hq_cand ↦ ?_⟩
    rcases mem_exampleNucleusCandidate_iff.1 hq_cand with hs | ⟨_, hb⟩
    · rw [mem_sphere_zero_iff_norm] at hs
      linarith [hp₀_norm, hq_le]
    · rw [mem_ball_zero_iff] at hb
      linarith [hp₀_norm, hq_le]
  have hnorm_cont : Continuous (fun q : OnePoint ℂ × ℂ ↦ ‖q.2‖) :=
    continuous_norm.comp continuous_snd
  obtain ⟨p₁, hp₁_S, hp₁_max⟩ := hS_comp.exists_isMaxOn hS_ne hnorm_cont.continuousOn
  have hp₁_D : p₁ ∈ D := hS_sub_D hp₁_S
  have hp₁_z : p₁.1 = ((0 : ℂ) : OnePoint ℂ) := (hD_sub p₁ hp₁_D).1
  have hp₁_norm : 1 < ‖p₁.2‖ := (hD_sub p₁ hp₁_D).2.1
  have hD_le_p₁ : ∀ q ∈ D, ‖q.2‖ ≤ ‖p₁.2‖ := by
    intro q hq_D
    by_cases hq_ge : ‖p₀.2‖ ≤ ‖q.2‖
    · exact hp₁_max ⟨hq_D.1, mem_univ _, hq_ge⟩
    · rw [not_le] at hq_ge
      exact hq_ge.le.trans hp₁_S.2.2
  let V : Set (OnePoint ℂ × ℂ) := OnePoint.affineChart.source ×ˢ {w : ℂ | 1 < ‖w‖}
  let v : OnePoint ℂ × ℂ → ℝ := fun q ↦
    ‖OnePoint.affineChart q.1‖ ^ 2 + (1 / 2 : ℝ) * ‖q.2‖ ^ 2 + (q.2 * star p₁.2).re
  obtain ⟨hV_open, hv_sm, hv_strict⟩ := isSmoothStrictlyPshOn_annulus_barrier p₁.2
  dsimp only at hV_open hv_sm hv_strict
  have hp₁_V : p₁ ∈ V := by
    refine ⟨?_, hp₁_norm⟩
    rw [hp₁_z, OnePoint.affineChart_source, mem_compl_iff, mem_singleton_iff]
    exact OnePoint.coe_ne_infty 0
  rw [isLocalMaximumSet_iff] at hD_loc
  refine hD_loc.2 ⟨p₁, V, v, hp₁_D, hV_open, hp₁_V, hv_sm, hv_strict, fun q hq hne ↦ ?_⟩
  have hq_z : q.1 = ((0 : ℂ) : OnePoint ℂ) := (hD_sub q hq.2).1
  have hq_w_ne : q.2 ≠ p₁.2 := fun heq ↦ hne (Prod.ext (hq_z.trans hp₁_z.symm) heq)
  have hq_le : ‖q.2‖ ≤ ‖p₁.2‖ := hD_le_p₁ q hq.2
  have hnorm_diff_pos : 0 < ‖q.2 - p₁.2‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hq_w_ne))
  have hid_q : (1 / 2 : ℝ) * ‖q.2‖ ^ 2 + (q.2 * star p₁.2).re =
      ‖q.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p₁.2‖ ^ 2 - (1 / 2 : ℝ) * ‖q.2 - p₁.2‖ ^ 2 := by
    have hsub := Complex.normSq_sub q.2 p₁.2
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at hsub
    change ‖q.2 - p₁.2‖ ^ 2 = ‖q.2‖ ^ 2 + ‖p₁.2‖ ^ 2 - 2 * (q.2 * star p₁.2).re at hsub
    linarith
  have hid_p₁ : (1 / 2 : ℝ) * ‖p₁.2‖ ^ 2 + (p₁.2 * star p₁.2).re =
      (3 / 2 : ℝ) * ‖p₁.2‖ ^ 2 := by
    have hmul : (p₁.2 * star p₁.2).re = ‖p₁.2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re]
    linarith
  have haff_q : OnePoint.affineChart q.1 = 0 := by
    rw [hq_z, OnePoint.affineChart_coe]
  have haff_p₁ : OnePoint.affineChart p₁.1 = 0 := by
    rw [hp₁_z, OnePoint.affineChart_coe]
  dsimp only [v]
  rw [haff_q, haff_p₁, norm_zero, zero_pow two_ne_zero, zero_add, zero_add, hid_q, hid_p₁]
  have hsq_le : ‖q.2‖ ^ 2 ≤ ‖p₁.2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq_le 2
  linarith

/-- In Example 2.3, `pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet` is a strict subset of
`pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet`, answering Shcherbina's Question 5.1 (`[Sh21,
Question 5.1]`). -/
theorem pshCore_ssubset_pshNucleus_exampleSet (k : ℕ∞) :
    pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet ⊂ pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet := by
  rw [pshCore_exampleSet k, pshNucleus_exampleSet]
  refine ⟨fun p hp ↦ mem_exampleNucleusCandidate_iff.2 (Or.inl hp.2), fun hsub ↦ ?_⟩
  have h0 : (((0 : ℂ) : OnePoint ℂ), (0 : ℂ)) ∈ exampleNucleusCandidate :=
    mem_exampleNucleusCandidate_iff.2 (Or.inr ⟨rfl, mem_ball_self zero_lt_one⟩)
  have hsph : (0 : ℂ) ∈ sphere (0 : ℂ) 1 := (hsub h0).2
  rw [mem_sphere_zero_iff_norm, norm_zero] at hsph
  norm_num at hsph

/-- In Example 2.3, the `C^k`-core and the nucleus of `exampleSet` are distinct for every
`k : ℕ∞`. -/
theorem pshCore_ne_pshNucleus_exampleSet (k : ℕ∞) :
    pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet ≠ pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet :=
  (pshCore_ssubset_pshNucleus_exampleSet k).ne

/-- Combined statement and non-vacuity witness for **Example 2.3**: on `OnePoint ℂ × ℂ`,
`exampleSet` is compact, its `C^k`-core `pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet` equals
`OnePoint ℂ × S¹` (a compact pseudoconcave union of compact `C^k`-Liouville sets), its nucleus
`pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet` equals `exampleNucleusCandidate`, and the core is a
strict subset of the nucleus. -/
theorem example_2_3 (k : ℕ∞) :
    IsCompact exampleSet ∧
      pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet = (univ : Set (OnePoint ℂ)) ×ˢ sphere (0 : ℂ) 1 ∧
      IsPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ)) (pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet) ∧
      (∀ w ∈ sphere (0 : ℂ) 1,
        IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {w})) ∧
      pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet = exampleNucleusCandidate ∧
      IsPseudoconcaveSet (𝓘(ℂ).prod 𝓘(ℂ)) (pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet) ∧
      pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k exampleSet ⊂ pshNucleus (𝓘(ℂ).prod 𝓘(ℂ)) exampleSet := by
  refine ⟨isCompact_exampleSet, pshCore_exampleSet k, ?_,
    fun w _ ↦ isLiouvilleSet_onePoint_prod_singleton k w, pshNucleus_exampleSet, ?_,
    pshCore_ssubset_pshNucleus_exampleSet k⟩
  · rw [pshCore_exampleSet k]
    exact isPseudoconcaveSet_onePoint_prod_sphere
  · rw [pshNucleus_exampleSet]
    exact isPseudoconcaveSet_exampleNucleusCandidate

end NucleusCalculation

end

end Papers.arxiv_2211_05887
