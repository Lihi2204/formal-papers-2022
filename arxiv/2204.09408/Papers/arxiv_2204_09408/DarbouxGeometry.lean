module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.PlanarCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Second Darboux Problem: Characteristic Parallelogram Iteration and Linear Case

This module formalizes the geometric characteristic-parallelogram iteration and the linear second
Darboux problem from Section 5.2 (lines 413–480, Eqs. (5.6)–(5.8)) of
`char_pal_gen.tex`.

## Main declarations

* `divWaveA`, `divWaveB`, `divWaveC`, `hyperbolicOp_divWave`, `betaCoeff_divWave`,
  `kernelKTilde_divWave`: characteristic setup for the divergence-form operator `∂_{x₁} ∂_{x₂} u`.
* `darbouxCone`, `openDarbouxCone`, `darbouxCompact`: closed/open Darboux sectors and compact
  triangular sub-sectors (`IsCompact`, `Convex`, `UniqueDiffOn`).
* `darbouxP`, `darbouxN`, `darbouxM`, `darbouxP_even`, `darbouxP_odd`, `darbouxN_even`,
  `darbouxN_odd`, `darbouxM_even`, `darbouxM_odd`, `tendsto_darbouxP_zero`: iterated characteristic
  parallelogram vertices, parity closed forms, cone/rectangle containment, and convergence to `0`.
* `darbouxRectTerm`, `darbouxOperator`, `darbouxRectTerm_norm_le`, `darbouxOperator_summable`,
  `darbouxOperator_tendstoUniformlyOn`, `continuousOn_darbouxOperator`,
  `darboux_finite_sum_identity`, `darboux_integral_representation`,
  `darboux_nonlinear_integral_representation`: integral operator, absolute/uniform convergence,
  boundary vanishing, and telescoping series Eq. (5.7).
* `darbouxTermFstDeriv`, `darbouxTermSndDeriv`, `contDiffOn_one_darbouxOperator`,
  `contDiffOn_two_darbouxOperator`, `partialX₁X₂_darbouxOperator`,
  `darboux_linear_classical_solution`, `darboux_linear_unique`: `C¹` and `C²` regularity of
  `darbouxOperator`, telescoping of mixed partials, and existence/uniqueness for Eq. (5.8).

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.2 (lines 413–420): divergence-form operator `A u = ∂_{x₁} ∂_{x₂} u` with
    characteristics `γ₁(x) = x₁`, `γ₂(x) = x₂`.
  - Section 5.2 (, , lines 421–474): characteristic parallelogram
    sequence `P_i, M_i, N_i`, finite telescoping identity, and integral representation Eq. (5.7).
  - Section 5.2 (, lines 475–480): uniform/absolute convergence, `C²` classical
    solution in the linear case `λ = 0`, and uniqueness.

## Formalization Notes

* In `char_pal_gen.tex` line 429, the definition of `M_i` omits the superscript `^(i)` on the
  second coordinate, writing `M_i := (β⁻¹ x₂^(i), x₂)` instead of `(β⁻¹ x₂^(i), x₂^(i))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Characteristic setup for `∂_{x₁} ∂_{x₂} u` -/

section CharacteristicSetup

/-- First second-order coefficient `a(x) = 0` for `A u = ∂_{x₁} ∂_{x₂} u`. -/
def divWaveA (_ : ℝ × ℝ) : ℝ := 0

/-- Mixed second-order coefficient `b(x) = 1 / 2` for `A u = ∂_{x₁} ∂_{x₂} u`. -/
def divWaveB (_ : ℝ × ℝ) : ℝ := 1 / 2

/-- Second second-order coefficient `c(x) = 0` for `A u = ∂_{x₁} ∂_{x₂} u`. -/
def divWaveC (_ : ℝ × ℝ) : ℝ := 0

theorem divWaveA_def : divWaveA = fun _ ↦ (0 : ℝ) := by rfl

theorem divWaveB_def : divWaveB = fun _ ↦ (1 / 2 : ℝ) := by rfl

theorem divWaveC_def : divWaveC = fun _ ↦ (0 : ℝ) := by rfl

@[simp]
theorem divWaveA_apply (x : ℝ × ℝ) : divWaveA x = 0 := by rfl

@[simp]
theorem divWaveB_apply (x : ℝ × ℝ) : divWaveB x = 1 / 2 := by rfl

@[simp]
theorem divWaveC_apply (x : ℝ × ℝ) : divWaveC x = 0 := by rfl

/-- The divergence-form hyperbolic operator `hyperbolicOp divWaveA divWaveB divWaveC` equals
`∂_{x₁} ∂_{x₂} u`. -/
theorem hyperbolicOp_divWave (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    hyperbolicOp divWaveA divWaveB divWaveC u x = partialX₁X₂ u x := by
  simp only [hyperbolicOp_apply, divWaveA_apply, divWaveB_apply, divWaveC_apply]
  ring

/-- `hyperbolicOp divWaveA divWaveB divWaveC` is strictly hyperbolic everywhere. -/
theorem isHyperbolicOn_divWave (Ω : Set (ℝ × ℝ)) :
    IsHyperbolicOn divWaveA divWaveB divWaveC Ω :=
  (isHyperbolicOn_iff ..).mpr fun x _ ↦ by
    simp only [divWaveA_apply, divWaveB_apply, divWaveC_apply]; norm_num

/-- `γ₁(x₁, x₂) = x₁` satisfies the characteristic equation (2.3) for `∂_{x₁} ∂_{x₂}`. -/
theorem isCharacteristicOn_divWave_fst (Ω : Set (ℝ × ℝ)) :
    IsCharacteristicOn divWaveA divWaveB divWaveC Prod.fst Ω :=
  (isCharacteristicOn_iff ..).mpr fun x _ ↦ by simp

/-- `γ₂(x₁, x₂) = x₂` satisfies the characteristic equation (2.3) for `∂_{x₁} ∂_{x₂}`. -/
theorem isCharacteristicOn_divWave_snd (Ω : Set (ℝ × ℝ)) :
    IsCharacteristicOn divWaveA divWaveB divWaveC Prod.snd Ω :=
  (isCharacteristicOn_iff ..).mpr fun x _ ↦ by simp

/-- The identity map `(x₁, x₂) ↦ (x₁, x₂)` is a `C²` characteristic diffeomorphism on any open
set `Ω`. -/
theorem isCharDiffeoOn_id {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsCharDiffeoOn Prod.fst Prod.snd id Ω Ω :=
  (isCharDiffeoOn_iff ..).mpr
    ⟨hΩ, hΩ, contDiffOn_id, contDiffOn_id, fun _ hx ↦ hx, fun _ hx ↦ hx,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The transformed mixed coefficient `β` equals `1` for `∂_{x₁} ∂_{x₂}`. -/
theorem betaCoeff_divWave (x : ℝ × ℝ) :
    betaCoeff divWaveA divWaveB divWaveC Prod.fst Prod.snd x = 1 := by simp

/-- `A γ₁ ≡ 0` for `γ₁(x) = x.1`. -/
theorem hyperbolicOp_divWave_fst (x : ℝ × ℝ) :
    hyperbolicOp divWaveA divWaveB divWaveC Prod.fst x = 0 := by
  rw [hyperbolicOp_divWave, partialX₁X₂_apply,
    show partialX₂ (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext partialX₂_fst]
  simp

/-- `A γ₂ ≡ 0` for `γ₂(x) = x.2`. -/
theorem hyperbolicOp_divWave_snd (x : ℝ × ℝ) :
    hyperbolicOp divWaveA divWaveB divWaveC Prod.snd x = 0 := by
  rw [hyperbolicOp_divWave, partialX₁X₂_apply,
    show partialX₂ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ 1 from funext partialX₂_snd]
  simp

/-- The normalized kernel `K̃` for `∂_{x₁} ∂_{x₂}` reduces to `f (z, (p, q, r))`. -/
theorem kernelKTilde_divWave (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (p q r : ℝ) :
    kernelKTilde divWaveA divWaveB divWaveC f Prod.fst Prod.snd id z p q r =
      f (z, (p, q, r)) := by
  rw [kernelKTilde_apply, betaCoeff_divWave, kernelK_apply, id_eq,
    hyperbolicOp_divWave_fst, hyperbolicOp_divWave_snd]
  simp

end CharacteristicSetup

/-! ### Darboux cone, compact triangular sub-sectors, and point sequence -/

section DarbouxConeAndSequence

/-- Closed Darboux sector `{x | 0 ≤ x.1 ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1}`. -/
def darbouxCone (α β : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1}

/-- Open Darboux sector `{x | 0 < x.1 ∧ α * x.1 < x.2 ∧ x.2 < β * x.1}`. -/
def openDarbouxCone (α β : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ α * x.1 < x.2 ∧ x.2 < β * x.1}

/-- Compact triangular truncation `{x | 0 ≤ x.1 ∧ x.1 ≤ R ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1}` of
the Darboux sector. -/
def darbouxCompact (α β R : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ R ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1}

@[simp]
theorem mem_darbouxCone_iff (α β : ℝ) (x : ℝ × ℝ) :
    x ∈ darbouxCone α β ↔ 0 ≤ x.1 ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1 := by rfl

@[simp]
theorem mem_openDarbouxCone_iff (α β : ℝ) (x : ℝ × ℝ) :
    x ∈ openDarbouxCone α β ↔ 0 < x.1 ∧ α * x.1 < x.2 ∧ x.2 < β * x.1 := by rfl

@[simp]
theorem mem_darbouxCompact_iff (α β R : ℝ) (x : ℝ × ℝ) :
    x ∈ darbouxCompact α β R ↔ 0 ≤ x.1 ∧ x.1 ≤ R ∧ α * x.1 ≤ x.2 ∧ x.2 ≤ β * x.1 := by rfl

theorem openDarbouxCone_subset_darbouxCone (α β : ℝ) :
    openDarbouxCone α β ⊆ darbouxCone α β := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

theorem darbouxCompact_subset_darbouxCone (α β R : ℝ) :
    darbouxCompact α β R ⊆ darbouxCone α β := fun _ hx ↦ ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

theorem isOpen_openDarbouxCone (α β : ℝ) : IsOpen (openDarbouxCone α β) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))

theorem convex_darbouxCone (α β : ℝ) : Convex ℝ (darbouxCone α β) := by
  rintro x hx y hy a b ha hb -
  rw [mem_darbouxCone_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem convex_openDarbouxCone (α β : ℝ) : Convex ℝ (openDarbouxCone α β) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openDarbouxCone_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | _
  · obtain rfl : b = 1 := by linarith
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem convex_darbouxCompact (α β R : ℝ) : Convex ℝ (darbouxCompact α β R) := by
  rintro x hx y hy a b ha hb hab
  rw [mem_darbouxCompact_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact ⟨by nlinarith,
    by nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb],
    by nlinarith, by nlinarith⟩

theorem isClosed_darbouxCompact (α β R : ℝ) : IsClosed (darbouxCompact α β R) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (continuous_const.mul continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (continuous_const.mul continuous_fst))))

theorem isCompact_darbouxCompact (α β R : ℝ) : IsCompact (darbouxCompact α β R) := by
  let M : ℝ := (|α| + |β|) * max R 0
  have hsub : darbouxCompact α β R ⊆ Icc 0 (max R 0) ×ˢ Icc (-M) M := fun x hx ↦
    have hx1 : x.1 ≤ max R 0 := hx.2.1.trans (le_max_left R 0)
    ⟨⟨hx.1, hx1⟩,
      ⟨by nlinarith [neg_abs_le α, abs_nonneg α, abs_nonneg β, hx.1, hx.2.2.1, hx1],
       by nlinarith [le_abs_self β, abs_nonneg α, abs_nonneg β, hx.1, hx.2.2.2, hx1]⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_darbouxCompact α β R) hsub

theorem mem_interior_darbouxCompact {α β R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ openDarbouxCone α β) (hpR : p.1 < R) :
    p ∈ interior (darbouxCompact α β R) := by
  let U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < R ∧ α * x.1 < x.2 ∧ x.2 < β * x.1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))))
  have hsub : U ⊆ darbouxCompact α β R := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  exact interior_maximal hsub hU ⟨hp.1, hpR, hp.2.1, hp.2.2⟩

theorem interior_darbouxCompact_nonempty {α β R : ℝ} (hαβ : α < β) (hR : 0 < R) :
    (interior (darbouxCompact α β R)).Nonempty :=
  ⟨(R / 2, ((α + β) / 2) * (R / 2)), mem_interior_darbouxCompact
    (by rw [mem_openDarbouxCone_iff]; exact ⟨by linarith, by nlinarith, by nlinarith⟩)
    (by linarith)⟩

theorem uniqueDiffOn_darbouxCompact {α β R : ℝ} (hαβ : α < β) (hR : 0 < R) :
    UniqueDiffOn ℝ (darbouxCompact α β R) :=
  uniqueDiffOn_convex (convex_darbouxCompact α β R) (interior_darbouxCompact_nonempty hαβ hR)

theorem darbouxCompact_mem_nhdsWithin {α β R : ℝ} {p : ℝ × ℝ} (hpR : p.1 < R) :
    darbouxCompact α β R ∈ 𝓝[darbouxCone α β] p :=
  mem_nhdsWithin.mpr ⟨{x : ℝ × ℝ | x.1 < R}, isOpen_lt continuous_fst continuous_const, hpR,
    fun _ hx ↦ ⟨hx.2.1, hx.1.le, hx.2.2.1, hx.2.2.2⟩⟩

/-- Iterated characteristic parallelogram corner sequence `P_i` starting at `P_0 = p`
(line 429 of `char_pal_gen.tex`). -/
def darbouxP (α β : ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p
  | i + 1 => (β⁻¹ * (darbouxP α β p i).2, α * (darbouxP α β p i).1)

/-- Lower characteristic boundary vertex `N_i = (x₁^(i), α x₁^(i))` on `x₂ = α x₁`. -/
def darbouxN (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  ((darbouxP α β p i).1, α * (darbouxP α β p i).1)

/-- Upper characteristic boundary vertex `M_i = (β⁻¹ x₂^(i), x₂^(i))` on `x₂ = β x₁`. -/
def darbouxM (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  (β⁻¹ * (darbouxP α β p i).2, (darbouxP α β p i).2)

@[simp]
theorem darbouxP_zero (α β : ℝ) (p : ℝ × ℝ) : darbouxP α β p 0 = p := by rfl

@[simp]
theorem darbouxP_succ (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxP α β p (i + 1) = (β⁻¹ * (darbouxP α β p i).2, α * (darbouxP α β p i).1) := by rfl

theorem darbouxN_def (α β : ℝ) (p : ℝ × ℝ) :
    darbouxN α β p = fun i ↦ ((darbouxP α β p i).1, α * (darbouxP α β p i).1) := by rfl

@[simp]
theorem darbouxN_apply (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxN α β p i = ((darbouxP α β p i).1, α * (darbouxP α β p i).1) := by rfl

theorem darbouxM_def (α β : ℝ) (p : ℝ × ℝ) :
    darbouxM α β p = fun i ↦ (β⁻¹ * (darbouxP α β p i).2, (darbouxP α β p i).2) := by rfl

@[simp]
theorem darbouxM_apply (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxM α β p i = (β⁻¹ * (darbouxP α β p i).2, (darbouxP α β p i).2) := by rfl

private lemma darbouxP_even_odd (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxP α β p (2 * n) = ((α * β⁻¹) ^ n * p.1, (α * β⁻¹) ^ n * p.2) ∧
      darbouxP α β p (2 * n + 1) = ((α * β⁻¹) ^ n * β⁻¹ * p.2, (α * β⁻¹) ^ n * α * p.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hev : darbouxP α β p (2 * (n + 1)) =
        ((α * β⁻¹) ^ (n + 1) * p.1, (α * β⁻¹) ^ (n + 1) * p.2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, darbouxP_succ, ih.2]; ext <;> ring
    exact ⟨hev, by rw [darbouxP_succ, hev]; ext <;> ring⟩

theorem darbouxP_even (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxP α β p (2 * n) = ((α * β⁻¹) ^ n * p.1, (α * β⁻¹) ^ n * p.2) :=
  (darbouxP_even_odd α β p n).1

theorem darbouxP_odd (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxP α β p (2 * n + 1) = ((α * β⁻¹) ^ n * β⁻¹ * p.2, (α * β⁻¹) ^ n * α * p.1) :=
  (darbouxP_even_odd α β p n).2

theorem darbouxN_even (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxN α β p (2 * n) = ((α * β⁻¹) ^ n * p.1, (α * β⁻¹) ^ n * α * p.1) := by
  rw [darbouxN_apply, darbouxP_even]; ext <;> ring

theorem darbouxN_odd (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxN α β p (2 * n + 1) = ((α * β⁻¹) ^ n * β⁻¹ * p.2, (α * β⁻¹) ^ (n + 1) * p.2) := by
  rw [darbouxN_apply, darbouxP_odd]; ext <;> ring

theorem darbouxM_even (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxM α β p (2 * n) = ((α * β⁻¹) ^ n * β⁻¹ * p.2, (α * β⁻¹) ^ n * p.2) := by
  rw [darbouxM_apply, darbouxP_even]; ext <;> ring

theorem darbouxM_odd (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxM α β p (2 * n + 1) = ((α * β⁻¹) ^ (n + 1) * p.1, (α * β⁻¹) ^ n * α * p.1) := by
  rw [darbouxM_apply, darbouxP_odd]; ext <;> ring

private lemma darbouxRatio_bounds {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) :
    0 < α * β⁻¹ ∧ α * β⁻¹ < 1 :=
  ⟨mul_pos hα (inv_pos.mpr (zero_lt_one.trans hβ1)),
    (div_lt_one (zero_lt_one.trans hβ1)).mpr (hα1.trans hβ1)⟩

private lemma darbouxP_zero_pt (α β : ℝ) (i : ℕ) : darbouxP α β (0, 0) i = (0, 0) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

theorem darbouxP_mem_darbouxCone {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    darbouxP α β p i ∈ darbouxCone α β := by
  induction i with
  | zero => simpa using hp
  | succ i ih =>
    rw [mem_darbouxCone_iff] at ih ⊢; rw [darbouxP_succ]
    exact ⟨mul_nonneg (inv_nonneg.mpr hβ.le) (by nlinarith [ih.1, ih.2.1]),
      mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hβ).mpr (by linarith [ih.2.2])) hα,
      by rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]; exact ih.2.1⟩

theorem darbouxP_mem_openDarbouxCone {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) (i : ℕ) :
    darbouxP α β p i ∈ openDarbouxCone α β := by
  induction i with
  | zero => simpa using hp
  | succ i ih =>
    rw [mem_openDarbouxCone_iff] at ih ⊢; rw [darbouxP_succ]
    exact ⟨mul_pos (inv_pos.mpr hβ) (by nlinarith [ih.1, ih.2.1]),
      mul_lt_mul_of_pos_left ((inv_mul_lt_iff₀ hβ).mpr (by linarith [ih.2.2])) hα,
      by rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]; exact ih.2.1⟩

theorem darbouxP_succ_fst_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    (darbouxP α β p (i + 1)).1 ≤ (darbouxP α β p i).1 := by
  rw [darbouxP_succ, inv_mul_le_iff₀ hβ]
  linarith [(darbouxP_mem_darbouxCone hα hβ hp i).2.2]

theorem darbouxP_succ_snd_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    (darbouxP α β p (i + 1)).2 ≤ (darbouxP α β p i).2 :=
  (darbouxP_mem_darbouxCone hα hβ hp i).2.1

theorem darbouxP_succ_fst_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) (i : ℕ) :
    (darbouxP α β p (i + 1)).1 < (darbouxP α β p i).1 := by
  rw [darbouxP_succ, inv_mul_lt_iff₀ hβ]
  linarith [(darbouxP_mem_openDarbouxCone hα hβ hp i).2.2]

theorem darbouxP_succ_snd_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) (i : ℕ) :
    (darbouxP α β p (i + 1)).2 < (darbouxP α β p i).2 :=
  (darbouxP_mem_openDarbouxCone hα hβ hp i).2.1

theorem darbouxP_fst_le_fst {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    (darbouxP α β p i).1 ≤ p.1 := by
  induction i with
  | zero => simp
  | succ i ih => exact (darbouxP_succ_fst_le hα hβ hp i).trans ih

theorem darbouxP_mem_darbouxCompact {α β R : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    darbouxP α β p i ∈ darbouxCompact α β R :=
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hc := darbouxP_mem_darbouxCone hα hβ hpc i
  ⟨hc.1, (darbouxP_fst_le_fst hα hβ hpc i).trans hp.2.1, hc.2.1, hc.2.2⟩

theorem darboux_rect_subset_darbouxCone {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    Icc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 ×ˢ
      Icc (darbouxP α β p (i + 1)).2 (darbouxP α β p i).2 ⊆ darbouxCone α β := by
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  have hi1 := darbouxP_mem_darbouxCone hα hβ hp (i + 1)
  rw [darbouxP_succ] at hz₁ hz₂
  refine ⟨hi1.1.trans hz₁.1, (mul_le_mul_of_nonneg_left hz₁.2 hα).trans hz₂.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hz₁.1 hβ.le
  rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  exact hz₂.2.trans hmul

theorem darboux_rect_subset_darbouxCompact {α β R : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    Icc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 ×ˢ
      Icc (darbouxP α β p (i + 1)).2 (darbouxP α β p i).2 ⊆ darbouxCompact α β R := fun _ hz ↦
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hc := darboux_rect_subset_darbouxCone hα hβ hpc i hz
  ⟨hc.1, hz.1.2.trans ((darbouxP_fst_le_fst hα hβ hpc i).trans hp.2.1), hc.2.1, hc.2.2⟩

theorem darboux_openRect_subset_openDarbouxCone {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) (i : ℕ) :
    Ioo (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 ×ˢ
      Ioo (darbouxP α β p (i + 1)).2 (darbouxP α β p i).2 ⊆ openDarbouxCone α β := by
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  have hi1 := darbouxP_mem_openDarbouxCone hα hβ hp (i + 1)
  rw [darbouxP_succ] at hz₁ hz₂
  refine ⟨hi1.1.trans hz₁.1, (mul_lt_mul_of_pos_left hz₁.2 hα).trans hz₂.1, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hz₁.1 hβ
  rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  exact hz₂.2.trans hmul

theorem darbouxN_mem_darbouxCone {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    darbouxN α β p i ∈ darbouxCone α β :=
  have hi := darbouxP_mem_darbouxCone hα hβ hp i
  ⟨hi.1, le_rfl, mul_le_mul_of_nonneg_right hαβ hi.1⟩

theorem darbouxM_mem_darbouxCone {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    darbouxM α β p i ∈ darbouxCone α β := by
  have hi1 := darbouxP_mem_darbouxCone hα hβ hp (i + 1)
  have hmul : β * (β⁻¹ * (darbouxP α β p i).2) = (darbouxP α β p i).2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  exact ⟨hi1.1, (mul_le_mul_of_nonneg_right hαβ hi1.1).trans hmul.le, hmul.ge⟩

theorem darbouxN_mem_darbouxCompact {α β R : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    darbouxN α β p i ∈ darbouxCompact α β R :=
  have hc := darbouxN_mem_darbouxCone hα hβ hαβ (darbouxCompact_subset_darbouxCone α β R hp) i
  ⟨hc.1, (darbouxP_mem_darbouxCompact hα hβ hp i).2.1, hc.2.1, hc.2.2⟩

theorem darbouxM_mem_darbouxCompact {α β R : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    darbouxM α β p i ∈ darbouxCompact α β R :=
  have hc := darbouxM_mem_darbouxCone hα hβ hαβ (darbouxCompact_subset_darbouxCone α β R hp) i
  ⟨hc.1, (darbouxP_mem_darbouxCompact hα hβ hp (i + 1)).2.1, hc.2.1, hc.2.2⟩

theorem tendsto_darbouxP_zero {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (p : ℝ × ℝ) : Tendsto (darbouxP α β p) atTop (𝓝 (0, 0)) := by
  obtain ⟨hρ₀, hρ₁⟩ := darbouxRatio_bounds hα hα1 hβ1
  have hpow : Tendsto (fun i : ℕ ↦ (α * β⁻¹) ^ (i / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ ha ↦ by omega⟩)
  set C := max (max |p.1| (|β⁻¹| * |p.2|)) (max |p.2| (|α| * |p.1|))
  refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hpow.mul_const C)
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · rw [darbouxP_even, Nat.mul_div_right _ two_pos, Prod.norm_mk, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ₀.le n)]
    exact max_le (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _))
        (pow_nonneg hρ₀.le n))
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
        (pow_nonneg hρ₀.le n))
  · rw [darbouxP_odd, show (2 * n + 1) / 2 = n by omega, Prod.norm_mk, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ₀.le n),
      mul_assoc, mul_assoc]
    exact max_le (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _))
        (pow_nonneg hρ₀.le n))
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        (pow_nonneg hρ₀.le n))

theorem darbouxP_fst_sub_succ_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    (darbouxP α β p i).1 - (darbouxP α β p (i + 1)).1 ≤ (α * β⁻¹) ^ (i / 2) * p.1 := by
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_nonneg hα (inv_nonneg.mpr hβ.le)
  have hp2 : 0 ≤ p.2 := by nlinarith [hp.1, hp.2.1]
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · rw [Nat.mul_div_right _ two_pos, darbouxP_even, darbouxP_odd]; dsimp only
    have hnn : 0 ≤ (α * β⁻¹) ^ n * β⁻¹ * p.2 := by positivity
    linarith
  · rw [show (2 * n + 1) / 2 = n by omega, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      darbouxP_odd, darbouxP_even]; dsimp only
    have h2 := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hβ).mpr hp.2.2) (pow_nonneg hρ₀ n)
    rw [← mul_assoc] at h2
    have hnn : 0 ≤ (α * β⁻¹) ^ (n + 1) * p.1 := mul_nonneg (pow_nonneg hρ₀ _) hp.1
    linarith

theorem darbouxP_snd_sub_succ_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (i : ℕ) :
    (darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2 ≤ (α * β⁻¹) ^ (i / 2) * (β * p.1) := by
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_nonneg hα (inv_nonneg.mpr hβ.le)
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · rw [Nat.mul_div_right _ two_pos, darbouxP_even, darbouxP_odd]; dsimp only
    have h2 := mul_le_mul_of_nonneg_left hp.2.2 (pow_nonneg hρ₀ n)
    have hnn : 0 ≤ (α * β⁻¹) ^ n * α * p.1 := mul_nonneg (mul_nonneg (pow_nonneg hρ₀ n) hα) hp.1
    linarith
  · rw [show (2 * n + 1) / 2 = n by omega, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      darbouxP_odd, darbouxP_even]; dsimp only
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαβ hp.1) (pow_nonneg hρ₀ n)
    have hnn : 0 ≤ (α * β⁻¹) ^ (n + 1) * p.2 :=
      mul_nonneg (pow_nonneg hρ₀ _) (by nlinarith [hp.1, hp.2.1])
    nlinarith [h2, hnn]

theorem darboux_rect_area_eq (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    ((darbouxP α β p i).1 - (darbouxP α β p (i + 1)).1) *
        ((darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2) =
      (α * β⁻¹) ^ i * (p.1 - β⁻¹ * p.2) * (p.2 - α * p.1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have heq : ((darbouxP α β p (i + 1)).1 - (darbouxP α β p (i + 1 + 1)).1) *
        ((darbouxP α β p (i + 1)).2 - (darbouxP α β p (i + 1 + 1)).2) =
        (α * β⁻¹) * (((darbouxP α β p i).1 - (darbouxP α β p (i + 1)).1) *
          ((darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2)) := by
      rw [darbouxP_succ _ _ _ (i + 1), darbouxP_succ _ _ _ i]; dsimp only; ring
    rw [heq, ih]; ring

end DarbouxConeAndSequence

/-! ### Rectangle integral operator, convergence, and Eq. (5.7) -/

section DarbouxRepresentation

private lemma compact_bound_norm {E : Type*} [NormedAddCommGroup E] {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hne : S.Nonempty) {f : ℝ × ℝ → E} (hf : ContinuousOn f S) :
    ∃ C ≥ 0, ∀ z ∈ S, ‖f z‖ ≤ C := by
  obtain ⟨z₀, _, hz₀⟩ := hS.exists_isMaxOn hne (continuous_norm.comp_continuousOn hf)
  exact ⟨‖f z₀‖, norm_nonneg _, fun _ hz ↦ hz₀ hz⟩

/-- Single characteristic rectangle integral `∬_{P_{i+1} M_i P_i N_i} F(z) dz`. -/
def darbouxRectTerm (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) : ℝ :=
  ∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
    ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂)

/-- Alternating series operator `∑' i, (-1)^i * darbouxRectTerm F α β p i` (Eqs. (5.7)–(5.8)). -/
def darbouxOperator (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' i : ℕ, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i

theorem darbouxRectTerm_def (F : ℝ × ℝ → ℝ) (α β : ℝ) :
    darbouxRectTerm F α β = fun p i ↦
      ∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂) := by rfl

@[simp]
theorem darbouxRectTerm_apply (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxRectTerm F α β p i =
      ∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂) := by rfl

theorem darbouxOperator_def (F : ℝ × ℝ → ℝ) (α β : ℝ) :
    darbouxOperator F α β = fun p ↦ ∑' i : ℕ, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i := by
  rfl

@[simp]
theorem darbouxOperator_apply (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) :
    darbouxOperator F α β p = ∑' i : ℕ, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i := by rfl

theorem darbouxRectTerm_norm_le {F : ℝ × ℝ → ℝ} {α β R M : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hM : 0 ≤ M)
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    |darbouxRectTerm F α β p i| ≤ M * β * R ^ 2 * (α * β⁻¹) ^ i := by
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hle1 := darbouxP_succ_fst_le hα hβ hpc i
  have hle2 := darbouxP_succ_snd_le hα hβ hpc i
  have hrect := darboux_rect_subset_darbouxCompact hα hβ hp i
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂))
    (a := (darbouxP α β p (i + 1)).1) (b := (darbouxP α β p i).1)
    (C := M * ((darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2)) fun z₁ hz₁ ↦ by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (f := fun z₂ ↦ F (z₁, z₂))
        (a := (darbouxP α β p (i + 1)).2) (b := (darbouxP α β p i).2) fun z₂ hz₂ ↦ by
          rw [Real.norm_eq_abs]; exact hF_bd (z₁, z₂)
            (hrect ⟨uIcc_of_le hle1 ▸ uIoc_subset_uIcc hz₁, uIcc_of_le hle2 ▸ uIoc_subset_uIcc hz₂⟩)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle2)] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)] at houter
  have hR : 0 ≤ R := hp.1.trans hp.2.1
  have hp2 : 0 ≤ p.2 := by nlinarith [hp.1, hp.2.2.1]
  have h1_nn : 0 ≤ p.1 - β⁻¹ * p.2 := by nlinarith [(inv_mul_le_iff₀ hβ).mpr hp.2.2.2]
  have h1_le : p.1 - β⁻¹ * p.2 ≤ R := by linarith [hp.2.1, mul_nonneg (inv_nonneg.mpr hβ.le) hp2]
  have h2_le : p.2 - α * p.1 ≤ β * R := by nlinarith [hp.1, hp.2.1, hp.2.2.2]
  have hρ_nn : 0 ≤ (α * β⁻¹) ^ i := pow_nonneg (mul_nonneg hα (inv_nonneg.mpr hβ.le)) i
  calc |darbouxRectTerm F α β p i|
      ≤ M * (((darbouxP α β p i).1 - (darbouxP α β p (i + 1)).1) *
          ((darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2)) := by
          rw [darbouxRectTerm_apply]; exact houter.trans_eq (by ring)
    _ = M * ((α * β⁻¹) ^ i * ((p.1 - β⁻¹ * p.2) * (p.2 - α * p.1))) := by
          rw [darboux_rect_area_eq]; ring
    _ ≤ M * ((α * β⁻¹) ^ i * (R * (β * R))) := by
          have := sub_nonneg.mpr hp.2.2.1; gcongr
    _ = M * β * R ^ 2 * (α * β⁻¹) ^ i := by ring

theorem darbouxOperator_summable {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCone α β)) {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) :
    Summable fun i : ℕ ↦ ‖(-1 : ℝ) ^ i * darbouxRectTerm F α β p i‖ := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hpR : p ∈ darbouxCompact α β (max p.1 1) := ⟨hp.1, le_max_left _ _, hp.2.1, hp.2.2⟩
  obtain ⟨M, hM, hFM⟩ := compact_bound_norm (isCompact_darbouxCompact α β (max p.1 1)) ⟨p, hpR⟩
    (hF.mono (darbouxCompact_subset_darbouxCone α β _))
  obtain ⟨hρ₀, hρ₁⟩ := darbouxRatio_bounds hα hα1 hβ1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left (M * β * (max p.1 1) ^ 2))
  simpa [Real.norm_eq_abs, abs_mul] using
    darbouxRectTerm_norm_le hα.le hβ hM (fun z hz ↦ by simpa using hFM z hz) hpR i

theorem darbouxOperator_tendstoUniformlyOn {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCompact α β R)) :
    TendstoUniformlyOn
      (fun n p ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i)
      (darbouxOperator F α β) atTop (darbouxCompact α β R) := by
  rcases lt_or_ge R 0 with hR | hR
  · exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦
      Eventually.of_forall fun _ p hp ↦ absurd (hp.1.trans hp.2.1) hR.not_ge
  · obtain ⟨M, hM, hFM⟩ := compact_bound_norm (isCompact_darbouxCompact α β R)
      ⟨(0, 0), ⟨le_rfl, hR, by simp, by simp⟩⟩ hF
    obtain ⟨hρ₀, hρ₁⟩ := darbouxRatio_bounds hα hα1 hβ1
    exact tendstoUniformlyOn_tsum_nat (u := fun i : ℕ ↦ M * β * R ^ 2 * (α * β⁻¹) ^ i)
      ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left _) fun i p hp ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using darbouxRectTerm_norm_le
          hα.le (zero_lt_one.trans hβ1) hM (fun z hz ↦ by simpa using hFM z hz) hp i

private lemma darbouxP_boundary_mem {α β : ℝ} (hβ : β ≠ 0) {p : ℝ × ℝ}
    (hb : p.2 = α * p.1 ∨ p.2 = β * p.1) (i : ℕ) :
    (darbouxP α β p i).2 = α * (darbouxP α β p i).1 ∨
      (darbouxP α β p i).2 = β * (darbouxP α β p i).1 := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [darbouxP_succ]
    rcases ih with h | h
    · right; rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul, h]
    · left; rw [h, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]

private lemma darbouxRectTerm_boundary_zero (F : ℝ × ℝ → ℝ) {α β : ℝ} (hβ : β ≠ 0)
    {p : ℝ × ℝ} (hb : p.2 = α * p.1 ∨ p.2 = β * p.1) (i : ℕ) :
    darbouxRectTerm F α β p i = 0 := by
  rw [darbouxRectTerm_apply]
  rcases darbouxP_boundary_mem hβ hb i with h | h
  · rw [show (darbouxP α β p (i + 1)).2 = (darbouxP α β p i).2 by rw [darbouxP_succ, h]]; simp
  · rw [show (darbouxP α β p (i + 1)).1 = (darbouxP α β p i).1 by
        rw [darbouxP_succ, h, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul],
      intervalIntegral.integral_same]

theorem darbouxOperator_boundary_alpha (F : ℝ × ℝ → ℝ) {α β : ℝ} (hβ : β ≠ 0) (x₁ : ℝ) :
    darbouxOperator F α β (x₁, α * x₁) = 0 := by
  simp only [darbouxOperator_apply]
  convert tsum_zero with i
  rw [darbouxRectTerm_boundary_zero F hβ (p := (x₁, α * x₁)) (Or.inl rfl) i, mul_zero]

theorem darbouxOperator_boundary_beta (F : ℝ × ℝ → ℝ) {α β : ℝ} (hβ : β ≠ 0) (x₁ : ℝ) :
    darbouxOperator F α β (x₁, β * x₁) = 0 := by
  simp only [darbouxOperator_apply]
  convert tsum_zero with i
  rw [darbouxRectTerm_boundary_zero F hβ (p := (x₁, β * x₁)) (Or.inr rfl) i, mul_zero]

theorem darbouxOperator_zero (F : ℝ × ℝ → ℝ) (α β : ℝ) :
    darbouxOperator F α β (0, 0) = 0 := by
  simp only [darbouxOperator_apply]
  convert tsum_zero with i
  simp [darbouxRectTerm_apply, darbouxP_zero_pt]

private lemma darboux_u_zero_eq_zero {u : ℝ × ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hu_cont : ContinuousOn u (darbouxCone α β)) (hbc : ∀ x₁ > 0, u (x₁, α * x₁) = 0) :
    u (0, 0) = 0 := by
  have hc : Continuous (fun t : ℝ ↦ (t, α * t)) :=
    continuous_id.prodMk (continuous_const.mul continuous_id)
  have ht : Tendsto (fun t : ℝ ↦ (t, α * t)) (𝓝[Ioi 0] 0) (𝓝[darbouxCone α β] (0, 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using
          (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
        eventually_mem_nhdsWithin.mono fun t ht ↦
          ⟨ht.le, le_rfl, mul_le_mul_of_nonneg_right hαβ ht.le⟩⟩
  exact tendsto_nhds_unique (((hu_cont (0, 0) (by simp)).tendsto.comp ht).congr'
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hbc t ht)) tendsto_const_nhds

theorem darboux_finite_sum_identity {u F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hu_cont : ContinuousOn u (darbouxCone α β))
    (hu_smooth : ContDiffOn ℝ 2 u (openDarbouxCone α β))
    (hF_cont : ContinuousOn F (darbouxCone α β))
    (hpde : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x = F x)
    (hbc : ∀ x₁ > 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) (n : ℕ) :
    u p = (-1 : ℝ) ^ n * u (darbouxP α β p n) +
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hu0 : u (0, 0) = 0 :=
    darboux_u_zero_eq_zero (hα1.trans hβ1).le hu_cont fun x₁ hx₁ ↦ (hbc x₁ hx₁).1
  rcases eq_or_lt_of_le hp.1 with hp1_0 | hp1_pos
  · have hp_0 : p = (0, 0) :=
      Prod.ext hp1_0.symm (by nlinarith [hp.2.1, hp.2.2])
    subst hp_0; simp [hu0, darbouxP_zero_pt, darbouxRectTerm_apply]
  · by_cases hb : p.2 = α * p.1 ∨ p.2 = β * p.1
    · have hPn_pos : 0 < (darbouxP α β p n).1 := by
        induction n with
        | zero => exact hp1_pos
        | succ k _ =>
          have hk := darbouxP_mem_darbouxCone hα.le hβ hp k
          rw [darbouxP_succ]; exact mul_pos (inv_pos.mpr hβ) (by nlinarith [hk.2.1])
      have huPn : u (darbouxP α β p n) = 0 := (darbouxP_boundary_mem hβ.ne' hb n).elim
        (fun h ↦ by
          have heq : darbouxP α β p n = ((darbouxP α β p n).1, α * (darbouxP α β p n).1) :=
            Prod.ext rfl h
          rw [heq]; exact (hbc _ hPn_pos).1)
        (fun h ↦ by
          have heq : darbouxP α β p n = ((darbouxP α β p n).1, β * (darbouxP α β p n).1) :=
            Prod.ext rfl h
          rw [heq]; exact (hbc _ hPn_pos).2)
      have hup : u p = 0 := hb.elim
        (fun h ↦ by
          have heq : p = (p.1, α * p.1) := Prod.ext rfl h
          rw [heq]; exact (hbc _ hp1_pos).1)
        (fun h ↦ by
          have heq : p = (p.1, β * p.1) := Prod.ext rfl h
          rw [heq]; exact (hbc _ hp1_pos).2)
      simp only [darbouxRectTerm_boundary_zero F hβ.ne' hb, hup, huPn, mul_zero,
        Finset.sum_const_zero, add_zero]
    · push Not at hb
      have hp_open : p ∈ openDarbouxCone α β :=
        ⟨hp1_pos, lt_of_le_of_ne hp.2.1 hb.1.symm, lt_of_le_of_ne hp.2.2 hb.2⟩
      have hstep : ∀ i : ℕ, u (darbouxP α β p i) =
          -u (darbouxP α β p (i + 1)) + darbouxRectTerm F α β p i := fun i ↦ by
        have hi := darbouxP_mem_openDarbouxCone hα hβ hp_open i
        have hi1 := darbouxP_mem_openDarbouxCone hα hβ hp_open (i + 1)
        have hrect := darboux_rect_subset_darbouxCone hα.le hβ hp i
        have hopen := darboux_openRect_subset_openDarbouxCone hα hβ hp_open i
        have hftc := theorem_4_1_rect_boundary (darbouxP_succ_fst_lt hα hβ hp_open i)
          (darbouxP_succ_snd_lt hα hβ hp_open i) (hu_cont.mono hrect) (hF_cont.mono hrect)
          (hu_smooth.mono hopen) fun z hz ↦ hpde z (hopen hz)
        have hMeq : ((darbouxP α β p (i + 1)).1, (darbouxP α β p i).2) =
            ((darbouxP α β p (i + 1)).1, β * (darbouxP α β p (i + 1)).1) := by
          refine Prod.ext rfl ?_
          rw [darbouxP_succ]
          dsimp only
          rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
        have hM : u ((darbouxP α β p (i + 1)).1, (darbouxP α β p i).2) = 0 := by
          rw [hMeq]; exact (hbc _ hi1.1).2
        have hN : u ((darbouxP α β p i).1, (darbouxP α β p (i + 1)).2) = 0 := (hbc _ hi.1).1
        rw [hM, hN] at hftc; rw [darbouxRectTerm_apply]; linarith
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ, ih, hstep n]
        ring

theorem darboux_integral_representation {u F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hu_cont : ContinuousOn u (darbouxCone α β))
    (hu_smooth : ContDiffOn ℝ 2 u (openDarbouxCone α β))
    (hF_cont : ContinuousOn F (darbouxCone α β))
    (hpde : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x = F x)
    (hbc : ∀ x₁ > 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm F α β p i) (u p) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hu0 : u (0, 0) = 0 :=
    darboux_u_zero_eq_zero (hα1.trans hβ1).le hu_cont fun x₁ hx₁ ↦ (hbc x₁ hx₁).1
  have hs : Summable fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm F α β p i :=
    (darbouxOperator_summable hα hα1 hβ1 hF_cont hp).of_norm
  have hP_tend : Tendsto (fun n ↦ u (darbouxP α β p n)) atTop (𝓝 0) :=
    hu0 ▸ (hu_cont (0, 0) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_darbouxP_zero hα hα1 hβ1 p,
        Eventually.of_forall fun n ↦ darbouxP_mem_darbouxCone hα.le hβ hp n⟩)
  have hbd_norm : ∀ n : ℕ, ‖(-1 : ℝ) ^ n * u (darbouxP α β p n)‖ ≤ ‖u (darbouxP α β p n)‖ :=
    fun n ↦ by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hrem : Tendsto (fun n ↦ (-1 : ℝ) ^ n * u (darbouxP α β p n)) atTop (𝓝 0) :=
    squeeze_zero_norm hbd_norm (by simpa using hP_tend.norm)
  have ht_u : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i)
      atTop (𝓝 (u p)) := by
    have h_eq : ∀ n : ℕ, ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * darbouxRectTerm F α β p i =
        u p - (-1 : ℝ) ^ n * u (darbouxP α β p n) := fun n ↦ by
      linarith [darboux_finite_sum_identity hα hα1 hβ1 hu_cont hu_smooth hF_cont hpde hbc hp n]
    simp_rw [h_eq]; simpa using tendsto_const_nhds.sub hrem
  have heq : darbouxOperator F α β p = u p :=
    tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht_u
  simpa only [← darbouxOperator_apply, heq] using hs.hasSum

theorem darboux_nonlinear_integral_representation {u f : ℝ × ℝ → ℝ}
    {g : (ℝ × ℝ) × ℝ → ℝ} {lam α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hu_cont : ContinuousOn u (darbouxCone α β))
    (hu_smooth : ContDiffOn ℝ 2 u (openDarbouxCone α β))
    (hf_cont : ContinuousOn f (darbouxCone α β))
    (hg_cont : ContinuousOn g (darbouxCone α β ×ˢ univ))
    (hpde : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x + lam * g (x, u x) = f x)
    (hbc : ∀ x₁ > 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCone α β) :
    u p = darbouxOperator (fun z ↦ f z - lam * g (z, u z)) α β p := by
  have hF_cont : ContinuousOn (fun z ↦ f z - lam * g (z, u z)) (darbouxCone α β) :=
    hf_cont.sub (continuousOn_const.mul
      (hg_cont.comp (continuousOn_id.prodMk hu_cont) fun _ hz ↦ ⟨hz, mem_univ _⟩))
  exact (darboux_integral_representation hα hα1 hβ1 hu_cont hu_smooth hF_cont
    (fun x hx ↦ by linarith [hpde x hx]) hbc hp).tsum_eq.symm

end DarbouxRepresentation

/-! ### Moving-rectangle differentiation and `C¹` regularity of `darbouxOperator` -/

section MovingRectDeriv

private def clampDarboux (α β R : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := max 0 (min x.1 R)
  (x₁, max (α * x₁) (min x.2 (β * x₁)))

private lemma continuous_clampDarboux (α β R : ℝ) : Continuous (clampDarboux α β R) :=
  let hx₁ : Continuous (fun x : ℝ × ℝ ↦ max 0 (min x.1 R)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  hx₁.prodMk ((continuous_const.mul hx₁).max (continuous_snd.min (continuous_const.mul hx₁)))

private lemma clampDarboux_mem {α β R : ℝ} (hαβ : α ≤ β) (hR : 0 ≤ R) (x : ℝ × ℝ) :
    clampDarboux α β R x ∈ darbouxCompact α β R := by
  dsimp only [clampDarboux]
  have h0 : 0 ≤ max 0 (min x.1 R) := le_max_left 0 _
  exact ⟨h0, max_le hR (min_le_right _ _), le_max_left _ _,
    max_le (mul_le_mul_of_nonneg_right hαβ h0) (min_le_right _ _)⟩

private lemma clampDarboux_eq_self {α β R : ℝ} {x : ℝ × ℝ} (hx : x ∈ darbouxCompact α β R) :
    clampDarboux α β R x = x := by
  have hx₁ : max 0 (min x.1 R) = x.1 := by rw [min_eq_left hx.2.1, max_eq_right hx.1]
  ext
  · exact hx₁
  · dsimp only [clampDarboux]; rw [hx₁, min_eq_left hx.2.2.2, max_eq_right hx.2.2.1]

private lemma continuous_moving_integral_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E × ℝ → ℝ} {r s : E → ℝ} (hr : Continuous r) (hs : Continuous s) (hH : Continuous H) :
    Continuous (fun x ↦ ∫ z in r x..s x, H (x, z)) := by
  rw [← continuousOn_univ, ← contDiffOn_zero (𝕜 := ℝ)]
  exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
    (contDiffOn_zero.mpr hr.continuousOn) (contDiffOn_zero.mpr hs.continuousOn)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (contDiffOn_zero.mpr hH.continuousOn)

private lemma hasDerivAt_clm_line (c : (ℝ × ℝ) →L[ℝ] ℝ) (p₀ v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ c (p₀ + τ • v)) (c v) t := by
  have hfun : (fun τ : ℝ ↦ c (p₀ + τ • v)) = fun τ ↦ c p₀ + c v * τ :=
    funext fun τ ↦ by simp [map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hfun]
  exact ((hasDerivAt_const t (c p₀)).fun_add ((hasDerivAt_id' t).const_mul (c v))).congr_deriv
    (by ring)

private def rectLinDeriv (G : ℝ × ℝ → ℝ) (a b c d : (ℝ × ℝ) →L[ℝ] ℝ) (v q : ℝ × ℝ) : ℝ :=
  (∫ z₂ in c q..d q, G (b q, z₂)) * b v - (∫ z₂ in c q..d q, G (a q, z₂)) * a v +
    ((∫ z₁ in a q..b q, G (z₁, d q)) * d v - (∫ z₁ in a q..b q, G (z₁, c q)) * c v)

private lemma continuous_rectLinDeriv {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (a b c d : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) : Continuous (rectLinDeriv G a b c d v) :=
  (((continuous_moving_integral_univ c.continuous d.continuous
        (hG.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))).mul
      continuous_const).sub
    ((continuous_moving_integral_univ c.continuous d.continuous
        (hG.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd))).mul
      continuous_const)).add
  (((continuous_moving_integral_univ a.continuous b.continuous
        (hG.comp (continuous_snd.prodMk (d.continuous.comp continuous_fst)))).mul
      continuous_const).sub
    ((continuous_moving_integral_univ a.continuous b.continuous
        (hG.comp (continuous_snd.prodMk (c.continuous.comp continuous_fst)))).mul
      continuous_const))

private lemma hasDerivAt_rect_line {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (a b c d : (ℝ × ℝ) →L[ℝ] ℝ) (p₀ v : ℝ × ℝ) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ z₁ in a (p₀ + t • v)..b (p₀ + t • v),
        ∫ z₂ in c (p₀ + t • v)..d (p₀ + t • v), G (z₁, z₂))
      (rectLinDeriv G a b c d v (p₀ + t₀ • v)) t₀ := by
  let H : ℝ × ℝ → ℝ := fun q ↦ ∫ z₂ in c (p₀ + q.1 • v)..d (p₀ + q.1 • v), G (q.2, z₂)
  let Ht : ℝ × ℝ → ℝ := fun q ↦
    G (q.2, d (p₀ + q.1 • v)) * d v - G (q.2, c (p₀ + q.1 • v)) * c v
  have hhf : Continuous (fun q : ℝ × ℝ ↦ p₀ + q.1 • v) :=
    (continuous_const.add (continuous_id.smul continuous_const)).comp continuous_fst
  have hH : Continuous H := continuous_moving_integral_univ (c.continuous.comp hhf)
    (d.continuous.comp hhf) (hG.comp (continuous_fst.snd.prodMk continuous_snd))
  have hHt : Continuous Ht :=
    ((hG.comp (continuous_snd.prodMk (d.continuous.comp hhf))).mul continuous_const).sub
      ((hG.comp (continuous_snd.prodMk (c.continuous.comp hhf))).mul continuous_const)
  have hderiv : ∀ z₁ ∈ (univ : Set ℝ), ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun τ ↦ H (τ, z₁)) (Ht (t, z₁)) univ t := fun z₁ _ t _ ↦ by
    have hin := hasDerivAt_moving_rectIntegral (F := fun q : ℝ × ℝ ↦ G (z₁, q.2))
      (Ft := fun _ ↦ (0 : ℝ)) convex_univ convex_univ ⟨0, by simp⟩ (by simp) (mem_univ _)
      (mem_univ _) (hG.comp (continuous_const.prodMk continuous_snd)).continuousOn
      continuousOn_const (fun z₂ _ τ _ ↦ by simpa using hasDerivWithinAt_const τ univ (G (z₁, z₂)))
      (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)
      (hasDerivAt_clm_line c p₀ v t) (hasDerivAt_clm_line d p₀ v t)
    simp only [intervalIntegral.integral_zero, add_zero] at hin
    exact hin.hasDerivWithinAt
  have hout := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩ (by simp)
    (mem_univ _) (mem_univ _) hH.continuousOn hHt.continuousOn hderiv
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)
    (hasDerivAt_clm_line a p₀ v t₀) (hasDerivAt_clm_line b p₀ v t₀)
  have hint : (∫ z₁ in a (p₀ + t₀ • v)..b (p₀ + t₀ • v), Ht (t₀, z₁)) =
      (∫ z₁ in a (p₀ + t₀ • v)..b (p₀ + t₀ • v), G (z₁, d (p₀ + t₀ • v))) * d v -
        (∫ z₁ in a (p₀ + t₀ • v)..b (p₀ + t₀ • v), G (z₁, c (p₀ + t₀ • v))) * c v := by
    have h₁ : Continuous (fun z₁ ↦ G (z₁, d (p₀ + t₀ • v)) * d v) :=
      (hG.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    have h₂ : Continuous (fun z₁ ↦ G (z₁, c (p₀ + t₀ • v)) * c v) :=
      (hG.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simpa only [H, rectLinDeriv, hint] using hout

private lemma hasFDerivAt_rectInt_linear {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (a b c d : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ ∫ z₁ in a q..b q, ∫ z₂ in c q..d q, G (z₁, z₂))
      (rectLinDeriv G a b c d (1, 0) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        rectLinDeriv G a b c d (0, 1) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_of_slice_derivs one_pos
    (fun q _ ↦ by
      have hpt : ∀ t : ℝ, (0, q.2) + t • (1, 0) = (t, q.2) := fun t ↦ by ext <;> simp
      simpa only [hpt] using hasDerivAt_rect_line hG a b c d (0, q.2) (1, 0) q.1)
    (fun q _ ↦ by
      have hpt : ∀ s : ℝ, (q.1, 0) + s • (0, 1) = (q.1, s) := fun s ↦ by ext <;> simp
      simpa only [hpt] using hasDerivAt_rect_line hG a b c d (q.1, 0) (0, 1) q.2)
    (continuous_rectLinDeriv hG a b c d (1, 0)).continuousAt
    (continuous_rectLinDeriv hG a b c d (0, 1)).continuousAt

private def darbouxPLin (α β : ℝ) : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)
  | 0 => ContinuousLinearMap.id ℝ (ℝ × ℝ)
  | i + 1 =>
    ((β⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (α • ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (darbouxPLin α β i)

private lemma darbouxPLin_apply (α β : ℝ) (i : ℕ) (p : ℝ × ℝ) :
    darbouxPLin α β i p = darbouxP α β p i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [darbouxPLin, darbouxP_succ, ih, ContinuousLinearMap.prod_apply, smul_eq_mul]

/-- First partial derivative `∂_{x₁} (darbouxRectTerm F α β · i)` without alternating sign. -/
def darbouxTermFstDeriv (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) : ℝ :=
  (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
      F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (1, 0) i).1 -
    (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
      F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (1, 0) (i + 1)).1 +
    ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (1, 0) i).2 -
      (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (1, 0) (i + 1)).2)

/-- Second partial derivative `∂_{x₂} (darbouxRectTerm F α β · i)` without alternating sign. -/
def darbouxTermSndDeriv (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) : ℝ :=
  (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
      F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (0, 1) i).1 -
    (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
      F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (0, 1) (i + 1)).1 +
    ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (0, 1) i).2 -
      (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
        F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (0, 1) (i + 1)).2)

theorem darbouxTermFstDeriv_def (F : ℝ × ℝ → ℝ) (α β : ℝ) :
    darbouxTermFstDeriv F α β = fun p i ↦
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (1, 0) i).1 -
        (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (1, 0) (i + 1)).1 +
        ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (1, 0) i).2 -
          (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (1, 0) (i + 1)).2) := by rfl

@[simp]
theorem darbouxTermFstDeriv_apply (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxTermFstDeriv F α β p i =
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (1, 0) i).1 -
        (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (1, 0) (i + 1)).1 +
        ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (1, 0) i).2 -
          (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (1, 0) (i + 1)).2) := by rfl

theorem darbouxTermSndDeriv_def (F : ℝ × ℝ → ℝ) (α β : ℝ) :
    darbouxTermSndDeriv F α β = fun p i ↦
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (0, 1) i).1 -
        (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (0, 1) (i + 1)).1 +
        ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (0, 1) i).2 -
          (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (0, 1) (i + 1)).2) := by rfl

@[simp]
theorem darbouxTermSndDeriv_apply (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    darbouxTermSndDeriv F α β p i =
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p i).1, z₂)) * (darbouxP α β (0, 1) i).1 -
        (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β (0, 1) (i + 1)).1 +
        ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p i).2)) * (darbouxP α β (0, 1) i).2 -
          (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β (0, 1) (i + 1)).2) := by rfl

theorem darbouxTermFstDeriv_even (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxTermFstDeriv F α β p (2 * n) =
      (α * β⁻¹) ^ n * (∫ z₂ in (darbouxP α β p (2 * n + 1)).2..(darbouxP α β p (2 * n)).2,
          F ((darbouxP α β p (2 * n)).1, z₂)) -
        (α * β⁻¹) ^ n * α *
          (∫ z₁ in (darbouxP α β p (2 * n + 1)).1..(darbouxP α β p (2 * n)).1,
            F (z₁, (darbouxP α β p (2 * n + 1)).2)) := by
  simp only [darbouxTermFstDeriv_apply, darbouxP_even α β (1, 0) n, darbouxP_odd α β (1, 0) n,
    mul_one, mul_zero]; ring

theorem darbouxTermFstDeriv_odd (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxTermFstDeriv F α β p (2 * n + 1) =
      -(α * β⁻¹) ^ (n + 1) *
          (∫ z₂ in (darbouxP α β p (2 * n + 2)).2..(darbouxP α β p (2 * n + 1)).2,
            F ((darbouxP α β p (2 * n + 2)).1, z₂)) +
        (α * β⁻¹) ^ n * α *
          (∫ z₁ in (darbouxP α β p (2 * n + 2)).1..(darbouxP α β p (2 * n + 1)).1,
            F (z₁, (darbouxP α β p (2 * n + 1)).2)) := by
  simp only [darbouxTermFstDeriv_apply, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
    darbouxP_odd α β (1, 0) n, darbouxP_even α β (1, 0) (n + 1), mul_one, mul_zero]; ring

theorem darbouxTermSndDeriv_even (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxTermSndDeriv F α β p (2 * n) =
      -(α * β⁻¹) ^ n * β⁻¹ *
          (∫ z₂ in (darbouxP α β p (2 * n + 1)).2..(darbouxP α β p (2 * n)).2,
            F ((darbouxP α β p (2 * n + 1)).1, z₂)) +
        (α * β⁻¹) ^ n *
          (∫ z₁ in (darbouxP α β p (2 * n + 1)).1..(darbouxP α β p (2 * n)).1,
            F (z₁, (darbouxP α β p (2 * n)).2)) := by
  simp only [darbouxTermSndDeriv_apply, darbouxP_even α β (0, 1) n, darbouxP_odd α β (0, 1) n,
    mul_one, mul_zero]; ring

theorem darbouxTermSndDeriv_odd (F : ℝ × ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    darbouxTermSndDeriv F α β p (2 * n + 1) =
      (α * β⁻¹) ^ n * β⁻¹ *
          (∫ z₂ in (darbouxP α β p (2 * n + 2)).2..(darbouxP α β p (2 * n + 1)).2,
            F ((darbouxP α β p (2 * n + 1)).1, z₂)) -
        (α * β⁻¹) ^ (n + 1) *
          (∫ z₁ in (darbouxP α β p (2 * n + 2)).1..(darbouxP α β p (2 * n + 1)).1,
            F (z₁, (darbouxP α β p (2 * n + 2)).2)) := by
  simp only [darbouxTermSndDeriv_apply, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
    darbouxP_odd α β (0, 1) n, darbouxP_even α β (0, 1) (n + 1), mul_one, mul_zero]; ring

private lemma darbouxRectTerm_eq_clamp {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (i : ℕ) :
    let Ftilde := F ∘ clampDarboux α β R
    ∀ q ∈ darbouxCompact α β R,
      darbouxRectTerm F α β q i = darbouxRectTerm Ftilde α β q i ∧
      darbouxTermFstDeriv F α β q i = darbouxTermFstDeriv Ftilde α β q i ∧
      darbouxTermSndDeriv F α β q i = darbouxTermSndDeriv Ftilde α β q i := by
  intro Ftilde q hq
  have hqc := darbouxCompact_subset_darbouxCone α β R hq
  have hle1 := darbouxP_succ_fst_le hα hβ hqc i
  have hle2 := darbouxP_succ_snd_le hα hβ hqc i
  have hrect := darboux_rect_subset_darbouxCompact hα hβ hq i
  have hs1 : ∀ b ∈ Icc (darbouxP α β q (i + 1)).1 (darbouxP α β q i).1,
      ∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2, F (b, z₂) =
        ∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2, Ftilde (b, z₂) := fun b hb ↦
    intervalIntegral.integral_congr fun z₂ hz₂ ↦ (congrArg F (clampDarboux_eq_self
      (hrect ⟨hb, uIcc_of_le hle2 ▸ hz₂⟩))).symm
  have hs2 : ∀ d ∈ Icc (darbouxP α β q (i + 1)).2 (darbouxP α β q i).2,
      ∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1, F (z₁, d) =
        ∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1, Ftilde (z₁, d) := fun d hd ↦
    intervalIntegral.integral_congr fun z₁ hz₁ ↦ (congrArg F (clampDarboux_eq_self
      (hrect ⟨uIcc_of_le hle1 ▸ hz₁, hd⟩))).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [darbouxRectTerm_apply]
    exact intervalIntegral.integral_congr fun z₁ hz₁ ↦ intervalIntegral.integral_congr
      fun z₂ hz₂ ↦ (congrArg F (clampDarboux_eq_self
        (hrect ⟨uIcc_of_le hle1 ▸ hz₁, uIcc_of_le hle2 ▸ hz₂⟩))).symm
  · simp only [darbouxTermFstDeriv_apply]
    rw [hs1 _ ⟨hle1, le_rfl⟩, hs1 _ ⟨le_rfl, hle1⟩, hs2 _ ⟨hle2, le_rfl⟩, hs2 _ ⟨le_rfl, hle2⟩]
  · simp only [darbouxTermSndDeriv_apply]
    rw [hs1 _ ⟨hle1, le_rfl⟩, hs1 _ ⟨le_rfl, hle1⟩, hs2 _ ⟨hle2, le_rfl⟩, hs2 _ ⟨le_rfl, hle2⟩]

private lemma darbouxTerm_hasFDerivWithin_and_cont {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β) (hR : 0 ≤ R)
    (hF : ContinuousOn F (darbouxCompact α β R)) (i : ℕ) :
    (∀ p ∈ darbouxCompact α β R, HasFDerivWithinAt (fun q ↦ darbouxRectTerm F α β q i)
      (darbouxTermFstDeriv F α β p i • ContinuousLinearMap.fst ℝ ℝ ℝ +
        darbouxTermSndDeriv F α β p i • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (darbouxCompact α β R) p) ∧
      ContinuousOn (fun q ↦ darbouxTermFstDeriv F α β q i) (darbouxCompact α β R) ∧
      ContinuousOn (fun q ↦ darbouxTermSndDeriv F α β q i) (darbouxCompact α β R) := by
  let Ftilde := F ∘ clampDarboux α β R
  have hFt : Continuous Ftilde :=
    hF.comp_continuous (continuous_clampDarboux α β R) (clampDarboux_mem hαβ hR)
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let b := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β i
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β i
  have hrect : ∀ q : ℝ × ℝ,
      darbouxRectTerm Ftilde α β q i = ∫ z₁ in a q..b q, ∫ z₂ in c q..d q, Ftilde (z₁, z₂) :=
    fun q ↦ by simp [darbouxRectTerm_apply, a, b, c, d, darbouxPLin_apply]
  have hderivEq : ∀ (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
      rectLinDeriv G a b c d (1, 0) q = darbouxTermFstDeriv G α β q i ∧
      rectLinDeriv G a b c d (0, 1) q = darbouxTermSndDeriv G α β q i := fun G q ↦
    ⟨by simp [rectLinDeriv, darbouxTermFstDeriv_apply, a, b, c, d, darbouxPLin_apply],
     by simp [rectLinDeriv, darbouxTermSndDeriv_apply, a, b, c, d, darbouxPLin_apply]⟩
  refine ⟨fun p hp ↦ ?_,
    ((continuous_rectLinDeriv hFt a b c d (1, 0)).congr fun q ↦ (hderivEq Ftilde q).1).continuousOn
      |>.congr fun q hq ↦ (darbouxRectTerm_eq_clamp hα hβ i q hq).2.1,
    ((continuous_rectLinDeriv hFt a b c d (0, 1)).congr fun q ↦ (hderivEq Ftilde q).2).continuousOn
      |>.congr fun q hq ↦ (darbouxRectTerm_eq_clamp hα hβ i q hq).2.2⟩
  have hfd := (hasFDerivAt_rectInt_linear hFt a b c d p).hasFDerivWithinAt
    (s := darbouxCompact α β R)
  have heq := darbouxRectTerm_eq_clamp (F := F) (R := R) hα hβ i p hp
  rw [(hderivEq Ftilde p).1, (hderivEq Ftilde p).2, ← heq.2.1, ← heq.2.2] at hfd
  exact hfd.congr (fun q hq ↦ (darbouxRectTerm_eq_clamp hα hβ i q hq).1.trans (hrect q))
    (heq.1.trans (hrect p))

theorem hasFDerivWithinAt_darbouxRectTerm {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β) (hF : ContinuousOn F (darbouxCompact α β R))
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    HasFDerivWithinAt (fun q ↦ darbouxRectTerm F α β q i)
      (darbouxTermFstDeriv F α β p i • ContinuousLinearMap.fst ℝ ℝ ℝ +
        darbouxTermSndDeriv F α β p i • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (darbouxCompact α β R) p :=
  (darbouxTerm_hasFDerivWithin_and_cont hα hβ hαβ (hp.1.trans hp.2.1) hF i).1 p hp

theorem continuousOn_darbouxTermFstDeriv {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β) (hF : ContinuousOn F (darbouxCompact α β R))
    (i : ℕ) :
    ContinuousOn (fun q ↦ darbouxTermFstDeriv F α β q i) (darbouxCompact α β R) :=
  (lt_or_ge R 0).elim (fun hR _ hx ↦ absurd (hx.1.trans hx.2.1) hR.not_ge)
    (fun hR ↦ (darbouxTerm_hasFDerivWithin_and_cont hα hβ hαβ hR hF i).2.1)

theorem continuousOn_darbouxTermSndDeriv {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β) (hF : ContinuousOn F (darbouxCompact α β R))
    (i : ℕ) :
    ContinuousOn (fun q ↦ darbouxTermSndDeriv F α β q i) (darbouxCompact α β R) :=
  (lt_or_ge R 0).elim (fun hR _ hx ↦ absurd (hx.1.trans hx.2.1) hR.not_ge)
    (fun hR ↦ (darbouxTerm_hasFDerivWithin_and_cont hα hβ hαβ hR hF i).2.2)

private lemma darbouxP_unit_bound {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (i : ℕ) :
    (|(darbouxP α β (1, 0) i).1| * β + |(darbouxP α β (1, 0) (i + 1)).1| * β +
      (|(darbouxP α β (1, 0) i).2| + |(darbouxP α β (1, 0) (i + 1)).2|) ≤
      2 * β * (α * β⁻¹) ^ (i - i / 2)) ∧
    (|(darbouxP α β (0, 1) i).1| * β + |(darbouxP α β (0, 1) (i + 1)).1| * β +
      (|(darbouxP α β (0, 1) i).2| + |(darbouxP α β (0, 1) (i + 1)).2|) ≤
      2 * β * α⁻¹ * (α * β⁻¹) ^ (i - i / 2)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_nonneg hα.le (inv_nonneg.mpr hβ.le)
  have h1le : 1 ≤ β * α⁻¹ := (le_mul_inv_iff₀ hα).mpr (by simpa using hαβ)
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · rw [show 2 * n - 2 * n / 2 = n by omega, darbouxP_even α β (1, 0) n,
      darbouxP_odd α β (1, 0) n, darbouxP_even α β (0, 1) n, darbouxP_odd α β (0, 1) n]
    simp only [mul_one, mul_zero, abs_zero, zero_mul, add_zero, zero_add,
      abs_of_nonneg (pow_nonneg hρ₀ n), abs_mul, abs_of_nonneg hα.le,
      abs_of_nonneg (inv_nonneg.mpr hβ.le)]
    have hinv : (α * β⁻¹) ^ n * β⁻¹ * β = (α * β⁻¹) ^ n := by field_simp [hβ.ne']
    exact ⟨by nlinarith [pow_nonneg hρ₀ n], by rw [hinv]; nlinarith [pow_nonneg hρ₀ n]⟩
  · rw [show 2 * n + 1 - (2 * n + 1) / 2 = n + 1 by omega, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      darbouxP_odd α β (1, 0) n, darbouxP_even α β (1, 0) (n + 1),
      darbouxP_odd α β (0, 1) n, darbouxP_even α β (0, 1) (n + 1)]
    simp only [mul_one, mul_zero, abs_zero, zero_mul, add_zero, zero_add,
      abs_of_nonneg (pow_nonneg hρ₀ _), abs_mul, abs_of_nonneg hα.le,
      abs_of_nonneg (inv_nonneg.mpr hβ.le)]
    have hpow1 : (α * β⁻¹) ^ (n + 1) * β = (α * β⁻¹) ^ n * α := by
      rw [pow_succ]; field_simp [hβ.ne']
    have hpow2 : (α * β⁻¹) ^ n * β⁻¹ * β = (α * β⁻¹) ^ (n + 1) * (β * α⁻¹) := by
      rw [pow_succ]; field_simp [hα.ne', hβ.ne']
    have hle : (α * β⁻¹) ^ (n + 1) ≤ (α * β⁻¹) ^ (n + 1) * (β * α⁻¹) :=
      le_mul_of_one_le_right (pow_nonneg hρ₀ _) h1le
    exact ⟨by rw [← hpow1]; linarith, by rw [hpow2]; linarith⟩

private lemma darbouxTermDir_norm_le {F : ℝ × ℝ → ℝ} {α β R M C₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α ≤ β) (hM : 0 ≤ M)
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) (v : ℝ × ℝ)
    (hv : |(darbouxP α β v i).1| * β + |(darbouxP α β v (i + 1)).1| * β +
      (|(darbouxP α β v i).2| + |(darbouxP α β v (i + 1)).2|) ≤ C₀ * (α * β⁻¹) ^ (i - i / 2)) :
    |(∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
        F ((darbouxP α β p i).1, z₂)) * (darbouxP α β v i).1 -
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
        F ((darbouxP α β p (i + 1)).1, z₂)) * (darbouxP α β v (i + 1)).1 +
      ((∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
          F (z₁, (darbouxP α β p i).2)) * (darbouxP α β v i).2 -
        (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
          F (z₁, (darbouxP α β p (i + 1)).2)) * (darbouxP α β v (i + 1)).2)| ≤
      C₀ * M * R * (α * β⁻¹) ^ i := by
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hle1 := darbouxP_succ_fst_le hα hβ hpc i
  have hle2 := darbouxP_succ_snd_le hα hβ hpc i
  have hrect := darboux_rect_subset_darbouxCompact hα hβ hp i
  have hρ₀ : 0 ≤ (α * β⁻¹) ^ (i / 2) := pow_nonneg (mul_nonneg hα (inv_nonneg.mpr hβ.le)) _
  set C := M * (α * β⁻¹) ^ (i / 2) * R
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hM hρ₀) (hp.1.trans hp.2.1)
  have hs1 : ∀ b ∈ Icc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1,
      |∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (b, z₂)| ≤ C * β := by
    intro b hb
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun z₂ ↦ F (b, z₂)) (a := (darbouxP α β p (i + 1)).2) (b := (darbouxP α β p i).2)
      fun z₂ hz₂ ↦ by
        rw [Real.norm_eq_abs]
        exact hF_bd (b, z₂) (hrect ⟨hb, uIcc_of_le hle2 ▸ uIoc_subset_uIcc hz₂⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle2)] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left ((darbouxP_snd_sub_succ_le hα hβ hαβ hpc i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2.1 hβ.le) hρ₀)) hM).trans_eq
      (by ring))
  have hs2 : ∀ d ∈ Icc (darbouxP α β p (i + 1)).2 (darbouxP α β p i).2,
      |∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1, F (z₁, d)| ≤ C := by
    intro d hd
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun z₁ ↦ F (z₁, d)) (a := (darbouxP α β p (i + 1)).1) (b := (darbouxP α β p i).1)
      fun z₁ hz₁ ↦ by
        rw [Real.norm_eq_abs]
        exact hF_bd (z₁, d) (hrect ⟨uIcc_of_le hle1 ▸ uIoc_subset_uIcc hz₁, hd⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left ((darbouxP_fst_sub_succ_le hα hβ hpc i).trans
      (mul_le_mul_of_nonneg_left hp.2.1 hρ₀)) hM).trans_eq (by ring))
  calc _ ≤ |∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p i).1, z₂)| * |(darbouxP α β v i).1| +
        |∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          F ((darbouxP α β p (i + 1)).1, z₂)| * |(darbouxP α β v (i + 1)).1| +
        (|∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p i).2)| * |(darbouxP α β v i).2| +
          |∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
            F (z₁, (darbouxP α β p (i + 1)).2)| * |(darbouxP α β v (i + 1)).2|) := by
          grw [abs_add_le, abs_sub, abs_sub, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ (C * β) * |(darbouxP α β v i).1| + (C * β) * |(darbouxP α β v (i + 1)).1| +
          (C * |(darbouxP α β v i).2| + C * |(darbouxP α β v (i + 1)).2|) := by
          gcongr
          · exact hs1 _ ⟨hle1, le_rfl⟩
          · exact hs1 _ ⟨le_rfl, hle1⟩
          · exact hs2 _ ⟨hle2, le_rfl⟩
          · exact hs2 _ ⟨le_rfl, hle2⟩
    _ = C * (|(darbouxP α β v i).1| * β + |(darbouxP α β v (i + 1)).1| * β +
          (|(darbouxP α β v i).2| + |(darbouxP α β v (i + 1)).2|)) := by ring
    _ ≤ C * (C₀ * (α * β⁻¹) ^ (i - i / 2)) := mul_le_mul_of_nonneg_left hv hC
    _ = C₀ * M * R * ((α * β⁻¹) ^ (i / 2) * (α * β⁻¹) ^ (i - i / 2)) := by ring
    _ = C₀ * M * R * (α * β⁻¹) ^ i := by
        rw [← pow_add, show i / 2 + (i - i / 2) = i by omega]

theorem darbouxTermFstDeriv_norm_le {F : ℝ × ℝ → ℝ} {α β R M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) (hM : 0 ≤ M)
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    |darbouxTermFstDeriv F α β p i| ≤ 2 * M * β * R * (α * β⁻¹) ^ i :=
  (darbouxTermDir_norm_le hα.le hβ hαβ hM hF_bd hp i (1, 0)
    (darbouxP_unit_bound hα hαβ i).1).trans_eq (by ring)

theorem darbouxTermSndDeriv_norm_le {F : ℝ × ℝ → ℝ} {α β R M : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hM : 0 ≤ M)
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) (i : ℕ) :
    |darbouxTermSndDeriv F α β p i| ≤ 2 * M * β * α⁻¹ * R * (α * β⁻¹) ^ i :=
  (darbouxTermDir_norm_le hα.le (hα.trans_le hαβ) hαβ hM hF_bd hp i (0, 1)
    (darbouxP_unit_bound hα hαβ i).2).trans_eq (by ring)

private lemma darbouxOperator_deriv_series_data {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R)
    (hF : ContinuousOn F (darbouxCompact α β R)) :
    ∃ v₁ v₂ : ℕ → ℝ, Summable v₁ ∧ Summable v₂ ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        HasFDerivWithinAt (fun x ↦ (-1 : ℝ) ^ i * darbouxRectTerm F α β x i)
          (((-1 : ℝ) ^ i * darbouxTermFstDeriv F α β q i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((-1 : ℝ) ^ i * darbouxTermSndDeriv F α β q i) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (darbouxCompact α β R) q) ∧
      (∀ q ∈ darbouxCompact α β R,
        Summable fun i ↦ (-1 : ℝ) ^ i * darbouxRectTerm F α β q i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i * darbouxTermFstDeriv F α β q i‖ ≤ v₁ i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i * darbouxTermSndDeriv F α β q i‖ ≤ v₂ i) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  obtain ⟨M, hM, hFM⟩ := compact_bound_norm (isCompact_darbouxCompact α β R)
    ⟨(0, 0), ⟨le_rfl, hR, by simp, by simp⟩⟩ hF
  obtain ⟨hρ₀, hρ₁⟩ := darbouxRatio_bounds hα hα1 hβ1
  refine ⟨fun i ↦ 2 * M * β * R * (α * β⁻¹) ^ i,
    fun i ↦ 2 * M * β * α⁻¹ * R * (α * β⁻¹) ^ i,
    (summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left _,
    (summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left _,
    fun i q hq ↦ ((hasFDerivWithinAt_darbouxRectTerm hα.le hβ hαβ hF hq i).const_smul
      ((-1 : ℝ) ^ i)).congr_fderiv (by ext <;> simp [smul_eq_mul]),
    fun q hq ↦ Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left (M * β * R ^ 2)) fun i ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          darbouxRectTerm_norm_le hα.le hβ hM (fun z hz ↦ by simpa using hFM z hz) hq i,
    fun i q hq ↦ by simpa [Real.norm_eq_abs, abs_mul] using
      darbouxTermFstDeriv_norm_le hα hβ hαβ hM (fun z hz ↦ by simpa using hFM z hz) hq i,
    fun i q hq ↦ by simpa [Real.norm_eq_abs, abs_mul] using
      darbouxTermSndDeriv_norm_le hα hαβ hM (fun z hz ↦ by simpa using hFM z hz) hq i⟩

theorem hasFDerivWithinAt_darbouxOperator {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCompact α β R))
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) :
    HasFDerivWithinAt (darbouxOperator F α β)
      ((∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermFstDeriv F α β p i) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermSndDeriv F α β p i) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (darbouxCompact α β R) p := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hfd_t, hf_sum, hb₁, hb₂⟩ :=
    darbouxOperator_deriv_series_data hα hα1 hβ1 (hp.1.trans hp.2.1) hF
  have hraw := convex_hasFDerivWithinAt_tsum (convex_darbouxCompact α β R)
    ((hv₁.mul_right _).add (hv₂.mul_right _)) hfd_t hf_sum
    (fun i q hq ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hb₁ i q hq) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hb₂ i q hq) (norm_nonneg _)))) hp
  have hs₁ : Summable fun i ↦ (-1 : ℝ) ^ i * darbouxTermFstDeriv F α β p i :=
    Summable.of_norm_bounded hv₁ fun i ↦ hb₁ i p hp
  have hs₂ : Summable fun i ↦ (-1 : ℝ) ^ i * darbouxTermSndDeriv F α β p i :=
    Summable.of_norm_bounded hv₂ fun i ↦ hb₂ i p hp
  have heq : (∑' i : ℕ, (((-1 : ℝ) ^ i * darbouxTermFstDeriv F α β p i) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((-1 : ℝ) ^ i * darbouxTermSndDeriv F α β p i) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      (∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermFstDeriv F α β p i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermSndDeriv F α β p i) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [Summable.tsum_add (hs₁.smul_const _) (hs₂.smul_const _),
      hs₁.tsum_smul_const, hs₂.tsum_smul_const]
  simpa only [darbouxOperator_def, heq] using hraw

theorem contDiffOn_one_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCone α β)) :
    ContDiffOn ℝ 1 (darbouxOperator F α β) (darbouxCone α β) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  intro p hp
  set S := darbouxCompact α β (p.1 + 1)
  have hFS : ContinuousOn F S := hF.mono (darbouxCompact_subset_darbouxCone α β _)
  obtain ⟨v₁, v₂, hv₁, hv₂, hfd_t, hf_sum, hb₁, hb₂⟩ :=
    darbouxOperator_deriv_series_data hα hα1 hβ1 (by linarith [hp.1]) hFS
  have hcS := convex_contDiffOn_one_tsum (convex_darbouxCompact α β (p.1 + 1))
    (uniqueDiffOn_darbouxCompact (hα1.trans hβ1) (by linarith [hp.1]))
    ((hv₁.mul_right _).add (hv₂.mul_right _)) hfd_t
    (fun i ↦ ((continuousOn_const.mul (continuousOn_darbouxTermFstDeriv hα.le hβ hαβ hFS i)).smul
        continuousOn_const).add
      ((continuousOn_const.mul (continuousOn_darbouxTermSndDeriv hα.le hβ hαβ hFS i)).smul
        continuousOn_const))
    hf_sum (fun i q hq ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hb₁ i q hq) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hb₂ i q hq) (norm_nonneg _))))
  exact ((hcS.congr fun q _ ↦ rfl) p ⟨hp.1, by linarith, hp.2.1, hp.2.2⟩).mono_of_mem_nhdsWithin
    (darbouxCompact_mem_nhdsWithin (by linarith))

theorem continuousOn_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCone α β)) :
    ContinuousOn (darbouxOperator F α β) (darbouxCone α β) :=
  (contDiffOn_one_darbouxOperator hα hα1 hβ1 hF).continuousOn

theorem partialX₁_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCone α β))
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) :
    partialX₁ (darbouxOperator F α β) p =
      ∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermFstDeriv F α β p i :=
  have hp_int := mem_interior_darbouxCompact (R := p.1 + 1) hp (by linarith)
  partialX₁_eq_of_hasFDerivWithinAt hp_int
    (hasFDerivWithinAt_darbouxOperator hα hα1 hβ1
      (hF.mono (darbouxCompact_subset_darbouxCone α β _)) (interior_subset hp_int))

theorem partialX₂_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContinuousOn F (darbouxCone α β))
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) :
    partialX₂ (darbouxOperator F α β) p =
      ∑' i : ℕ, (-1 : ℝ) ^ i * darbouxTermSndDeriv F α β p i :=
  have hp_int := mem_interior_darbouxCompact (R := p.1 + 1) hp (by linarith)
  partialX₂_eq_of_hasFDerivWithinAt hp_int
    (hasFDerivWithinAt_darbouxOperator hα hα1 hβ1
      (hF.mono (darbouxCompact_subset_darbouxCone α β _)) (interior_subset hp_int))

end MovingRectDeriv

end Papers.arxiv_2204_09408

end
