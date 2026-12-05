module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Sobolev Space `H^1_\alpha` for the 1D Degenerate Wave Equation

This module formalizes Definition 1(I)-(II) (the weighted Sobolev space `H^1_\alpha` in both the
weakly degenerate case `0 < α < 1` and the strongly degenerate case `1 ≤ α < 2`) from Section 1 of
Araújo, Demarque, and Viana (`arXiv:2209.02108`, lines 356-376), together with its canonical
absolutely continuous representative, the Hardy-Poincaré inequality, completeness, and non-vacuity.

## Main definitions

- `L2Unit`, `L2Time`, `L1L2Space`, `OpenCylinder`, `L2Cylinder`: canonical `Lp` and domain carriers.
- `IsWeightedH1Rep`: exact pointwise absolute-continuity and boundary-value predicate matching
  Definition 1(I) (WDC) and Definition 1(II) (SDC).
- `WeightedH1`: the Hilbert space `H^1_\alpha` with norm
  `‖u‖ = (‖u‖_{L^2(0,1)}^2 + ‖x^{\alpha/2} u_x‖_{L^2(0,1)}^2)^{1/2}`.
- `WeightedH1.rep`: the canonical absolutely continuous representative on `(0, 1]`.

## Main results

- `WeightedH1.hardy_poincare`: `‖u.val‖^2 ≤ (2 - α)⁻¹ * ‖u.wDeriv‖^2` for `α ∈ (0, 2)`.
- `WeightedH1.completeSpace`: completeness of `H^1_\alpha` for `α ∈ (0, 2)`.
- `WeightedH1.nontrivial`: `H^1_\alpha` is nontrivial (witnessed by `x ↦ x * (1 - x)`).
-/

public section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-- The spatial interval `(0, 1)`. -/
abbrev unitIoo : Set ℝ := Set.Ioo (0 : ℝ) 1

/-- The open spatial domain `(0, 1)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev unitOpens : TopologicalSpace.Opens ℝ := ⟨unitIoo, isOpen_Ioo⟩

/-- The canonical Hilbert space `L^2(0, 1)`. -/
abbrev L2Unit : Type := Lp ℝ 2 (volume.restrict unitIoo)

/-- The open time interval `(0, T)`. -/
abbrev timeIoo (T : ℝ) : Set ℝ := Set.Ioo (0 : ℝ) T

/-- The open time domain `(0, T)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev timeOpens (T : ℝ) : TopologicalSpace.Opens ℝ := ⟨timeIoo T, isOpen_Ioo⟩

/-- The canonical Hilbert space `L^2(0, T)`. -/
abbrev L2Time (T : ℝ) : Type := Lp ℝ 2 (volume.restrict (timeIoo T))

/-- The canonical Bochner space `L^1(0, T; L^2(0, 1))`. -/
abbrev L1L2Space (T : ℝ) : Type := Lp L2Unit 1 (volume.restrict (timeIoo T))

/-- The space-time cylinder `Q = (0, T) × (0, 1)`. -/
abbrev OpenCylinder (T : ℝ) : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1, isOpen_Ioo.prod isOpen_Ioo⟩

/-- The canonical Hilbert space `L^2(Q)`. -/
abbrev L2Cylinder (T : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (OpenCylinder T : Set (ℝ × ℝ)))

/-! ### Power-weight integrability helpers on `(0, 1)` -/

private lemma memLp_Ioo_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound
    ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private lemma rpow_neg_half_memLp_of_pos (α : ℝ) {a : ℝ} (ha0 : 0 < a) (_ha1 : a ≤ 1) :
    MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo a 1)) := by
  refine memLp_Ioo_of_continuousOn_Icc fun s hs => ?_
  exact (Real.continuousAt_rpow_const s (-(α / 2))
    (Or.inl (lt_of_lt_of_le ha0 hs.1).ne')).continuousWithinAt

private lemma rpow_neg_half_memLp_unit {α : ℝ} (hα1 : α < 1) :
    MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict unitIoo) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ => s ^ (-(α / 2))) (volume.restrict unitIoo) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro s hs
    exact (Real.continuousAt_rpow_const s (-(α / 2)) (Or.inl hs.1.ne')).continuousWithinAt
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hsq : ∀ᵐ s ∂volume.restrict unitIoo, ‖s ^ (-(α / 2))‖ ^ 2 = s ^ (-α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hs.1.le]
    congr 1; ring
  rw [integrable_congr hsq]
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint

private lemma rpow_neg_half_mul_intervalIntegrable_of_pos (α : ℝ) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) (g : L2Unit) :
    IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume a 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1]
  have h1 := rpow_neg_half_memLp_of_pos α ha0 ha1
  have h2 : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioo a 1)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0.le) le_rfl)
  exact h1.integrable_mul h2

private lemma rpow_neg_half_mul_intervalIntegrable_zero {α : ℝ} (hα1 : α < 1) (g : L2Unit) :
    IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (rpow_neg_half_memLp_unit hα1).integrable_mul (Lp.memLp g)

private lemma ae_unitIoo_of_forall_pos {P : ℝ → Prop}
    (h : ∀ a ∈ unitIoo, ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), P x) :
    ∀ᵐ x ∂volume.restrict unitIoo, P x := by
  have hunion : unitIoo = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
    ext x; simp only [unitIoo, Set.mem_Ioo, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
      refine ⟨n, ?_, hx1⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have h1 : 1 < x * (n : ℝ) := by rw [div_lt_iff₀ hx0] at hn; linarith
      nlinarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
  rw [hunion, MeasureTheory.ae_restrict_iUnion_iff]
  intro n
  refine h (1 / ((n : ℝ) + 2)) ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

/-! ### Weighted Sobolev Space `H^1_\alpha` (Definition 1) -/

/-- Exact pointwise representation predicate for `H^1_\alpha` (Definition 1(I)-(II),
`arXiv:2209.02108`, lines 356-376):
- For `α ∈ (0, 1)` (WDC): `f` is absolutely continuous on `[0, 1]` with `f(0) = f(1) = 0`.
- For `α ∈ [1, 2)` (SDC): `f` is locally absolutely continuous on `(0, 1]` with `f(1) = 0`.
In both cases `f = u` a.e. on `(0, 1)` and `x^{\alpha/2} f'(x) = g(x)` a.e. on `(0, 1)`. -/
def IsWeightedH1Rep (α : ℝ) (f : ℝ → ℝ) (u g : L2Unit) : Prop :=
  f =ᵐ[volume.restrict unitIoo] (u : ℝ → ℝ) ∧
  f 1 = 0 ∧
  (∀ a ∈ unitIoo, AbsolutelyContinuousOnInterval f a 1) ∧
  (α < 1 → AbsolutelyContinuousOnInterval f 0 1 ∧ f 0 = 0) ∧
  (fun x : ℝ => x ^ (α / 2) * deriv f x) =ᵐ[volume.restrict unitIoo] (g : ℝ → ℝ)

private lemma isWeightedH1Rep_zero (α : ℝ) :
    IsWeightedH1Rep α (fun _ => 0) 0 0 := by
  refine ⟨?_, rfl, fun a _ => ?_, fun _ => ⟨?_, rfl⟩, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx
    exact hx.symm
  · exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  · exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)] with x hx
    simp only [deriv_const', mul_zero]
    exact hx.symm

private lemma ae_differentiableAt_Ioo_of_ac {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ unitIoo)
    (hf : AbsolutelyContinuousOnInterval f a 1) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), DifferentiableAt ℝ f x := by
  have h1 : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1), x ∈ Set.uIcc a 1 → DifferentiableAt ℝ f x :=
    ae_restrict_of_ae hf.ae_differentiableAt
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  exact hx (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩)

private lemma ae_deriv_add_of_ac {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ a ∈ unitIoo, AbsolutelyContinuousOnInterval f₁ a 1)
    (hf₂ : ∀ a ∈ unitIoo, AbsolutelyContinuousOnInterval f₂ a 1) :
    ∀ᵐ x ∂volume.restrict unitIoo, deriv (f₁ + f₂) x = deriv f₁ x + deriv f₂ x := by
  refine ae_unitIoo_of_forall_pos fun a ha => ?_
  filter_upwards [ae_differentiableAt_Ioo_of_ac ha (hf₁ a ha),
    ae_differentiableAt_Ioo_of_ac ha (hf₂ a ha)] with x hx₁ hx₂
  exact deriv_add hx₁ hx₂

private lemma ae_deriv_smul_of_ac {f : ℝ → ℝ} (c : ℝ)
    (hf : ∀ a ∈ unitIoo, AbsolutelyContinuousOnInterval f a 1) :
    ∀ᵐ x ∂volume.restrict unitIoo, deriv (c • f) x = c * deriv f x := by
  refine ae_unitIoo_of_forall_pos fun a ha => ?_
  filter_upwards [ae_differentiableAt_Ioo_of_ac ha (hf a ha)] with x hx
  exact deriv_const_mul c hx

private lemma isWeightedH1Rep_add {α : ℝ} {f₁ f₂ : ℝ → ℝ} {u₁ g₁ u₂ g₂ : L2Unit}
    (h₁ : IsWeightedH1Rep α f₁ u₁ g₁) (h₂ : IsWeightedH1Rep α f₂ u₂ g₂) :
    IsWeightedH1Rep α (f₁ + f₂) (u₁ + u₂) (g₁ + g₂) := by
  rcases h₁ with ⟨hu₁, h1₁, hac₁, hwdc₁, hg₁⟩
  rcases h₂ with ⟨hu₂, h1₂, hac₂, hwdc₂, hg₂⟩
  refine ⟨?_, ?_, fun a ha => (hac₁ a ha).add (hac₂ a ha), fun hα1 => ?_, ?_⟩
  · filter_upwards [hu₁, hu₂, Lp.coeFn_add u₁ u₂] with x hx₁ hx₂ hadd
    change f₁ x + f₂ x = (u₁ + u₂ : L2Unit) x
    rw [hadd, Pi.add_apply, hx₁, hx₂]
  · simp [h1₁, h1₂]
  · exact ⟨(hwdc₁ hα1).1.add (hwdc₂ hα1).1, by simp [(hwdc₁ hα1).2, (hwdc₂ hα1).2]⟩
  · filter_upwards [hg₁, hg₂, Lp.coeFn_add g₁ g₂, ae_deriv_add_of_ac hac₁ hac₂]
      with x hxg₁ hxg₂ hadd hder
    change x ^ (α / 2) * deriv (f₁ + f₂) x = (g₁ + g₂ : L2Unit) x
    rw [hadd, Pi.add_apply, hder, mul_add, hxg₁, hxg₂]

private lemma isWeightedH1Rep_smul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {u g : L2Unit}
    (h : IsWeightedH1Rep α f u g) :
    IsWeightedH1Rep α (c • f) (c • u) (c • g) := by
  rcases h with ⟨hu, h1, hac, hwdc, hg⟩
  refine ⟨?_, ?_, fun a ha => (hac a ha).const_smul c, fun hα1 => ?_, ?_⟩
  · filter_upwards [hu, Lp.coeFn_smul c u] with x hxu hsmul
    change c * f x = (c • u : L2Unit) x
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hxu]
  · simp [h1]
  · exact ⟨(hwdc hα1).1.const_smul c, by simp [(hwdc hα1).2]⟩
  · filter_upwards [hg, Lp.coeFn_smul c g, ae_deriv_smul_of_ac c hac]
      with x hxg hsmul hder
    change x ^ (α / 2) * deriv (c • f) x = (c • g : L2Unit) x
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hder, ← hxg]; ring

/-- The submodule of `WithLp 2 (L2Unit × L2Unit)` defining `H^1_\alpha`. -/
def weightedH1Submodule (α : ℝ) : Submodule ℝ (WithLp 2 (L2Unit × L2Unit)) where
  carrier := { p | ∃ f : ℝ → ℝ, IsWeightedH1Rep α f (WithLp.fst p) (WithLp.snd p) }
  zero_mem' := ⟨fun _ => 0, isWeightedH1Rep_zero α⟩
  add_mem' := by
    rintro p₁ p₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    exact ⟨f₁ + f₂, isWeightedH1Rep_add hf₁ hf₂⟩
  smul_mem' := by
    rintro c p ⟨f, hf⟩
    exact ⟨c • f, isWeightedH1Rep_smul c hf⟩

/-- The weighted Sobolev space `H^1_\alpha` (Definition 1(I)-(II)), inheriting the exact
Hilbert space norm `‖u‖ = (‖u‖_{L^2(0,1)}^2 + ‖x^{\alpha/2} u_x‖_{L^2(0,1)}^2)^{1/2}`
as a subspace of `WithLp 2 (L2Unit × L2Unit)`. -/
abbrev WeightedH1 (α : ℝ) : Type := ↥(weightedH1Submodule α)

namespace WeightedH1

/-- Continuous linear inclusion `H^1_\alpha →L[ℝ] L^2(0, 1)`. -/
noncomputable def valL {α : ℝ} : WeightedH1 α →L[ℝ] L2Unit :=
  (WithLp.fstL 2 ℝ L2Unit L2Unit).comp (weightedH1Submodule α).subtypeL

/-- The underlying `L^2(0, 1)` function of `u ∈ H^1_\alpha`. -/
noncomputable def val {α : ℝ} (u : WeightedH1 α) : L2Unit := valL u

/-- Continuous linear map `u ↦ x^{\alpha/2} u_x` from `H^1_\alpha` to `L^2(0, 1)`. -/
noncomputable def wDerivL {α : ℝ} : WeightedH1 α →L[ℝ] L2Unit :=
  (WithLp.sndL 2 ℝ L2Unit L2Unit).comp (weightedH1Submodule α).subtypeL

/-- The weighted derivative `x^{\alpha/2} u_x ∈ L^2(0, 1)` of `u ∈ H^1_\alpha`. -/
noncomputable def wDeriv {α : ℝ} (u : WeightedH1 α) : L2Unit := wDerivL u

@[simp] theorem valL_apply {α : ℝ} (u : WeightedH1 α) : valL u = u.val := by rfl
@[simp] theorem wDerivL_apply {α : ℝ} (u : WeightedH1 α) : wDerivL u = u.wDeriv := by rfl
@[simp] theorem val_zero {α : ℝ} : (0 : WeightedH1 α).val = 0 := by rfl
@[simp] theorem wDeriv_zero {α : ℝ} : (0 : WeightedH1 α).wDeriv = 0 := by rfl
@[simp] theorem val_add {α : ℝ} (u v : WeightedH1 α) : (u + v).val = u.val + v.val := by rfl
@[simp] theorem wDeriv_add {α : ℝ} (u v : WeightedH1 α) :
    (u + v).wDeriv = u.wDeriv + v.wDeriv := by rfl
@[simp] theorem val_sub {α : ℝ} (u v : WeightedH1 α) : (u - v).val = u.val - v.val := by rfl
@[simp] theorem wDeriv_sub {α : ℝ} (u v : WeightedH1 α) :
    (u - v).wDeriv = u.wDeriv - v.wDeriv := by rfl
@[simp] theorem val_neg {α : ℝ} (u : WeightedH1 α) : (-u).val = -u.val := by rfl
@[simp] theorem wDeriv_neg {α : ℝ} (u : WeightedH1 α) : (-u).wDeriv = -u.wDeriv := by rfl
@[simp] theorem val_smul {α : ℝ} (c : ℝ) (u : WeightedH1 α) : (c • u).val = c • u.val := by rfl
@[simp] theorem wDeriv_smul {α : ℝ} (c : ℝ) (u : WeightedH1 α) :
    (c • u).wDeriv = c • u.wDeriv := by rfl

@[ext]
theorem ext {α : ℝ} {u v : WeightedH1 α} (hval : u.val = v.val) (hw : u.wDeriv = v.wDeriv) :
    u = v := by
  apply Subtype.ext
  exact (WithLp.ofLp_injective 2) (Prod.ext hval hw)

theorem norm_sq_eq {α : ℝ} (u : WeightedH1 α) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.wDeriv‖ ^ 2 := by
  change ‖(u : WithLp 2 (L2Unit × L2Unit))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem inner_eq {α : ℝ} (u v : WeightedH1 α) :
    ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ⟪u.wDeriv, v.wDeriv⟫_ℝ := by
  change ⟪(u : WithLp 2 (L2Unit × L2Unit)), (v : WithLp 2 (L2Unit × L2Unit))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  rfl

theorem norm_val_le {α : ℝ} (u : WeightedH1 α) : ‖u.val‖ ≤ ‖u‖ := by
  have h : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖u.wDeriv‖]
  nlinarith [norm_nonneg u.val, norm_nonneg u]

theorem norm_wDeriv_le {α : ℝ} (u : WeightedH1 α) : ‖u.wDeriv‖ ≤ ‖u‖ := by
  have h : ‖u.wDeriv‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖u.val‖]
  nlinarith [norm_nonneg u.wDeriv, norm_nonneg u]

theorem exists_rep {α : ℝ} (u : WeightedH1 α) :
    ∃ f : ℝ → ℝ, IsWeightedH1Rep α f u.val u.wDeriv := u.2

/-- The canonical pointwise representative of `u ∈ H^1_\alpha`, given on `(0, 1]` by
`u(x) = -∫_x^1 s^{-\alpha/2} (x^{\alpha/2} u_x)(s) ds` and `0` outside `(0, 1)`. -/
noncomputable def rep {α : ℝ} (u : WeightedH1 α) (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0 else -(∫ s in x..1, s ^ (-(α / 2)) * u.wDeriv s)

theorem rep_def {α : ℝ} (u : WeightedH1 α) (x : ℝ) :
    u.rep x = if x ≤ 0 ∨ 1 ≤ x then 0 else -(∫ s in x..1, s ^ (-(α / 2)) * u.wDeriv s) := by rfl

@[simp]
theorem rep_one {α : ℝ} (u : WeightedH1 α) : u.rep 1 = 0 := by
  simp [rep]

@[simp]
theorem rep_zero_pt {α : ℝ} (u : WeightedH1 α) : u.rep 0 = 0 := by
  simp [rep]

theorem rep_eq_neg_integral {α : ℝ} (u : WeightedH1 α) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    u.rep x = -(∫ s in x..1, s ^ (-(α / 2)) * u.wDeriv s) := by
  by_cases h1 : x = 1
  · subst h1; simp [rep]
  · have hlt : x < 1 := lt_of_le_of_ne hx1 h1
    simp [rep, not_le.mpr hx0, not_le.mpr hlt]

theorem eq_rep_of_isWeightedH1Rep {α : ℝ} {u : WeightedH1 α} {f : ℝ → ℝ}
    (hf : IsWeightedH1Rep α f u.val u.wDeriv) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    f x = u.rep x := by
  rcases hf with ⟨_, hf1, hfac, _, hfg⟩
  rw [rep_eq_neg_integral u hx0 hx1]
  by_cases h1 : x = 1
  · subst h1; simp [hf1]
  · have hlt : x < 1 := lt_of_le_of_ne hx1 h1
    have hftc : ∫ s in x..1, deriv f s = f 1 - f x :=
      (hfac x ⟨hx0, hlt⟩).integral_deriv_eq_sub
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo x 1),
        deriv f s = s ^ (-(α / 2)) * u.wDeriv s := by
      have hfg' := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hx0.le) hfg
      filter_upwards [hfg', ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      have hs0 : 0 < s := lt_trans hx0 hsIoo.1
      rw [← hs, ← mul_assoc, ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, one_mul]
    have hint_eq : ∫ s in x..1, deriv f s = ∫ s in x..1, s ^ (-(α / 2)) * u.wDeriv s := by
      rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integral_congr_ae hae
    linarith

theorem rep_ae_eq_val {α : ℝ} (u : WeightedH1 α) :
    u.rep =ᵐ[volume.restrict unitIoo] (u.val : ℝ → ℝ) := by
  obtain ⟨f, hf⟩ := u.exists_rep
  filter_upwards [hf.1, ae_restrict_mem measurableSet_Ioo] with x hfx hx
  rw [← hfx, eq_rep_of_isWeightedH1Rep hf hx.1 hx.2.le]

theorem rep_sub_eq_integral {α : ℝ} (u : WeightedH1 α) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    u.rep y - u.rep x = ∫ s in x..y, s ^ (-(α / 2)) * u.wDeriv s := by
  rw [rep_eq_neg_integral u hx0 hx1, rep_eq_neg_integral u hy0 hy1]
  have ha : 0 < min x y := lt_min hx0 hy0
  have hint_y := rpow_neg_half_mul_intervalIntegrable_of_pos α hy0 hy1 u.wDeriv
  have hint_xy : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * u.wDeriv s) volume x y := by
    have hmin := rpow_neg_half_mul_intervalIntegrable_of_pos α ha (min_le_of_left_le hx1) u.wDeriv
    have hsub : Set.uIcc x y ⊆ Set.uIcc (min x y) 1 := by
      rw [Set.uIcc_of_le (min_le_of_left_le hx1)]
      exact Set.uIcc_subset_Icc ⟨min_le_left _ _, hx1⟩ ⟨min_le_right _ _, hy1⟩
    exact hmin.mono_set hsub
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_xy hint_y
  linarith

theorem rep_isWeightedH1Rep {α : ℝ} (u : WeightedH1 α) :
    IsWeightedH1Rep α u.rep u.val u.wDeriv := by
  obtain ⟨f, hf⟩ := u.exists_rep
  have hagree : Set.EqOn f u.rep (Set.Ioc 0 1) := fun x hx =>
    eq_rep_of_isWeightedH1Rep hf hx.1 hx.2
  refine ⟨u.rep_ae_eq_val, u.rep_one, ?_, ?_, ?_⟩
  · intro a ha
    have hsub : Set.uIcc a 1 ⊆ Set.Ioc 0 1 := by
      rw [Set.uIcc_of_le ha.2.le]
      exact fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, hx.2⟩
    exact (hf.2.2.1 a ha).congr (hagree.mono hsub)
  · intro hα1
    have hwdc := hf.2.2.2.1 hα1
    have hagree01 : Set.EqOn f u.rep (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rw [u.rep_zero_pt, hwdc.2]
      · exact hagree ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
    exact ⟨hwdc.1.congr hagree01, u.rep_zero_pt⟩
  · have hder : ∀ᵐ x ∂volume.restrict unitIoo, deriv u.rep x = deriv f x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hagree ⟨hy.1, hy.2.le⟩).symm
    filter_upwards [hder, hf.2.2.2.2] with x hdx hgx
    rw [hdx, hgx]

theorem wdc_orthog_condition {α : ℝ} (hα1 : α < 1) (u : WeightedH1 α) :
    ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * u.wDeriv s = 0 := by
  have hf := u.rep_isWeightedH1Rep
  have hwdc := hf.2.2.2.1 hα1
  have hftc : ∫ s in (0 : ℝ)..1, deriv u.rep s = 0 := by
    have h := hwdc.1.integral_deriv_eq_sub
    rw [u.rep_one, u.rep_zero_pt, sub_self] at h
    exact h
  have hae : ∀ᵐ s ∂volume.restrict unitIoo,
      deriv u.rep s = s ^ (-(α / 2)) * u.wDeriv s := by
    filter_upwards [hf.2.2.2.2, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    rw [← hs, ← mul_assoc, ← Real.rpow_add hsIoo.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hgoal : ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * u.wDeriv s =
      ∫ s in (0 : ℝ)..1, deriv u.rep s := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (integral_congr_ae hae).symm
  rw [hgoal, hftc]

private lemma sq_integral_mul_le_of_memLp_two {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ s, f s * g s ∂μ) ^ 2 ≤ (∫ s, (f s) ^ 2 ∂μ) * ∫ s, (g s) ^ 2 ∂μ := by
  have hcs : |⟪hf.toLp f, hg.toLp g⟫_ℝ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ :=
    abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ s, f s * g s ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s hfs hgs
    change ⟪(hf.toLp f) s, (hg.toLp g) s⟫_ℝ = f s * g s
    rw [RCLike.inner_apply, conj_trivial, hfs, hgs, mul_comm]
  have hf_sq : ‖hf.toLp f‖ ^ 2 = ∫ s, (f s) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with s hfs
    change ⟪(hf.toLp f) s, (hf.toLp f) s⟫_ℝ = (f s) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hfs, sq]
  have hg_sq : ‖hg.toLp g‖ ^ 2 = ∫ s, (g s) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with s hgs
    change ⟪(hg.toLp g) s, (hg.toLp g) s⟫_ℝ = (g s) ^ 2
    rw [RCLike.inner_apply, conj_trivial, hgs, sq]
  rw [hinner] at hcs
  calc (∫ s, f s * g s ∂μ) ^ 2 = |∫ s, f s * g s ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by gcongr
    _ = ‖hf.toLp f‖ ^ 2 * ‖hg.toLp g‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ s, (f s) ^ 2 ∂μ) * ∫ s, (g s) ^ 2 ∂μ := by rw [hf_sq, hg_sq]

/-- Pointwise Cauchy-Schwarz bound on `|u(x)|^2` for `x ∈ (0, 1]`. -/
theorem rep_sq_le_rpow_integral {α : ℝ} (u : WeightedH1 α) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (u.rep x) ^ 2 ≤ (∫ s in Set.Ioo x 1, s ^ (-α)) * ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 := by
  rw [rep_eq_neg_integral u hx0 hx1, neg_sq, intervalIntegral.integral_of_le hx1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h1 := rpow_neg_half_memLp_of_pos α hx0 hx1
  have h2 : MemLp (u.wDeriv : ℝ → ℝ) 2 (volume.restrict (Set.Ioo x 1)) :=
    (Lp.memLp u.wDeriv).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx0.le) le_rfl)
  refine le_trans (sq_integral_mul_le_of_memLp_two h1 h2) (le_of_eq ?_)
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := lt_trans hx0 hs.1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
  congr 1; ring

private lemma integral_rpow_neg_eq_bound {α x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∫ s in Set.Ioo x 1, s ^ (-α) ≤
      if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx1]
  split_ifs with h1
  · subst h1
    have hEq : Set.EqOn (fun s : ℝ => s ^ (-(1 : ℝ))) (fun s => s⁻¹) (Set.uIcc x 1) := by
      intro s _; exact Real.rpow_neg_one s
    rw [intervalIntegral.integral_congr hEq, integral_inv_of_pos hx0 zero_lt_one,
      one_div, Real.log_inv]
  · have hne : (-α) ≠ -1 := by intro h; exact h1 (by linarith)
    have h0 : (0 : ℝ) ∉ Set.uIcc x 1 := by
      rw [Set.uIcc_of_le hx1]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), Real.one_rpow]
    have hne1 : 1 - α ≠ 0 := by intro h; exact h1 (by linarith)
    have hne2 : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsub : (1 - x ^ (-α + 1)) / (-α + 1) = (x ^ (1 - α) - 1) / (α - 1) := by
      rw [show -α + 1 = 1 - α by ring, div_eq_div_iff hne1 hne2]; ring
    rw [hsub]

private lemma integral_hardy_weight {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ x in unitIoo, (if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1)) =
      (2 - α)⁻¹ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h1
  · subst h1
    rw [intervalIntegral.integral_neg, integral_log]
    norm_num
  · have h1a : -1 < 1 - α := by linarith
    have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (1 - α)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' h1a
    have hint2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
      integral_rpow (Or.inl h1a), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    have hne1 : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hne2 : 2 - α ≠ 0 := by linarith
    have hne3 : 1 - α + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3]
    ring

private lemma integrable_hardy_weight {α : ℝ} (_hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun x : ℝ => if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1))
      unitIoo volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  split_ifs with h1
  · exact IntervalIntegrable.neg intervalIntegral.intervalIntegrable_log'
  · have h1a : -1 < 1 - α := by linarith
    exact ((intervalIntegral.intervalIntegrable_rpow' h1a).sub intervalIntegrable_const).div_const _

private lemma l2Unit_norm_sq_eq_integral (g : L2Unit) :
    ‖g‖ ^ 2 = ∫ s in unitIoo, (g s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change ⟪g s, g s⟫_ℝ = (g s) ^ 2
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- Hardy-Poincaré inequality on `H^1_\alpha` for all `α ∈ (0, 2)`:
`‖u‖_{L^2(0,1)}^2 ≤ (2 - α)⁻¹ ‖x^{\alpha/2} u_x‖_{L^2(0,1)}^2`. -/
theorem hardy_poincare {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : WeightedH1 α) :
    ‖u.val‖ ^ 2 ≤ (2 - α)⁻¹ * ‖u.wDeriv‖ ^ 2 := by
  have hval_sq : ‖u.val‖ ^ 2 = ∫ x in unitIoo, (u.rep x) ^ 2 := by
    rw [l2Unit_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [u.rep_ae_eq_val] with x hx
    rw [hx]
  have hw_sq : ‖u.wDeriv‖ ^ 2 = ∫ s in unitIoo, (u.wDeriv s) ^ 2 :=
    l2Unit_norm_sq_eq_integral u.wDeriv
  have hint_lhs : IntegrableOn (fun x => (u.rep x) ^ 2) unitIoo volume := by
    refine (Lp.memLp u.val).integrable_sq.congr ?_
    filter_upwards [u.rep_ae_eq_val] with x hx
    rw [hx]
  have hint_w : IntegrableOn (fun s => (u.wDeriv s) ^ 2) unitIoo volume :=
    (Lp.memLp u.wDeriv).integrable_sq
  have hint_rhs : IntegrableOn
      (fun x => (if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1)) * ‖u.wDeriv‖ ^ 2)
      unitIoo volume := (integrable_hardy_weight hα0 hα2).mul_const _
  rw [hval_sq]
  calc ∫ x in unitIoo, (u.rep x) ^ 2
      ≤ ∫ x in unitIoo,
          (if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1)) * ‖u.wDeriv‖ ^ 2 := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx => ?_
        have h1 := u.rep_sq_le_rpow_integral hx.1 hx.2.le
        have h2 := integral_rpow_neg_eq_bound hα0 hα2 hx.1 hx.2.le
        have h3 : ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 ≤ ‖u.wDeriv‖ ^ 2 := by
          rw [hw_sq]
          exact setIntegral_mono_set hint_w (ae_of_all _ fun s => sq_nonneg _)
            (Eventually.of_forall (Set.Ioo_subset_Ioo_left hx.1.le))
        have hpos1 : 0 ≤ ∫ s in Set.Ioo x 1, s ^ (-α) :=
          setIntegral_nonneg measurableSet_Ioo fun s hs =>
            Real.rpow_nonneg (lt_trans hx.1 hs.1).le _
        have hpos2 : 0 ≤ ∫ s in Set.Ioo x 1, (u.wDeriv s) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        exact le_trans h1 (mul_le_mul h2 h3 hpos2 (le_trans hpos1 h2))
    _ = (∫ x in unitIoo, if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1)) *
          ‖u.wDeriv‖ ^ 2 := integral_mul_const _ _
    _ = (2 - α)⁻¹ * ‖u.wDeriv‖ ^ 2 := by rw [integral_hardy_weight hα0 hα2]

theorem norm_sq_le_wDeriv_sq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (u : WeightedH1 α) :
    ‖u‖ ^ 2 ≤ (1 + (2 - α)⁻¹) * ‖u.wDeriv‖ ^ 2 := by
  rw [norm_sq_eq]
  linarith [u.hardy_poincare hα0 hα2]

theorem ext_wDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {u v : WeightedH1 α}
    (hw : u.wDeriv = v.wDeriv) : u = v := by
  have hsub : (u - v).wDeriv = 0 := by rw [wDeriv_sub, hw, sub_self]
  have hval : ‖(u - v).val‖ ^ 2 ≤ 0 := by
    calc ‖(u - v).val‖ ^ 2 ≤ (2 - α)⁻¹ * ‖(u - v).wDeriv‖ ^ 2 := (u - v).hardy_poincare hα0 hα2
      _ = 0 := by simp [hsub]
  have hv0 : (u - v).val = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (u - v).val]
  exact sub_eq_zero.mp (WeightedH1.ext hv0 hsub)

/-- Integral reconstruction operator `g ↦ (x ↦ -∫_x^1 s^{-\alpha/2} g(s) ds)` on `(0, 1)`. -/
private noncomputable def reconstructFun (α : ℝ) (g : L2Unit) (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0 else -(∫ s in x..1, s ^ (-(α / 2)) * g s)

private lemma reconstructFun_memLp {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (g : L2Unit) :
    MemLp (reconstructFun α g) 2 (volume.restrict unitIoo) := by
  have hcont : ContinuousOn (reconstructFun α g) unitIoo := by
    intro x hx
    have hcont_at : ContinuousAt (fun y => -(∫ s in y..1, s ^ (-(α / 2)) * g s)) x := by
      have ha : 0 < x / 2 := half_pos hx.1
      have ha1 : x / 2 ≤ 1 := by linarith [hx.2]
      have hint := rpow_neg_half_mul_intervalIntegrable_of_pos α ha ha1 g
      have h1 : ContinuousOn (fun y => ∫ s in (x / 2)..y, s ^ (-(α / 2)) * g s)
          (Set.uIcc (x / 2) 1) := by
        refine intervalIntegral.continuousOn_primitive_interval ?_
        rw [Set.uIcc_of_le ha1]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha1).1 hint
      have h2 : ContinuousAt (fun y => ∫ s in (x / 2)..y, s ^ (-(α / 2)) * g s) x :=
        h1.continuousAt (by rw [Set.uIcc_of_le ha1]; exact Icc_mem_nhds (by linarith [hx.1]) hx.2)
      have hEq : (fun y => -(∫ s in y..1, s ^ (-(α / 2)) * g s)) =ᶠ[𝓝 x]
          (fun y => (∫ s in (x / 2)..y, s ^ (-(α / 2)) * g s) -
            (∫ s in (x / 2)..1, s ^ (-(α / 2)) * g s)) := by
        filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : x / 2 < x) hx.2] with y hy
        have hy1 : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume (x / 2) y :=
          hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [Set.uIcc_of_le ha1]; exact ⟨hy.1.le, hy.2.le⟩))
        have hy2 : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume y 1 :=
          hint.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le ha1]; exact ⟨hy.1.le, hy.2.le⟩) right_mem_uIcc)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hy1 hy2
        linarith
      exact (h2.sub continuousAt_const).congr hEq.symm
    have hEq' : reconstructFun α g =ᶠ[𝓝 x] (fun y => -(∫ s in y..1, s ^ (-(α / 2)) * g s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp [reconstructFun, not_le.mpr hy.1, not_le.mpr hy.2]
    exact (hcont_at.congr hEq'.symm).continuousWithinAt
  have hmeas : AEStronglyMeasurable (reconstructFun α g) (volume.restrict unitIoo) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hbound : IntegrableOn
      (fun x => (if α = 1 then -Real.log x else (x ^ (1 - α) - 1) / (α - 1)) * ‖g‖ ^ 2)
      unitIoo volume := (integrable_hardy_weight hα0 hα2).mul_const _
  refine hbound.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  simp only [reconstructFun, not_le.mpr hx.1, not_le.mpr hx.2, or_self, ↓reduceIte, neg_sq]
  rw [intervalIntegral.integral_of_le hx.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h1 := rpow_neg_half_memLp_of_pos α hx.1 hx.2.le
  have h2 : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioo x 1)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx.1.le) le_rfl)
  have hsq : (∫ s in Set.Ioo x 1, s ^ (-(α / 2)) * g s) ^ 2 ≤
      (∫ s in Set.Ioo x 1, s ^ (-α)) * ∫ s in Set.Ioo x 1, (g s) ^ 2 := by
    refine le_trans (sq_integral_mul_le_of_memLp_two h1 h2) (le_of_eq ?_)
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := lt_trans hx.1 hs.1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1; ring
  have h3 : ∫ s in Set.Ioo x 1, (g s) ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [l2Unit_norm_sq_eq_integral g]
    exact setIntegral_mono_set (Lp.memLp g).integrable_sq (ae_of_all _ fun s => sq_nonneg _)
      (Eventually.of_forall (Set.Ioo_subset_Ioo_left hx.1.le))
  have h4 := integral_rpow_neg_eq_bound hα0 hα2 hx.1 hx.2.le
  have hpos1 : 0 ≤ ∫ s in Set.Ioo x 1, s ^ (-α) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs => Real.rpow_nonneg (lt_trans hx.1 hs.1).le _
  exact le_trans hsq (mul_le_mul h4 h3 (integral_nonneg fun _ => sq_nonneg _) (le_trans hpos1 h4))

private lemma reconstructFun_isWeightedH1Rep {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (g : L2Unit)
    (hwdc : α < 1 → ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * g s = 0) :
    IsWeightedH1Rep α (reconstructFun α g)
      ((reconstructFun_memLp hα0 hα2 g).toLp (reconstructFun α g)) g := by
  refine ⟨(MemLp.coeFn_toLp _).symm, by simp [reconstructFun], ?_, ?_, ?_⟩
  · intro a ha
    have hint := rpow_neg_half_mul_intervalIntegrable_of_pos α ha.1 ha.2.le g
    have hac : AbsolutelyContinuousOnInterval
        (fun x => -(∫ s in (1 : ℝ)..x, -(s ^ (-(α / 2)) * g s))) a 1 := by
      have h1 := (hint.neg).absolutelyContinuousOnInterval_intervalIntegral
        (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨ha.2.le, le_rfl⟩)
      exact h1.neg
    refine hac.congr ?_
    rw [Set.uIcc_of_le ha.2.le]
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha.1 hx.1
    by_cases hx1 : x = 1
    · subst hx1; simp [reconstructFun]
    · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      simp only [reconstructFun, not_le.mpr hx0, not_le.mpr hlt, or_self, ↓reduceIte]
      rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_symm]
  · intro hα1
    have hint := rpow_neg_half_mul_intervalIntegrable_zero hα1 g
    have hac : AbsolutelyContinuousOnInterval
        (fun x => ∫ s in (0 : ℝ)..x, s ^ (-(α / 2)) * g s) 0 1 :=
      hint.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    refine ⟨hac.congr ?_, by simp [reconstructFun]⟩
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [reconstructFun]
    · by_cases hx1 : x = 1
      · subst hx1; simp [reconstructFun, hwdc hα1]
      · have h0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have h1 : x < 1 := lt_of_le_of_ne hx.2 hx1
        simp only [reconstructFun, not_le.mpr h0, not_le.mpr h1, or_self, ↓reduceIte]
        have h0x : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume 0 x :=
          hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [Set.uIcc_of_le zero_le_one]; exact hx))
        have hx1' : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume x 1 :=
          hint.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le zero_le_one]; exact hx) right_mem_uIcc)
        have hadd := intervalIntegral.integral_add_adjacent_intervals h0x hx1'
        linarith [hwdc hα1]
  · refine ae_unitIoo_of_forall_pos fun a ha => ?_
    have hint := rpow_neg_half_mul_intervalIntegrable_of_pos α ha.1 ha.2.le g
    have hftc : ∀ᵐ x ∂volume.restrict (Set.Ioo a 1),
        HasDerivAt (fun y => ∫ s in a..y, s ^ (-(α / 2)) * g s) (x ^ (-(α / 2)) * g x) x := by
      have hderiv := ae_restrict_of_ae (μ := volume) (s := Set.Ioo a 1) hint.ae_hasDerivAt_integral
      filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      exact hx (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩) a
        (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨le_rfl, ha.2.le⟩)
    filter_upwards [hftc, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hEq : reconstructFun α g =ᶠ[𝓝 x]
        (fun y => (∫ s in a..y, s ^ (-(α / 2)) * g s) -
          (∫ s in a..1, s ^ (-(α / 2)) * g s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      have hy0 : 0 < y := lt_trans ha.1 hy.1
      simp only [reconstructFun, not_le.mpr hy0, not_le.mpr hy.2, or_self, ↓reduceIte]
      have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume a y :=
        hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
          (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨hy.1.le, hy.2.le⟩))
      have h2 : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * g s) volume y 1 :=
        hint.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le ha.2.le]; exact ⟨hy.1.le, hy.2.le⟩) right_mem_uIcc)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hd : HasDerivAt (reconstructFun α g) (x ^ (-(α / 2)) * g x) x :=
      (hx.sub_const _).congr_of_eventuallyEq hEq
    rw [hd.deriv, ← mul_assoc, ← Real.rpow_add (lt_trans ha.1 hxIoo.1),
      add_neg_cancel, Real.rpow_zero, one_mul]

/-- Construct an element of `H^1_\alpha` from its weighted derivative `g = x^{\alpha/2} u_x`
(subject to `∫_0^1 s^{-\alpha/2} g(s) ds = 0` when `α < 1`). -/
noncomputable def ofWDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (g : L2Unit)
    (hwdc : α < 1 → ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * g s = 0) : WeightedH1 α :=
  ⟨WithLp.toLp 2 ((reconstructFun_memLp hα0 hα2 g).toLp (reconstructFun α g), g),
    ⟨reconstructFun α g, reconstructFun_isWeightedH1Rep hα0 hα2 g hwdc⟩⟩

@[simp]
theorem wDeriv_ofWDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (g : L2Unit)
    (hwdc : α < 1 → ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * g s = 0) :
    (ofWDeriv hα0 hα2 g hwdc).wDeriv = g := by rfl

/-- Completeness of `H^1_\alpha` for `α ∈ (0, 2)`. -/
theorem completeSpace {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    CompleteSpace (WeightedH1 α) := by
  suffices hclosed : IsClosed (weightedH1Submodule α : Set (WithLp 2 (L2Unit × L2Unit))) from
    hclosed.completeSpace_coe
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  have hlim_val : Tendsto (fun n => WithLp.fst (p n)) atTop (𝓝 (WithLp.fst q)) :=
    (WithLp.fstL 2 ℝ L2Unit L2Unit).continuous.continuousAt.tendsto.comp hlim
  have hlim_w : Tendsto (fun n => WithLp.snd (p n)) atTop (𝓝 (WithLp.snd q)) :=
    (WithLp.sndL 2 ℝ L2Unit L2Unit).continuous.continuousAt.tendsto.comp hlim
  have hwdc_q : α < 1 → ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * WithLp.snd q s = 0 := by
    intro hα1
    let wLp : L2Unit := (rpow_neg_half_memLp_unit hα1).toLp (fun s => s ^ (-(α / 2)))
    have hinner : ∀ g : L2Unit, ∫ s in (0 : ℝ)..1, s ^ (-(α / 2)) * g s = ⟪wLp, g⟫_ℝ := by
      intro g
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (rpow_neg_half_memLp_unit hα1)] with s hs
      change s ^ (-(α / 2)) * g s = ⟪wLp s, g s⟫_ℝ
      rw [RCLike.inner_apply, conj_trivial, hs, mul_comm]
    rw [hinner]
    have hcont : Tendsto (fun n => ⟪wLp, WithLp.snd (p n)⟫_ℝ) atTop (𝓝 ⟪wLp, WithLp.snd q⟫_ℝ) :=
      (innerSL ℝ wLp).continuous.continuousAt.tendsto.comp hlim_w
    have hzero : ∀ n, ⟪wLp, WithLp.snd (p n)⟫_ℝ = 0 := fun n => by
      rw [← hinner]; exact wdc_orthog_condition hα1 ⟨p n, hp n⟩
    simp_rw [hzero] at hcont
    exact tendsto_nhds_unique hcont tendsto_const_nhds
  let uq : WeightedH1 α := ofWDeriv hα0 hα2 (WithLp.snd q) hwdc_q
  have hval_tendsto : Tendsto (fun n => WithLp.fst (p n)) atTop (𝓝 uq.val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos_sq : 0 < Real.sqrt (2 - α)⁻¹ := Real.sqrt_pos.mpr (by positivity)
    have hε' : 0 < ε / Real.sqrt (2 - α)⁻¹ := div_pos hε hpos_sq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim_w (ε / Real.sqrt (2 - α)⁻¹) hε'
    refine ⟨N, fun n hn => ?_⟩
    let d : WeightedH1 α := ⟨p n, hp n⟩ - uq
    have hhp := d.hardy_poincare hα0 hα2
    have hdw_eq : d.wDeriv = WithLp.snd (p n) - WithLp.snd q := rfl
    have hdv_eq : d.val = WithLp.fst (p n) - uq.val := rfl
    have hdist_w : ‖d.wDeriv‖ < ε / Real.sqrt (2 - α)⁻¹ := by
      rw [hdw_eq, ← dist_eq_norm]; exact hN n hn
    have hdist_val : ‖d.val‖ ≤ Real.sqrt (2 - α)⁻¹ * ‖d.wDeriv‖ := by
      have h1 : ‖d.val‖ ^ 2 ≤ (Real.sqrt (2 - α)⁻¹ * ‖d.wDeriv‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hhp
      exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hlt : Real.sqrt (2 - α)⁻¹ * ‖d.wDeriv‖ < ε := by
      calc Real.sqrt (2 - α)⁻¹ * ‖d.wDeriv‖
          < Real.sqrt (2 - α)⁻¹ * (ε / Real.sqrt (2 - α)⁻¹) :=
            mul_lt_mul_of_pos_left hdist_w hpos_sq
        _ = ε := mul_div_cancel₀ ε hpos_sq.ne'
    rw [dist_eq_norm, ← hdv_eq]
    exact lt_of_le_of_lt hdist_val hlt
  have hval_eq : WithLp.fst q = uq.val := tendsto_nhds_unique hlim_val hval_tendsto
  have hq_eq : q = (uq : WithLp 2 (L2Unit × L2Unit)) :=
    (WithLp.ofLp_injective 2) (Prod.ext hval_eq rfl)
  rw [hq_eq]
  exact uq.2

private lemma ofContDiff_memLp_val {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    MemLp f 2 (volume.restrict unitIoo) :=
  memLp_Ioo_of_continuousOn_Icc hf.continuousOn

private lemma ofContDiff_memLp_wDeriv {α : ℝ} (hα0 : 0 < α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    MemLp (fun x => x ^ (α / 2) * deriv f x) 2 (volume.restrict unitIoo) := by
  have hder_cont : ContinuousOn (fun x => x ^ (α / 2) * derivWithin f (Set.Icc 0 1) x)
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    intro x _
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).continuousAt.continuousWithinAt
  refine (memLp_Ioo_of_continuousOn_Icc hder_cont).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  congr 1
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- Construct an element of `H^1_\alpha` from a `C^1` function on `[0, 1]` vanishing at `0, 1`. -/
noncomputable def ofContDiff {α : ℝ} (hα0 : 0 < α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0) : WeightedH1 α :=
  ⟨WithLp.toLp 2 ((ofContDiff_memLp_val hf).toLp f,
      (ofContDiff_memLp_wDeriv hα0 hf).toLp (fun x => x ^ (α / 2) * deriv f x)),
    ⟨f, (MemLp.coeFn_toLp (ofContDiff_memLp_val hf)).symm, hf1,
      fun a ha => (hf.mono (by
        rw [Set.uIcc_of_le ha.2.le]
        exact Set.Icc_subset_Icc_left ha.1.le)).absolutelyContinuousOnInterval,
      fun _ => ⟨(by rwa [← Set.uIcc_of_le zero_le_one] at hf :
        ContDiffOn ℝ 1 f (Set.uIcc 0 1)).absolutelyContinuousOnInterval, hf0⟩,
      (MemLp.coeFn_toLp (ofContDiff_memLp_wDeriv hα0 hf)).symm⟩⟩

theorem val_ofContDiff_ae {α : ℝ} (hα0 : 0 < α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    ((ofContDiff hα0 hf hf0 hf1).val : ℝ → ℝ) =ᵐ[volume.restrict unitIoo] f :=
  MemLp.coeFn_toLp (ofContDiff_memLp_val hf)

theorem rep_ofContDiff {α : ℝ} (hα0 : 0 < α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (ofContDiff hα0 hf hf0 hf1).rep x = f x := by
  have hrep : IsWeightedH1Rep α f (ofContDiff hα0 hf hf0 hf1).val
      (ofContDiff hα0 hf hf0 hf1).wDeriv := by
    refine ⟨(val_ofContDiff_ae hα0 hf hf0 hf1).symm, hf1, ?_, ?_, ?_⟩
    · intro a ha
      have hsub : Set.uIcc a 1 ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le ha.2.le]; exact Set.Icc_subset_Icc_left ha.1.le
      exact (hf.mono hsub).absolutelyContinuousOnInterval
    · intro _
      rw [← Set.uIcc_of_le zero_le_one] at hf
      exact ⟨hf.absolutelyContinuousOnInterval, hf0⟩
    · exact (MemLp.coeFn_toLp (ofContDiff_memLp_wDeriv hα0 hf)).symm
  exact (eq_rep_of_isWeightedH1Rep hrep hx0 hx1).symm

/-- Non-vacuity: `H^1_\alpha` is nontrivial for every `α > 0`, witnessed by `x ↦ x * (1 - x)`. -/
theorem nontrivial {α : ℝ} (hα0 : 0 < α) : Nontrivial (WeightedH1 α) := by
  have hf : ContDiffOn ℝ 1 (fun x : ℝ => x * (1 - x)) (Set.Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  let u : WeightedH1 α := ofContDiff hα0 hf (by norm_num) (by norm_num)
  refine ⟨⟨u, 0, fun h => ?_⟩⟩
  have hval := congr_arg (fun w : WeightedH1 α => w.rep (1 / 2)) h
  have hu : u.rep (1 / 2) = 1 / 4 := by
    rw [rep_ofContDiff hα0 hf (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h0 : (0 : WeightedH1 α).rep (1 / 2) = 0 := by
    have hw0 : ((0 : WeightedH1 α).wDeriv : ℝ → ℝ) =ᵐ[volume.restrict unitIoo] 0 :=
      Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)
    rw [rep_eq_neg_integral _ (by norm_num) (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo (1 / 2 : ℝ) 1),
        s ^ (-(α / 2)) * (0 : WeightedH1 α).wDeriv s = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hw0] with s hs
      have hs0 : (0 : WeightedH1 α).wDeriv s = 0 := hs
      rw [hs0, mul_zero]
    rw [integral_congr_ae hae, integral_zero, neg_zero]
  linarith

end WeightedH1

end Papers.arxiv_2209_02108
