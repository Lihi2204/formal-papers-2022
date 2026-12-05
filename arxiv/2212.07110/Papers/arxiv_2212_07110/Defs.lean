module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimComplex.AntiderivPoincare
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.MeanInequalities

/-!
# Functional Setting for the Locally Damped Euler-Bernoulli Beam (`arXiv:2212.07110v1`, §1–§2)

Under standard Lean axioms, this module formalizes the spatial damping profile, the left- and
right-clamped complex Sobolev spaces `H²_l(0, ℓ₀)` and `H²_r(ℓ₀, ℓ)` equipped with their
second-derivative Hilbert norms, the coupled transmission state Hilbert space `ℋ`, and the
weighted Young inequality from `arXiv:2212.07110v1` (§1, §2.2, §2.4).

## Main declarations

* `Papers.arxiv_2212_07110.dampingCoeff`: localized structural damping profile `𝟙_{(ℓ₀, ℓ)}`.
* `Papers.arxiv_2212_07110.H2Left`, `Papers.arxiv_2212_07110.h2LeftD2Equiv`: left-clamped
  Hilbert space `H²_l(0, ℓ₀)` with norm `‖v_xx‖_{L²(0, ℓ₀)}` and isometric `D²` equivalence.
* `Papers.arxiv_2212_07110.H2Right`, `Papers.arxiv_2212_07110.h2RightD2Equiv`: right-clamped
  Hilbert space `H²_r(ℓ₀, ℓ)` with norm `‖w_xx‖_{L²(ℓ₀, ℓ)}` and isometric `D²` equivalence.
* `Papers.arxiv_2212_07110.BeamState`: transmission state Hilbert space `ℋ` with exact squared
  norm `‖v_xx‖² + ‖V‖² + ‖w_xx‖² + ‖W‖²`.
* `Papers.arxiv_2212_07110.young_rpow_sq`: Young's inequality `X^{2/p} Y^{2/q} ≤ X² + Y²`.

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`):
  * §1 (`\eqref{E1}` damping coefficient `a(x)`): `dampingCoeff`.
  * §2.2 (`H^2_l(0, \ell_0)`, `H^2_r(\ell_0, \ell)`, `\mathcal{H}`): `H2Left`, `H2Right`,
    `BeamState`, `norm_sq_beamState`, `inner_beamState`.
  * §2.4 (`\eqref{young}`): `young_rpow_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Localized Damping Coefficient and Endpoint Trace Helpers -/

/-- Localized structural damping profile `a(x) = 𝟙_{(ℓ₀, ℓ)}(x)`, vanishing on `(0, ℓ₀)` and
equal to `1` on `(ℓ₀, ℓ)`. -/
def dampingCoeff (ℓ₀ ℓ x : ℝ) : ℝ := (Set.Ioo ℓ₀ ℓ).indicator 1 x

theorem dampingCoeff_def (ℓ₀ ℓ x : ℝ) :
    dampingCoeff ℓ₀ ℓ x = (Set.Ioo ℓ₀ ℓ).indicator 1 x := by rfl

@[simp, grind =]
theorem dampingCoeff_of_mem_left {ℓ₀ ℓ x : ℝ} (hx : x ∈ Set.Ioo 0 ℓ₀) :
    dampingCoeff ℓ₀ ℓ x = 0 := by
  rw [dampingCoeff_def]
  exact Set.indicator_of_notMem (fun (h : x ∈ Set.Ioo ℓ₀ ℓ) ↦ lt_irrefl x (hx.2.trans h.1)) 1

@[simp, grind =]
theorem dampingCoeff_of_mem_right {ℓ₀ ℓ x : ℝ} (hx : x ∈ Set.Ioo ℓ₀ ℓ) :
    dampingCoeff ℓ₀ ℓ x = 1 := by
  rw [dampingCoeff_def]; exact Set.indicator_of_mem hx 1

/-- Left endpoint `a` packaged as an element of `Set.Icc a b` for `a < b`. -/
@[expose] def leftEndpt {a b : ℝ} (hab : a < b) : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩

@[simp, grind =] theorem coe_leftEndpt {a b : ℝ} (hab : a < b) : (leftEndpt hab : ℝ) = a := rfl

/-- Right endpoint `b` packaged as an element of `Set.Icc a b` for `a < b`. -/
@[expose] def rightEndpt {a b : ℝ} (hab : a < b) : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩

@[simp, grind =] theorem coe_rightEndpt {a b : ℝ} (hab : a < b) : (rightEndpt hab : ℝ) = b := rfl

/-- Compatibility of `hkIterEvalL` with `hkLowerOrderLeL` for `j < m ≤ k`. -/
@[simp, grind =]
theorem hkIterEvalL_hkLowerOrderLeL {a b : ℝ} (hab : a < b) {j m k : ℕ}
    (hjm : j < m) (hmk : m ≤ k) (x : Set.Icc a b) (f : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab hjm x (hkLowerOrderLeL (intervalOpens a b) m k hmk f) =
      hkIterEvalL hab (lt_of_lt_of_le hjm hmk) x f := by
  have hae₁ := hkIterDerivL_ae_eq_hkIterRepL hab hjm
    (hkLowerOrderLeL (intervalOpens a b) m k hmk f)
  have hae₂ := hkIterDerivL_ae_eq_hkIterRepL hab (lt_of_lt_of_le hjm hmk) f
  rw [hkIterDerivL_hkLowerOrderLeL] at hae₁
  have hae := hae₁.symm.trans hae₂
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have hcont₁ : ContinuousOn
      (fun t ↦ hkIterRepL hab hjm
        (hkLowerOrderLeL (intervalOpens a b) m k hmk f) (Set.projIcc a b hab.le t))
      (Set.Icc a b) :=
    ((hkIterRepL hab hjm _).continuous.comp continuous_projIcc).continuousOn
  have hcont₂ : ContinuousOn
      (fun t ↦ hkIterRepL hab (lt_of_lt_of_le hjm hmk) f (Set.projIcc a b hab.le t))
      (Set.Icc a b) :=
    ((hkIterRepL hab _ f).continuous.comp continuous_projIcc).continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hcont₁ hcont₂ x.2
  simpa only [hkIterEvalL_def, Set.projIcc_of_mem hab.le x.2] using heq

/-! ### 2. Left-Clamped Sobolev Space `H²_l(0, ℓ₀)` -/

/-- Left-clamped complex Sobolev space `H²_l(0, ℓ₀) = {v ∈ H²(0, ℓ₀) : v(0) = v_x(0) = 0}`,
equipped with the exact Hilbert norm `‖v_xx‖_{L²(0, ℓ₀)}`. -/
@[ext]
structure H2Left (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) where
  /-- Underlying `H²((0, ℓ₀); ℂ)` element. -/
  val : HkOpen1D (intervalOpens 0 ℓ₀) 2
  /-- Clamped deflection condition `v(0) = 0`. -/
  eval_zero : hkIterEvalL hℓ₀ (by omega : 0 < 2) (leftEndpt hℓ₀) val = 0
  /-- Clamped slope condition `v_x(0) = 0`. -/
  deriv_eval_zero : hkIterEvalL hℓ₀ (by omega : 1 < 2) (leftEndpt hℓ₀) val = 0

section H2LeftSpace

variable {ℓ₀ : ℝ} {hℓ₀ : 0 < ℓ₀}

instance instZeroH2Left : Zero (H2Left ℓ₀ hℓ₀) := ⟨0, map_zero _, map_zero _⟩
instance instAddH2Left : Add (H2Left ℓ₀ hℓ₀) :=
  ⟨fun u v ↦ ⟨u.val + v.val, by simp [u.eval_zero, v.eval_zero],
    by simp [u.deriv_eval_zero, v.deriv_eval_zero]⟩⟩
instance instNegH2Left : Neg (H2Left ℓ₀ hℓ₀) :=
  ⟨fun u ↦ ⟨-u.val, by simp [u.eval_zero], by simp [u.deriv_eval_zero]⟩⟩
instance instSubH2Left : Sub (H2Left ℓ₀ hℓ₀) :=
  ⟨fun u v ↦ ⟨u.val - v.val, by simp [u.eval_zero, v.eval_zero],
    by simp [u.deriv_eval_zero, v.deriv_eval_zero]⟩⟩
instance instSMulNatH2Left : SMul ℕ (H2Left ℓ₀ hℓ₀) :=
  ⟨fun n u ↦ ⟨n • u.val,
    by rw [← Nat.cast_smul_eq_nsmul ℂ, map_smul, u.eval_zero, smul_zero],
    by rw [← Nat.cast_smul_eq_nsmul ℂ, map_smul, u.deriv_eval_zero, smul_zero]⟩⟩
instance instSMulIntH2Left : SMul ℤ (H2Left ℓ₀ hℓ₀) :=
  ⟨fun n u ↦ ⟨n • u.val,
    by rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, u.eval_zero, smul_zero],
    by rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, u.deriv_eval_zero, smul_zero]⟩⟩
instance instSMulComplexH2Left : SMul ℂ (H2Left ℓ₀ hℓ₀) :=
  ⟨fun c u ↦ ⟨c • u.val, by simp [u.eval_zero], by simp [u.deriv_eval_zero]⟩⟩

@[simp, grind =] theorem H2Left.zero_val : (0 : H2Left ℓ₀ hℓ₀).val = 0 := by rfl
@[simp, grind =]
theorem H2Left.add_val (u v : H2Left ℓ₀ hℓ₀) : (u + v).val = u.val + v.val := by rfl
@[simp, grind =] theorem H2Left.neg_val (u : H2Left ℓ₀ hℓ₀) : (-u).val = -u.val := by rfl
@[simp, grind =]
theorem H2Left.sub_val (u v : H2Left ℓ₀ hℓ₀) : (u - v).val = u.val - v.val := by rfl
@[simp, grind =]
theorem H2Left.smul_val (c : ℂ) (u : H2Left ℓ₀ hℓ₀) : (c • u).val = c • u.val := by rfl

instance instAddCommGroupH2Left : AddCommGroup (H2Left ℓ₀ hℓ₀) :=
  Function.Injective.addCommGroup H2Left.val (fun _ _ ↦ H2Left.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexH2Left : Module ℂ (H2Left ℓ₀ hℓ₀) :=
  Function.Injective.module ℂ ⟨⟨H2Left.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ H2Left.ext) (fun _ _ ↦ rfl)

private lemma h2Left_eq_of_d2_eq {u v : H2Left ℓ₀ hℓ₀}
    (h : hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl u.val =
      hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val) : u = v := by
  have hpoinc := norm_hkOpen1D_two_le_of_clamped_left hℓ₀ (u - v).val
    (u - v).eval_zero (u - v).deriv_eval_zero
  rw [H2Left.sub_val, map_sub, h, sub_self, norm_zero, mul_zero] at hpoinc
  exact sub_eq_zero.mp (H2Left.ext (norm_le_zero_iff.mp hpoinc))

instance instNormedAddCommGroupH2Left : NormedAddCommGroup (H2Left ℓ₀ hℓ₀) :=
  NormedAddCommGroup.induced _ _
    ({ toFun v := hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val
       map_zero' := map_zero _
       map_add' u v := map_add _ u.val v.val } :
      H2Left ℓ₀ hℓ₀ →+ Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)))
    (fun _ _ h ↦ by exact h2Left_eq_of_d2_eq h)

instance instInnerH2Left : Inner ℂ (H2Left ℓ₀ hℓ₀) where
  inner u v :=
    ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl u.val,
      hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val⟫_ℂ

theorem H2Left.norm_def (v : H2Left ℓ₀ hℓ₀) :
    ‖v‖ = ‖hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val‖ := by rfl

theorem H2Left.inner_def (u v : H2Left ℓ₀ hℓ₀) :
    ⟪u, v⟫_ℂ =
      ⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl u.val,
        hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val⟫_ℂ := by rfl

instance instInnerProductSpaceH2Left : InnerProductSpace ℂ (H2Left ℓ₀ hℓ₀) where
  norm_smul_le c v := by rw [H2Left.norm_def, H2Left.norm_def, H2Left.smul_val, map_smul, norm_smul]
  norm_sq_eq_re_inner v := by rw [H2Left.norm_def, H2Left.inner_def]; exact norm_sq_eq_re_inner _
  conj_inner_symm u v := by rw [H2Left.inner_def, H2Left.inner_def]; exact inner_conj_symm _ _
  add_left u v w := by
    rw [H2Left.inner_def, H2Left.inner_def, H2Left.inner_def, H2Left.add_val, map_add,
      inner_add_left]
  smul_left u v c := by
    rw [H2Left.inner_def, H2Left.inner_def, H2Left.smul_val, map_smul, inner_smul_left]

/-- Linear isometric equivalence `v ↦ v_xx` between `H²_l(0, ℓ₀)` and `L²(0, ℓ₀)`. -/
def h2LeftD2Equiv (hℓ₀ : 0 < ℓ₀) :
    H2Left ℓ₀ hℓ₀ ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) where
  toFun v := hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val
  map_add' u v := map_add _ u.val v.val
  map_smul' c v := map_smul _ c v.val
  invFun g :=
    ⟨leftAntiderivHkL hℓ₀ 1
        (leftAntiderivHkL hℓ₀ 0 ((hkZeroEquivLp (intervalOpens 0 ℓ₀)).symm g)),
      hkIterEvalL_zero_leftAntiderivHkL_left hℓ₀ 1 _,
      by rw [hkIterEvalL_succ_apply, hkDerivL_leftAntiderivHkL];
         exact hkIterEvalL_zero_leftAntiderivHkL_left hℓ₀ 0 _⟩
  left_inv v := by
    refine h2Left_eq_of_d2_eq ?_
    change hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl
      (leftAntiderivHkL hℓ₀ 1 (leftAntiderivHkL hℓ₀ 0 ((hkZeroEquivLp _).symm _))) = _
    rw [hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_succ_apply,
      hkDerivL_leftAntiderivHkL, hkIterDerivL_zero, hkValueL_zero_symm_hkZeroEquivLp]
  right_inv g := by
    change hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl
      (leftAntiderivHkL hℓ₀ 1 (leftAntiderivHkL hℓ₀ 0 ((hkZeroEquivLp _).symm g))) = g
    rw [hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_succ_apply,
      hkDerivL_leftAntiderivHkL, hkIterDerivL_zero, hkValueL_zero_symm_hkZeroEquivLp]
  norm_map' v := (H2Left.norm_def v).symm

@[grind =]
theorem h2LeftD2Equiv_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftD2Equiv hℓ₀ v = hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val := by rfl

@[grind =]
theorem h2LeftD2Equiv_symm_val (hℓ₀ : 0 < ℓ₀)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    ((h2LeftD2Equiv hℓ₀).symm g).val =
      leftAntiderivHkL hℓ₀ 1
        (leftAntiderivHkL hℓ₀ 0 ((hkZeroEquivLp (intervalOpens 0 ℓ₀)).symm g)) := by rfl

instance instCompleteSpaceH2Left : CompleteSpace (H2Left ℓ₀ hℓ₀) :=
  (h2LeftD2Equiv hℓ₀).toIsometryEquiv.completeSpace

/-- Clamped Poincaré bound `‖v.val‖_{H²(0, ℓ₀)} ≤ C * ‖v‖_{H²_l(0, ℓ₀)}`. -/
theorem norm_val_h2Left_le (v : H2Left ℓ₀ hℓ₀) :
    ‖v.val‖ ≤ hkClampedPoincareConst 0 ℓ₀ * ‖v‖ := by
  rw [H2Left.norm_def]
  exact norm_hkOpen1D_two_le_of_clamped_left hℓ₀ v.val v.eval_zero v.deriv_eval_zero

/-- Continuous linear inclusion `H²_l(0, ℓ₀) →L[ℂ] H²(0, ℓ₀)`. -/
def h2LeftValL (hℓ₀ : 0 < ℓ₀) : H2Left ℓ₀ hℓ₀ →L[ℂ] HkOpen1D (intervalOpens 0 ℓ₀) 2 :=
  LinearMap.mkContinuous
    { toFun := H2Left.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (hkClampedPoincareConst 0 ℓ₀) norm_val_h2Left_le

@[simp, grind =]
theorem h2LeftValL_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) : h2LeftValL hℓ₀ v = v.val := by rfl

/-- Continuous linear `L²(0, ℓ₀)` value map `v ↦ v` on `H²_l(0, ℓ₀)`. -/
def h2LeftLpL (hℓ₀ : 0 < ℓ₀) :
    H2Left ℓ₀ hℓ₀ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  (hkValueL (intervalOpens 0 ℓ₀) 2).comp (h2LeftValL hℓ₀)
@[grind =] theorem h2LeftLpL_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftLpL hℓ₀ v = hkValueL (intervalOpens 0 ℓ₀) 2 v.val := by rfl

/-- Continuous linear first-derivative map `v ↦ v_x` from `H²_l(0, ℓ₀)` to `L²(0, ℓ₀)`. -/
def h2LeftD1L (hℓ₀ : 0 < ℓ₀) :
    H2Left ℓ₀ hℓ₀ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  (hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega)).comp (h2LeftValL hℓ₀)
@[grind =] theorem h2LeftD1L_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftD1L hℓ₀ v = hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega) v.val := by rfl

/-- Continuous linear second-derivative map `v ↦ v_xx` from `H²_l(0, ℓ₀)` to `L²(0, ℓ₀)`. -/
def h2LeftD2L (hℓ₀ : 0 < ℓ₀) :
    H2Left ℓ₀ hℓ₀ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  (h2LeftD2Equiv hℓ₀).toLinearIsometry.toContinuousLinearMap
@[grind =] theorem h2LeftD2L_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftD2L hℓ₀ v = hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl v.val := by rfl

/-- Continuous right-endpoint deflection trace `v ↦ v(ℓ₀)` on `H²_l(0, ℓ₀)`. -/
def h2LeftEvalRightL (hℓ₀ : 0 < ℓ₀) : H2Left ℓ₀ hℓ₀ →L[ℂ] ℂ :=
  (hkIterEvalL hℓ₀ (by omega : 0 < 2) (rightEndpt hℓ₀)).comp (h2LeftValL hℓ₀)
@[simp, grind =] theorem h2LeftEvalRightL_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftEvalRightL hℓ₀ v = hkIterEvalL hℓ₀ (by omega : 0 < 2) (rightEndpt hℓ₀) v.val := by rfl

/-- Continuous right-endpoint slope trace `v ↦ v_x(ℓ₀)` on `H²_l(0, ℓ₀)`. -/
def h2LeftDerivEvalRightL (hℓ₀ : 0 < ℓ₀) : H2Left ℓ₀ hℓ₀ →L[ℂ] ℂ :=
  (hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀)).comp (h2LeftValL hℓ₀)
@[simp, grind =] theorem h2LeftDerivEvalRightL_apply (hℓ₀ : 0 < ℓ₀) (v : H2Left ℓ₀ hℓ₀) :
    h2LeftDerivEvalRightL hℓ₀ v =
      hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀) v.val := by rfl
end H2LeftSpace

/-! ### 3. Right-Clamped Sobolev Space `H²_r(ℓ₀, ℓ)` -/

/-- Right-clamped complex Sobolev space `H²_r(ℓ₀, ℓ) = {w ∈ H²(ℓ₀, ℓ) : w(ℓ) = w_x(ℓ) = 0}`,
equipped with the exact Hilbert norm `‖w_xx‖_{L²(ℓ₀, ℓ)}`. -/
@[ext]
structure H2Right (ℓ₀ ℓ : ℝ) (hℓ : ℓ₀ < ℓ) where
  /-- Underlying `H²((ℓ₀, ℓ); ℂ)` element. -/
  val : HkOpen1D (intervalOpens ℓ₀ ℓ) 2
  /-- Clamped deflection condition `w(ℓ) = 0`. -/
  eval_right : hkIterEvalL hℓ (by omega : 0 < 2) (rightEndpt hℓ) val = 0
  /-- Clamped slope condition `w_x(ℓ) = 0`. -/
  deriv_eval_right : hkIterEvalL hℓ (by omega : 1 < 2) (rightEndpt hℓ) val = 0

section H2RightSpace

variable {ℓ₀ ℓ : ℝ} {hℓ : ℓ₀ < ℓ}

instance instZeroH2Right : Zero (H2Right ℓ₀ ℓ hℓ) := ⟨0, map_zero _, map_zero _⟩
instance instAddH2Right : Add (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun u v ↦ ⟨u.val + v.val, by simp [u.eval_right, v.eval_right],
    by simp [u.deriv_eval_right, v.deriv_eval_right]⟩⟩
instance instNegH2Right : Neg (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun u ↦ ⟨-u.val, by simp [u.eval_right], by simp [u.deriv_eval_right]⟩⟩
instance instSubH2Right : Sub (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun u v ↦ ⟨u.val - v.val, by simp [u.eval_right, v.eval_right],
    by simp [u.deriv_eval_right, v.deriv_eval_right]⟩⟩
instance instSMulNatH2Right : SMul ℕ (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun n u ↦ ⟨n • u.val,
    by rw [← Nat.cast_smul_eq_nsmul ℂ, map_smul, u.eval_right, smul_zero],
    by rw [← Nat.cast_smul_eq_nsmul ℂ, map_smul, u.deriv_eval_right, smul_zero]⟩⟩
instance instSMulIntH2Right : SMul ℤ (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun n u ↦ ⟨n • u.val,
    by rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, u.eval_right, smul_zero],
    by rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, u.deriv_eval_right, smul_zero]⟩⟩
instance instSMulComplexH2Right : SMul ℂ (H2Right ℓ₀ ℓ hℓ) :=
  ⟨fun c u ↦ ⟨c • u.val, by simp [u.eval_right], by simp [u.deriv_eval_right]⟩⟩

@[simp, grind =] theorem H2Right.zero_val : (0 : H2Right ℓ₀ ℓ hℓ).val = 0 := by rfl
@[simp, grind =]
theorem H2Right.add_val (u v : H2Right ℓ₀ ℓ hℓ) : (u + v).val = u.val + v.val := by rfl
@[simp, grind =] theorem H2Right.neg_val (u : H2Right ℓ₀ ℓ hℓ) : (-u).val = -u.val := by rfl
@[simp, grind =]
theorem H2Right.sub_val (u v : H2Right ℓ₀ ℓ hℓ) : (u - v).val = u.val - v.val := by rfl
@[simp, grind =]
theorem H2Right.smul_val (c : ℂ) (u : H2Right ℓ₀ ℓ hℓ) : (c • u).val = c • u.val := by rfl

instance instAddCommGroupH2Right : AddCommGroup (H2Right ℓ₀ ℓ hℓ) :=
  Function.Injective.addCommGroup H2Right.val (fun _ _ ↦ H2Right.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexH2Right : Module ℂ (H2Right ℓ₀ ℓ hℓ) :=
  Function.Injective.module ℂ ⟨⟨H2Right.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ H2Right.ext) (fun _ _ ↦ rfl)

private lemma h2Right_eq_of_d2_eq {u v : H2Right ℓ₀ ℓ hℓ}
    (h : hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl u.val =
      hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl v.val) : u = v := by
  have hpoinc := norm_hkOpen1D_two_le_of_clamped_right hℓ (u - v).val
    (u - v).eval_right (u - v).deriv_eval_right
  rw [H2Right.sub_val, map_sub, h, sub_self, norm_zero, mul_zero] at hpoinc
  exact sub_eq_zero.mp (H2Right.ext (norm_le_zero_iff.mp hpoinc))

instance instNormedAddCommGroupH2Right : NormedAddCommGroup (H2Right ℓ₀ ℓ hℓ) :=
  NormedAddCommGroup.induced _ _
    ({ toFun w := hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl w.val
       map_zero' := map_zero _
       map_add' u v := map_add _ u.val v.val } :
      H2Right ℓ₀ ℓ hℓ →+ Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)))
    (fun _ _ h ↦ by exact h2Right_eq_of_d2_eq h)

instance instInnerH2Right : Inner ℂ (H2Right ℓ₀ ℓ hℓ) where
  inner u v :=
    ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl u.val,
      hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl v.val⟫_ℂ

theorem H2Right.norm_def (w : H2Right ℓ₀ ℓ hℓ) :
    ‖w‖ = ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl w.val‖ := by rfl

theorem H2Right.inner_def (u v : H2Right ℓ₀ ℓ hℓ) :
    ⟪u, v⟫_ℂ =
      ⟪hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl u.val,
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl v.val⟫_ℂ := by rfl

instance instInnerProductSpaceH2Right : InnerProductSpace ℂ (H2Right ℓ₀ ℓ hℓ) where
  norm_smul_le c w := by
    rw [H2Right.norm_def, H2Right.norm_def, H2Right.smul_val, map_smul, norm_smul]
  norm_sq_eq_re_inner w := by rw [H2Right.norm_def, H2Right.inner_def]; exact norm_sq_eq_re_inner _
  conj_inner_symm u v := by rw [H2Right.inner_def, H2Right.inner_def]; exact inner_conj_symm _ _
  add_left u v w := by
    rw [H2Right.inner_def, H2Right.inner_def, H2Right.inner_def, H2Right.add_val, map_add,
      inner_add_left]
  smul_left u v c := by
    rw [H2Right.inner_def, H2Right.inner_def, H2Right.smul_val, map_smul, inner_smul_left]

/-- Linear isometric equivalence `w ↦ w_xx` between `H²_r(ℓ₀, ℓ)` and `L²(ℓ₀, ℓ)`. -/
def h2RightD2Equiv (hℓ : ℓ₀ < ℓ) :
    H2Right ℓ₀ ℓ hℓ ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) where
  toFun w := hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl w.val
  map_add' u v := map_add _ u.val v.val
  map_smul' c v := map_smul _ c v.val
  invFun g :=
    ⟨rightAntiderivHkL hℓ 1
        (rightAntiderivHkL hℓ 0 ((hkZeroEquivLp (intervalOpens ℓ₀ ℓ)).symm g)),
      hkIterEvalL_zero_rightAntiderivHkL_right hℓ 1 _,
      by rw [hkIterEvalL_succ_apply, hkDerivL_rightAntiderivHkL];
         exact hkIterEvalL_zero_rightAntiderivHkL_right hℓ 0 _⟩
  left_inv w := by
    refine h2Right_eq_of_d2_eq ?_
    change hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl
      (rightAntiderivHkL hℓ 1 (rightAntiderivHkL hℓ 0 ((hkZeroEquivLp _).symm _))) = _
    rw [hkIterDerivL_succ_apply, hkDerivL_rightAntiderivHkL, hkIterDerivL_succ_apply,
      hkDerivL_rightAntiderivHkL, hkIterDerivL_zero, hkValueL_zero_symm_hkZeroEquivLp]
  right_inv g := by
    change hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl
      (rightAntiderivHkL hℓ 1 (rightAntiderivHkL hℓ 0 ((hkZeroEquivLp _).symm g))) = g
    rw [hkIterDerivL_succ_apply, hkDerivL_rightAntiderivHkL, hkIterDerivL_succ_apply,
      hkDerivL_rightAntiderivHkL, hkIterDerivL_zero, hkValueL_zero_symm_hkZeroEquivLp]
  norm_map' w := (H2Right.norm_def w).symm

@[grind =]
theorem h2RightD2Equiv_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightD2Equiv hℓ w = hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl w.val := by rfl

@[grind =]
theorem h2RightD2Equiv_symm_val (hℓ : ℓ₀ < ℓ)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ))) :
    ((h2RightD2Equiv hℓ).symm g).val =
      rightAntiderivHkL hℓ 1
        (rightAntiderivHkL hℓ 0 ((hkZeroEquivLp (intervalOpens ℓ₀ ℓ)).symm g)) := by rfl

instance instCompleteSpaceH2Right : CompleteSpace (H2Right ℓ₀ ℓ hℓ) :=
  (h2RightD2Equiv hℓ).toIsometryEquiv.completeSpace

/-- Clamped Poincaré bound `‖w.val‖_{H²(ℓ₀, ℓ)} ≤ C * ‖w‖_{H²_r(ℓ₀, ℓ)}`. -/
theorem norm_val_h2Right_le (w : H2Right ℓ₀ ℓ hℓ) :
    ‖w.val‖ ≤ hkClampedPoincareConst ℓ₀ ℓ * ‖w‖ := by
  rw [H2Right.norm_def]
  exact norm_hkOpen1D_two_le_of_clamped_right hℓ w.val w.eval_right w.deriv_eval_right

/-- Continuous linear inclusion `H²_r(ℓ₀, ℓ) →L[ℂ] H²(ℓ₀, ℓ)`. -/
def h2RightValL (hℓ : ℓ₀ < ℓ) : H2Right ℓ₀ ℓ hℓ →L[ℂ] HkOpen1D (intervalOpens ℓ₀ ℓ) 2 :=
  LinearMap.mkContinuous
    { toFun := H2Right.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (hkClampedPoincareConst ℓ₀ ℓ) norm_val_h2Right_le

@[simp, grind =]
theorem h2RightValL_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) : h2RightValL hℓ w = w.val := by rfl

/-- Continuous linear `L²(ℓ₀, ℓ)` value map `w ↦ w` on `H²_r(ℓ₀, ℓ)`. -/
def h2RightLpL (hℓ : ℓ₀ < ℓ) :
    H2Right ℓ₀ ℓ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) :=
  (hkValueL (intervalOpens ℓ₀ ℓ) 2).comp (h2RightValL hℓ)
@[grind =] theorem h2RightLpL_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightLpL hℓ w = hkValueL (intervalOpens ℓ₀ ℓ) 2 w.val := by rfl

/-- Continuous linear first-derivative map `w ↦ w_x` from `H²_r(ℓ₀, ℓ)` to `L²(ℓ₀, ℓ)`. -/
def h2RightD1L (hℓ : ℓ₀ < ℓ) :
    H2Right ℓ₀ ℓ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) :=
  (hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega)).comp (h2RightValL hℓ)
@[grind =] theorem h2RightD1L_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightD1L hℓ w = hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) w.val := by rfl

/-- Continuous linear second-derivative map `w ↦ w_xx` from `H²_r(ℓ₀, ℓ)` to `L²(ℓ₀, ℓ)`. -/
def h2RightD2L (hℓ : ℓ₀ < ℓ) :
    H2Right ℓ₀ ℓ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) :=
  (h2RightD2Equiv hℓ).toLinearIsometry.toContinuousLinearMap
@[grind =] theorem h2RightD2L_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightD2L hℓ w = hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl w.val := by rfl

/-- Continuous left-endpoint deflection trace `w ↦ w(ℓ₀)` on `H²_r(ℓ₀, ℓ)`. -/
def h2RightEvalLeftL (hℓ : ℓ₀ < ℓ) : H2Right ℓ₀ ℓ hℓ →L[ℂ] ℂ :=
  (hkIterEvalL hℓ (by omega : 0 < 2) (leftEndpt hℓ)).comp (h2RightValL hℓ)
@[simp, grind =] theorem h2RightEvalLeftL_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightEvalLeftL hℓ w = hkIterEvalL hℓ (by omega : 0 < 2) (leftEndpt hℓ) w.val := by rfl

/-- Continuous left-endpoint slope trace `w ↦ w_x(ℓ₀)` on `H²_r(ℓ₀, ℓ)`. -/
def h2RightDerivEvalLeftL (hℓ : ℓ₀ < ℓ) : H2Right ℓ₀ ℓ hℓ →L[ℂ] ℂ :=
  (hkIterEvalL hℓ (by omega : 1 < 2) (leftEndpt hℓ)).comp (h2RightValL hℓ)
@[simp, grind =] theorem h2RightDerivEvalLeftL_apply (hℓ : ℓ₀ < ℓ) (w : H2Right ℓ₀ ℓ hℓ) :
    h2RightDerivEvalLeftL hℓ w =
      hkIterEvalL hℓ (by omega : 1 < 2) (leftEndpt hℓ) w.val := by rfl
end H2RightSpace

/-! ### 4. Coupled Transmission State Hilbert Space `ℋ` (`BeamState`) -/

/-- Transmission state Hilbert space of coupled deflections and velocities
`(v, V, w, W) ∈ H²_l(0, ℓ₀) × L²(0, ℓ₀) × H²_r(ℓ₀, ℓ) × L²(ℓ₀, ℓ)`
satisfying `v(ℓ₀) = w(ℓ₀)` and `v_x(ℓ₀) = w_x(ℓ₀)`, equipped with squared norm
`‖v_xx‖² + ‖V‖² + ‖w_xx‖² + ‖W‖²`. -/
@[ext]
structure BeamState (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) where
  /-- Left-segment deflection `v ∈ H²_l(0, ℓ₀)`. -/
  v : H2Left ℓ₀ hℓ₀
  /-- Left-segment velocity `V ∈ L²(0, ℓ₀)`. -/
  vVel : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))
  /-- Right-segment deflection `w ∈ H²_r(ℓ₀, ℓ)`. -/
  w : H2Right ℓ₀ ℓ hℓ
  /-- Right-segment velocity `W ∈ L²(ℓ₀, ℓ)`. -/
  wVel : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ))
  /-- Interface deflection continuity `v(ℓ₀) = w(ℓ₀)`. -/
  trans_val : h2LeftEvalRightL hℓ₀ v = h2RightEvalLeftL hℓ w
  /-- Interface slope continuity `v_x(ℓ₀) = w_x(ℓ₀)`. -/
  trans_deriv : h2LeftDerivEvalRightL hℓ₀ v = h2RightDerivEvalLeftL hℓ w

section BeamStateSpace

variable {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}

instance instZeroBeamState : Zero (BeamState ℓ₀ ℓ hℓ₀ hℓ) := ⟨0, 0, 0, 0, by simp, by simp⟩
instance instAddBeamState : Add (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.v + z₂.v, z₁.vVel + z₂.vVel, z₁.w + z₂.w, z₁.wVel + z₂.wVel,
    by simp [map_add, z₁.trans_val, z₂.trans_val],
    by simp [map_add, z₁.trans_deriv, z₂.trans_deriv]⟩⟩
instance instNegBeamState : Neg (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun z ↦ ⟨-z.v, -z.vVel, -z.w, -z.wVel,
    by simp [map_neg, z.trans_val], by simp [map_neg, z.trans_deriv]⟩⟩
instance instSubBeamState : Sub (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.v - z₂.v, z₁.vVel - z₂.vVel, z₁.w - z₂.w, z₁.wVel - z₂.wVel,
    by simp [map_sub, z₁.trans_val, z₂.trans_val],
    by simp [map_sub, z₁.trans_deriv, z₂.trans_deriv]⟩⟩
instance instSMulNatBeamState : SMul ℕ (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun n z ↦ ⟨n • z.v, n • z.vVel, n • z.w, n • z.wVel,
    by rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, map_smul, z.trans_val],
    by rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, map_smul,
      z.trans_deriv]⟩⟩
instance instSMulIntBeamState : SMul ℤ (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun n z ↦ ⟨n • z.v, n • z.vVel, n • z.w, n • z.wVel,
    by rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, map_smul, map_smul, z.trans_val],
    by rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, map_smul, map_smul,
      z.trans_deriv]⟩⟩
instance instSMulComplexBeamState : SMul ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  ⟨fun c z ↦ ⟨c • z.v, c • z.vVel, c • z.w, c • z.wVel,
    by simp [map_smul, z.trans_val], by simp [map_smul, z.trans_deriv]⟩⟩

@[simp, grind =] theorem BeamState.zero_v : (0 : BeamState ℓ₀ ℓ hℓ₀ hℓ).v = 0 := by rfl
@[simp, grind =] theorem BeamState.zero_vVel : (0 : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel = 0 := by rfl
@[simp, grind =] theorem BeamState.zero_w : (0 : BeamState ℓ₀ ℓ hℓ₀ hℓ).w = 0 := by rfl
@[simp, grind =] theorem BeamState.zero_wVel : (0 : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel = 0 := by rfl
@[simp, grind =] theorem BeamState.add_v (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ + z₂).v = z₁.v + z₂.v := by rfl
@[simp, grind =] theorem BeamState.add_vVel (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ + z₂).vVel = z₁.vVel + z₂.vVel := by rfl
@[simp, grind =] theorem BeamState.add_w (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ + z₂).w = z₁.w + z₂.w := by rfl
@[simp, grind =] theorem BeamState.add_wVel (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ + z₂).wVel = z₁.wVel + z₂.wVel := by rfl
@[simp, grind =] theorem BeamState.neg_v (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : (-z).v = -z.v := by rfl
@[simp, grind =] theorem BeamState.neg_vVel (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (-z).vVel = -z.vVel := by rfl
@[simp, grind =] theorem BeamState.neg_w (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : (-z).w = -z.w := by rfl
@[simp, grind =] theorem BeamState.neg_wVel (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (-z).wVel = -z.wVel := by rfl
@[simp, grind =] theorem BeamState.sub_v (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ - z₂).v = z₁.v - z₂.v := by rfl
@[simp, grind =] theorem BeamState.sub_vVel (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ - z₂).vVel = z₁.vVel - z₂.vVel := by rfl
@[simp, grind =] theorem BeamState.sub_w (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ - z₂).w = z₁.w - z₂.w := by rfl
@[simp, grind =] theorem BeamState.sub_wVel (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (z₁ - z₂).wVel = z₁.wVel - z₂.wVel := by rfl
@[simp, grind =] theorem BeamState.smul_v (c : ℂ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (c • z).v = c • z.v := by rfl
@[simp, grind =] theorem BeamState.smul_vVel (c : ℂ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (c • z).vVel = c • z.vVel := by rfl
@[simp, grind =] theorem BeamState.smul_w (c : ℂ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (c • z).w = c • z.w := by rfl
@[simp, grind =] theorem BeamState.smul_wVel (c : ℂ) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (c • z).wVel = c • z.wVel := by rfl

instance instAddCommGroupBeamState : AddCommGroup (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  Function.Injective.addCommGroup
    (fun z : BeamState ℓ₀ ℓ hℓ₀ hℓ ↦ ((z.v, z.vVel), (z.w, z.wVel)))
    (fun _ _ h ↦ BeamState.ext
      (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).1).2
      (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexBeamState : Module ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  Function.Injective.module ℂ
    ⟨⟨fun z : BeamState ℓ₀ ℓ hℓ₀ hℓ ↦ ((z.v, z.vVel), (z.w, z.wVel)), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ BeamState.ext
      (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).1).2
      (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
    (fun _ _ ↦ rfl)

private abbrev BeamLeftPair (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀) :=
  WithLp 2 (H2Left ℓ₀ hℓ₀ × Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)))
private abbrev BeamRightPair (ℓ₀ ℓ : ℝ) (hℓ : ℓ₀ < ℓ) :=
  WithLp 2 (H2Right ℓ₀ ℓ hℓ × Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)))
private abbrev BeamAmbient (ℓ₀ ℓ : ℝ) (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :=
  WithLp 2 (BeamLeftPair ℓ₀ hℓ₀ × BeamRightPair ℓ₀ ℓ hℓ)

instance instNormedAddCommGroupBeamState : NormedAddCommGroup (BeamState ℓ₀ ℓ hℓ₀ hℓ) :=
  NormedAddCommGroup.induced _ _
    ({ toFun z := WithLp.toLp 2 (WithLp.toLp 2 (z.v, z.vVel), WithLp.toLp 2 (z.w, z.wVel)),
       map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      BeamState ℓ₀ ℓ hℓ₀ hℓ →+
        WithLp 2
          (WithLp 2 (H2Left ℓ₀ hℓ₀ × Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) ×
            WithLp 2 (H2Right ℓ₀ ℓ hℓ ×
              Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)))))
    (fun _ _ h ↦ BeamState.ext
      (congrArg (fun p ↦ p.ofLp.1.ofLp.1) h) (congrArg (fun p ↦ p.ofLp.1.ofLp.2) h)
      (congrArg (fun p ↦ p.ofLp.2.ofLp.1) h) (congrArg (fun p ↦ p.ofLp.2.ofLp.2) h))

instance instInnerBeamState : Inner ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ) where
  inner z₁ z₂ := ⟪z₁.v, z₂.v⟫_ℂ + ⟪z₁.vVel, z₂.vVel⟫_ℂ + ⟪z₁.w, z₂.w⟫_ℂ + ⟪z₁.wVel, z₂.wVel⟫_ℂ

/-- Exact complex inner product identity on `BeamState`. -/
theorem inner_beamState (z₁ z₂ : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ⟪z₁, z₂⟫_ℂ =
      ⟪z₁.v, z₂.v⟫_ℂ + ⟪z₁.vVel, z₂.vVel⟫_ℂ + ⟪z₁.w, z₂.w⟫_ℂ + ⟪z₁.wVel, z₂.wVel⟫_ℂ := by rfl

/-- Exact Hilbert squared norm identity on `BeamState`:
`‖z‖² = ‖z.v‖² + ‖z.vVel‖² + ‖z.w‖² + ‖z.wVel‖²`. -/
theorem norm_sq_beamState (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖z‖ ^ 2 = ‖z.v‖ ^ 2 + ‖z.vVel‖ ^ 2 + ‖z.w‖ ^ 2 + ‖z.wVel‖ ^ 2 := by
  have h : ‖z‖ = ‖(WithLp.toLp 2 (WithLp.toLp 2 (z.v, z.vVel),
      WithLp.toLp 2 (z.w, z.wVel)) : BeamAmbient ℓ₀ ℓ hℓ₀ hℓ)‖ := rfl
  rw [h, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_norm_sq_eq_of_L2]; ring

instance instInnerProductSpaceBeamState : InnerProductSpace ℂ (BeamState ℓ₀ ℓ hℓ₀ hℓ) where
  norm_smul_le c z := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [norm_sq_beamState, mul_pow, norm_sq_beamState]
    simp only [BeamState.smul_v, BeamState.smul_vVel, BeamState.smul_w, BeamState.smul_wVel,
      norm_smul, mul_pow]; linarith
  norm_sq_eq_re_inner z := by
    rw [norm_sq_beamState, inner_beamState, RCLike.re_to_complex]; simp only [Complex.add_re]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) z.v, norm_sq_eq_re_inner (𝕜 := ℂ) z.vVel,
      norm_sq_eq_re_inner (𝕜 := ℂ) z.w, norm_sq_eq_re_inner (𝕜 := ℂ) z.wVel]; rfl
  conj_inner_symm z₁ z₂ := by
    rw [inner_beamState, inner_beamState, map_add, map_add, map_add,
      inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm]
  add_left z₁ z₂ z₃ := by
    rw [inner_beamState, inner_beamState, inner_beamState]
    simp only [BeamState.add_v, BeamState.add_vVel, BeamState.add_w, BeamState.add_wVel,
      inner_add_left]; ring
  smul_left z₁ z₂ c := by
    rw [inner_beamState, inner_beamState]
    simp only [BeamState.smul_v, BeamState.smul_vVel, BeamState.smul_w, BeamState.smul_wVel,
      inner_smul_left]; ring

theorem norm_v_le (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ‖z.v‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [norm_sq_beamState]; nlinarith [sq_nonneg ‖z.vVel‖, sq_nonneg ‖z.w‖, sq_nonneg ‖z.wVel‖]
theorem norm_vVel_le (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ‖z.vVel‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [norm_sq_beamState]; nlinarith [sq_nonneg ‖z.v‖, sq_nonneg ‖z.w‖, sq_nonneg ‖z.wVel‖]
theorem norm_w_le (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ‖z.w‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [norm_sq_beamState]; nlinarith [sq_nonneg ‖z.v‖, sq_nonneg ‖z.vVel‖, sq_nonneg ‖z.wVel‖]
theorem norm_wVel_le (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ‖z.wVel‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [norm_sq_beamState]; nlinarith [sq_nonneg ‖z.v‖, sq_nonneg ‖z.vVel‖, sq_nonneg ‖z.w‖]

private def beamAmbientCond1L (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) : BeamAmbient ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] ℂ :=
  (h2LeftEvalRightL hℓ₀).comp ((WithLp.fstL 2 ℂ _ _).comp
      (WithLp.fstL 2 ℂ (BeamLeftPair ℓ₀ hℓ₀) (BeamRightPair ℓ₀ ℓ hℓ))) -
    (h2RightEvalLeftL hℓ).comp ((WithLp.fstL 2 ℂ _ _).comp
      (WithLp.sndL 2 ℂ (BeamLeftPair ℓ₀ hℓ₀) (BeamRightPair ℓ₀ ℓ hℓ)))

private def beamAmbientCond2L (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) : BeamAmbient ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] ℂ :=
  (h2LeftDerivEvalRightL hℓ₀).comp ((WithLp.fstL 2 ℂ _ _).comp
      (WithLp.fstL 2 ℂ (BeamLeftPair ℓ₀ hℓ₀) (BeamRightPair ℓ₀ ℓ hℓ))) -
    (h2RightDerivEvalLeftL hℓ).comp ((WithLp.fstL 2 ℂ _ _).comp
      (WithLp.sndL 2 ℂ (BeamLeftPair ℓ₀ hℓ₀) (BeamRightPair ℓ₀ ℓ hℓ)))

private def beamSubspace (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) : Submodule ℂ (BeamAmbient ℓ₀ ℓ hℓ₀ hℓ) :=
  LinearMap.ker (beamAmbientCond1L hℓ₀ hℓ).toLinearMap ⊓
    LinearMap.ker (beamAmbientCond2L hℓ₀ hℓ).toLinearMap

private lemma isClosed_beamSubspace (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    IsClosed (beamSubspace hℓ₀ hℓ : Set (BeamAmbient ℓ₀ ℓ hℓ₀ hℓ)) := by
  rw [beamSubspace, Submodule.coe_inf]
  exact IsClosed.inter (beamAmbientCond1L hℓ₀ hℓ).isClosed_ker
    (beamAmbientCond2L hℓ₀ hℓ).isClosed_ker

private def beamStateEquivSubspace (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ ≃ᵢ beamSubspace hℓ₀ hℓ where
  toFun z := ⟨WithLp.toLp 2 (WithLp.toLp 2 (z.v, z.vVel), WithLp.toLp 2 (z.w, z.wVel)),
    ⟨sub_eq_zero.mpr z.trans_val, sub_eq_zero.mpr z.trans_deriv⟩⟩
  invFun p := ⟨p.1.ofLp.1.ofLp.1, p.1.ofLp.1.ofLp.2, p.1.ofLp.2.ofLp.1, p.1.ofLp.2.ofLp.2,
    sub_eq_zero.mp p.2.1, sub_eq_zero.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  isometry_toFun _ _ := rfl

instance instCompleteSpaceBeamState : CompleteSpace (BeamState ℓ₀ ℓ hℓ₀ hℓ) := by
  have : IsClosed (beamSubspace hℓ₀ hℓ : Set (BeamAmbient ℓ₀ ℓ hℓ₀ hℓ)) :=
    isClosed_beamSubspace hℓ₀ hℓ
  exact (beamStateEquivSubspace hℓ₀ hℓ).completeSpace

/-- Continuous linear projection `z ↦ z.v` from `BeamState` to `H²_l(0, ℓ₀)`. -/
def beamStateVL (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) : BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] H2Left ℓ₀ hℓ₀ :=
  LinearMap.mkContinuous
    { toFun := BeamState.v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_v_le z)
@[simp, grind =] theorem beamStateVL_apply (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : beamStateVL hℓ₀ hℓ z = z.v := by rfl

/-- Continuous linear projection `z ↦ z.vVel` from `BeamState` to `L²(0, ℓ₀)`. -/
def beamStateVVelL (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  LinearMap.mkContinuous
    { toFun := BeamState.vVel, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_vVel_le z)
@[grind =] theorem beamStateVVelL_apply (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : beamStateVVelL hℓ₀ hℓ z = z.vVel := by rfl

/-- Continuous linear projection `z ↦ z.w` from `BeamState` to `H²_r(ℓ₀, ℓ)`. -/
def beamStateWL (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) : BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] H2Right ℓ₀ ℓ hℓ :=
  LinearMap.mkContinuous
    { toFun := BeamState.w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_w_le z)
@[simp, grind =] theorem beamStateWL_apply (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : beamStateWL hℓ₀ hℓ z = z.w := by rfl

/-- Continuous linear projection `z ↦ z.wVel` from `BeamState` to `L²(ℓ₀, ℓ)`. -/
def beamStateWVelL (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    BeamState ℓ₀ ℓ hℓ₀ hℓ →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens ℓ₀ ℓ)) :=
  LinearMap.mkContinuous
    { toFun := BeamState.wVel, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]; exact norm_wVel_le z)
@[grind =] theorem beamStateWVelL_apply (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) : beamStateWVelL hℓ₀ hℓ z = z.wVel := by rfl
end BeamStateSpace

/-! ### 5. Weighted Young Inequality -/

/-- Weighted Young inequality for squared right-hand side:
for `X, Y ≥ 0` and conjugate exponents `p, q > 0` with `1 / p + 1 / q = 1`,
`X ^ (2 / p) * Y ^ (2 / q) ≤ X ^ 2 + Y ^ 2`. -/
theorem young_rpow_sq {X Y p q : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    X ^ (2 / p) * Y ^ (2 / q) ≤ X ^ 2 + Y ^ 2 := by
  have hwp : 0 ≤ 1 / p := by positivity
  have hwq : 0 ≤ 1 / q := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted hwp hwq (sq_nonneg X) (sq_nonneg Y) hpq
  have hXp : (X ^ 2) ^ (1 / p) = X ^ (2 / p) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX]; norm_num [div_eq_mul_inv]
  have hYq : (Y ^ 2) ^ (1 / q) = Y ^ (2 / q) := by
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY]; norm_num [div_eq_mul_inv]
  rw [hXp, hYq] at hgm
  nlinarith [sq_nonneg X, sq_nonneg Y, show 1 / p ≤ 1 by linarith, show 1 / q ≤ 1 by linarith]

/-- Special case `(p, q) = (3 / 2, 3)` of `young_rpow_sq`. -/
theorem young_rpow_four_thirds_two_thirds {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X ^ (4 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
  simpa only [show (2 : ℝ) / (3 / 2 : ℝ) = 4 / 3 by norm_num] using
    young_rpow_sq hX hY (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3) (by norm_num)

/-- Special case `(p, q) = (3, 3 / 2)` of `young_rpow_sq`. -/
theorem young_rpow_two_thirds_four_thirds {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X ^ (2 / 3 : ℝ) * Y ^ (4 / 3 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
  simpa only [show (2 : ℝ) / (3 / 2 : ℝ) = 4 / 3 by norm_num] using
    young_rpow_sq hX hY (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)

/-- Special case `(p, q) = (4 / 3, 4)` of `young_rpow_sq`. -/
theorem young_rpow_three_halves_half {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
  simpa only [show (2 : ℝ) / (4 / 3 : ℝ) = 3 / 2 by norm_num,
      show (2 : ℝ) / (4 : ℝ) = 1 / 2 by norm_num] using
    young_rpow_sq hX hY (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 4) (by norm_num)

/-- Special case `(p, q) = (4, 4 / 3)` of `young_rpow_sq`. -/
theorem young_rpow_half_three_halves {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X ^ (1 / 2 : ℝ) * Y ^ (3 / 2 : ℝ) ≤ X ^ 2 + Y ^ 2 := by
  simpa only [show (2 : ℝ) / (4 : ℝ) = 1 / 2 by norm_num,
      show (2 : ℝ) / (4 / 3 : ℝ) = 3 / 2 by norm_num] using
    young_rpow_sq hX hY (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)

/-- Special case `(p, q) = (2, 2)` of `young_rpow_sq`. -/
theorem young_mul_le_sq_add_sq {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * Y ≤ X ^ 2 + Y ^ 2 := by
  have h := young_rpow_sq hX hY (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num)
  simpa only [div_self (two_ne_zero' ℝ), Real.rpow_one] using h

end Papers.arxiv_2212_07110

end
