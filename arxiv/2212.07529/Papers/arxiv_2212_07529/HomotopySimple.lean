module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.AntiunitaryTheory
public import Papers.arxiv_2212_07529.HomotopyReduction
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy Classification for Non-Winding Symmetry Classes

Homotopy classifications for seven symmetry classes without winding invariants from Avron and
Turner (`arXiv:2212.07529v1`): `None` (Sec. 4.1) & `Θ_+` (Sec. 4.2): `{σ_z}`; `Θ_-` (Sec. 3.1.2):
empty; `C_+` (Sec. 4.3.1) & `B` (Sec. 4.4): `{±σ_x, ±R_1}`; `C_-` (Sec. 4.3.2): `{σ_z}` (see
`HomotopySiteRefl` for `S` and `S ∧ Θ_+`).

## Formalization Notes

Table 1 (`main.tex:128–130`) and Table 2 (`main.tex:1100`) list `{σ_y}` for `C_- ∧ Θ_+` (`CI`),
which fails `Θ_+` (`σ_y^* = -σ_y ≠ σ_y`). Formalized in `table1_cMinusAndThetaPlus_sigmaY_erratum`,
with the repaired single class `{σ_z}` in `gappedSymmHomotopic_cMinusAndThetaPlus_sigmaZ` and
`equiv_homotopyPhaseClass_cMinusAndThetaPlus`.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex

/-! ### Internal sphere, sign, and half-circle gluing helpers -/

private lemma simplyConnected_sphere :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)

theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x ↦ ![a x, b x, c x] := continuous_pi fun i ↦ by fin_cases i <;> assumption

theorem fin3_eq_zero_of_sq_sum_eq_zero {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0) : v = 0 := by
  ext i; fin_cases i <;> (dsimp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])

private lemma mem_sphere_of_sq_sum {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_three, sq_abs] using hv
  rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg (WithLp.toLp 2 v)]

private lemma sq_sum_of_mem_sphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have hn : ‖x.1‖ ^ 2 = 1 := by rw [show ‖x.1‖ = 1 by simp, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Fin.sum_univ_three, sq_abs] using hn

theorem ne_zero_of_mem_sphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
  have hn := sq_sum_of_mem_sphere (x := x); simp [congrFun h0] at hn

private def zNorthSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], mem_sphere_of_sq_sum (by norm_num)⟩

theorem neg_pauli (x : Fin 3 → ℝ) : -TauCeti.pauli x = TauCeti.pauli (-x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring

theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  ext1; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma norm_blochVecL2_eq_one {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : blochVec A 0 ^ 2 + blochVec A 1 ^ 2 + blochVec A 2 ^ 2 = 1) : ‖blochVecL2 A‖ = 1 := by
  have hsq : ‖blochVecL2 A‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_three, sq_abs] using hA
  nlinarith [norm_nonneg (blochVecL2 A)]

private lemma unitBlochVec_pauli_unit {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A = TauCeti.pauli v) (hg : IsGappedHermitian A) :
    unitBlochVec A hg = ⟨WithLp.toLp 2 v, mem_sphere_of_sq_sum hv⟩ := by
  have hn : ‖blochVecL2 (TauCeti.pauli v)‖ = 1 := norm_blochVecL2_eq_one (by simpa using hv)
  ext i; simp [coe_unitBlochVec, hA, hn]

private lemma unitBlochVec_sigmaZ : unitBlochVec sigmaZ isGappedHermitian_sigmaZ = zNorthSphere :=
  unitBlochVec_pauli_unit (by norm_num) sigmaZ_def _

private lemma unitBlochVec_pauli_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    unitBlochVec (TauCeti.pauli (WithLp.ofLp x.1))
      (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere) = x :=
  unitBlochVec_pauli_unit (sq_sum_of_mem_sphere (x := x)) rfl _

theorem sq_sum_blochVec_unitBlochLoop {S : SymmetryClass} (H : GappedSymmLoop S)
    (z : Circle) : blochVec ((unitBlochLoop H).toContinuousMap z) 0 ^ 2 +
      blochVec ((unitBlochLoop H).toContinuousMap z) 1 ^ 2 +
      blochVec ((unitBlochLoop H).toContinuousMap z) 2 ^ 2 = 1 := by
  rw [blochVec_unitBlochLoop]; exact sq_sum_of_mem_sphere

theorem blochVec_unitBlochLoop_of_unit {S : SymmetryClass} (H : GappedSymmLoop S)
    (z : Circle) (hz : blochVec (H.toContinuousMap z) 0 ^ 2 +
      blochVec (H.toContinuousMap z) 1 ^ 2 + blochVec (H.toContinuousMap z) 2 ^ 2 = 1) :
    blochVec ((unitBlochLoop H).toContinuousMap z) = blochVec (H.toContinuousMap z) := by
  have hn := norm_blochVecL2_eq_one hz; ext i; simp [hn]

private lemma isHermitian_const {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (z : Circle) : (constBlochLoop A z).IsHermitian := by simpa using hA

private lemma norm_xz_eq_one (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx : x.1 1 = 0) : ‖(x.1 0 : ℂ) + (x.1 2 : ℂ) * I‖ = 1 := by
  have hns : Complex.normSq ((x.1 0 : ℂ) + (x.1 2 : ℂ) * I) = 1 := by
    rw [Complex.normSq_apply]; simp [← pow_two]
    have hsq := sq_sum_of_mem_sphere (x := x); rw [hx] at hsq; linarith
  nlinarith [norm_nonneg ((x.1 0 : ℂ) + (x.1 2 : ℂ) * I),
    Complex.normSq_eq_norm_sq ((x.1 0 : ℂ) + (x.1 2 : ℂ) * I)]

/-- Sign unit in `ℤˣ`: `1` when `0 ≤ r`, `-1` when `r < 0`. -/
noncomputable def realSignUnit (r : ℝ) : ℤˣ := if 0 ≤ r then 1 else -1

theorem realSignUnit_def (r : ℝ) : realSignUnit r = if 0 ≤ r then 1 else -1 := by
  unfold realSignUnit; rfl

theorem realSignUnit_eq_one_iff {r : ℝ} (hr : r ≠ 0) : realSignUnit r = 1 ↔ 0 < r := by
  unfold realSignUnit; split_ifs with h <;>
    [exact ⟨fun _ ↦ lt_of_le_of_ne h hr.symm, fun _ ↦ rfl⟩;
     exact ⟨fun h1 ↦ absurd h1 (by decide), fun hlt ↦ absurd hlt.le h⟩]

theorem realSignUnit_eq_neg_one_iff {r : ℝ} : realSignUnit r = -1 ↔ r < 0 := by
  unfold realSignUnit; split_ifs with h <;>
    [exact ⟨fun h1 ↦ absurd h1 (by decide), fun hlt ↦ absurd h hlt.not_ge⟩; simp [lt_of_not_ge h]]

theorem realSignUnit_neg_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    realSignUnit (-r) = -realSignUnit r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [realSignUnit_eq_neg_one_iff.mpr hlt,
      (realSignUnit_eq_one_iff (neg_ne_zero.mpr hr)).mpr (neg_pos.mpr hlt)]; decide
  · rw [(realSignUnit_eq_one_iff hr).mpr hgt, realSignUnit_eq_neg_one_iff.mpr (neg_lt_zero.mpr hgt)]

theorem continuous_ne_zero_sign_eq {f : unitInterval → ℝ} (hf : Continuous f)
    (hne : ∀ s, f s ≠ 0) : realSignUnit (f 0) = realSignUnit (f 1) := by
  have hgc : ContinuousOn (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) :=
    (hf.comp continuous_projIcc).continuousOn
  have hg0 : f (Set.projIcc 0 1 zero_le_one 0) = f 0 := congrArg f (Set.projIcc_left zero_le_one)
  have hg1 : f (Set.projIcc 0 1 zero_le_one 1) = f 1 := congrArg f (Set.projIcc_right zero_le_one)
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hne 1) with h1 | h1
  · exact (realSignUnit_eq_neg_one_iff.mpr h0).trans (realSignUnit_eq_neg_one_iff.mpr h1).symm
  · obtain ⟨_, _, ht⟩ := intermediate_value_Icc zero_le_one hgc
      ⟨hg0.symm ▸ h0.le, hg1.symm ▸ h1.le⟩; exact absurd ht (hne _)
  · obtain ⟨_, _, ht⟩ := intermediate_value_Icc' zero_le_one hgc
      ⟨hg1.symm ▸ h1.le, hg0.symm ▸ h0.le⟩; exact absurd ht (hne _)
  · exact ((realSignUnit_eq_one_iff (hne 0)).mpr h0).trans
      ((realSignUnit_eq_one_iff (hne 1)).mpr h1).symm

private noncomputable def iccZeroPiToUnit (k : Set.Icc (0 : ℝ) Real.pi) : unitInterval :=
  ⟨k.1 / Real.pi, div_nonneg k.2.1 Real.pi_pos.le, (div_le_one Real.pi_pos).mpr k.2.2⟩
private lemma iccZeroPiToUnit_zero : iccZeroPiToUnit ⟨0, le_rfl, Real.pi_pos.le⟩ = 0 :=
  Subtype.ext (by simp [iccZeroPiToUnit])
private lemma iccZeroPiToUnit_pi : iccZeroPiToUnit ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ = 1 :=
  Subtype.ext (by simp [iccZeroPiToUnit])
private noncomputable def halfLoopPath {S : SymmetryClass} (H : GappedSymmLoop S)
    {x₀ x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx₀ : unitBlochVec (H.toContinuousMap 1) (H.gapped 1) = x₀)
    (hx₁ : unitBlochVec (H.toContinuousMap (-1)) (H.gapped (-1)) = x₁) : Path x₀ x₁ where
  toFun t := unitBlochVec (H.toContinuousMap (Circle.exp (Real.pi * (t : ℝ)))) (H.gapped _)
  continuous_toFun := Continuous.subtype_mk ((continuous_unitBlochVec H.toContinuousMap.continuous
    H.gapped).comp (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))) _
  source' := by ext i; simp [coe_unitBlochVec, ← hx₀]
  target' := by ext i; simp [coe_unitBlochVec, circle_exp_pi, ← hx₁]
private noncomputable def pathHomotopyToIccZeroPi
    {x₀ x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {p₀ p₁ : Path x₀ x₁}
    (G : p₀.Homotopy p₁) : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ) where
  toFun q := WithLp.ofLp (G (q.1, iccZeroPiToUnit q.2) : EuclideanSpace ℝ (Fin 3))
  continuous_toFun := (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp
    (G.continuous.comp (continuous_fst.prodMk
      ((Continuous.subtype_mk (continuous_subtype_val.div_const Real.pi) _).comp continuous_snd))))
private noncomputable def concatHomotopyIccZeroPi
    (F₁ F₂ : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ))
    (hmatch : ∀ k, F₁ (1, k) = F₂ (0, k)) :
    C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ) where
  toFun p := if (p.1 : ℝ) ≤ 1 / 2 then F₁ (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
    else F₂ (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2)
  continuous_toFun := Continuous.if_le
    (F₁.continuous.comp ((continuous_projIcc.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
    (F₂.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd))
    (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
      have h1 : 2 * (p.1 : ℝ) = 1 := by linarith
      rw [h1, sub_self, Set.projIcc_right, Set.projIcc_left]; exact hmatch p.2
private lemma concatHomotopyIccZeroPi_cases
    (F₁ F₂ : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ))
    (hm : ∀ k, F₁ (1, k) = F₂ (0, k)) (s : unitInterval) (k : Set.Icc (0 : ℝ) Real.pi) :
    ∃ s' : unitInterval, concatHomotopyIccZeroPi F₁ F₂ hm (s, k) = F₁ (s', k) ∨
      concatHomotopyIccZeroPi F₁ F₂ hm (s, k) = F₂ (s', k) := by
  dsimp [concatHomotopyIccZeroPi]; split_ifs <;> [exact ⟨_, Or.inl rfl⟩; exact ⟨_, Or.inr rfl⟩]
private lemma concatHomotopyIccZeroPi_zero
    (F₁ F₂ : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ))
    (hm : ∀ k, F₁ (1, k) = F₂ (0, k)) (k : Set.Icc (0 : ℝ) Real.pi) :
    concatHomotopyIccZeroPi F₁ F₂ hm (0, k) = F₁ (0, k) := by
  dsimp [concatHomotopyIccZeroPi]; split_ifs with h <;> [skip; norm_num at h]
  refine congrArg F₁ (Prod.ext (Subtype.ext ?_) rfl); simp [Set.projIcc_left]
private lemma concatHomotopyIccZeroPi_one
    (F₁ F₂ : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ))
    (hm : ∀ k, F₁ (1, k) = F₂ (0, k)) (k : Set.Icc (0 : ℝ) Real.pi) :
    concatHomotopyIccZeroPi F₁ F₂ hm (1, k) = F₂ (1, k) := by
  dsimp [concatHomotopyIccZeroPi]; split_ifs with h <;> [norm_num at h; skip]
  refine congrArg F₂ (Prod.ext (Subtype.ext (by norm_num [Set.projIcc_right])) rfl)

/-- Negation involution `k ↦ -k` on `Set.Icc (-π) π`. -/
def negIccPi (k : Set.Icc (-Real.pi) Real.pi) : Set.Icc (-Real.pi) Real.pi :=
  ⟨-k.1, neg_le_neg k.2.2, neg_le.mp k.2.1⟩

@[simp] theorem coe_negIccPi (k : Set.Icc (-Real.pi) Real.pi) :
    (negIccPi k : ℝ) = -k.1 := by unfold negIccPi; rfl

private def negIccNegToPos (k : Set.Icc (-Real.pi) 0) : Set.Icc (0 : ℝ) Real.pi :=
  ⟨-k.1, neg_nonneg.mpr k.2.2, neg_le.mp k.2.1⟩

theorem descendFromIccPi_pauli_inv_step
    (f : C(Set.Icc (-Real.pi) Real.pi, Fin 3 → ℝ))
    (hf : f ⟨-Real.pi, neg_pi_mem_iccPi⟩ = f ⟨Real.pi, pi_mem_iccPi⟩)
    (P : Circle → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop)
    (hP : ∀ k : Set.Icc (-Real.pi) Real.pi, P (iccPiToCircle k) (f k) (f (negIccPi k))) :
    let g : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) :=
      descendFromIccPi ⟨fun k ↦ TauCeti.pauli (f k), continuous_pauli_comp f.continuous⟩
        (congrArg TauCeti.pauli hf)
    (∀ w, (g w).IsHermitian) ∧ ∀ z, P z (blochVec (g z)) (blochVec (g z⁻¹)) ∧
      traceHalf (g z) = 0 ∧ traceHalf (g z⁻¹) = 0 := by
  intro g; refine ⟨fun w ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := iccPiToCircle_surjective w
    dsimp only [g]; rw [descendFromIccPi_apply]; exact TauCeti.isHermitian_pauli _
  · obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
    rw [show (iccPiToCircle k)⁻¹ = iccPiToCircle (negIccPi k) by
      simp [iccPiToCircle_apply, Circle.exp_neg, negIccPi]]
    dsimp only [g]; rw [descendFromIccPi_apply, descendFromIccPi_apply]
    dsimp only [ContinuousMap.coe_mk]; simpa [blochVec_pauli, traceHalf_pauli] using hP k

theorem gappedSymmHomotopic_of_iccPi_homotopy {S : SymmetryClass}
    {H₀ H₁ : GappedSymmLoop S} (Fvec : C(unitInterval × Set.Icc (-Real.pi) Real.pi, Fin 3 → ℝ))
    (hF_pi : ∀ s : unitInterval,
      Fvec (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = Fvec (s, ⟨Real.pi, pi_mem_iccPi⟩))
    (hF_ne : ∀ s k, Fvec (s, k) ≠ 0)
    (h0 : ∀ k : Set.Icc (-Real.pi) Real.pi,
      Fvec (0, k) = blochVec ((unitBlochLoop H₀).toContinuousMap (iccPiToCircle k)))
    (h1 : ∀ k : Set.Icc (-Real.pi) Real.pi,
      Fvec (1, k) = blochVec ((unitBlochLoop H₁).toContinuousMap (iccPiToCircle k)))
    (hS : ∀ s : unitInterval, SatisfiesSymmetry S
      (descendFromIccPi ⟨fun k ↦ TauCeti.pauli (Fvec (s, k)),
        continuous_pauli_comp (Fvec.continuous.comp (continuous_const.prodMk continuous_id))⟩
        (congrArg TauCeti.pauli (hF_pi s)))) : GappedSymmHomotopic S H₀ H₁ := by
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H₀) (gappedSymmHomotopic_trans
    ?_ (gappedSymmHomotopic_symm (gappedSymmHomotopic_unitBlochLoop H₁)))
  rw [gappedSymmHomotopic_iff]
  refine descendHomotopyWithFromIccPi
    ⟨fun p ↦ TauCeti.pauli (Fvec p), continuous_pauli_comp Fvec.continuous⟩
    (fun s ↦ congrArg TauCeti.pauli (hF_pi s))
    (fun k ↦ by dsimp; rw [h0 k, blochVec_unitBlochLoop, ← unitBlochLoop_apply])
    (fun k ↦ by dsimp; rw [h1 k, blochVec_unitBlochLoop, ← unitBlochLoop_apply]) fun s ↦
    ⟨(isGappedBlochLoop_def _).mpr fun z ↦ by
      obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
      rw [descendFromIccPi_apply]; exact isGappedHermitian_pauli.mpr (hF_ne s k), hS s⟩

private lemma gappedSymmHomotopic_of_iccZeroPi_homotopy {S : SymmetryClass}
    {H₀ H₁ : GappedSymmLoop S} (σ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hσ_cont : Continuous σ)
    (hσ_inv : ∀ v, σ (σ v) = v) (hσ_zero : σ 0 = 0)
    (P : (Fin 3 → ℝ) → Prop) (hP_inv : ∀ v, P v → P (σ v))
    (hS_of : ∀ H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ z, (H z).IsHermitian) → (∀ z, traceHalf (H z) = 0) →
      (∀ z, blochVec (H z) = σ (blochVec (H z⁻¹))) →
      (∀ z, P (blochVec (H z))) → SatisfiesSymmetry S H)
    (hS_vec : ∀ H : GappedSymmLoop S, ∀ z : Circle,
      blochVec ((unitBlochLoop H).toContinuousMap z) =
        σ (blochVec ((unitBlochLoop H).toContinuousMap z⁻¹)))
    (FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ)) (hFR_ne : ∀ s k, FR (s, k) ≠ 0)
    (hFR_zero : ∀ s, σ (FR (s, ⟨0, le_rfl, Real.pi_pos.le⟩)) = FR (s, ⟨0, le_rfl, Real.pi_pos.le⟩))
    (hFR_pi : ∀ s, σ (FR (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩)) =
      FR (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩))
    (hFR_P : ∀ s k, P (FR (s, k)))
    (h0 : ∀ k, FR (0, k) = blochVec ((unitBlochLoop H₀).toContinuousMap (Circle.exp k.1)))
    (h1 : ∀ k, FR (1, k) = blochVec ((unitBlochLoop H₁).toContinuousMap (Circle.exp k.1))) :
    GappedSymmHomotopic S H₀ H₁ := by
  let FL : C(unitInterval × Set.Icc (-Real.pi) 0, Fin 3 → ℝ) :=
    ⟨fun p ↦ σ (FR (p.1, negIccNegToPos p.2)), hσ_cont.comp (FR.continuous.comp
      (continuous_fst.prodMk ((Continuous.subtype_mk continuous_subtype_val.neg _).comp
        continuous_snd)))⟩
  let Fvec := glueIccPiHomotopy FL FR fun s ↦ by
    dsimp [FL]; rw [show negIccNegToPos ⟨0, neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ =
      ⟨0, le_rfl, Real.pi_pos.le⟩ from Subtype.ext neg_zero, hFR_zero s]
  have hF_pi (s : unitInterval) :
      Fvec (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = Fvec (s, ⟨Real.pi, pi_mem_iccPi⟩) := by
    dsimp only [Fvec]; rw [glueIccPiHomotopy_of_nonpos _ _ _ s _ (neg_nonpos.mpr Real.pi_pos.le),
      glueIccPiHomotopy_of_nonneg _ _ _ s _ Real.pi_pos.le]
    dsimp [FL]; rw [show negIccNegToPos ⟨-Real.pi, le_rfl, neg_nonpos.mpr Real.pi_pos.le⟩ =
      ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ from Subtype.ext (neg_neg _), hFR_pi s]
  have hF_ne (s : unitInterval) (k : Set.Icc (-Real.pi) Real.pi) : Fvec (s, k) ≠ 0 := by
    dsimp only [Fvec]; rcases le_total k.1 0 with hk | hk
    · rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk]
      exact fun h0 ↦ hFR_ne s _ (by rw [← hσ_inv (FR _)]; exact (congrArg σ h0).trans hσ_zero)
    · rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk]; exact hFR_ne s _
  have h_end {H : GappedSymmLoop S} {s : unitInterval} (hs : ∀ k : Set.Icc (0 : ℝ) Real.pi,
      FR (s, k) = blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)))
      (k : Set.Icc (-Real.pi) Real.pi) :
      Fvec (s, k) = blochVec ((unitBlochLoop H).toContinuousMap (iccPiToCircle k)) := by
    dsimp only [Fvec]; rcases le_total k.1 0 with hk | hk
    · rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk]; dsimp [FL]; rw [hs _]
      simpa [negIccNegToPos, iccPiToCircle_apply, Circle.exp_neg] using
        (hS_vec H (Circle.exp k.1)).symm
    · rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk, iccPiToCircle_apply]; exact hs _
  refine gappedSymmHomotopic_of_iccPi_homotopy Fvec hF_pi hF_ne (h_end h0) (h_end h1) fun s ↦ ?_
  have hd := descendFromIccPi_pauli_inv_step
    ⟨fun k ↦ Fvec (s, k), Fvec.continuous.comp (continuous_const.prodMk continuous_id)⟩
    (hF_pi s) (fun _ a b ↦ a = σ b) fun k ↦ by
      dsimp only [Fvec, negIccPi, ContinuousMap.coe_mk]; rcases le_total k.1 0 with hk | hk
      · rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk,
          glueIccPiHomotopy_of_nonneg _ _ _ s _ (neg_nonneg.mpr hk)]; rfl
      · rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk,
          glueIccPiHomotopy_of_nonpos _ _ _ s _ (neg_nonpos.mpr hk)]
        dsimp [FL]; rw [show negIccNegToPos ⟨-k.1, neg_le_neg k.2.2, neg_nonpos.mpr hk⟩ =
          ⟨k.1, hk, k.2.2⟩ from Subtype.ext (neg_neg _), hσ_inv]
  refine hS_of _ hd.1 (fun z ↦ (hd.2 z).2.1) (fun z ↦ (hd.2 z).1) fun z ↦ ?_
  obtain ⟨k, rfl⟩ := iccPiToCircle_surjective z
  rw [descendFromIccPi_apply]; dsimp only [Fvec, ContinuousMap.coe_mk]; rw [blochVec_pauli]
  rcases le_total k.1 0 with hk | hk
  · rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk]; exact hP_inv _ (hFR_P s _)
  · rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk]; exact hFR_P s _

theorem anchor_sign_invariant_of {S : SymmetryClass} (z : Circle) (i : Fin 3)
    (hne : ∀ H : GappedSymmLoop S, blochVec (H.toContinuousMap z) i ≠ 0)
    {H₀ H₁ : GappedSymmLoop S} (h : GappedSymmHomotopic S H₀ H₁) :
    realSignUnit (blochVec (H₀.toContinuousMap z) i) =
      realSignUnit (blochVec (H₁.toContinuousMap z) i) := by
  obtain ⟨F⟩ := (gappedSymmHomotopic_iff H₀ H₁).mp h
  have h0 := continuous_ne_zero_sign_eq ((continuous_apply i).comp (continuous_blochVec.comp
    (F.continuous.comp (continuous_id.prodMk continuous_const))))
    fun s ↦ hne ⟨F.curry s, (F.prop s).1, (F.prop s).2⟩
  dsimp at h0
  rw [show F (0, z) = H₀.toContinuousMap z from F.map_zero_left z,
    show F (1, z) = H₁.toContinuousMap z from F.map_one_left z] at h0; exact h0

/-- Select between `a` (`u = 1`) and `b` (`u = -1`) indexed by `u : ℤˣ`. -/
noncomputable def unitSelect {α : Type*} (a b : α) (u : ℤˣ) : α := if u = 1 then a else b

@[simp] theorem unitSelect_one {α : Type*} (a b : α) : unitSelect a b 1 = a := by simp [unitSelect]

@[simp] theorem unitSelect_neg_one {α : Type*} (a b : α) : unitSelect a b (-1) = b := by
  simp [unitSelect, show (-1 : ℤˣ) ≠ 1 by decide]

private noncomputable def unitClassEquiv {S : SymmetryClass} (rep : GappedSymmLoop S)
    (h : ∀ H : GappedSymmLoop S, GappedSymmHomotopic S H rep) : HomotopyPhaseClass S ≃ Unit where
  toFun _ := (); invFun _ := HomotopyPhaseClass.mk rep
  left_inv q := by induction q using HomotopyPhaseClass.ind with
    | h H => exact (HomotopyPhaseClass.mk_eq_mk_iff.mpr (h H)).symm
  right_inv _ := rfl

/-- Equivalence `HomotopyPhaseClass S ≃ ℤˣ` from a homotopy invariant `inv` and representatives
`rep`. -/
noncomputable def twoClassEquiv {S : SymmetryClass}
    (inv : GappedSymmLoop S → ℤˣ) (hInv : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → inv H₀ = inv H₁)
    (rep : ℤˣ → GappedSymmLoop S) (hRep : ∀ u, inv (rep u) = u)
    (hHom : ∀ H, GappedSymmHomotopic S H (rep (inv H))) : HomotopyPhaseClass S ≃ ℤˣ where
  toFun := HomotopyPhaseClass.lift inv hInv; invFun u := HomotopyPhaseClass.mk (rep u)
  left_inv q := by induction q using HomotopyPhaseClass.ind with
    | h H => rw [HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.mk_eq_mk_iff]
             exact gappedSymmHomotopic_symm (hHom H)
  right_inv u := by simp [hRep]

@[simp] theorem twoClassEquiv_apply {S : SymmetryClass}
    (inv : GappedSymmLoop S → ℤˣ) (hInv : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → inv H₀ = inv H₁)
    (rep : ℤˣ → GappedSymmLoop S) (hRep : ∀ u, inv (rep u) = u)
    (hHom : ∀ H, GappedSymmHomotopic S H (rep (inv H))) (H : GappedSymmLoop S) :
    twoClassEquiv inv hInv rep hRep hHom (HomotopyPhaseClass.mk H) = inv H := by
  unfold twoClassEquiv; simp

@[simp] theorem twoClassEquiv_symm_apply {S : SymmetryClass}
    (inv : GappedSymmLoop S → ℤˣ) (hInv : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → inv H₀ = inv H₁)
    (rep : ℤˣ → GappedSymmLoop S) (hRep : ∀ u, inv (rep u) = u)
    (hHom : ∀ H, GappedSymmHomotopic S H (rep (inv H))) (u : ℤˣ) :
    (twoClassEquiv inv hInv rep hRep hHom).symm u = HomotopyPhaseClass.mk (rep u) := by
  unfold twoClassEquiv; rfl


/-! ### Canonical gapped representatives and constant-loop path bridges -/

/-- Construct a gapped `S`-symmetric Bloch loop from a constant gapped Hermitian matrix `A`
satisfying `S`. -/
noncomputable def constGappedSymmLoop (S : SymmetryClass) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hAg : IsGappedHermitian A) (hAs : SatisfiesSymmetry S (constBlochLoop A)) :
    GappedSymmLoop S := ⟨constBlochLoop A, isGappedBlochLoop_constBlochLoop.mpr hAg, hAs⟩

theorem constGappedSymmLoop_toContinuousMap (S : SymmetryClass) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hAg : IsGappedHermitian A) (hAs : SatisfiesSymmetry S (constBlochLoop A)) :
    (constGappedSymmLoop S A hAg hAs).toContinuousMap = constBlochLoop A := by
  unfold constGappedSymmLoop; rfl

@[simp]
theorem constGappedSymmLoop_apply (S : SymmetryClass) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hAg : IsGappedHermitian A) (hAs : SatisfiesSymmetry S (constBlochLoop A)) (z : Circle) :
    (constGappedSymmLoop S A hAg hAs).toContinuousMap z = A := by unfold constGappedSymmLoop; simp

/-- The constant representative `σ_z` as a `GappedSymmLoop S`. -/
noncomputable def sigmaZGappedLoop (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop sigmaZ)) : GappedSymmLoop S :=
  constGappedSymmLoop S sigmaZ isGappedHermitian_sigmaZ hS
@[simp] theorem sigmaZGappedLoop_toContinuousMap (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop sigmaZ)) :
    (sigmaZGappedLoop S hS).toContinuousMap = constBlochLoop sigmaZ := by
  unfold sigmaZGappedLoop; exact constGappedSymmLoop_toContinuousMap ..

/-- The constant representative `-σ_z` as a `GappedSymmLoop S`. -/
noncomputable def negSigmaZGappedLoop (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop (-sigmaZ))) : GappedSymmLoop S :=
  constGappedSymmLoop S (-sigmaZ) (isGappedHermitian_neg.mpr isGappedHermitian_sigmaZ) hS
@[simp] theorem negSigmaZGappedLoop_toContinuousMap (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop (-sigmaZ))) :
    (negSigmaZGappedLoop S hS).toContinuousMap = constBlochLoop (-sigmaZ) := by
  unfold negSigmaZGappedLoop; exact constGappedSymmLoop_toContinuousMap ..

/-- The constant representative `σ_x` as a `GappedSymmLoop S`. -/
noncomputable def sigmaXGappedLoop (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop sigmaX)) : GappedSymmLoop S :=
  constGappedSymmLoop S sigmaX isGappedHermitian_sigmaX hS
@[simp] theorem sigmaXGappedLoop_toContinuousMap (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop sigmaX)) :
    (sigmaXGappedLoop S hS).toContinuousMap = constBlochLoop sigmaX := by
  unfold sigmaXGappedLoop; exact constGappedSymmLoop_toContinuousMap ..

/-- The constant representative `-σ_x` as a `GappedSymmLoop S`. -/
noncomputable def negSigmaXGappedLoop (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop (-sigmaX))) : GappedSymmLoop S :=
  constGappedSymmLoop S (-sigmaX) (isGappedHermitian_neg.mpr isGappedHermitian_sigmaX) hS
@[simp] theorem negSigmaXGappedLoop_toContinuousMap (S : SymmetryClass)
    (hS : SatisfiesSymmetry S (constBlochLoop (-sigmaX))) :
    (negSigmaXGappedLoop S hS).toContinuousMap = constBlochLoop (-sigmaX) := by
  unfold negSigmaXGappedLoop; exact constGappedSymmLoop_toContinuousMap ..

/-- The winding representative `R_n` (`windingMatrix n`) as a `GappedSymmLoop S`. -/
noncomputable def windingMatrixGappedLoop (S : SymmetryClass) (n : ℤ)
    (hS : SatisfiesSymmetry S (windingMatrix n)) : GappedSymmLoop S :=
  ⟨windingMatrix n, isGappedBlochLoop_windingMatrix n, hS⟩
@[simp] theorem windingMatrixGappedLoop_toContinuousMap (S : SymmetryClass) (n : ℤ)
    (hS : SatisfiesSymmetry S (windingMatrix n)) :
    (windingMatrixGappedLoop S n hS).toContinuousMap = windingMatrix n := by
  unfold windingMatrixGappedLoop; rfl

/-- The negated winding representative `-R_n` as a `GappedSymmLoop S`. -/
noncomputable def negWindingMatrixGappedLoop (S : SymmetryClass) (n : ℤ)
    (hS : SatisfiesSymmetry S (-windingMatrix n)) : GappedSymmLoop S :=
  ⟨-windingMatrix n, (isGappedBlochLoop_def _).mpr fun z ↦
    isGappedHermitian_neg.mpr (isGappedHermitian_windingMatrix n z), hS⟩
@[simp] theorem negWindingMatrixGappedLoop_toContinuousMap (S : SymmetryClass) (n : ℤ)
    (hS : SatisfiesSymmetry S (-windingMatrix n)) :
    (negWindingMatrixGappedLoop S n hS).toContinuousMap = -windingMatrix n := by
  unfold negWindingMatrixGappedLoop; rfl

/-- A constant Pauli loop `constBlochLoop (TauCeti.pauli x)` satisfies `Θ_+` iff `x 1 = 0`. -/
theorem satisfiesSymmetry_constBlochLoop_pauli_thetaPlus (x : Fin 3 → ℝ) :
    SatisfiesSymmetry .thetaPlus (constBlochLoop (TauCeti.pauli x)) ↔ x 1 = 0 := by
  rw [satisfiesSymmetry_thetaPlus_iff (isHermitian_const (TauCeti.isHermitian_pauli x))]
  simp only [constBlochLoop_apply, blochVec_pauli, traceHalf_pauli]
  exact ⟨fun h ↦ by linarith [(h 1).2.1], fun h1 _ ↦ ⟨trivial, by linarith, trivial, trivial⟩⟩

private lemma satisfiesSymmetry_constPauli_cMinus (x : Fin 3 → ℝ) :
    SatisfiesSymmetry .cMinus (constBlochLoop (TauCeti.pauli x)) := by
  rw [satisfiesSymmetry_cMinus_iff (isHermitian_const (TauCeti.isHermitian_pauli x))]; intro z; simp

/-- `constBlochLoop sigmaZ` satisfies `Θ_+`. -/
theorem satisfiesSymmetry_sigmaZ_thetaPlus :
    SatisfiesSymmetry .thetaPlus (constBlochLoop sigmaZ) := by
  rw [sigmaZ_def, satisfiesSymmetry_constBlochLoop_pauli_thetaPlus]; simp

/-- `constBlochLoop sigmaZ` satisfies `C_-`. -/
theorem satisfiesSymmetry_sigmaZ_cMinus : SatisfiesSymmetry .cMinus (constBlochLoop sigmaZ) := by
  rw [sigmaZ_def]; exact satisfiesSymmetry_constPauli_cMinus _

private lemma satisfiesSymmetry_cPlus_or_bondRefl_of {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian)
    (hvec : ∀ z, blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
      blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧ blochVec (H z) 2 = -blochVec (H z⁻¹) 2)
    (htr : ∀ z, traceHalf (H z) = 0) : SatisfiesSymmetry S H := by
  rcases hS with rfl | rfl
  · exact (satisfiesSymmetry_cPlus_iff hH).mpr fun z ↦
      ⟨(hvec z).1, (hvec z).2.1, (hvec z).2.2, by rw [htr z, htr z⁻¹]; ring⟩
  · exact (satisfiesSymmetry_bondRefl_iff hH).mpr fun z ↦
      ⟨(hvec z).1, (hvec z).2.1, (hvec z).2.2, by rw [htr z, htr z⁻¹]⟩
private lemma satisfiesSymmetry_winding_cb {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) (n : ℤ) : SatisfiesSymmetry S (windingMatrix n) :=
  satisfiesSymmetry_cPlus_or_bondRefl_of hS (isHermitian_windingMatrix n)
    (fun z ↦ by obtain ⟨k, rfl⟩ := Circle.exp_surjective z; simp [← Circle.exp_neg])
    (fun _ ↦ by simp [traceHalf_def])
private lemma satisfiesSymmetry_negWinding_cb {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) (n : ℤ) : SatisfiesSymmetry S (-windingMatrix n) :=
  satisfiesSymmetry_cPlus_or_bondRefl_of hS (fun z ↦ (isHermitian_windingMatrix n z).neg)
    (fun z ↦ by obtain ⟨k, rfl⟩ := Circle.exp_surjective z; simp [← Circle.exp_neg])
    (fun _ ↦ by simp [traceHalf_def])
private lemma satisfiesSymmetry_constSigmaX_cb {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) : SatisfiesSymmetry S (constBlochLoop sigmaX) :=
  satisfiesSymmetry_cPlus_or_bondRefl_of hS (isHermitian_const isHermitian_sigmaX)
    (fun _ ↦ by simp [sigmaX_def]) (fun _ ↦ by simp [sigmaX_def])
private lemma satisfiesSymmetry_constNegSigmaX_cb {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) : SatisfiesSymmetry S (constBlochLoop (-sigmaX)) :=
  satisfiesSymmetry_cPlus_or_bondRefl_of hS (isHermitian_const isHermitian_sigmaX.neg)
    (fun _ ↦ by simp [sigmaX_def, neg_pauli]) (fun _ ↦ by simp [sigmaX_def, neg_pauli])

/-- `constBlochLoop sigmaX` satisfies `C_+`. -/
theorem satisfiesSymmetry_sigmaX_cPlus : SatisfiesSymmetry .cPlus (constBlochLoop sigmaX) :=
  satisfiesSymmetry_constSigmaX_cb (Or.inl rfl)
/-- `constBlochLoop (-sigmaX)` satisfies `C_+`. -/
theorem satisfiesSymmetry_negSigmaX_cPlus : SatisfiesSymmetry .cPlus (constBlochLoop (-sigmaX)) :=
  satisfiesSymmetry_constNegSigmaX_cb (Or.inl rfl)
/-- `windingMatrix n` satisfies `C_+` for all `n : ℤ`. -/
theorem satisfiesSymmetry_windingMatrix_cPlus (n : ℤ) :
    SatisfiesSymmetry .cPlus (windingMatrix n) := satisfiesSymmetry_winding_cb (Or.inl rfl) n
/-- `-windingMatrix n` satisfies `C_+` for all `n : ℤ`. -/
theorem satisfiesSymmetry_negWindingMatrix_cPlus (n : ℤ) :
    SatisfiesSymmetry .cPlus (-windingMatrix n) := satisfiesSymmetry_negWinding_cb (Or.inl rfl) n
/-- `constBlochLoop sigmaX` satisfies `B`. -/
theorem satisfiesSymmetry_sigmaX_bondRefl : SatisfiesSymmetry .bondRefl (constBlochLoop sigmaX) :=
  satisfiesSymmetry_constSigmaX_cb (Or.inr rfl)
/-- `constBlochLoop (-sigmaX)` satisfies `B`. -/
theorem satisfiesSymmetry_negSigmaX_bondRefl :
    SatisfiesSymmetry .bondRefl (constBlochLoop (-sigmaX)) :=
  satisfiesSymmetry_constNegSigmaX_cb (Or.inr rfl)
/-- `windingMatrix n` satisfies `B` for all `n : ℤ`. -/
theorem satisfiesSymmetry_windingMatrix_bondRefl (n : ℤ) :
    SatisfiesSymmetry .bondRefl (windingMatrix n) := satisfiesSymmetry_winding_cb (Or.inr rfl) n
/-- `-windingMatrix n` satisfies `B` for all `n : ℤ`. -/
theorem satisfiesSymmetry_negWindingMatrix_bondRefl (n : ℤ) :
    SatisfiesSymmetry .bondRefl (-windingMatrix n) :=
  satisfiesSymmetry_negWinding_cb (Or.inr rfl) n

/-- `constBlochLoop sigmaZ` satisfies `S`. -/
theorem satisfiesSymmetry_sigmaZ_siteRefl :
    SatisfiesSymmetry .siteRefl (constBlochLoop sigmaZ) := by
  rw [satisfiesSymmetry_siteRefl_iff (isHermitian_const isHermitian_sigmaZ)]; simp [sigmaZ_def]
/-- `constBlochLoop (-sigmaZ)` satisfies `S`. -/
theorem satisfiesSymmetry_negSigmaZ_siteRefl :
    SatisfiesSymmetry .siteRefl (constBlochLoop (-sigmaZ)) := by
  rw [satisfiesSymmetry_siteRefl_iff (isHermitian_const isHermitian_sigmaZ.neg)]
  simp [sigmaZ_def, neg_pauli]
/-- `constBlochLoop sigmaZ` satisfies `S ∧ Θ_+`. -/
theorem satisfiesSymmetry_sigmaZ_siteAndThetaPlus :
    SatisfiesSymmetry .siteAndThetaPlus (constBlochLoop sigmaZ) :=
  (satisfiesSymmetry_siteAndThetaPlus _).mpr
    ⟨satisfiesSymmetry_sigmaZ_siteRefl, satisfiesSymmetry_sigmaZ_thetaPlus⟩
/-- `constBlochLoop (-sigmaZ)` satisfies `S ∧ Θ_+`. -/
theorem satisfiesSymmetry_negSigmaZ_siteAndThetaPlus :
    SatisfiesSymmetry .siteAndThetaPlus (constBlochLoop (-sigmaZ)) :=
  (satisfiesSymmetry_siteAndThetaPlus _).mpr ⟨satisfiesSymmetry_negSigmaZ_siteRefl, by
    rw [sigmaZ_def, neg_pauli, satisfiesSymmetry_constBlochLoop_pauli_thetaPlus]; simp⟩

/-- Any two points on `S²` are connected by a continuous path on `S²`. -/
theorem path_between_sphere_points
    (x₀ x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Nonempty (Path x₀ x₁) := by
  have := simplyConnected_sphere; exact ⟨PathConnectedSpace.somePath x₀ x₁⟩

/-- Any two points on the `x-z` equator `y = 0` of `S²` are connected by a continuous path in
`S²` staying inside the `x-z` plane. -/
theorem path_between_equator_points (x₀ x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx₀ : x₀.1 1 = 0) (hx₁ : x₁.1 1 = 0) :
    ∃ γ : Path x₀ x₁, ∀ s : unitInterval, (γ s).1 1 = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := (Complex.norm_eq_one_iff _).mp (norm_xz_eq_one x₀ hx₀)
  obtain ⟨θ₁, hθ₁⟩ := (Complex.norm_eq_one_iff _).mp (norm_xz_eq_one x₁ hx₁)
  let α : unitInterval → ℝ := fun s ↦ (1 - (s : ℝ)) * θ₀ + (s : ℝ) * θ₁
  have hα : Continuous α := ((continuous_const.sub continuous_subtype_val).mul
    continuous_const).add (continuous_subtype_val.mul continuous_const)
  have hpt (θ : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hx1 : x.1 1 = 0)
      (hθ : Complex.exp ((θ : ℂ) * I) = (x.1 0 : ℂ) + (x.1 2 : ℂ) * I) :
      (⟨WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ], mem_sphere_of_sq_sum
        (by simp [Real.cos_sq_add_sin_sq])⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = x := by
    ext i; fin_cases i
    · simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hθ
    · simpa using hx1.symm
    · simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hθ
  refine ⟨{
    toFun := fun s ↦ ⟨WithLp.toLp 2 ![Real.cos (α s), 0, Real.sin (α s)],
      mem_sphere_of_sq_sum (by simp [Real.cos_sq_add_sin_sq])⟩
    continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_vec3
      (Real.continuous_cos.comp hα) continuous_const (Real.continuous_sin.comp hα))) _
    source' := hpt (α 0) x₀ hx₀ (by simpa [α] using hθ₀)
    target' := hpt (α 1) x₁ hx₁ (by simpa [α] using hθ₁) }, fun _ ↦ by simp⟩

/-- Two constant gapped `S`-symmetric loops are `S`-homotopic whenever a path on `S²` connects
their unit Bloch vectors while preserving `SatisfiesSymmetry S`. -/
theorem sphereEquivPoint_homotopic {S : SymmetryClass} {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₀ : IsGappedHermitian A₀) (hs₀ : SatisfiesSymmetry S (constBlochLoop A₀))
    (h₁ : IsGappedHermitian A₁) (hs₁ : SatisfiesSymmetry S (constBlochLoop A₁))
    (γ : Path (unitBlochVec A₀ h₀) (unitBlochVec A₁ h₁))
    (hγ : ∀ s : unitInterval, SatisfiesSymmetry S
      (constBlochLoop (TauCeti.pauli (WithLp.ofLp (γ s : EuclideanSpace ℝ (Fin 3)))))) :
    GappedSymmHomotopic S (constGappedSymmLoop S A₀ h₀ hs₀) (constGappedSymmLoop S A₁ h₁ hs₁) := by
  refine gappedSymmHomotopic_of_blochVec_homotopy
    ⟨fun p ↦ WithLp.ofLp (γ p.1 : EuclideanSpace ℝ (Fin 3)), (PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))⟩
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ ne_zero_of_mem_sphere) fun s ↦ ?_
  convert hγ s using 1; ext z; simp

/-! ### Section 4.1: No symmetry (`None`) -/

/-- Every gapped Bloch loop without symmetry constraints is homotopic to `σ_z`. -/
theorem gappedSymmHomotopic_none_sigmaZ (H : GappedSymmLoop .none) :
    GappedSymmHomotopic .none H
      (sigmaZGappedLoop .none ((satisfiesSymmetry_none _).mpr trivial)) := by
  let x₀ := unitBlochVec (H.toContinuousMap 1) (H.gapped 1)
  let p : Path x₀ x₀ :=
    { toFun := fun t ↦ unitBlochVec (H.toContinuousMap (TauCeti.unitToCircle t)) (H.gapped _)
      continuous_toFun := Continuous.subtype_mk ((continuous_unitBlochVec
        H.toContinuousMap.continuous H.gapped).comp TauCeti.unitToCircle.continuous) _
      source' := by simp [x₀, TauCeti.unitToCircle_zero]
      target' := by simp [x₀, TauCeti.unitToCircle_one] }
  obtain ⟨F⟩ := simplyConnected_sphere.paths_homotopic p (Path.refl x₀)
  let constX₀ := constGappedSymmLoop .none (TauCeti.pauli (WithLp.ofLp x₀.1))
    (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere) ((satisfiesSymmetry_none _).mpr trivial)
  have h1 : GappedSymmHomotopic .none (unitBlochLoop H) constX₀ := (gappedSymmHomotopic_iff _ _).mpr
    (descendHomotopyWithToCircle
      ⟨fun q ↦ TauCeti.pauli (WithLp.ofLp (F q : EuclideanSpace ℝ (Fin 3))), continuous_pauli_comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp F.continuous))⟩
      (fun s ↦ by dsimp; rw [F.source s, F.target s]) (fun t ↦ by simp [p])
      (fun t ↦ by simp [constX₀]) fun s ↦ ⟨(isGappedBlochLoop_def _).mpr fun z ↦ by
        obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
        rw [descendToCircle_unitToCircle]; exact isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere,
        (satisfiesSymmetry_none _).mpr trivial⟩)
  obtain ⟨γ⟩ := path_between_sphere_points x₀ zNorthSphere
  exact gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H)
    (gappedSymmHomotopic_trans h1 (sphereEquivPoint_homotopic (S := .none)
      (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere) ((satisfiesSymmetry_none _).mpr trivial)
      isGappedHermitian_sigmaZ ((satisfiesSymmetry_none _).mpr trivial)
      (γ.cast (unitBlochVec_pauli_sphere x₀) unitBlochVec_sigmaZ)
      (fun _ ↦ (satisfiesSymmetry_none _).mpr trivial)))

/-- Any two gapped constant Bloch loops are homotopic in symmetry class `.none`. -/
theorem constBlochLoop_none_homotopic {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsGappedHermitian A) (hB : IsGappedHermitian B) :
    GappedSymmHomotopic .none
      (constGappedSymmLoop .none A hA ((satisfiesSymmetry_none _).mpr trivial))
      (constGappedSymmLoop .none B hB ((satisfiesSymmetry_none _).mpr trivial)) :=
  gappedSymmHomotopic_trans (gappedSymmHomotopic_none_sigmaZ _)
    (gappedSymmHomotopic_symm (gappedSymmHomotopic_none_sigmaZ _))

/-- Equivalence `HomotopyPhaseClass .none ≃ Unit`. -/
noncomputable def equiv_homotopyPhaseClass_none : HomotopyPhaseClass .none ≃ Unit :=
  unitClassEquiv (sigmaZGappedLoop .none ((satisfiesSymmetry_none _).mpr trivial))
    gappedSymmHomotopic_none_sigmaZ

/-- `HomotopyPhaseClass .none` has a unique equivalence class. -/
noncomputable instance instUniqueHomotopyPhaseClassNone : Unique (HomotopyPhaseClass .none) :=
  equiv_homotopyPhaseClass_none.unique

/-! ### Section 4.2: Bosonic time-reversal symmetry (`Θ_+`) -/

private noncomputable def rotY (θ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * Real.cos θ - v 2 * Real.sin θ, v 1, v 0 * Real.sin θ + v 2 * Real.cos θ]
private lemma continuous_rotY {X : Type*} [TopologicalSpace X]
    {θ : X → ℝ} (hθ : Continuous θ) {v : X → Fin 3 → ℝ} (hv : Continuous v) :
    Continuous fun p ↦ rotY (θ p) (v p) :=
  continuous_vec3 ((((continuous_apply 0).comp hv).mul (Real.continuous_cos.comp hθ)).sub
      (((continuous_apply 2).comp hv).mul (Real.continuous_sin.comp hθ)))
    ((continuous_apply 1).comp hv)
    ((((continuous_apply 0).comp hv).mul (Real.continuous_sin.comp hθ)).add
      (((continuous_apply 2).comp hv).mul (Real.continuous_cos.comp hθ)))
private lemma rotY_zero (v : Fin 3 → ℝ) : rotY 0 v = v := by ext i; fin_cases i <;> simp [rotY]
private lemma rotY_sq_sum (θ : ℝ) (v : Fin 3 → ℝ) :
    rotY θ v 0 ^ 2 + rotY θ v 1 ^ 2 + rotY θ v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  dsimp [rotY]; linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq θ
private lemma rotY_ne_zero (θ : ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) : rotY θ v ≠ 0 :=
  fun h ↦ hv (fin3_eq_zero_of_sq_sum_eq_zero (by rw [← rotY_sq_sum θ v, h]; simp))
private def reflectY (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, -v 1, v 2]
private lemma continuous_reflectY : Continuous reflectY :=
  continuous_vec3 (continuous_apply 0) (continuous_apply 1).neg (continuous_apply 2)
private lemma reflectY_invol (v : Fin 3 → ℝ) : reflectY (reflectY v) = v := by
  ext i; fin_cases i <;> simp [reflectY]
private lemma reflectY_eq_self {v : Fin 3 → ℝ} (hv : v 1 = 0) : reflectY v = v := by
  ext i; fin_cases i <;> [rfl; simp [reflectY, hv]; rfl]

/-- Every gapped `Θ_+`-symmetric Bloch loop is `Θ_+`-homotopic to `σ_z`. -/
theorem gappedSymmHomotopic_thetaPlus_sigmaZ (H : GappedSymmLoop .thetaPlus) :
    GappedSymmHomotopic .thetaPlus H
      (sigmaZGappedLoop .thetaPlus satisfiesSymmetry_sigmaZ_thetaPlus) := by
  let x₀ := unitBlochVec (H.toContinuousMap 1) (H.gapped 1)
  let x₁ := unitBlochVec (H.toContinuousMap (-1)) (H.gapped (-1))
  have hx_y (z : Circle) (hz : z⁻¹ = z) : blochVec (H.toContinuousMap z) 1 = 0 := by
    have htp := (satisfiesSymmetry_thetaPlus_iff fun w ↦ (H.gapped w).isHermitian).mp H.satisfies z
    rw [hz] at htp; linarith [htp.2.1]
  have hx₀_y : x₀.1 1 = 0 := by simp [x₀, coe_unitBlochVec, hx_y 1 inv_one]
  have hx₁_y : x₁.1 1 = 0 := by simp [x₁, coe_unitBlochVec, hx_y (-1) (by rw [inv_neg, inv_one])]
  let w₀ : ℂ := (x₀.1 0 : ℂ) + (x₀.1 2 : ℂ) * I; let w₁ : ℂ := (x₁.1 0 : ℂ) + (x₁.1 2 : ℂ) * I
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff (w₀ / w₁)).mp
    (by rw [norm_div, norm_xz_eq_one x₀ hx₀_y, norm_xz_eq_one x₁ hx₁_y, div_one])
  have hrot_eq : rotY φ (WithLp.ofLp x₁.1) = WithLp.ofLp x₀.1 := by
    have hmul : Complex.exp ((φ : ℂ) * I) * w₁ = w₀ := by
      rw [hφ, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by
        rw [norm_xz_eq_one x₁ hx₁_y]; exact one_ne_zero))]
    have hrot_c : (rotY φ (WithLp.ofLp x₁.1) 0 : ℂ) + (rotY φ (WithLp.ofLp x₁.1) 2 : ℂ) * I =
        Complex.exp ((φ : ℂ) * I) * w₁ := by
      dsimp [rotY, w₁]; rw [Complex.exp_ofReal_mul_I]; apply Complex.ext <;> simp <;> ring
    rw [← hrot_c] at hmul; ext i; fin_cases i <;>
      [simpa [w₀] using congrArg Complex.re hmul; simpa [rotY, hx₀_y] using hx₁_y;
       simpa [w₀] using congrArg Complex.im hmul]
  let FR1 : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ) :=
    ⟨fun p ↦ rotY ((p.1 : ℝ) * (p.2.1 / Real.pi) * φ)
        (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp p.2.1))),
      continuous_rotY (((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).div_const Real.pi)).mul continuous_const)
        (continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
          (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_snd))))⟩
  let pMid : Path x₀ x₀ :=
    { toFun := fun t ↦ ⟨WithLp.toLp 2 (rotY ((t : ℝ) * φ)
          (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (Real.pi * (t : ℝ)))))),
        mem_sphere_of_sq_sum (by rw [rotY_sq_sum]; exact sq_sum_blochVec_unitBlochLoop H _)⟩
      continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_rotY (continuous_subtype_val.mul continuous_const)
          (continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
            (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))))) _
      source' := by ext i; simp [rotY_zero, x₀, coe_unitBlochVec]
      target' := by ext i; dsimp; rw [one_mul, mul_one, circle_exp_pi, show blochVec
        ((unitBlochLoop H).toContinuousMap (-1)) = WithLp.ofLp x₁.1 by
          ext j; simp [x₁, coe_unitBlochVec], hrot_eq] }
  obtain ⟨G⟩ := simplyConnected_sphere.paths_homotopic pMid (Path.refl x₀)
  let FR2 := pathHomotopyToIccZeroPi G
  have hmatch (k : Set.Icc (0 : ℝ) Real.pi) : FR1 (1, k) = FR2 (0, k) := by
    dsimp [FR1, FR2, pathHomotopyToIccZeroPi]; rw [G.apply_zero]
    simp [pMid, iccZeroPiToUnit, mul_div_cancel₀ _ Real.pi_pos.ne']
  let FR := concatHomotopyIccZeroPi FR1 FR2 hmatch
  let constX₀ := constGappedSymmLoop .thetaPlus (TauCeti.pauli (WithLp.ofLp x₀.1))
    (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere)
    ((satisfiesSymmetry_constBlochLoop_pauli_thetaPlus _).mpr hx₀_y)
  have h1_const : GappedSymmHomotopic .thetaPlus H constX₀ :=
    gappedSymmHomotopic_of_iccZeroPi_homotopy reflectY continuous_reflectY reflectY_invol
      (by simp [reflectY]) (fun _ ↦ True) (fun _ _ ↦ trivial)
      (fun _ hH ht hs _ ↦ (satisfiesSymmetry_thetaPlus_iff hH).mpr fun z ↦
        ⟨congrFun (hs z) 0, congrFun (hs z) 1, congrFun (hs z) 2, by rw [ht z, ht z⁻¹]⟩)
      (fun H' z ↦ by
        obtain ⟨h0, h1, h2, _⟩ := (satisfiesSymmetry_thetaPlus_iff fun w ↦
          ((unitBlochLoop H').gapped w).isHermitian).mp (unitBlochLoop H').satisfies z
        ext i; fin_cases i <;> [exact h0; exact h1; exact h2]) FR
      (fun s k ↦ by
        rcases concatHomotopyIccZeroPi_cases FR1 FR2 hmatch s k with ⟨_, h | h⟩ <;> rw [h]
        · exact rotY_ne_zero _ (by rw [blochVec_unitBlochLoop]; exact ne_zero_of_mem_sphere)
        · exact ne_zero_of_mem_sphere)
      (fun s ↦ by
        obtain ⟨_, h | h⟩ := concatHomotopyIccZeroPi_cases FR1 FR2 hmatch s _ <;> rw [h]
        · dsimp [FR1]; rw [zero_div, mul_zero, zero_mul, Circle.exp_zero, rotY_zero]
          exact reflectY_eq_self (by rw [blochVec_unitBlochLoop]; exact hx₀_y)
        · dsimp [FR2, pathHomotopyToIccZeroPi]; rw [iccZeroPiToUnit_zero, G.source _]
          exact reflectY_eq_self hx₀_y)
      (fun s ↦ by
        obtain ⟨_, h | h⟩ := concatHomotopyIccZeroPi_cases FR1 FR2 hmatch s _ <;> rw [h]
        · dsimp [FR1]; rw [div_self Real.pi_pos.ne', mul_one, circle_exp_pi]
          exact reflectY_eq_self (show rotY _ _ 1 = 0 by rw [blochVec_unitBlochLoop]; exact hx₁_y)
        · dsimp [FR2, pathHomotopyToIccZeroPi]; rw [iccZeroPiToUnit_pi, G.target _]
          exact reflectY_eq_self hx₀_y)
      (fun _ _ ↦ trivial)
      (fun k ↦ by dsimp [FR]; rw [concatHomotopyIccZeroPi_zero]; simp [FR1, rotY_zero])
      (fun k ↦ by
        dsimp [FR]; rw [concatHomotopyIccZeroPi_one]; dsimp [FR2, pathHomotopyToIccZeroPi]
        rw [G.apply_one, blochVec_unitBlochLoop_of_unit constX₀ (Circle.exp k.1)
          (by simpa [constX₀] using sq_sum_of_mem_sphere (x := x₀))]
        simp [constX₀, x₀, coe_unitBlochVec])
  obtain ⟨γ, hγ⟩ := path_between_equator_points x₀ zNorthSphere hx₀_y (by simp [zNorthSphere])
  exact gappedSymmHomotopic_trans h1_const (sphereEquivPoint_homotopic (S := .thetaPlus)
    (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere)
    ((satisfiesSymmetry_constBlochLoop_pauli_thetaPlus _).mpr hx₀_y)
    isGappedHermitian_sigmaZ satisfiesSymmetry_sigmaZ_thetaPlus
    (γ.cast (unitBlochVec_pauli_sphere x₀) unitBlochVec_sigmaZ)
    (fun s ↦ (satisfiesSymmetry_constBlochLoop_pauli_thetaPlus _).mpr (hγ s)))

/-- Equivalence `HomotopyPhaseClass .thetaPlus ≃ Unit`. -/
noncomputable def equiv_homotopyPhaseClass_thetaPlus : HomotopyPhaseClass .thetaPlus ≃ Unit :=
  unitClassEquiv (sigmaZGappedLoop .thetaPlus satisfiesSymmetry_sigmaZ_thetaPlus)
    gappedSymmHomotopic_thetaPlus_sigmaZ

/-- `HomotopyPhaseClass .thetaPlus` has a unique equivalence class. -/
noncomputable instance instUniqueHomotopyPhaseClassThetaPlus :
    Unique (HomotopyPhaseClass .thetaPlus) := equiv_homotopyPhaseClass_thetaPlus.unique

/-! ### Section 3.1.2: Fermionic time-reversal symmetry (`Θ_-`) -/

/-- No gapped Bloch loop satisfies fermionic time-reversal symmetry `Θ_-`. -/
theorem isEmpty_gappedSymmLoop_thetaMinus : IsEmpty (GappedSymmLoop .thetaMinus) := by
  refine ⟨fun H ↦ general_thetaMinus_not_gapped sigmaY_mem_unitaryGroup transpose_sigmaY
    H.toContinuousMap (fun z ↦ ?_) H.isGapped⟩
  rw [antiunitaryConj_def, star_sigmaY]; exact (satisfiesSymmetry_thetaMinus _).mp H.satisfies z

/-- The homotopy phase quotient `HomotopyPhaseClass .thetaMinus` is empty. -/
theorem isEmpty_homotopyPhaseClass_thetaMinus : IsEmpty (HomotopyPhaseClass .thetaMinus) :=
  ⟨fun q ↦ by
    induction q using HomotopyPhaseClass.ind with
    | h H => exact isEmpty_gappedSymmLoop_thetaMinus.false H⟩

/-! ### Sections 4.3.1 & 4.4: Particle-hole `C_+` and bond reflection `B` -/

private def reflectYZ (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, -v 1, -v 2]
private lemma continuous_reflectYZ : Continuous reflectYZ :=
  continuous_vec3 (continuous_apply 0) (continuous_apply 1).neg (continuous_apply 2).neg
private lemma reflectYZ_invol (v : Fin 3 → ℝ) : reflectYZ (reflectYZ v) = v := by
  ext i; fin_cases i <;> simp [reflectYZ]
private lemma reflectYZ_eq_self {v : Fin 3 → ℝ} (h1 : v 1 = 0) (h2 : v 2 = 0) :
    reflectYZ v = v := by ext i; fin_cases i <;> simp [reflectYZ, h1, h2]

private lemma unitBlochVec_axis_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsGappedHermitian A)
    (i : Fin 3) (hzero : ∀ j ≠ i, blochVec A j = 0) :
    blochVec A i ≠ 0 ∧ (unitBlochVec A hA).1 i = (if 0 ≤ blochVec A i then (1 : ℝ) else -1) ∧
      ∀ j ≠ i, (unitBlochVec A hA).1 j = 0 := by
  have hi : blochVec A i ≠ 0 :=
    fun h0 ↦ hA.blochVec_ne_zero (funext fun j ↦ if hj : j = i then hj ▸ h0 else hzero j hj)
  have hsq : ‖blochVecL2 A‖ ^ 2 = |blochVec A i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ absurd (Finset.mem_univ i) h), Real.norm_eq_abs, blochVecL2_apply]
  have hn : ‖blochVecL2 A‖ = |blochVec A i| := by
    nlinarith [norm_nonneg (blochVecL2 A), abs_nonneg (blochVec A i)]
  refine ⟨hi, ?_, fun j hj ↦ by simp [coe_unitBlochVec, hzero j hj]⟩
  rw [coe_unitBlochVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, blochVecL2_apply, hn]
  split_ifs with h0
  · rw [abs_of_pos (lt_of_le_of_ne h0 hi.symm), inv_mul_cancel₀ hi]
  · rw [abs_of_neg (lt_of_not_ge h0), inv_neg, neg_mul, inv_mul_cancel₀ hi]

private lemma cPlus_bondRefl_anchor_yz_zero {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) (hSat : SatisfiesSymmetry S H)
    {z : Circle} (hz : z⁻¹ = z) : blochVec (H z) 1 = 0 ∧ blochVec (H z) 2 = 0 := by
  rcases hS with rfl | rfl
  · have hc := (satisfiesSymmetry_cPlus_iff hH).mp hSat z; rw [hz] at hc
    exact ⟨by linarith [hc.2.1], by linarith [hc.2.2.1]⟩
  · have hb := (satisfiesSymmetry_bondRefl_iff hH).mp hSat z; rw [hz] at hb
    exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩

private lemma cPlus_bondRefl_homotopic_of_sign_eq {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) {H₀ H₁ : GappedSymmLoop S}
    (h1 : realSignUnit (blochVec (H₀.toContinuousMap 1) 0) =
      realSignUnit (blochVec (H₁.toContinuousMap 1) 0))
    (hneg1 : realSignUnit (blochVec (H₀.toContinuousMap (-1)) 0) =
      realSignUnit (blochVec (H₁.toContinuousMap (-1)) 0)) : GappedSymmHomotopic S H₀ H₁ := by
  have h_eq (z : Circle) (hz : z⁻¹ = z) (hs : realSignUnit (blochVec (H₀.toContinuousMap z) 0) =
      realSignUnit (blochVec (H₁.toContinuousMap z) 0)) :
      unitBlochVec (H₀.toContinuousMap z) (H₀.gapped z) =
        unitBlochVec (H₁.toContinuousMap z) (H₁.gapped z) := by
    have ax (H : GappedSymmLoop S) := unitBlochVec_axis_eq (H.gapped z) 0 fun j hj ↦ by
      have yz := cPlus_bondRefl_anchor_yz_zero hS (fun w ↦ (H.gapped w).isHermitian) H.satisfies hz
      fin_cases j <;> [exact absurd rfl hj; exact yz.1; exact yz.2]
    have hs' : (if 0 ≤ blochVec (H₀.toContinuousMap z) 0 then (1 : ℝ) else -1) =
        if 0 ≤ blochVec (H₁.toContinuousMap z) 0 then 1 else -1 := by
      unfold realSignUnit at hs; split_ifs at hs ⊢ <;> first | rfl | exact absurd hs (by decide)
    ext i; fin_cases i <;> [exact (ax H₀).2.1.trans (hs'.trans (ax H₁).2.1.symm);
      exact ((ax H₀).2.2 1 (by decide)).trans ((ax H₁).2.2 1 (by decide)).symm;
      exact ((ax H₀).2.2 2 (by decide)).trans ((ax H₁).2.2 2 (by decide)).symm]
  have ha := cPlus_bondRefl_anchor_yz_zero hS (fun w ↦ (H₀.gapped w).isHermitian)
    H₀.satisfies inv_one
  have hb := cPlus_bondRefl_anchor_yz_zero hS (fun w ↦ (H₀.gapped w).isHermitian)
    H₀.satisfies (by rw [inv_neg, inv_one])
  obtain ⟨G⟩ := simplyConnected_sphere.paths_homotopic (halfLoopPath H₀ rfl rfl)
    (halfLoopPath H₁ (h_eq 1 inv_one h1).symm (h_eq (-1) (by rw [inv_neg, inv_one]) hneg1).symm)
  exact gappedSymmHomotopic_of_iccZeroPi_homotopy reflectYZ continuous_reflectYZ reflectYZ_invol
    (by simp [reflectYZ]) (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun _ hH ht hsymm _ ↦ satisfiesSymmetry_cPlus_or_bondRefl_of hS hH (fun z ↦
      ⟨congrFun (hsymm z) 0, congrFun (hsymm z) 1, congrFun (hsymm z) 2⟩) ht)
    (fun H z ↦ by
      rcases hS with rfl | rfl
      · obtain ⟨h0', h1', h2', _⟩ := (satisfiesSymmetry_cPlus_iff fun w ↦
          ((unitBlochLoop H).gapped w).isHermitian).mp (unitBlochLoop H).satisfies z
        ext i; fin_cases i <;> [exact h0'; exact h1'; exact h2']
      · obtain ⟨h0', h1', h2', _⟩ := (satisfiesSymmetry_bondRefl_iff fun w ↦
          ((unitBlochLoop H).gapped w).isHermitian).mp (unitBlochLoop H).satisfies z
        ext i; fin_cases i <;> [exact h0'; exact h1'; exact h2'])
    (pathHomotopyToIccZeroPi G) (fun _ _ ↦ ne_zero_of_mem_sphere)
    (fun s ↦ by dsimp [pathHomotopyToIccZeroPi]; rw [iccZeroPiToUnit_zero, G.source s]
                exact reflectYZ_eq_self (by simp [coe_unitBlochVec, ha.1])
                  (by simp [coe_unitBlochVec, ha.2]))
    (fun s ↦ by dsimp [pathHomotopyToIccZeroPi]; rw [iccZeroPiToUnit_pi, G.target s]
                exact reflectYZ_eq_self (by simp [coe_unitBlochVec, hb.1])
                  (by simp [coe_unitBlochVec, hb.2])) (fun _ _ ↦ trivial)
    (fun k ↦ by dsimp [pathHomotopyToIccZeroPi]; rw [G.apply_zero]; ext i
                simp [halfLoopPath, iccZeroPiToUnit, mul_div_cancel₀ _ Real.pi_pos.ne'])
    (fun k ↦ by dsimp [pathHomotopyToIccZeroPi]; rw [G.apply_one]; ext i
                simp [halfLoopPath, iccZeroPiToUnit, mul_div_cancel₀ _ Real.pi_pos.ne'])

private lemma cPlus_bondRefl_anchorSign_invariant {S : SymmetryClass}
    (hS : S = .cPlus ∨ S = .bondRefl) {H₀ H₁ : GappedSymmLoop S}
    (h : GappedSymmHomotopic S H₀ H₁) : (realSignUnit (blochVec (H₀.toContinuousMap 1) 0),
     realSignUnit (blochVec (H₀.toContinuousMap (-1)) 0)) =
    (realSignUnit (blochVec (H₁.toContinuousMap 1) 0),
     realSignUnit (blochVec (H₁.toContinuousMap (-1)) 0)) := by
  have hne (z : Circle) (hz : z⁻¹ = z) (H : GappedSymmLoop S) :
      blochVec (H.toContinuousMap z) 0 ≠ 0 := (unitBlochVec_axis_eq (H.gapped z) 0 fun j hj ↦ by
    have yz := cPlus_bondRefl_anchor_yz_zero hS (fun w ↦ (H.gapped w).isHermitian) H.satisfies hz
    fin_cases j <;> [exact absurd rfl hj; exact yz.1; exact yz.2]).1
  exact Prod.ext (anchor_sign_invariant_of 1 0 (hne 1 inv_one) h)
    (anchor_sign_invariant_of (-1) 0 (hne (-1) (by rw [inv_neg, inv_one])) h)

private noncomputable def cbRepOfSign {S : SymmetryClass}
    (hsX : SatisfiesSymmetry S (constBlochLoop sigmaX))
    (hsNX : SatisfiesSymmetry S (constBlochLoop (-sigmaX)))
    (hsW : SatisfiesSymmetry S (windingMatrix 1))
    (hsNW : SatisfiesSymmetry S (-windingMatrix 1)) (p : ℤˣ × ℤˣ) : GappedSymmLoop S :=
  unitSelect (unitSelect (sigmaXGappedLoop S hsX) (windingMatrixGappedLoop S 1 hsW) p.2)
    (unitSelect (negWindingMatrixGappedLoop S 1 hsNW) (negSigmaXGappedLoop S hsNX) p.2) p.1
private lemma cbAnchorSign_cbRepOfSign {S : SymmetryClass}
    (hsX : SatisfiesSymmetry S (constBlochLoop sigmaX))
    (hsNX : SatisfiesSymmetry S (constBlochLoop (-sigmaX)))
    (hsW : SatisfiesSymmetry S (windingMatrix 1))
    (hsNW : SatisfiesSymmetry S (-windingMatrix 1)) (p : ℤˣ × ℤˣ) :
    (realSignUnit (blochVec ((cbRepOfSign hsX hsNX hsW hsNW p).toContinuousMap 1) 0),
     realSignUnit (blochVec ((cbRepOfSign hsX hsNX hsW hsNW p).toContinuousMap (-1)) 0)) = p := by
  rcases p with ⟨u, v⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [cbRepOfSign, unitSelect_one, unitSelect_neg_one, sigmaX_def, neg_pauli, realSignUnit]
private noncomputable def fourClassEquiv {S : SymmetryClass} (hS : S = .cPlus ∨ S = .bondRefl)
    (anchorSign : GappedSymmLoop S → ℤˣ × ℤˣ)
    (hInv : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → anchorSign H₀ = anchorSign H₁)
    (hSign : ∀ H, anchorSign H = (realSignUnit (blochVec (H.toContinuousMap 1) 0),
      realSignUnit (blochVec (H.toContinuousMap (-1)) 0)))
    (rep : ℤˣ × ℤˣ → GappedSymmLoop S) (hRep : ∀ p, anchorSign (rep p) = p) :
    HomotopyPhaseClass S ≃ ℤˣ × ℤˣ where
  toFun := HomotopyPhaseClass.lift anchorSign hInv; invFun p := HomotopyPhaseClass.mk (rep p)
  left_inv q := by induction q using HomotopyPhaseClass.ind with | h H =>
    rw [HomotopyPhaseClass.lift_mk, HomotopyPhaseClass.mk_eq_mk_iff]
    have hs := (hSign (rep (anchorSign H))).symm.trans ((hRep (anchorSign H)).trans (hSign H))
    exact cPlus_bondRefl_homotopic_of_sign_eq hS (congrArg Prod.fst hs) (congrArg Prod.snd hs)
  right_inv p := by simp [hRep]
private lemma four_reps_of_equiv {S : SymmetryClass} (e : HomotopyPhaseClass S ≃ ℤˣ × ℤˣ)
    (rep : ℤˣ × ℤˣ → GappedSymmLoop S) (hinv : ∀ p, e.symm p = HomotopyPhaseClass.mk (rep p)) :
    (∀ q, q = HomotopyPhaseClass.mk (rep (1, 1)) ∨ q = HomotopyPhaseClass.mk (rep (-1, -1)) ∨
      q = HomotopyPhaseClass.mk (rep (1, -1)) ∨ q = HomotopyPhaseClass.mk (rep (-1, 1))) ∧
    ([HomotopyPhaseClass.mk (rep (1, 1)), HomotopyPhaseClass.mk (rep (-1, -1)),
      HomotopyPhaseClass.mk (rep (1, -1)), HomotopyPhaseClass.mk (rep (-1, 1))] :
      List (HomotopyPhaseClass S)).Nodup := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · have hq := e.symm_apply_apply q; rcases he : e q with ⟨u, v⟩; rw [he] at hq
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      rw [hinv] at hq <;> [exact Or.inl hq.symm; exact Or.inr (Or.inr (Or.inl hq.symm));
        exact Or.inr (Or.inr (Or.inr hq.symm)); exact Or.inr (Or.inl hq.symm)]
  · have hnd : ([(1, 1), (-1, -1), (1, -1), (-1, 1)] : List (ℤˣ × ℤˣ)).Nodup := by decide
    simpa [hinv] using hnd.map e.symm.injective

/-- The anchoring sign invariant `(sgn x_0, sgn x_π) ∈ ℤˣ × ℤˣ` for `C_+`-symmetric loops. -/
noncomputable def cPlusAnchorSign (H : GappedSymmLoop .cPlus) : ℤˣ × ℤˣ :=
  (realSignUnit (blochVec (H.toContinuousMap 1) 0),
   realSignUnit (blochVec (H.toContinuousMap (-1)) 0))

theorem cPlusAnchorSign_def (H : GappedSymmLoop .cPlus) :
    cPlusAnchorSign H = (realSignUnit (blochVec (H.toContinuousMap 1) 0),
      realSignUnit (blochVec (H.toContinuousMap (-1)) 0)) := by
  unfold cPlusAnchorSign; rfl

/-- Homotopy invariance of `cPlusAnchorSign` under `GappedSymmHomotopic .cPlus`. -/
theorem cPlusAnchorSign_invariant {H₀ H₁ : GappedSymmLoop .cPlus}
    (h : GappedSymmHomotopic .cPlus H₀ H₁) : cPlusAnchorSign H₀ = cPlusAnchorSign H₁ :=
  cPlus_bondRefl_anchorSign_invariant (Or.inl rfl) h

/-- Classification `HomotopyPhaseClass .cPlus ≃ ℤˣ × ℤˣ`. -/
noncomputable def equiv_homotopyPhaseClass_cPlus : HomotopyPhaseClass .cPlus ≃ ℤˣ × ℤˣ :=
  fourClassEquiv (Or.inl rfl) cPlusAnchorSign (fun _ _ h ↦ cPlusAnchorSign_invariant h)
    (fun _ ↦ rfl) (cbRepOfSign satisfiesSymmetry_sigmaX_cPlus satisfiesSymmetry_negSigmaX_cPlus
      (satisfiesSymmetry_windingMatrix_cPlus 1) (satisfiesSymmetry_negWindingMatrix_cPlus 1))
    (cbAnchorSign_cbRepOfSign satisfiesSymmetry_sigmaX_cPlus satisfiesSymmetry_negSigmaX_cPlus
      (satisfiesSymmetry_windingMatrix_cPlus 1) (satisfiesSymmetry_negWindingMatrix_cPlus 1))

@[simp] theorem equiv_homotopyPhaseClass_cPlus_apply (H : GappedSymmLoop .cPlus) :
    equiv_homotopyPhaseClass_cPlus (HomotopyPhaseClass.mk H) = cPlusAnchorSign H := by
  unfold equiv_homotopyPhaseClass_cPlus fourClassEquiv; simp

@[simp] theorem equiv_homotopyPhaseClass_cPlus_symm_apply (p : ℤˣ × ℤˣ) :
    equiv_homotopyPhaseClass_cPlus.symm p = HomotopyPhaseClass.mk (unitSelect
      (unitSelect (sigmaXGappedLoop .cPlus satisfiesSymmetry_sigmaX_cPlus)
        (windingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_windingMatrix_cPlus 1)) p.2)
      (unitSelect (negWindingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_negWindingMatrix_cPlus 1))
        (negSigmaXGappedLoop .cPlus satisfiesSymmetry_negSigmaX_cPlus) p.2) p.1) := by
  unfold equiv_homotopyPhaseClass_cPlus fourClassEquiv cbRepOfSign; rfl

/-- `Fintype` instance on `HomotopyPhaseClass .cPlus`. -/
noncomputable instance instFintypeHomotopyPhaseClassCPlus : Fintype (HomotopyPhaseClass .cPlus) :=
  Fintype.ofEquiv (ℤˣ × ℤˣ) equiv_homotopyPhaseClass_cPlus.symm

/-- `C_+`-symmetric gapped loops fall into four distinct homotopy classes `{±σ_x, ±R_1}`. -/
theorem homotopyPhaseClass_cPlus_eq_four_reps :
    (∀ q : HomotopyPhaseClass .cPlus,
      q = HomotopyPhaseClass.mk (sigmaXGappedLoop .cPlus satisfiesSymmetry_sigmaX_cPlus) ∨
      q = HomotopyPhaseClass.mk (negSigmaXGappedLoop .cPlus satisfiesSymmetry_negSigmaX_cPlus) ∨
      q = HomotopyPhaseClass.mk
        (windingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_windingMatrix_cPlus 1)) ∨
      q = HomotopyPhaseClass.mk
        (negWindingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_negWindingMatrix_cPlus 1))) ∧
    ([HomotopyPhaseClass.mk (sigmaXGappedLoop .cPlus satisfiesSymmetry_sigmaX_cPlus),
      HomotopyPhaseClass.mk (negSigmaXGappedLoop .cPlus satisfiesSymmetry_negSigmaX_cPlus),
      HomotopyPhaseClass.mk
        (windingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_windingMatrix_cPlus 1)),
      HomotopyPhaseClass.mk
        (negWindingMatrixGappedLoop .cPlus 1 (satisfiesSymmetry_negWindingMatrix_cPlus 1))]
      : List (HomotopyPhaseClass .cPlus)).Nodup ∧
    Fintype.card (HomotopyPhaseClass .cPlus) = 4 := by
  have h := four_reps_of_equiv equiv_homotopyPhaseClass_cPlus _ (fun _ ↦ rfl)
  exact ⟨by simpa [cbRepOfSign, unitSelect_one, unitSelect_neg_one] using h.1,
    by simpa [cbRepOfSign, unitSelect_one, unitSelect_neg_one] using h.2,
    by rw [Fintype.card_congr equiv_homotopyPhaseClass_cPlus, Fintype.card_prod,
      Fintype.card_units_int]⟩

/-- The anchoring sign invariant `(sgn x_0, sgn x_π) ∈ ℤˣ × ℤˣ` for `B`-symmetric loops. -/
noncomputable def bondReflAnchorSign (H : GappedSymmLoop .bondRefl) : ℤˣ × ℤˣ :=
  (realSignUnit (blochVec (H.toContinuousMap 1) 0),
   realSignUnit (blochVec (H.toContinuousMap (-1)) 0))

theorem bondReflAnchorSign_def (H : GappedSymmLoop .bondRefl) :
    bondReflAnchorSign H = (realSignUnit (blochVec (H.toContinuousMap 1) 0),
      realSignUnit (blochVec (H.toContinuousMap (-1)) 0)) := by
  unfold bondReflAnchorSign; rfl

/-- Homotopy invariance of `bondReflAnchorSign` under `GappedSymmHomotopic .bondRefl`. -/
theorem bondReflAnchorSign_invariant {H₀ H₁ : GappedSymmLoop .bondRefl}
    (h : GappedSymmHomotopic .bondRefl H₀ H₁) : bondReflAnchorSign H₀ = bondReflAnchorSign H₁ :=
  cPlus_bondRefl_anchorSign_invariant (Or.inr rfl) h

/-- Classification `HomotopyPhaseClass .bondRefl ≃ ℤˣ × ℤˣ`. -/
noncomputable def equiv_homotopyPhaseClass_bondRefl : HomotopyPhaseClass .bondRefl ≃ ℤˣ × ℤˣ :=
  fourClassEquiv (Or.inr rfl) bondReflAnchorSign (fun _ _ h ↦ bondReflAnchorSign_invariant h)
    (fun _ ↦ rfl) (cbRepOfSign satisfiesSymmetry_sigmaX_bondRefl
      satisfiesSymmetry_negSigmaX_bondRefl (satisfiesSymmetry_windingMatrix_bondRefl 1)
      (satisfiesSymmetry_negWindingMatrix_bondRefl 1))
    (cbAnchorSign_cbRepOfSign satisfiesSymmetry_sigmaX_bondRefl satisfiesSymmetry_negSigmaX_bondRefl
      (satisfiesSymmetry_windingMatrix_bondRefl 1)
      (satisfiesSymmetry_negWindingMatrix_bondRefl 1))

@[simp] theorem equiv_homotopyPhaseClass_bondRefl_apply (H : GappedSymmLoop .bondRefl) :
    equiv_homotopyPhaseClass_bondRefl (HomotopyPhaseClass.mk H) = bondReflAnchorSign H := by
  unfold equiv_homotopyPhaseClass_bondRefl fourClassEquiv; simp

@[simp] theorem equiv_homotopyPhaseClass_bondRefl_symm_apply (p : ℤˣ × ℤˣ) :
    equiv_homotopyPhaseClass_bondRefl.symm p = HomotopyPhaseClass.mk (unitSelect
      (unitSelect (sigmaXGappedLoop .bondRefl satisfiesSymmetry_sigmaX_bondRefl)
        (windingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_windingMatrix_bondRefl 1)) p.2)
      (unitSelect
        (negWindingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_negWindingMatrix_bondRefl 1))
        (negSigmaXGappedLoop .bondRefl satisfiesSymmetry_negSigmaX_bondRefl) p.2) p.1) := by
  unfold equiv_homotopyPhaseClass_bondRefl fourClassEquiv cbRepOfSign; rfl

/-- `Fintype` instance on `HomotopyPhaseClass .bondRefl`. -/
noncomputable instance instFintypeHomotopyPhaseClassBondRefl :
    Fintype (HomotopyPhaseClass .bondRefl) :=
  Fintype.ofEquiv (ℤˣ × ℤˣ) equiv_homotopyPhaseClass_bondRefl.symm

/-- `B`-symmetric gapped loops fall into four distinct homotopy classes `{±σ_x, ±R_1}`. -/
theorem homotopyPhaseClass_bondRefl_eq_four_reps :
    (∀ q : HomotopyPhaseClass .bondRefl,
      q = HomotopyPhaseClass.mk (sigmaXGappedLoop .bondRefl satisfiesSymmetry_sigmaX_bondRefl) ∨
      q = HomotopyPhaseClass.mk
        (negSigmaXGappedLoop .bondRefl satisfiesSymmetry_negSigmaX_bondRefl) ∨
      q = HomotopyPhaseClass.mk
        (windingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_windingMatrix_bondRefl 1)) ∨
      q = HomotopyPhaseClass.mk (negWindingMatrixGappedLoop .bondRefl 1
        (satisfiesSymmetry_negWindingMatrix_bondRefl 1))) ∧
    ([HomotopyPhaseClass.mk (sigmaXGappedLoop .bondRefl satisfiesSymmetry_sigmaX_bondRefl),
      HomotopyPhaseClass.mk (negSigmaXGappedLoop .bondRefl satisfiesSymmetry_negSigmaX_bondRefl),
      HomotopyPhaseClass.mk
        (windingMatrixGappedLoop .bondRefl 1 (satisfiesSymmetry_windingMatrix_bondRefl 1)),
      HomotopyPhaseClass.mk (negWindingMatrixGappedLoop .bondRefl 1
        (satisfiesSymmetry_negWindingMatrix_bondRefl 1))]
      : List (HomotopyPhaseClass .bondRefl)).Nodup ∧
    Fintype.card (HomotopyPhaseClass .bondRefl) = 4 := by
  have h := four_reps_of_equiv equiv_homotopyPhaseClass_bondRefl _ (fun _ ↦ rfl)
  exact ⟨by simpa [cbRepOfSign, unitSelect_one, unitSelect_neg_one] using h.1,
    by simpa [cbRepOfSign, unitSelect_one, unitSelect_neg_one] using h.2,
    by rw [Fintype.card_congr equiv_homotopyPhaseClass_bondRefl, Fintype.card_prod,
      Fintype.card_units_int]⟩

/-! ### Sections 4.3.2 & Table 1 / 2 Case-1 Erratum: `C_-` and `C_- ∧ Θ_+` -/

private lemma selfRetract_homotopic_const {S : SymmetryClass}
    (hS : S = .cMinus ∨ S = .cMinusAndThetaPlus) (H : GappedSymmLoop S)
    (hsigZ : SatisfiesSymmetry S (constBlochLoop sigmaZ)) :
    GappedSymmHomotopic S H (sigmaZGappedLoop S hsigZ) := by
  let x₀ := unitBlochVec (H.toContinuousMap 1) (H.gapped 1)
  have hx₀_y : S = .cMinusAndThetaPlus → x₀.1 1 = 0 := fun hEq ↦ by
    subst hEq; simp [x₀, coe_unitBlochVec, ((satisfiesSymmetry_cMinusAndThetaPlus_iff
      fun z ↦ (H.gapped z).isHermitian).mp H.satisfies 1).1]
  have hSat {x : Fin 3 → ℝ} (hx : S = .cMinusAndThetaPlus → x 1 = 0) :
      SatisfiesSymmetry S (constBlochLoop (TauCeti.pauli x)) := by
    rcases hS with rfl | rfl
    · exact satisfiesSymmetry_constPauli_cMinus x
    · exact (satisfiesSymmetry_cMinusAndThetaPlus _).mpr ⟨satisfiesSymmetry_constPauli_cMinus x,
        (satisfiesSymmetry_constBlochLoop_pauli_thetaPlus x).mpr (hx rfl)⟩
  let constX₀ := constGappedSymmLoop S (TauCeti.pauli (WithLp.ofLp x₀.1))
    (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere) (hSat hx₀_y)
  let FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ) :=
    ⟨fun p ↦ blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp ((1 - (p.1 : ℝ)) * p.2.1))),
      continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
        (Circle.exp.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))))⟩
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_of_iccZeroPi_homotopy id continuous_id
      (fun _ ↦ rfl) rfl (fun v ↦ S = .cMinusAndThetaPlus → v 1 = 0) (fun _ hv ↦ hv)
      (fun _ hH ht hsymm hy ↦ by
        rcases hS with rfl | rfl
        · exact (satisfiesSymmetry_cMinus_iff hH).mpr fun z ↦ ⟨hsymm z, by rw [ht z, ht z⁻¹]; ring⟩
        · exact (satisfiesSymmetry_cMinusAndThetaPlus_iff hH).mpr fun z ↦
            ⟨hy z rfl, ht z, congrFun (hsymm z) 0, congrFun (hsymm z) 2⟩)
      (fun H' z ↦ by
        rcases hS with rfl | rfl
        · exact ((satisfiesSymmetry_cMinus_iff fun w ↦
            ((unitBlochLoop H').gapped w).isHermitian).mp (unitBlochLoop H').satisfies z).1
        · exact ((satisfiesSymmetry_cMinus_iff fun w ↦ ((unitBlochLoop H').gapped w).isHermitian).mp
            ((satisfiesSymmetry_cMinusAndThetaPlus _).mp (unitBlochLoop H').satisfies).1 z).1)
      FR (fun _ _ ↦ by dsimp [FR]; rw [blochVec_unitBlochLoop]; exact ne_zero_of_mem_sphere)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s k hEq ↦ by
        subst hEq; exact ((satisfiesSymmetry_cMinusAndThetaPlus_iff fun w ↦
          ((unitBlochLoop H).gapped w).isHermitian).mp (unitBlochLoop H).satisfies _).1)
      (fun k ↦ by simp [FR]) fun k ↦ by
        simp only [FR, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, Circle.exp_zero]
        rw [blochVec_unitBlochLoop_of_unit constX₀ _
          (by simpa [constX₀] using sq_sum_of_mem_sphere (x := x₀))]
        simp [constX₀, x₀, coe_unitBlochVec]) ?_
  obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ zNorthSphere, ∀ s, S = .cMinusAndThetaPlus → (γ s).1 1 = 0 := by
    rcases hS with rfl | rfl
    · obtain ⟨γ⟩ := path_between_sphere_points x₀ zNorthSphere; exact ⟨γ, fun _ h ↦ by cases h⟩
    · obtain ⟨γ, hγ⟩ :=
        path_between_equator_points x₀ zNorthSphere (hx₀_y rfl) (by simp [zNorthSphere])
      exact ⟨γ, fun s _ ↦ hγ s⟩
  exact sphereEquivPoint_homotopic (isGappedHermitian_pauli.mpr ne_zero_of_mem_sphere) (hSat hx₀_y)
    isGappedHermitian_sigmaZ hsigZ (γ.cast (unitBlochVec_pauli_sphere x₀) unitBlochVec_sigmaZ)
    (fun s ↦ hSat (hγ s))

/-- Every gapped `C_-`-symmetric Bloch loop is `C_-`-homotopic to `σ_z` via self-retracing
contraction `x̂_s(k) = x̂((1 - s)|k|)`. -/
theorem gappedSymmHomotopic_cMinus_sigmaZ (H : GappedSymmLoop .cMinus) :
    GappedSymmHomotopic .cMinus H (sigmaZGappedLoop .cMinus satisfiesSymmetry_sigmaZ_cMinus) :=
  selfRetract_homotopic_const (Or.inl rfl) H satisfiesSymmetry_sigmaZ_cMinus

/-- Equivalence `HomotopyPhaseClass .cMinus ≃ Unit`. -/
noncomputable def equiv_homotopyPhaseClass_cMinus : HomotopyPhaseClass .cMinus ≃ Unit :=
  unitClassEquiv (sigmaZGappedLoop .cMinus satisfiesSymmetry_sigmaZ_cMinus)
    gappedSymmHomotopic_cMinus_sigmaZ

/-- `HomotopyPhaseClass .cMinus` has a unique equivalence class. -/
noncomputable instance instUniqueHomotopyPhaseClassCMinus : Unique (HomotopyPhaseClass .cMinus) :=
  equiv_homotopyPhaseClass_cMinus.unique

/-- Erratum disproof for Table 1 (`main.tex:128–130`) and Table 2 (`main.tex:1100`):
`constBlochLoop sigmaY` fails `Θ_+` time-reversal symmetry and therefore does not satisfy
`C_- ∧ Θ_+`. -/
theorem table1_cMinusAndThetaPlus_sigmaY_erratum :
    ¬ SatisfiesSymmetry .thetaPlus (constBlochLoop sigmaY) ∧
      ¬ SatisfiesSymmetry .cMinusAndThetaPlus (constBlochLoop sigmaY) := by
  have htp : ¬ SatisfiesSymmetry .thetaPlus (constBlochLoop sigmaY) := by
    intro h; rw [sigmaY_def, satisfiesSymmetry_constBlochLoop_pauli_thetaPlus] at h; norm_num at h
  exact ⟨htp, fun hc ↦ htp ((satisfiesSymmetry_cMinusAndThetaPlus _).mp hc).2⟩

/-- `constBlochLoop sigmaZ` satisfies `C_- ∧ Θ_+` (repaired representative for Table 1 / 2). -/
theorem cMinusAndThetaPlus_sigmaZ_satisfies :
    SatisfiesSymmetry .cMinusAndThetaPlus (constBlochLoop sigmaZ) :=
  (satisfiesSymmetry_cMinusAndThetaPlus _).mpr
    ⟨satisfiesSymmetry_sigmaZ_cMinus, satisfiesSymmetry_sigmaZ_thetaPlus⟩

/-- `constBlochLoop sigmaX` satisfies `C_- ∧ Θ_+`. -/
theorem cMinusAndThetaPlus_sigmaX_satisfies :
    SatisfiesSymmetry .cMinusAndThetaPlus (constBlochLoop sigmaX) :=
  (satisfiesSymmetry_cMinusAndThetaPlus _).mpr
    ⟨by rw [sigmaX_def]; exact satisfiesSymmetry_constPauli_cMinus _,
     by rw [sigmaX_def, satisfiesSymmetry_constBlochLoop_pauli_thetaPlus]; simp⟩

/-- Every gapped `(C_- ∧ Θ_+)`-symmetric Bloch loop is homotopic to `σ_z` via self-retracing
contraction in the `x-z` circle followed by equatorial rotation to `(0, 0, 1)`. -/
theorem gappedSymmHomotopic_cMinusAndThetaPlus_sigmaZ (H : GappedSymmLoop .cMinusAndThetaPlus) :
    GappedSymmHomotopic .cMinusAndThetaPlus H
      (sigmaZGappedLoop .cMinusAndThetaPlus cMinusAndThetaPlus_sigmaZ_satisfies) :=
  selfRetract_homotopic_const (Or.inr rfl) H cMinusAndThetaPlus_sigmaZ_satisfies

/-- Equivalence `HomotopyPhaseClass .cMinusAndThetaPlus ≃ Unit` (repaired Table 1 / 2). -/
noncomputable def equiv_homotopyPhaseClass_cMinusAndThetaPlus :
    HomotopyPhaseClass .cMinusAndThetaPlus ≃ Unit :=
  unitClassEquiv (sigmaZGappedLoop .cMinusAndThetaPlus cMinusAndThetaPlus_sigmaZ_satisfies)
    gappedSymmHomotopic_cMinusAndThetaPlus_sigmaZ

/-- `HomotopyPhaseClass .cMinusAndThetaPlus` has a unique equivalence class. -/
noncomputable instance instUniqueHomotopyPhaseClassCMinusAndThetaPlus :
    Unique (HomotopyPhaseClass .cMinusAndThetaPlus) :=
  equiv_homotopyPhaseClass_cMinusAndThetaPlus.unique

/-- `σ_x` and `σ_z` belong to the same `C_- ∧ Θ_+` homotopy class. -/
theorem sigmaX_homotopic_sigmaZ_cMinusAndThetaPlus : GappedSymmHomotopic .cMinusAndThetaPlus
    (sigmaXGappedLoop .cMinusAndThetaPlus cMinusAndThetaPlus_sigmaX_satisfies)
    (sigmaZGappedLoop .cMinusAndThetaPlus cMinusAndThetaPlus_sigmaZ_satisfies) :=
  gappedSymmHomotopic_cMinusAndThetaPlus_sigmaZ _

end Papers.arxiv_2212_07529
