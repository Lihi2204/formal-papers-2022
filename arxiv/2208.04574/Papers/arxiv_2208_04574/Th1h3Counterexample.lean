module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04574.CircularCylinderShell
public import Papers.arxiv_2208_04574.ExistenceUniqueness

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curved-Shell Sobolev Non-Vacuity Witness and Counterexample to Printed Theorem 3.3

Abstract real-Hilbert-space clopen connectedness breakdown engine for affine pencils of symmetric
continuous bilinear forms, joint curved-shell Sobolev non-vacuity witness for the linearized
$O(h^5)$ and repaired $O(h^3)$ Cosserat shell existence theorems on `circularCylinderParam` over
`unitDiskOpens`, and full Sobolev Hilbert-space counterexamples (`¬ IsCoercive` and `¬ ∃! u`) to
the printed statement of Theorem 3.3, formalized under standard Lean axioms.

## Main declarations

- **Hilbert-space affine pencil breakdown**: `exists_not_existsUnique_of_coercive_and_neg`.
- **Circular-cylinder domain regularity**: `circularCylinder_contDiffAt_unitDisk`,
  `circularCylinder_continuousOn_unitDisk`, `circularCylinder_gradTheta0_le_sqrt3`,
  `circularCylinder_det_gradTheta0_ge_one`, `circularCylinder_principalCurv_le_one`.
- **Curved-shell Sobolev non-vacuity witness**: `circularCylinder_th100_and_th1h3_witness`.
- **Counterexamples to printed Theorem 3.3**: `erratum_th1h3_not_coercive`,
  `erratum_th1h3_not_existsUnique`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0), Section 3.3
  (`lines 843–1012`): `Theorem \ref{th100}` (`\eqref{wfproblem}`) and `Theorem \ref{th1h3}`
  (`\eqref{wfproblemh3}`).

## Formalization Notes

In `linear-models.tex` (`arXiv:2208.04574v1`),
`Theorem \ref{th1h3}` (`lines 999–1000`) prints `c_2^+ / C_1^+` in condition `i)` and
`C_1^+ / c_1^+` in condition `ii)`, omitting `\mu_{\mathrm{c}} > 0` and replacing
`\max\{C_1^+, \mu_{\mathrm{c}}\}` and `\min\{c_1^+, \mu_{\mathrm{c}}\}` from
`Proposition \ref{coerh3r}` (`lines 429–430`). On the curved circular cylinder
`circularCylinderParam` over `unitDiskOpens` with unit Lamé/curvature moduli and thickness
`h = 1 / 10`, both printed thickness bounds hold simultaneously independent of `\mu_{\mathrm{c}}`,
yet `erratum_th1h3_not_coercive` and `erratum_th1h3_not_existsUnique` exhibit positive Cosserat
couple moduli `\mu_{\mathrm{c}} > 0` for which `shellBilinFormH3` fails coercivity and fails
unique weak solvability in `AdmissibleSpace unitDiskOpens`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Abstract Real-Hilbert-Space Clopen Connectedness Breakdown Engine -/

section HilbertConnectednessBreakdown

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma psd_symm_discriminant {F : H →L[ℝ] H →L[ℝ] ℝ}
    (hsymm : ∀ x y : H, F x y = F y x) (hpsd : ∀ z : H, 0 ≤ F z z) (x y : H) :
    (F x y) ^ 2 ≤ F x x * F y y := by
  have hquad : ∀ r : ℝ, 0 ≤ F x x + 2 * r * F x y + r ^ 2 * F y y := fun r ↦ by
    have h0 := hpsd (x + r • y)
    have hexp : F (x + r • y) (x + r • y) = F x x + 2 * r * F x y + r ^ 2 * F y y := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm y x]
      ring
    linarith
  by_cases hy : F y y = 0
  · by_contra hlt
    have hxy_ne : F x y ≠ 0 := fun h0 ↦ hlt (by rw [h0, hy]; norm_num)
    have hq := hquad (-(F x x + 1) / (2 * F x y))
    have h2ne : 2 * F x y ≠ 0 := mul_ne_zero two_ne_zero hxy_ne
    have hsimp : F x x + 2 * (-(F x x + 1) / (2 * F x y)) * F x y +
        (-(F x x + 1) / (2 * F x y)) ^ 2 * F y y = -1 := by
      rw [hy, mul_zero, add_zero]; field_simp [h2ne]; ring
    linarith
  · have hy_pos : 0 < F y y := lt_of_le_of_ne (hpsd y) (Ne.symm hy)
    have hq := hquad (-(F x y / F y y))
    have hsimp : F x x + 2 * (-(F x y / F y y)) * F x y + (-(F x y / F y y)) ^ 2 * F y y =
        F x x - (F x y) ^ 2 / F y y := by field_simp [hy]; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hy_pos] at hq
    exact hq

private lemma psd_ball_of_coercive {B₀ B₁ : H →L[ℝ] H →L[ℝ] ℝ} {t c : ℝ}
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ (B₀ + t • B₁) x x)
    {s : ℝ} (hs : s ∈ Metric.ball t (c / (‖B₁‖ + 1))) (x : H) :
    0 ≤ (B₀ + s • B₁) x x := by
  have hst : |s - t| < c / (‖B₁‖ + 1) := by simpa [Real.dist_eq] using mem_ball.mp hs
  have hB1_pos : 0 < ‖B₁‖ + 1 := by positivity
  have hmul : |s - t| * ‖B₁‖ ≤ c := by
    have h1 : |s - t| * ‖B₁‖ ≤ |s - t| * (‖B₁‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact h1.trans ((lt_div_iff₀ hB1_pos).mp hst).le
  have hpert : |(s - t) * B₁ x x| ≤ c * ‖x‖ ^ 2 := by
    rw [abs_mul]
    have hb : |B₁ x x| ≤ ‖B₁‖ * ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq, mul_assoc] using B₁.le_opNorm₂ x x
    calc |s - t| * |B₁ x x| ≤ |s - t| * (‖B₁‖ * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (|s - t| * ‖B₁‖) * ‖x‖ ^ 2 := by ring
      _ ≤ c * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hexp : (B₀ + s • B₁) x x = (B₀ + t • B₁) x x + (s - t) * B₁ x x := by
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  linarith [hcoer x, neg_abs_le ((s - t) * B₁ x x)]

variable [CompleteSpace H]

private def rieszOp (F : H →L[ℝ] H →L[ℝ] ℝ) : H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp F

private lemma inner_rieszOp_apply (F : H →L[ℝ] H →L[ℝ] ℝ) (u w : H) :
    ⟪rieszOp F u, w⟫_ℝ = F u w :=
  InnerProductSpace.toDual_symm_apply

private lemma rieszOp_bijective_of_existsUnique {F : H →L[ℝ] H →L[ℝ] ℝ}
    (hF : ∀ ℓ : StrongDual ℝ H, ∃! u : H, ∀ w : H, F u w = ℓ w) :
    Function.Bijective (rieszOp F) := by
  refine ⟨fun u₁ u₂ heq ↦ ?_, fun y ↦ ?_⟩
  · let ℓ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (rieszOp F u₁)
    obtain ⟨u, _, huniq⟩ := hF ℓ
    have hu₁ : ∀ w : H, F u₁ w = ℓ w := fun w ↦ (inner_rieszOp_apply F u₁ w).symm
    have hu₂ : ∀ w : H, F u₂ w = ℓ w := fun w ↦ by
      rw [← inner_rieszOp_apply, ← heq]; rfl
    exact (huniq u₁ hu₁).trans (huniq u₂ hu₂).symm
  · obtain ⟨u, hu, -⟩ := hF (InnerProductSpace.toDual ℝ H y)
    refine ⟨u, ext_inner_right ℝ fun w ↦ ?_⟩
    exact (inner_rieszOp_apply F u w).trans (hu w)

private lemma coercive_of_psd_and_bijective {F : H →L[ℝ] H →L[ℝ] ℝ}
    (hsymm : ∀ x y : H, F x y = F y x) (hpsd : ∀ z : H, 0 ≤ F z z)
    (hbij : Function.Bijective (rieszOp F)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ F x x := by
  let T := rieszOp F
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let M : ℝ := (‖(e.symm : H →L[ℝ] H)‖ ^ 2 + 1) * (‖F‖ + 1)
  have hM_pos : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun x ↦ ?_⟩
  have hTx_inner : F x (T x) = ‖T x‖ ^ 2 := by
    rw [← inner_rieszOp_apply, real_inner_self_eq_norm_sq]
  have hFTx_ub : F (T x) (T x) ≤ (‖F‖ + 1) * ‖T x‖ ^ 2 := by
    have h1 : F (T x) (T x) ≤ ‖F (T x) (T x)‖ := le_abs_self _
    have h2 : ‖F (T x) (T x)‖ ≤ ‖F‖ * ‖T x‖ * ‖T x‖ := F.le_opNorm₂ (T x) (T x)
    nlinarith [sq_nonneg ‖T x‖]
  have hdisc := psd_symm_discriminant hsymm hpsd x (T x)
  rw [hTx_inner] at hdisc
  have hTx_sq : ‖T x‖ ^ 2 ≤ (‖F‖ + 1) * F x x := by
    by_cases h0 : ‖T x‖ = 0
    · rw [h0]; nlinarith [hpsd x, norm_nonneg F]
    · have hpos : 0 < ‖T x‖ ^ 2 := sq_pos_of_ne_zero h0
      have h4 : (‖T x‖ ^ 2) ^ 2 ≤ F x x * ((‖F‖ + 1) * ‖T x‖ ^ 2) :=
        hdisc.trans (mul_le_mul_of_nonneg_left hFTx_ub (hpsd x))
      nlinarith
  have hx_eq : e.symm (T x) = x := ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ x
  have hx_norm : ‖x‖ ≤ ‖(e.symm : H →L[ℝ] H)‖ * ‖T x‖ := by
    calc ‖x‖ = ‖(e.symm : H →L[ℝ] H) (T x)‖ := congrArg norm hx_eq.symm
      _ ≤ ‖(e.symm : H →L[ℝ] H)‖ * ‖T x‖ := (e.symm : H →L[ℝ] H).le_opNorm (T x)
  have hx_sq : ‖x‖ ^ 2 ≤ (‖(e.symm : H →L[ℝ] H)‖ ^ 2 + 1) * ‖T x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
    rw [mul_pow] at hsq
    nlinarith [sq_nonneg ‖T x‖]
  have hM_le : ‖x‖ ^ 2 ≤ M * F x x := by
    dsimp only [M]
    calc ‖x‖ ^ 2 ≤ (‖(e.symm : H →L[ℝ] H)‖ ^ 2 + 1) * ‖T x‖ ^ 2 := hx_sq
      _ ≤ (‖(e.symm : H →L[ℝ] H)‖ ^ 2 + 1) * ((‖F‖ + 1) * F x x) :=
          mul_le_mul_of_nonneg_left hTx_sq (by positivity)
      _ = (‖(e.symm : H →L[ℝ] H)‖ ^ 2 + 1) * (‖F‖ + 1) * F x x := by ring
  exact (mul_le_mul_of_nonneg_left hM_le (inv_nonneg.mpr hM_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hM_pos.ne' (F x x))

/-- Along an affine pencil `B₀ + t • B₁` of symmetric continuous bilinear forms on a real Hilbert
space `H`, if `B₀ + t₀ • B₁` is coercive at `t₀` while `B₀ + t₁ • B₁` takes a strictly negative
diagonal value at `t₁ ≥ t₀`, then there exist `t ∈ [t₀, t₁]` and `ℓ ∈ StrongDual ℝ H` for which
unique weak solvability `(∃! u, ∀ w, (B₀ + t • B₁) u w = ℓ w)` fails. -/
theorem exists_not_existsUnique_of_coercive_and_neg {B₀ B₁ : H →L[ℝ] H →L[ℝ] ℝ}
    (hB₀ : ∀ x y : H, B₀ x y = B₀ y x) (hB₁ : ∀ x y : H, B₁ x y = B₁ y x)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hcoer : IsCoercive (B₀ + t₀ • B₁))
    (hneg : ∃ u₀ : H, (B₀ + t₁ • B₁) u₀ u₀ < 0) :
    ∃ t ∈ Set.Icc t₀ t₁, ∃ ℓ : StrongDual ℝ H,
      ¬ ∃! u : H, ∀ w : H, (B₀ + t • B₁) u w = ℓ w := by
  by_contra hall
  push Not at hall
  let P : Set ℝ := {t : ℝ | ∀ x : H, 0 ≤ (B₀ + t • B₁) x x}
  have hP_eq : P = ⋂ x : H, {t : ℝ | 0 ≤ B₀ x x + t * B₁ x x} := by
    ext t; simp [P]
  have hP_closed : IsClosed P := by
    rw [hP_eq]
    exact isClosed_iInter fun x ↦
      isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have h_open_on_Icc : ∀ t ∈ Set.Icc t₀ t₁, t ∈ P → t ∈ interior P := fun t htI htP ↦ by
    have hsymm : ∀ x y : H, (B₀ + t • B₁) x y = (B₀ + t • B₁) y x := fun x y ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, hB₀ x y, hB₁ x y]
    obtain ⟨c, hc, hcoer_t⟩ := coercive_of_psd_and_bijective hsymm htP
      (rieszOp_bijective_of_existsUnique (hall t htI))
    have hδ : 0 < c / (‖B₁‖ + 1) := by positivity
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds t hδ) fun s hs x ↦
        psd_ball_of_coercive hcoer_t hs x)
  have hcov : Set.Icc t₀ t₁ ⊆ interior P ∪ Pᶜ := fun t htI ↦ by
    by_cases htP : t ∈ P
    · exact Or.inl (h_open_on_Icc t htI htP)
    · exact Or.inr htP
  have ht₀_mem : (Set.Icc t₀ t₁ ∩ interior P).Nonempty :=
    ⟨t₀, ⟨le_rfl, ht⟩, h_open_on_Icc t₀ ⟨le_rfl, ht⟩ fun x ↦ hcoer.apply_self_nonneg x⟩
  obtain ⟨u₀, hu₀⟩ := hneg
  have ht₁_mem : (Set.Icc t₀ t₁ ∩ Pᶜ).Nonempty :=
    ⟨t₁, ⟨ht, le_rfl⟩, fun ht₁P ↦ not_le_of_gt hu₀ (ht₁P u₀)⟩
  obtain ⟨t, -, ht_int, ht_compl⟩ :=
    isPreconnected_Icc (interior P) Pᶜ isOpen_interior hP_closed.isOpen_compl hcov ht₀_mem ht₁_mem
  exact ht_compl (interior_subset ht_int)

private lemma exists_not_existsUnique_of_pointwise_affine (B₀ B₁ : H →L[ℝ] H →L[ℝ] ℝ)
    (F : ℝ → H →L[ℝ] H →L[ℝ] ℝ)
    (hF : ∀ (t : ℝ) (u w : H), F t u w = B₀ u w + t * B₁ u w)
    (hB₀ : ∀ x y : H, B₀ x y = B₀ y x) (hB₁ : ∀ x y : H, B₁ x y = B₁ y x)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hcoer : IsCoercive (F t₀))
    (u₀ : H) (hu₀ : F t₁ u₀ u₀ < 0) :
    ∃ t ∈ Set.Icc t₀ t₁, ∃ ℓ : StrongDual ℝ H,
      ¬ ∃! u : H, ∀ w : H, F t u w = ℓ w := by
  have hEq : ∀ t : ℝ, F t = B₀ + t • B₁ := fun t ↦
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [hF t u w, add_apply, smul_apply, smul_eq_mul]
  have hcoer' : IsCoercive (B₀ + t₀ • B₁) := hEq t₀ ▸ hcoer
  have hneg' : ∃ u₀ : H, (B₀ + t₁ • B₁) u₀ u₀ < 0 := ⟨u₀, hEq t₁ ▸ hu₀⟩
  obtain ⟨t, htI, ℓ, hnot⟩ :=
    exists_not_existsUnique_of_coercive_and_neg hB₀ hB₁ ht hcoer' hneg'
  exact ⟨t, htI, ℓ, fun hex ↦ hnot (hEq t ▸ hex)⟩

private lemma coercive_nonzero_load_pair (B₅ B₃ : H →L[ℝ] H →L[ℝ] ℝ)
    (hB₅ : IsCoercive B₅) (hB₃ : IsCoercive B₃) (f : H) (hf : f ≠ 0) :
    let ℓ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H f
    ℓ ≠ 0 ∧ (∃! u₅ : H, ∀ w : H, B₅ u₅ w = ℓ w) ∧ (∃! u₃ : H, ∀ w : H, B₃ u₃ w = ℓ w) ∧
      (∃ u₅ u₃ : H, u₅ ≠ 0 ∧ u₃ ≠ 0 ∧ 0 < B₅ u₅ u₅ ∧ 0 < B₃ u₃ u₃ ∧
        (∀ w : H, B₅ u₅ w = ℓ w) ∧ (∀ w : H, B₃ u₃ w = ℓ w)) := by
  intro ℓ
  have hf_sq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hℓf : ℓ f = ‖f‖ ^ 2 := by
    change ⟪f, f⟫_ℝ = ‖f‖ ^ 2; exact real_inner_self_eq_norm_sq f
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hf_sq.ne' (by rw [← hℓf, h0]; rfl)
  have hex5 : ∃! u₅ : H, ∀ w : H, B₅ u₅ w = ℓ w := IsCoercive.existsUnique_forall_eq hB₅ ℓ
  have hex3 : ∃! u₃ : H, ∀ w : H, B₃ u₃ w = ℓ w := IsCoercive.existsUnique_forall_eq hB₃ ℓ
  rcases hex5 with ⟨u₅, hu₅, huniq₅⟩
  rcases hex3 with ⟨u₃, hu₃, huniq₃⟩
  have hu₅_ne : u₅ ≠ 0 := fun h0 ↦ hf_sq.ne' (by
    have h := hu₅ f; rw [h0, map_zero, zero_apply, hℓf] at h; exact h.symm)
  have hu₃_ne : u₃ ≠ 0 := fun h0 ↦ hf_sq.ne' (by
    have h := hu₃ f; rw [h0, map_zero, zero_apply, hℓf] at h; exact h.symm)
  rcases hB₅ with ⟨c₅, hc₅, hle₅⟩
  rcases hB₃ with ⟨c₃, hc₃, hle₃⟩
  have hu₅_pos : 0 < B₅ u₅ u₅ := lt_of_lt_of_le
    (mul_pos (mul_pos hc₅ (norm_pos_iff.mpr hu₅_ne)) (norm_pos_iff.mpr hu₅_ne)) (hle₅ u₅)
  have hu₃_pos : 0 < B₃ u₃ u₃ := lt_of_lt_of_le
    (mul_pos (mul_pos hc₃ (norm_pos_iff.mpr hu₃_ne)) (norm_pos_iff.mpr hu₃_ne)) (hle₃ u₃)
  exact ⟨hℓ_ne, ⟨u₅, hu₅, huniq₅⟩, ⟨u₃, hu₃, huniq₃⟩,
    ⟨u₅, u₃, hu₅_ne, hu₃_ne, hu₅_pos, hu₃_pos, hu₅, hu₃⟩⟩

end HilbertConnectednessBreakdown

/-! ### 2. Circular-Cylinder Domain Regularity & Numerical Constitutive Bounds -/

section NumericalAndGeometricBounds

/-- `circularCylinderParam` is `C^2` at every point of `unitDiskOpens`. -/
theorem circularCylinder_contDiffAt_unitDisk :
    ∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x :=
  fun x _ ↦ contDiffAt_circularCylinderParam x

/-- `circularCylinderParam` is continuous on `unitDiskOpens`. -/
theorem circularCylinder_continuousOn_unitDisk :
    ContinuousOn circularCylinderParam (unitDiskOpens : Set ℝ²) :=
  contDiff_circularCylinderParam.continuous.continuousOn

/-- On `unitDiskOpens`, the Frobenius norm of `gradTheta0 circularCylinderParam` is bounded by
`√3`. -/
theorem circularCylinder_gradTheta0_le_sqrt3 :
    ∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ √3 :=
  fun x _ ↦ (norm_gradTheta0_circularCylinderParam x).le

/-- On `unitDiskOpens`, `det(gradTheta0 circularCylinderParam x) ≥ 1`. -/
theorem circularCylinder_det_gradTheta0_ge_one :
    ∀ x ∈ (unitDiskOpens : Set ℝ²), 1 ≤ (gradTheta0 circularCylinderParam x).det :=
  fun x _ ↦ (det_gradTheta0_circularCylinderParam x).ge

/-- On `unitDiskOpens`, both principal curvatures of `circularCylinderParam` have absolute value
at most `1`. -/
theorem circularCylinder_principalCurv_le_one :
    ∀ x ∈ (unitDiskOpens : Set ℝ²),
      max |principalCurv1 circularCylinderParam x| |principalCurv2 circularCylinderParam x| ≤ 1 :=
  fun x _ ↦ (max_principalCurv_circularCylinderParam x).le

private lemma shellInftyMinEig_one : shellInftyMinEig 1 1 = 1 := by
  rw [shellInftyMinEig_def]; norm_num

private lemma shellInftyMaxEig_one : shellInftyMaxEig 1 1 = 2 := by
  rw [shellInftyMaxEig_def]; norm_num

private lemma curvMinEig_one : curvMinEig 1 1 1 1 1 = 1 := by
  rw [curvMinEig_def]; norm_num

private lemma th100_alpha_bound_half : (1 / 2 : ℝ) < √(2 / 3 * (29 - √761)) := by
  have h761 : √761 < (28 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

private lemma printed_th1h3_branch_i_unit :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2 * √3 ∧ (1 / 10 : ℝ) * 1 < 1 / 2 ∧
      (1 / 10 : ℝ) ^ 2 < ((5 - 2 * √6) * ((1 / 2 : ℝ) ^ 2 - 12) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2)) *
        (curvMinEig 1 1 1 1 1 / shellInftyMaxEig 1 1) := by
  have h3 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h6 : √6 < (49 / 20 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, by linarith, by norm_num, ?_⟩
  rw [curvMinEig_one, shellInftyMaxEig_one]
  nlinarith

private lemma printed_th1h3_branch_ii_unit :
    (1 / 10 : ℝ) * 1 < 1 / (5 : ℝ) ∧
      max (1 + √2 / 2)
        ((1 + √(1 + 3 * (shellInftyMaxEig 1 1 / shellInftyMinEig 1 1))) / 2) < (5 : ℝ) := by
  have h2 : √2 < (2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h7 : √7 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, max_lt (by linarith) ?_⟩
  rw [shellInftyMaxEig_one, shellInftyMinEig_one]
  norm_num at h7 ⊢
  linarith

private lemma repaired_th1h3_branch_i_muc_one :
    (1 / 10 : ℝ) ^ 2 < ((5 - 2 * √6) * ((1 / 2 : ℝ) ^ 2 - 12) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2)) *
      (curvMinEig 1 1 1 1 1 / max (shellInftyMaxEig 1 1) 1) := by
  have hmax : max (shellInftyMaxEig 1 1) 1 = shellInftyMaxEig 1 1 := by
    rw [shellInftyMaxEig_one]; norm_num
  rw [hmax]; exact printed_th1h3_branch_i_unit.2.2.2

private lemma repaired_th1h3_branch_ii_muc_one :
    max (1 + √2 / 2)
      ((1 + √(1 + 3 * (max (shellInftyMaxEig 1 1) 1 / min (shellInftyMinEig 1 1) 1))) / 2) <
        (5 : ℝ) := by
  have hmax : max (shellInftyMaxEig 1 1) 1 = shellInftyMaxEig 1 1 := by
    rw [shellInftyMaxEig_one]; norm_num
  have hmin : min (shellInftyMinEig 1 1) 1 = shellInftyMinEig 1 1 := by
    rw [shellInftyMinEig_one]; norm_num
  rw [hmax, hmin]; exact printed_th1h3_branch_ii_unit.2

end NumericalAndGeometricBounds

/-! ### 3. General-Domain Variational Packaging & Circular-Cylinder Instantiation -/

section GeneralDomainHelpers

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma not_isCoercive_of_diag_neg {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (u : V) (hneg : B u u < 0) : ¬ IsCoercive B :=
  fun hcoer ↦ not_le_of_gt hneg (hcoer.apply_self_nonneg u)

private lemma shell_witness_variational {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hω : Bornology.IsBounded (ω : Set ℝ²))
    (hκ : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ 1)
    (f : AdmissibleSpace ω) (hf : f ≠ 0) :
    let PiLin : StrongDual ℝ (AdmissibleSpace ω) :=
      InnerProductSpace.toDual ℝ (AdmissibleSpace ω) f
    let B₅ := shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 1 (1 / 10)
    let B₃ := shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 1 (1 / 10)
    PiLin ≠ 0 ∧ IsCoercive B₅ ∧ IsCoercive B₃ ∧
      (∃! u₅ : AdmissibleSpace ω, ∀ w, B₅ u₅ w = PiLin w) ∧
      (∃! u₃ : AdmissibleSpace ω, ∀ w, B₃ u₃ w = PiLin w) ∧
      (∃ u₅ u₃ : AdmissibleSpace ω,
        u₅ ≠ 0 ∧ u₃ ≠ 0 ∧ 0 < B₅ u₅ u₅ ∧ 0 < B₃ u₃ u₃ ∧
        (∀ w, B₅ u₅ w = PiLin w) ∧ (∀ w, B₃ u₃ w = PiLin w)) := by
  intro PiLin B₅ B₃
  have hc5 : IsCoercive B₅ := isCoercive_shellBilinFormH5 hy₀ hΘ ha₀ hdet hω hκ
    printed_th1h3_branch_i_unit.2.2.1 th100_alpha_bound_half one_pos one_pos (by norm_num)
    one_pos one_pos one_pos one_pos (by norm_num)
  have hc3 : IsCoercive B₃ := isCoercive_shellBilinFormH3 hy₀ hΘ ha₀ hdet hω hκ
    one_pos one_pos (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)
    (Or.inl ⟨1 / 2, printed_th1h3_branch_i_unit.1, printed_th1h3_branch_i_unit.2.1,
      printed_th1h3_branch_i_unit.2.2.1, repaired_th1h3_branch_i_muc_one⟩)
  have _hc3_ii : IsCoercive B₃ := isCoercive_shellBilinFormH3 hy₀ hΘ ha₀ hdet hω hκ
    one_pos one_pos (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)
    (Or.inr ⟨5, by norm_num, printed_th1h3_branch_ii_unit.1, repaired_th1h3_branch_ii_muc_one⟩)
  have hpair := @coercive_nonzero_load_pair (AdmissibleSpace ω) _ inferInstance inferInstance
    B₅ B₃ hc5 hc3 f hf
  exact ⟨hpair.1, hc5, hc3, hpair.2.1, hpair.2.2.1, hpair.2.2.2⟩

private lemma shell_h3_breakdown_on_domain {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hω : Bornology.IsBounded (ω : Set ℝ²))
    (hκ : ∀ x ∈ (ω : Set ℝ²), max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ 1)
    (u₀ : AdmissibleSpace ω)
    (hneg_ex : ∃ μc_bad : ℝ, 1 < μc_bad ∧ 0 < μc_bad ∧
      shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 μc_bad 1 1 1 1 (1 / 10) u₀ u₀ < 0) :
    ∃ (μc : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace ω)),
      1 ≤ μc ∧ 0 < μc ∧
      (∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
        shellBilinFormH5 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 μc 1 1 1 1 (1 / 10) u w = PiLin w) ∧
      ¬ (∃! u : AdmissibleSpace ω, ∀ w : AdmissibleSpace ω,
        shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 μc 1 1 1 1 (1 / 10) u w = PiLin w) := by
  have hc3 : IsCoercive (shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 1 (1 / 10)) :=
    isCoercive_shellBilinFormH3 hy₀ hΘ ha₀ hdet hω hκ one_pos one_pos (by norm_num)
      one_pos one_pos one_pos one_pos (by norm_num)
      (Or.inl ⟨1 / 2, printed_th1h3_branch_i_unit.1, printed_th1h3_branch_i_unit.2.1,
        printed_th1h3_branch_i_unit.2.2.1, repaired_th1h3_branch_i_muc_one⟩)
  obtain ⟨μc_bad, h1_lt, _, hneg_bad⟩ := hneg_ex
  let B₀ := shellBilinFormH3Base hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 (1 / 10)
  let B₁ := shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 (1 / 10)
  have hbd := @exists_not_existsUnique_of_pointwise_affine (AdmissibleSpace ω) _ inferInstance
    inferInstance B₀ B₁
    (fun μc ↦ shellBilinFormH3 hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 μc 1 1 1 1 (1 / 10))
    (fun μc u w ↦ shellBilinFormH3_apply_eq_base_add_mul hy₀ hΘ ha₀ hdet ⟨1, hκ⟩
      1 1 μc 1 1 1 1 (1 / 10) u w)
    (shellBilinFormH3Base_symm hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 (1 / 10))
    (shellBilinFormH3SkewSlope_symm hy₀ hΘ ha₀ hdet ⟨1, hκ⟩ 1 1 1 1 1 1 (1 / 10))
    1 μc_bad h1_lt.le hc3 u₀ hneg_bad
  rcases hbd with ⟨μc, ⟨h1_le, _⟩, PiLin, hnot⟩
  have hμc_pos : 0 < μc := lt_of_lt_of_le one_pos h1_le
  have hex5 := th100_existence_uniqueness_h5 hy₀ hΘ ha₀ hdet hω hκ
    printed_th1h3_branch_i_unit.2.2.1 th100_alpha_bound_half
    (μ := 1) (lam := 1) one_pos hμc_pos (by norm_num) one_pos one_pos one_pos one_pos
    (by norm_num) PiLin
  exact ⟨μc, PiLin, h1_le, hμc_pos, hex5, hnot⟩

/-- Joint curved-shell Sobolev non-vacuity witness on `circularCylinderParam` over `unitDiskOpens`
with unit moduli (`\mu = \lambda = \mu_c = L_c = b_1 = b_2 = b_3 = 1`), thickness `h = 1 / 10`,
parameters `\alpha = 1 / 2`, `a = 5`, and nonzero Riesz load `PiLin`: all domain/midsurface
regularity assumptions (`H^1`, `C^2`, injectivity, boundedness, nonvanishing Jacobian, nonzero
mean curvature `H(0) = 1 / 2`) and all hypotheses of the $O(h^5)$ theorem and both branches of the
repaired $O(h^3)$ theorem hold simultaneously, yielding unique nonzero positive-energy weak
solutions `u₅` and `u₃` in `AdmissibleSpace unitDiskOpens`. -/
theorem circularCylinder_th100_and_th1h3_witness :
    let PiLin : StrongDual ℝ (AdmissibleSpace unitDiskOpens) :=
      InnerProductSpace.toDual ℝ (AdmissibleSpace unitDiskOpens) th1h3CounterexampleState
    let B₅ := shellBilinFormH5 circularCylinder_contDiffAt_unitDisk
      ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩ one_pos circularCylinder_det_gradTheta0_ge_one
      ⟨1, circularCylinder_principalCurv_le_one⟩ 1 1 1 1 1 1 1 (1 / 10)
    let B₃ := shellBilinFormH3 circularCylinder_contDiffAt_unitDisk
      ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩ one_pos circularCylinder_det_gradTheta0_ge_one
      ⟨1, circularCylinder_principalCurv_le_one⟩ 1 1 1 1 1 1 1 (1 / 10)
    Bornology.IsBounded (unitDiskOpens : Set ℝ²) ∧
      (unitDiskOpens : Set ℝ²).Nonempty ∧
      ContinuousOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      Set.InjOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      (∃ Y : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume unitDiskOpens 2),
        ∀ i : Fin 3, TauCeti.W1p.value (Y i) =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
          fun x ↦ circularCylinderParam x i) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ √3) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), 1 ≤ (gradTheta0 circularCylinderParam x).det) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²),
        max |principalCurv1 circularCylinderParam x|
          |principalCurv2 circularCylinderParam x| ≤ 1) ∧
      meanCurv circularCylinderParam 0 = 1 / 2 ∧
      ((1 / 10 : ℝ) * 1 < 1 / 2 ∧ (1 / 2 : ℝ) < √(2 / 3 * (29 - √761))) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2 * √3 ∧ (1 / 10 : ℝ) * 1 < 1 / 2 ∧
        (1 / 10 : ℝ) ^ 2 < ((5 - 2 * √6) * ((1 / 2 : ℝ) ^ 2 - 12) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2)) *
          (curvMinEig 1 1 1 1 1 / max (shellInftyMaxEig 1 1) 1)) ∧
      ((1 / 10 : ℝ) * 1 < 1 / (5 : ℝ) ∧
        max (1 + √2 / 2)
          ((1 + √(1 + 3 * (max (shellInftyMaxEig 1 1) 1 / min (shellInftyMinEig 1 1) 1))) / 2) <
            (5 : ℝ)) ∧
      PiLin ≠ 0 ∧ IsCoercive B₅ ∧ IsCoercive B₃ ∧
      (∃! u₅ : AdmissibleSpace unitDiskOpens, ∀ w, B₅ u₅ w = PiLin w) ∧
      (∃! u₃ : AdmissibleSpace unitDiskOpens, ∀ w, B₃ u₃ w = PiLin w) ∧
      (∃ u₅ u₃ : AdmissibleSpace unitDiskOpens,
        u₅ ≠ 0 ∧ u₃ ≠ 0 ∧ 0 < B₅ u₅ u₅ ∧ 0 < B₃ u₃ u₃ ∧
        (∀ w, B₅ u₅ w = PiLin w) ∧ (∀ w, B₃ u₃ w = PiLin w)) :=
  let hpi := printed_th1h3_branch_i_unit
  let hv := shell_witness_variational circularCylinder_contDiffAt_unitDisk
    ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩ one_pos circularCylinder_det_gradTheta0_ge_one
    isBounded_unitDiskOpens circularCylinder_principalCurv_le_one
    th1h3CounterexampleState th1h3CounterexampleState_ne_zero
  ⟨isBounded_unitDiskOpens,
    ⟨(0 : ℝ²), coe_unitDiskOpens ▸ Metric.mem_ball_self zero_lt_one⟩,
    circularCylinder_continuousOn_unitDisk, injOn_circularCylinderParam_unitDisk,
    circularCylinderParam_mem_sobolevH1, circularCylinder_contDiffAt_unitDisk,
    circularCylinder_gradTheta0_le_sqrt3, circularCylinder_det_gradTheta0_ge_one,
    circularCylinder_principalCurv_le_one, meanCurv_circularCylinderParam 0,
    ⟨hpi.2.2.1, th100_alpha_bound_half⟩,
    ⟨hpi.1, hpi.2.1, hpi.2.2.1, repaired_th1h3_branch_i_muc_one⟩,
    ⟨printed_th1h3_branch_ii_unit.1, repaired_th1h3_branch_ii_muc_one⟩, hv⟩

/-- Counterexample to coercivity under the printed hypotheses of the truncated $O(h^3)$ theorem:
on the curved circular cylinder `circularCylinderParam` over `unitDiskOpens` with
`\mu = \lambda = L_c = b_1 = b_2 = b_3 = 1`, `h = 1 / 10`, `\alpha = 1 / 2`, and `a = 5`, there
exists `\mu_c > 1` (`0 < \mu_c`) such that all standing/local regularity assumptions, all
constitutive positivity assumptions, and both printed thickness bounds `(i)` and `(ii)` hold
simultaneously, yet `shellBilinFormH3` takes a strictly negative value at the nonzero admissible
state `th1h3CounterexampleState` and is therefore not coercive on `AdmissibleSpace unitDiskOpens`.
-/
theorem erratum_th1h3_not_coercive :
    ∃ μc : ℝ, 1 < μc ∧ 0 < μc ∧
      let B₃ := shellBilinFormH3 circularCylinder_contDiffAt_unitDisk
        ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩ one_pos circularCylinder_det_gradTheta0_ge_one
        ⟨1, circularCylinder_principalCurv_le_one⟩ 1 1 μc 1 1 1 1 (1 / 10)
      Bornology.IsBounded (unitDiskOpens : Set ℝ²) ∧
      ContinuousOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      Set.InjOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      (∃ Y : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume unitDiskOpens 2),
        ∀ i : Fin 3, TauCeti.W1p.value (Y i) =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
          fun x ↦ circularCylinderParam x i) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ √3) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), 1 ≤ (gradTheta0 circularCylinderParam x).det) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²),
        max |principalCurv1 circularCylinderParam x|
          |principalCurv2 circularCylinderParam x| ≤ 1) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2 * √3 ∧ (1 / 10 : ℝ) * 1 < 1 / 2 ∧
        (1 / 10 : ℝ) ^ 2 < ((5 - 2 * √6) * ((1 / 2 : ℝ) ^ 2 - 12) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2)) *
          (curvMinEig 1 1 1 1 1 / shellInftyMaxEig 1 1)) ∧
      ((1 / 10 : ℝ) * 1 < 1 / (5 : ℝ) ∧
        max (1 + √2 / 2)
          ((1 + √(1 + 3 * (shellInftyMaxEig 1 1 / shellInftyMinEig 1 1))) / 2) < (5 : ℝ)) ∧
      th1h3CounterexampleState ≠ 0 ∧
      B₃ th1h3CounterexampleState th1h3CounterexampleState < 0 ∧
      ¬ IsCoercive B₃ := by
  have hraw := th1h3_exists_neg_energy_large_muc
    circularCylinder_contDiffAt_unitDisk ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩
    one_pos circularCylinder_det_gradTheta0_ge_one ⟨1, circularCylinder_principalCurv_le_one⟩
    1 1 1 1 1 1 1
  rcases hraw with ⟨μc, h1_lt, hμc_pos, hneg⟩
  exact ⟨μc, h1_lt, hμc_pos, isBounded_unitDiskOpens, circularCylinder_continuousOn_unitDisk,
    injOn_circularCylinderParam_unitDisk, circularCylinderParam_mem_sobolevH1,
    circularCylinder_contDiffAt_unitDisk, circularCylinder_gradTheta0_le_sqrt3,
    circularCylinder_det_gradTheta0_ge_one, circularCylinder_principalCurv_le_one,
    printed_th1h3_branch_i_unit, printed_th1h3_branch_ii_unit,
    th1h3CounterexampleState_ne_zero, hneg,
    not_isCoercive_of_diag_neg (V := AdmissibleSpace unitDiskOpens)
      _ th1h3CounterexampleState hneg⟩

/-- Counterexample to unique weak solvability under the printed hypotheses of the truncated
$O(h^3)$ theorem: on the curved circular cylinder `circularCylinderParam` over `unitDiskOpens`
with `\mu = \lambda = L_c = b_1 = b_2 = b_3 = 1`, `h = 1 / 10`, `\alpha = 1 / 2`, and `a = 5`,
there exist `\mu_c \ge 1` (`0 < \mu_c`) and a bounded linear load
`PiLin : StrongDual ℝ (AdmissibleSpace unitDiskOpens)` such that all standing/local regularity
assumptions, all constitutive positivity assumptions, and both printed thickness bounds `(i)` and
`(ii)` hold simultaneously (and the full $O(h^5)$ variational problem admits a unique weak
solution), yet the truncated $O(h^3)$ variational problem fails unique weak solvability in
`AdmissibleSpace unitDiskOpens`. -/
theorem erratum_th1h3_not_existsUnique :
    ∃ (μc : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace unitDiskOpens)),
      1 ≤ μc ∧ 0 < μc ∧
      Bornology.IsBounded (unitDiskOpens : Set ℝ²) ∧
      ContinuousOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      Set.InjOn circularCylinderParam (unitDiskOpens : Set ℝ²) ∧
      (∃ Y : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume unitDiskOpens 2),
        ∀ i : Fin 3, TauCeti.W1p.value (Y i) =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
          fun x ↦ circularCylinderParam x i) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ √3) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²), 1 ≤ (gradTheta0 circularCylinderParam x).det) ∧
      (∀ x ∈ (unitDiskOpens : Set ℝ²),
        max |principalCurv1 circularCylinderParam x|
          |principalCurv2 circularCylinderParam x| ≤ 1) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2 * √3 ∧ (1 / 10 : ℝ) * 1 < 1 / 2 ∧
        (1 / 10 : ℝ) ^ 2 < ((5 - 2 * √6) * ((1 / 2 : ℝ) ^ 2 - 12) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2)) *
          (curvMinEig 1 1 1 1 1 / shellInftyMaxEig 1 1)) ∧
      ((1 / 10 : ℝ) * 1 < 1 / (5 : ℝ) ∧
        max (1 + √2 / 2)
          ((1 + √(1 + 3 * (shellInftyMaxEig 1 1 / shellInftyMinEig 1 1))) / 2) < (5 : ℝ)) ∧
      (∃! u : AdmissibleSpace unitDiskOpens, ∀ w : AdmissibleSpace unitDiskOpens,
        shellBilinFormH5 circularCylinder_contDiffAt_unitDisk
          ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩
          one_pos circularCylinder_det_gradTheta0_ge_one
          ⟨1, circularCylinder_principalCurv_le_one⟩ 1 1 μc 1 1 1 1 (1 / 10) u w = PiLin w) ∧
      ¬ (∃! u : AdmissibleSpace unitDiskOpens, ∀ w : AdmissibleSpace unitDiskOpens,
        shellBilinFormH3 circularCylinder_contDiffAt_unitDisk
          ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩
          one_pos circularCylinder_det_gradTheta0_ge_one
          ⟨1, circularCylinder_principalCurv_le_one⟩ 1 1 μc 1 1 1 1 (1 / 10) u w = PiLin w) := by
  have hneg_ex := th1h3_exists_neg_energy_large_muc
    circularCylinder_contDiffAt_unitDisk ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩
    one_pos circularCylinder_det_gradTheta0_ge_one ⟨1, circularCylinder_principalCurv_le_one⟩
    1 1 1 1 1 1 1
  have hbd := shell_h3_breakdown_on_domain
    circularCylinder_contDiffAt_unitDisk ⟨√3, circularCylinder_gradTheta0_le_sqrt3⟩
    one_pos circularCylinder_det_gradTheta0_ge_one isBounded_unitDiskOpens
    circularCylinder_principalCurv_le_one th1h3CounterexampleState hneg_ex
  rcases hbd with ⟨μc, PiLin, h1_le, hμc_pos, hex5, hnot⟩
  exact ⟨μc, PiLin, h1_le, hμc_pos, isBounded_unitDiskOpens,
    circularCylinder_continuousOn_unitDisk, injOn_circularCylinderParam_unitDisk,
    circularCylinderParam_mem_sobolevH1, circularCylinder_contDiffAt_unitDisk,
    circularCylinder_gradTheta0_le_sqrt3, circularCylinder_det_gradTheta0_ge_one,
    circularCylinder_principalCurv_le_one, printed_th1h3_branch_i_unit,
    printed_th1h3_branch_ii_unit, hex5, hnot⟩

end GeneralDomainHelpers

end Papers.arxiv_2208_04574

end
