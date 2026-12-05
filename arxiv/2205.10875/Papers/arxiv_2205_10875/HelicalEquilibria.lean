module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v1),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10875.CoupleEquilibria
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Helical Couple Equilibria, Circular Pure Bending, and Prop 4.6 Counterexamples

This module formalizes Proposition 4.6, circular-helix centerline integration, the circular
pure-bending specialization (`θ = π / 2`, `M₃ = 0`), large-couple `M₁ → ±∞` limits, and
Proposition 4.6 typographical counterexamples of Section 4.3 ("Rod subject to isolated contact
couples") of K. R. Rajagopal and Casey Rodriguez, *"On an elastic strain-limiting special
Cosserat rod model"* (`arXiv:2205.10875v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.helicalCompliancePrefactor`, `Papers.arxiv_2205_10875.helicalPhi`,
  `Papers.arxiv_2205_10875.helicalPsi`,
  `Papers.arxiv_2205_10875.helical_couple_equilibrium_characterization`, and
  `Papers.arxiv_2205_10875.helical_centerline_helix_formula`: helical isolated-couple
  characterization (with repaired `1 / α ^ 2` factor in `φ`) and circular-helix integration of
  the centerline (`r'` with repaired `\sin φ(s) g₂` coefficient).
- `Papers.arxiv_2205_10875.helicalCoupleConfig` and
  `Papers.arxiv_2205_10875.helicalCoupleEquilibrium`: explicit helical equilibrium construction.
- `Papers.arxiv_2205_10875.circularBendingCenterline`,
  `Papers.arxiv_2205_10875.circularBendingU1`, `Papers.arxiv_2205_10875.circularBendingU2`,
  `Papers.arxiv_2205_10875.circularBendingCenterline_geometry`, and
  `Papers.arxiv_2205_10875.circularBending_pure_bending_strains`: circular pure-bending
  specialization and `M₁ → ±∞` curvature limits.
- `Papers.arxiv_2205_10875.exists_printed_prop46_phi_counterexample` and
  `Papers.arxiv_2205_10875.exists_printed_prop46_rprimehelix_counterexample`: genuine-carrier
  strain-limited equilibrium counterexamples refuting the two Proposition 4.6 printing slips.

## Source correspondence

- Section 4.3 (`Strain_Limited_SCRod.tex`, lines 1272–1349): Proposition 4.6,
  , helix parameters `(a, b)` (line 1321), and circular pure bending with
  `M₁ → ±∞` limits (lines 1323–1348).

## Formalization Notes

Two typographical slips in Proposition 4.6 of `arXiv:2205.10875v1` are accompanied by
genuine-carrier strain-limited equilibrium counterexamples:
1. Line 1280 omits `1 / α ^ 2` in `\varphi(s)` from `\sin\theta \varphi' = -u M₁` with
   `u = [1 + Q^*(m, n)^{p / 2}]^{-1 / p} / α ^ 2` (retained in `\psi(s)` and line 1328); refuted
   for `α = 2` in `exists_printed_prop46_phi_counterexample`.
2. Line 1317 prints `\cos\varphi(s) \boldsymbol{g}_2` in place of
   `\sin\varphi(s) \boldsymbol{g}_2` when expanding `v_3 \boldsymbol{d}_3(s)` via
   ; refuted at `s = 0` (`\varphi(0) = 0`) in
   `exists_printed_prop46_rprimehelix_counterexample`.
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace


private theorem eq_const_of_deriv_eq_zero_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {f : ℝ → E} (hf : Differentiable ℝ f)
    (hd : ∀ s ∈ Set.Icc 0 L, deriv f s = 0) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) : f a = f b := by
  have hle := (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s _ ↦ hf s) (fun s hs ↦ by rw [hd s hs, norm_zero]) hb ha
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem eq_linear_of_deriv_eq_const_Icc {L c : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hf : Differentiable ℝ f)
    (hd : ∀ s ∈ Set.Icc 0 L, deriv f s = c) {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    f s = c * s + f 0 := by
  let g : ℝ → ℝ := fun t ↦ f t - c * t
  have hg_deriv : ∀ t ∈ Set.Icc 0 L, deriv g t = 0 := fun t ht ↦ by
    have hsub := ((hf t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)).deriv
    change deriv g t = _ at hsub; rw [hsub, hd t ht, mul_one, sub_self]
  have heq := eq_const_of_deriv_eq_zero_Icc (hf.sub ((differentiable_id).const_mul c))
    hg_deriv hs ⟨le_rfl, le_of_lt hL⟩
  dsimp [g] at heq; linarith

private theorem deriv_eq_zero_of_eq_zero_Icc {L s : ℝ} (hL : 0 < L) (hs : s ∈ Set.Icc 0 L)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f s) (hzero : ∀ t ∈ Set.Icc 0 L, f t = 0) :
    deriv f s = 0 := by
  have huniq := uniqueDiffOn_Icc hL s hs
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin huniq,
    derivWithin_congr (fun t ht ↦ hzero t ht) (hzero s hs),
    (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt.derivWithin huniq]

private theorem norm_sq_span_zero_one {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g)
    (x y : ℝ) : ‖x • g 0 + y • g 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hg.inner_self 0, hg.inner_self 1, hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
  ring

private theorem tendsto_compliance_mul_atTop (P : RodMaterialConstants) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (1 + c * |x| ^ P.p) ^ (-(1 / P.p)) * x)
      Filter.atTop (nhds (c ^ (-(1 / P.p)))) := by
  have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
  have hlim_inner : Filter.Tendsto (fun x : ℝ ↦ x ^ (-P.p) + c) Filter.atTop (nhds c) := by
    simpa only [zero_add] using (tendsto_rpow_neg_atTop P.hp).add_const c
  refine (((continuousAt_id.rpow_const (Or.inl (ne_of_gt hc))).tendsto).comp hlim_inner).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hprod : x ^ P.p * x ^ (-P.p) = 1 := by rw [← rpow_add hx, add_neg_cancel, rpow_zero]
  have hfac : 1 + c * |x| ^ P.p = x ^ P.p * (x ^ (-P.p) + c) := by
    rw [abs_of_pos hx]; linear_combination -hprod
  have hxinv : (x ^ P.p) ^ (-(1 / P.p)) = x⁻¹ := by
    rw [← rpow_mul (le_of_lt hx), show P.p * (-(1 / P.p)) = -1 by field_simp, rpow_neg_one]
  rw [hfac, mul_rpow (le_of_lt (rpow_pos_of_pos hx P.p))
    (le_of_lt (add_pos (rpow_pos_of_pos hx (-P.p)) hc)), hxinv]
  calc
    (x ^ (-P.p) + c) ^ (-(1 / P.p)) = (x ^ (-P.p) + c) ^ (-(1 / P.p)) * (x⁻¹ * x) := by
      rw [inv_mul_cancel₀ hx_ne, mul_one]
    _ = x⁻¹ * (x ^ (-P.p) + c) ^ (-(1 / P.p)) * x := by ring

private theorem inner_basis02_eq {f : Fin 3 → Vec3} (hf : IsRightHandedOrthonormalFrame f)
    (a b : ℝ) : (fun k : Fin 3 ↦ ⟪a • f 0 + b • f 2, f k⟫) = ![a, 0, b] := by
  funext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, inner_add_left, real_inner_smul_left]
  · rw [hf.inner_self 0, hf.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]; ring
  · rw [hf.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
      hf.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]; ring
  · rw [hf.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), hf.inner_self 2]; ring

private theorem inner_basis2_eq {f : Fin 3 → Vec3} (hf : IsRightHandedOrthonormalFrame f)
    (c : ℝ) : (fun k : Fin 3 ↦ ⟪c • f 2, f k⟫) = ![0, 0, c] := by
  simpa using inner_basis02_eq hf 0 c

/-- Compliance prefactor `[1 + |M₁|^p (1 / α² + (η² / det23) cot² θ)^(p / 2)]^(-1 / p)` of a
helical isolated-couple state. -/
noncomputable def helicalCompliancePrefactor (P : RodMaterialConstants) (M₁ θ : ℝ) : ℝ :=
  (1 + |M₁| ^ P.p * (1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2) ^ (P.p / 2)) ^
    (-(1 / P.p))

/-- Definitional formula for `helicalCompliancePrefactor`. -/
theorem helicalCompliancePrefactor_def (P : RodMaterialConstants) (M₁ θ : ℝ) :
    helicalCompliancePrefactor P M₁ θ =
      (1 + |M₁| ^ P.p * (1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2) ^ (P.p / 2)) ^
        (-(1 / P.p)) := by rfl

/-- Positivity of `helicalCompliancePrefactor`. -/
theorem helicalCompliancePrefactor_pos (P : RodMaterialConstants) (M₁ θ : ℝ) :
    0 < helicalCompliancePrefactor P M₁ θ := by
  rw [helicalCompliancePrefactor_def]
  have hbase : 0 ≤ 1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2 :=
    add_nonneg (one_div_nonneg.mpr (sq_nonneg P.α))
      (mul_nonneg (div_nonneg (sq_nonneg P.η) (le_of_lt P.det23_pos)) (sq_nonneg _))
  exact rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (rpow_nonneg (abs_nonneg M₁) _) (rpow_nonneg hbase _))) _

/-- Azimuthal angle `φ(s)` of a helical isolated-couple equilibrium with `φ(0) = 0` and `γ = 1`
(restoring the factor `1 / α ^ 2` from `u = complianceFactor / α ^ 2`). -/
noncomputable def helicalPhi (P : RodMaterialConstants) (M₁ θ s : ℝ) : ℝ :=
  -helicalCompliancePrefactor P M₁ θ * (1 / P.α ^ 2) * M₁ * (Real.sin θ)⁻¹ * s

/-- Definitional formula for `helicalPhi`. -/
theorem helicalPhi_def (P : RodMaterialConstants) (M₁ θ s : ℝ) :
    helicalPhi P M₁ θ s =
      -helicalCompliancePrefactor P M₁ θ * (1 / P.α ^ 2) * M₁ * (Real.sin θ)⁻¹ * s := by rfl

/-- Twist angle `ψ(s)` of a helical isolated-couple equilibrium with initial value `ψ₀` and
`γ = 1`. -/
noncomputable def helicalPsi (P : RodMaterialConstants) (M₁ θ ψ₀ s : ℝ) : ℝ :=
  -(1 - P.det23 / (P.α ^ 2 * P.η ^ 2)) * helicalCompliancePrefactor P M₁ θ *
      (P.η ^ 2 / P.det23) * M₁ * Real.cot θ * s + ψ₀

/-- Definitional formula for `helicalPsi`. -/
theorem helicalPsi_def (P : RodMaterialConstants) (M₁ θ ψ₀ s : ℝ) :
    helicalPsi P M₁ θ ψ₀ s =
      -(1 - P.det23 / (P.α ^ 2 * P.η ^ 2)) * helicalCompliancePrefactor P M₁ θ *
          (P.η ^ 2 / P.det23) * M₁ * Real.cot θ * s + ψ₀ := by rfl

/-- Azimuthal winding rate `φ'` of a helical isolated-couple state. -/
noncomputable def helicalAzimuthRate (P : RodMaterialConstants) (M₁ θ : ℝ) : ℝ :=
  -helicalCompliancePrefactor P M₁ θ * (1 / P.α ^ 2) * M₁ * (Real.sin θ)⁻¹

/-- Constant dilatation `v₃` of a helical isolated-couple state. -/
noncomputable def helicalDilatationV3 (P : RodMaterialConstants) (M₁ θ : ℝ) : ℝ :=
  1 + helicalCompliancePrefactor P M₁ θ * (P.ι / P.det23) * M₁ * Real.cot θ

/-- Signed helix radius `a = v₃ sin θ / φ'` of a helical isolated-couple state. -/
noncomputable def helicalSignedRadius (P : RodMaterialConstants) (M₁ θ : ℝ) : ℝ :=
  helicalDilatationV3 P M₁ θ * Real.sin θ / helicalAzimuthRate P M₁ θ

/-- Axial pitch rate `b = v₃ cos θ` of a helical isolated-couple state. -/
noncomputable def helicalAxialRate (P : RodMaterialConstants) (M₁ θ : ℝ) : ℝ :=
  helicalDilatationV3 P M₁ θ * Real.cos θ

/-- Explicit helical centerline curve `r(s)` starting at `r₀` for parameters `(P, g, θ₀, M₁)`. -/
noncomputable def helicalCenterline (P : RodMaterialConstants) (g : Fin 3 → Vec3) (r₀ : Vec3)
    (θ₀ M₁ s : ℝ) : Vec3 :=
  r₀ + (helicalSignedRadius P M₁ θ₀ * Real.sin (helicalPhi P M₁ θ₀ s)) • g 0 +
    (helicalSignedRadius P M₁ θ₀ * (1 - Real.cos (helicalPhi P M₁ θ₀ s))) • g 1 +
    (helicalAxialRate P M₁ θ₀ * s) • g 2

/-- Definitional formula for `helicalCenterline`. -/
theorem helicalCenterline_def (P : RodMaterialConstants) (g : Fin 3 → Vec3) (r₀ : Vec3)
    (θ₀ M₁ s : ℝ) :
    helicalCenterline P g r₀ θ₀ M₁ s =
      r₀ + (helicalSignedRadius P M₁ θ₀ * Real.sin (helicalPhi P M₁ θ₀ s)) • g 0 +
        (helicalSignedRadius P M₁ θ₀ * (1 - Real.cos (helicalPhi P M₁ θ₀ s))) • g 1 +
        (helicalAxialRate P M₁ θ₀ * s) • g 2 := by rfl

private theorem hasDerivAt_helicalPhi (P : RodMaterialConstants) (M₁ θ s : ℝ) :
    HasDerivAt (helicalPhi P M₁ θ) (helicalAzimuthRate P M₁ θ) s :=
  ((hasDerivAt_id s).const_mul (helicalAzimuthRate P M₁ θ)).congr_deriv (mul_one _)

private theorem hasDerivAt_helicalPsi (P : RodMaterialConstants) (M₁ θ ψ₀ s : ℝ) :
    HasDerivAt (helicalPsi P M₁ θ ψ₀)
      (-(1 - P.det23 / (P.α ^ 2 * P.η ^ 2)) * helicalCompliancePrefactor P M₁ θ *
        (P.η ^ 2 / P.det23) * M₁ * Real.cot θ) s :=
  (((hasDerivAt_id s).const_mul _).add_const ψ₀).congr_deriv (mul_one _)

private theorem hasDerivAt_helicalCenterline (P : RodMaterialConstants) (g : Fin 3 → Vec3)
    (r₀ : Vec3) {θ₀ M₁ : ℝ} (hsin : Real.sin θ₀ ≠ 0) (hM₁ : M₁ ≠ 0) (s : ℝ) :
    HasDerivAt (helicalCenterline P g r₀ θ₀ M₁)
      (helicalDilatationV3 P M₁ θ₀ • eulerE g (helicalPhi P M₁ θ₀ s) θ₀ 2) s := by
  let ω := helicalAzimuthRate P M₁ θ₀
  let a := helicalSignedRadius P M₁ θ₀
  let b := helicalAxialRate P M₁ θ₀
  have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (ne_of_gt (helicalCompliancePrefactor_pos P M₁ θ₀)))
    (ne_of_gt (one_div_pos.mpr (sq_pos_of_pos P.hα)))) hM₁) (inv_ne_zero hsin)
  have haω : a * ω = helicalDilatationV3 P M₁ θ₀ * Real.sin θ₀ := div_mul_cancel₀ _ hω_ne
  have hφ := hasDerivAt_helicalPhi P M₁ θ₀ s
  have hc0 : HasDerivAt (fun t ↦ a * Real.sin (helicalPhi P M₁ θ₀ t))
      (helicalDilatationV3 P M₁ θ₀ * Real.sin θ₀ * Real.cos (helicalPhi P M₁ θ₀ s)) s :=
    (hφ.sin.const_mul a).congr_deriv (by linear_combination Real.cos (helicalPhi P M₁ θ₀ s) * haω)
  have hc1 : HasDerivAt (fun t ↦ a * (1 - Real.cos (helicalPhi P M₁ θ₀ t)))
      (helicalDilatationV3 P M₁ θ₀ * Real.sin θ₀ * Real.sin (helicalPhi P M₁ θ₀ s)) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub hφ.cos).const_mul a).congr_deriv
      (by linear_combination Real.sin (helicalPhi P M₁ θ₀ s) * haω)
  have hc2 := ((hasDerivAt_id s).const_mul b).congr_deriv (mul_one b)
  refine ((((hasDerivAt_const s r₀).add (hc0.smul_const (g 0))).add
    (hc1.smul_const (g 1))).add (hc2.smul_const (g 2))).congr_deriv ?_
  rw [zero_add, eulerE_two]; dsimp [b, helicalAxialRate]
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem differentiable_helicalCenterline (P : RodMaterialConstants) (g : Fin 3 → Vec3)
    (r₀ : Vec3) (θ₀ M₁ : ℝ) : Differentiable ℝ (helicalCenterline P g r₀ θ₀ M₁) := by
  have hφ : Differentiable ℝ (helicalPhi P M₁ θ₀) := fun s ↦
    (hasDerivAt_helicalPhi P M₁ θ₀ s).differentiableAt
  exact (((differentiable_const r₀).add
    ((hφ.sin.const_mul (helicalSignedRadius P M₁ θ₀)).smul_const (g 0))).add
    (((differentiable_const (1 : ℝ)).sub hφ.cos |>.const_mul
      (helicalSignedRadius P M₁ θ₀)).smul_const (g 1))).add
    (((differentiable_id).const_mul (helicalAxialRate P M₁ θ₀)).smul_const (g 2))

private theorem complianceFactor_helical_eq (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (M₁ θ : ℝ) :
    complianceFactor P ![M₁, 0, -M₁ * Real.cot θ] 0 = helicalCompliancePrefactor P M₁ θ := by
  have hbase : 0 ≤ 1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2 :=
    add_nonneg (one_div_nonneg.mpr (sq_nonneg P.α))
      (mul_nonneg (div_nonneg (sq_nonneg P.η) (le_of_lt P.det23_pos)) (sq_nonneg _))
  have hq : stressQuadForm P ![M₁, 0, -M₁ * Real.cot θ] 0 =
      |M₁| ^ 2 * (1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2) := by
    rw [stressQuadForm_def, sq_abs]; simp; ring
  have hqp : (stressQuadForm P ![M₁, 0, -M₁ * Real.cot θ] 0) ^ (P.p / 2) =
      |M₁| ^ P.p * (1 / P.α ^ 2 + (P.η ^ 2 / P.det23) * Real.cot θ ^ 2) ^ (P.p / 2) := by
    rw [hq, mul_rpow (sq_nonneg |M₁|) hbase, ← rpow_natCast |M₁| 2, ← rpow_mul (abs_nonneg M₁),
      show (2 : ℕ) * (P.p / 2) = P.p by push_cast; ring]
  rw [complianceFactor_def, helicalCompliancePrefactor_def, hγ1, one_rpow, hqp]

private theorem strainFromStress_helical_eq (P : RodMaterialConstants) {m : Fin 3 → ℝ}
    {C M₁ ψs θ₀ : ℝ} (hcf : complianceFactor P m 0 = C)
    (hm0 : m 0 = M₁ * Real.cos ψs) (hm1 : m 1 = -M₁ * Real.sin ψs)
    (hm2 : m 2 = -M₁ * Real.cot θ₀) :
    strainFromStressU P m 0 =
        ![C * (1 / P.α ^ 2) * M₁ * Real.cos ψs, -C * (1 / P.α ^ 2) * M₁ * Real.sin ψs,
          -C * (P.η ^ 2 / P.det23) * M₁ * Real.cot θ₀] ∧
      strainFromStressV P m 0 = ![0, 0, 1 + C * (P.ι / P.det23) * M₁ * Real.cot θ₀] :=
  ⟨by funext k; fin_cases k <;> simp [hcf, hm0, hm1, hm2, div_eq_mul_inv] <;> ring,
    by funext k; fin_cases k <;> simp [hcf, hm2, div_eq_mul_inv]; ring⟩

/-- Compatibility condition for isolated-couple states with `M₂ = 0`, `M₁(0) ≠ 0`, and
`θ(0) ∈ [0, π / 2]`: necessarily `θ(0) ∈ (0, π / 2]`, `φ'(s) ≠ 0` on `[0, cfg.L]`, and
`M₃(0) = -M₁(0) * cot θ(0)`. -/
theorem eulerCoupleM_two_eq_neg_mul_cot_of_ne_zero {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    (hM1_ne : eulerCoupleM eq g φ θ 0 0 ≠ 0) (hθ0 : θ 0 ∈ Set.Icc 0 (Real.pi / 2)) :
    θ 0 ∈ Set.Ioc 0 (Real.pi / 2) ∧
      (∀ s ∈ Set.Icc 0 cfg.L, deriv φ s ≠ 0) ∧
      eulerCoupleM eq g φ θ 0 2 = -eulerCoupleM eq g φ θ 0 0 * Real.cot (θ 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hprod_ne : ∀ s ∈ Set.Icc 0 cfg.L, Real.sin (θ s) * deriv φ s ≠ 0 := fun s hs hz ↦
    hM1_ne ((exists_sin_theta_mul_deriv_phi_eq_zero_iff hconst hparam hf hl hnL hM2).mp
      ⟨s, hs, hz⟩)
  have hsin0_ne : Real.sin (θ 0) ≠ 0 := left_ne_zero_of_mul (hprod_ne 0 h0)
  have hθ0_pos : 0 < θ 0 :=
    (eq_or_lt_of_le hθ0.1).resolve_left fun hz ↦ hsin0_ne (by rw [← hz, Real.sin_zero])
  have hdφ_ne : ∀ s ∈ Set.Icc 0 cfg.L, deriv φ s ≠ 0 := fun s hs ↦
    right_ne_zero_of_mul (hprod_ne s hs)
  have hlin := (mul_eq_zero.mp
    (isolated_couple_reduced_ode_system hconst hparam hf hl hnL hM2 h0).2.2.2.2.2).resolve_right
      (hdφ_ne 0 h0)
  refine ⟨⟨hθ0_pos, hθ0.2⟩, hdφ_ne, ?_⟩
  rw [Real.cot_eq_cos_div_sin]; exact eq_of_sub_eq_zero (by field_simp; linarith)

/-- Characterization of helical strain-limited equilibrium states under isolated contact couples
(`N = 0`, `M₂ = 0`, `M₁(0) ≠ 0`, `θ(0) ∈ (0, π / 2]`, `M₃(0) = -M₁(0) cot θ(0)`, `φ(0) = 0`,
`γ = 1`), including the repaired azimuthal angle `helicalPhi` and tangent expansion along
`{g₁, g₂, g₃}`. -/
theorem helical_couple_equilibrium_characterization {P : RodMaterialConstants} (hγ1 : P.γ = 1)
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    (hM1_ne : eulerCoupleM eq g φ θ 0 0 ≠ 0) (hθ0 : θ 0 ∈ Set.Ioc 0 (Real.pi / 2))
    (hM3 : eulerCoupleM eq g φ θ 0 2 = -eulerCoupleM eq g φ θ 0 0 * Real.cot (θ 0))
    (hφ0 : φ 0 = 0) :
    let M₁ := eulerCoupleM eq g φ θ 0 0
    let θ₀ := θ 0
    let C := helicalCompliancePrefactor P M₁ θ₀
    ∀ s ∈ Set.Icc 0 cfg.L,
      θ s = θ₀ ∧
        deriv φ s ≠ 0 ∧
        φ s = helicalPhi P M₁ θ₀ s ∧
        ψ s = helicalPsi P M₁ θ₀ (ψ 0) s ∧
        cfg.strainU s =
          ![C * (1 / P.α ^ 2) * M₁ * Real.cos (ψ s),
            -C * (1 / P.α ^ 2) * M₁ * Real.sin (ψ s),
            -C * (P.η ^ 2 / P.det23) * M₁ * Real.cot θ₀] ∧
        cfg.strainV s = ![0, 0, 1 + C * (P.ι / P.det23) * M₁ * Real.cot θ₀] ∧
        deriv cfg.r s = cfg.strainV s 2 • cfg.d3 s ∧
        deriv cfg.r s =
          (cfg.strainV s 2 * Real.sin θ₀ * Real.cos (φ s)) • g 0 +
            (cfg.strainV s 2 * Real.sin θ₀ * Real.sin (φ s)) • g 1 +
            (cfg.strainV s 2 * Real.cos θ₀) • g 2 := by
  dsimp only
  set M₁ := eulerCoupleM eq g φ θ 0 0; set θ₀ := θ 0
  set C := helicalCompliancePrefactor P M₁ θ₀
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hsin_ne : Real.sin θ₀ ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi hθ0.1 (lt_of_le_of_lt hθ0.2 (half_lt_self Real.pi_pos)))
  have hθ_eq : ∀ t ∈ Set.Icc 0 cfg.L, θ t = θ₀ :=
    fun t ht ↦ theta_eq_const_of_eulerCoupleM_one_eq_zero hconst hparam hM2 ht h0
  have heM_eq : ∀ t ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ t = ![M₁, 0, -M₁ * Real.cot θ₀] := by
    intro t ht; funext k; fin_cases k
    · exact eulerCoupleM_zero_eq_const_of_isolated_couple hconst hparam hf hl hnL hM2 ht h0
    · exact hM2 t ht
    · simp only [Fin.reduceFinMk,
        eulerCoupleM_two_eq_const_of_isolated_couple hconst hparam hf hl hnL ht h0, hM3]; rfl
  have hcf_eq : ∀ t ∈ Set.Icc 0 cfg.L,
      complianceFactor P (eq.coupleComp t) (eq.forceComp t) = C := fun t ht ↦ by
    rw [complianceFactor_euler_eq P eq hparam ht, heM_eq t ht,
      eulerForceN_zero_of_isolated_couple eq hf hnL g φ θ ht]
    exact complianceFactor_helical_eq P hγ1 M₁ θ₀
  have hstrains : ∀ t ∈ Set.Icc 0 cfg.L,
      cfg.strainU t =
          ![C * (1 / P.α ^ 2) * M₁ * Real.cos (ψ t), -C * (1 / P.α ^ 2) * M₁ * Real.sin (ψ t),
            -C * (P.η ^ 2 / P.det23) * M₁ * Real.cot θ₀] ∧
        cfg.strainV t = ![0, 0, 1 + C * (P.ι / P.det23) * M₁ * Real.cot θ₀] := fun t ht ↦ by
    have hfc := forceComp_zero_of_isolated_couple eq hf hnL ht
    have hcf0 : complianceFactor P (eq.coupleComp t) 0 = C := by rw [← hfc, hcf_eq t ht]
    have hcc0 : eq.coupleComp t 0 = M₁ * Real.cos (ψ t) := by
      rw [coupleComp_zero_eq_eulerCoupleM eq hparam ht, heM_eq t ht]; simp
    have hcc1 : eq.coupleComp t 1 = -M₁ * Real.sin (ψ t) := by
      rw [coupleComp_one_eq_eulerCoupleM eq hparam ht, heM_eq t ht]; simp
    have hcc2 : eq.coupleComp t 2 = -M₁ * Real.cot θ₀ := by
      rw [coupleComp_two_eq_eulerCoupleM eq hparam ht, heM_eq t ht]; rfl
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨hu, hv⟩
    rw [hu, hv, hfc]; exact strainFromStress_helical_eq P hcf0 hcc0 hcc1 hcc2
  set ω := helicalAzimuthRate P M₁ θ₀
  have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (ne_of_gt (helicalCompliancePrefactor_pos P M₁ θ₀)))
    (ne_of_gt (one_div_pos.mpr (sq_pos_of_pos P.hα)))) hM1_ne) (inv_ne_zero hsin_ne)
  have hφ_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv φ t = ω := fun t ht ↦ by
    have hode := sin_theta_mul_deriv_phi_eq hconst hparam ht
    rw [hθ_eq t ht, bendingComplianceU_def, hcf_eq t ht, congr_fun (heM_eq t ht) 0] at hode
    calc deriv φ t = (Real.sin θ₀ * deriv φ t) * (Real.sin θ₀)⁻¹ := by field_simp
      _ = ω := by rw [hode]; dsimp [ω, helicalAzimuthRate]; ring
  have hψ_deriv : ∀ t ∈ Set.Icc 0 cfg.L,
      deriv ψ t =
        -(1 - P.det23 / (P.α ^ 2 * P.η ^ 2)) * C * (P.η ^ 2 / P.det23) * M₁ * Real.cot θ₀ := by
    intro t ht
    have hd := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
    have hprod : Real.cos θ₀ * ω = -C * (1 / P.α ^ 2) * M₁ * Real.cot θ₀ := by
      dsimp [ω, helicalAzimuthRate]; rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]; ring
    have hu2 : cfg.strainU t 2 = -C * (P.η ^ 2 / P.det23) * M₁ * Real.cot θ₀ :=
      congr_fun (hstrains t ht).1 2
    rw [hθ_eq t ht, hφ_deriv t ht, hprod, hu2] at hd
    have hα_ne := ne_of_gt P.hα; have hη_ne := ne_of_gt P.hη; have hΔ_ne := ne_of_gt P.det23_pos
    generalize P.det23 = D at hΔ_ne hd ⊢
    have halg : -C * (P.η ^ 2 / D) * M₁ * Real.cot θ₀ - (-C * (1 / P.α ^ 2) * M₁ * Real.cot θ₀) =
        -(1 - D / (P.α ^ 2 * P.η ^ 2)) * C * (P.η ^ 2 / D) * M₁ * Real.cot θ₀ := by
      field_simp; ring
    linarith
  intro s hs
  have hφ_eq : φ s = helicalPhi P M₁ θ₀ s := by
    rw [eq_linear_of_deriv_eq_const_Icc cfg.hL hparam.differentiable_φ hφ_deriv hs, hφ0, add_zero]
    rfl
  have hψ_eq : ψ s = helicalPsi P M₁ θ₀ (ψ 0) s := by
    rw [eq_linear_of_deriv_eq_const_Icc cfg.hL hparam.differentiable_ψ hψ_deriv hs]; rfl
  rcases hstrains s hs with ⟨hus, hvs⟩
  have hdr_d3 : deriv cfg.r s = cfg.strainV s 2 • cfg.d3 s := by
    rw [cfg.deriv_r_eq_sum_strainV hs, Fin.sum_univ_three, congr_fun hvs 0, congr_fun hvs 1]
    simp [cfg.frame_two]
  have hdr_g : deriv cfg.r s =
      (cfg.strainV s 2 * Real.sin θ₀ * Real.cos (φ s)) • g 0 +
        (cfg.strainV s 2 * Real.sin θ₀ * Real.sin (φ s)) • g 1 +
        (cfg.strainV s 2 * Real.cos θ₀) • g 2 := by
    rw [hdr_d3, ← cfg.frame_two, hparam.frame_eq hs, hθ_eq s hs, eulerFrame_two, eulerE_two]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨hθ_eq s hs, hφ_deriv s hs ▸ hω_ne, hφ_eq, hψ_eq, hus, hvs, hdr_d3, hdr_g⟩

/-- Integrated circular-helix geometry of the centerline `r(s)` for any helical isolated-couple
equilibrium: `r(s)` winds around the axis through `r(0) + a • g₂` parallel to `g₃` with signed
radius `a = v₃(0) sin θ(0) / φ'(0)` (Euclidean radius `|a|`) and axial pitch rate
`b = v₃(0) cos θ(0)`. -/
theorem helical_centerline_helix_formula {P : RodMaterialConstants} (hγ1 : P.γ = 1)
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    (hM1_ne : eulerCoupleM eq g φ θ 0 0 ≠ 0) (hθ0 : θ 0 ∈ Set.Ioc 0 (Real.pi / 2))
    (hM3 : eulerCoupleM eq g φ θ 0 2 = -eulerCoupleM eq g φ θ 0 0 * Real.cot (θ 0))
    (hφ0 : φ 0 = 0) :
    let a := cfg.strainV 0 2 * Real.sin (θ 0) / deriv φ 0
    let b := cfg.strainV 0 2 * Real.cos (θ 0)
    let c := cfg.r 0 + a • g 1
    ∀ s ∈ Set.Icc 0 cfg.L,
      cfg.r s - cfg.r 0 =
          (a * Real.sin (φ s)) • g 0 + (a * (1 - Real.cos (φ s))) • g 1 + (b * s) • g 2 ∧
        cfg.r s - c =
          (a * Real.sin (φ s)) • g 0 - (a * Real.cos (φ s)) • g 1 + (b * s) • g 2 ∧
        ‖(cfg.r s - c) - (b * s) • g 2‖ = |a| ∧ ⟪cfg.r s - c, g 2⟫ = b * s := by
  dsimp only
  have hchar := helical_couple_equilibrium_characterization hγ1 hconst hparam hf hl hnL hM2
    hM1_ne hθ0 hM3 hφ0
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  set M₁ := eulerCoupleM eq g φ θ 0 0; set θ₀ := θ 0
  have hsin_ne : Real.sin θ₀ ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi hθ0.1 (lt_of_le_of_lt hθ0.2 (half_lt_self Real.pi_pos)))
  have hv3_eq : cfg.strainV 0 2 = helicalDilatationV3 P M₁ θ₀ :=
    congr_fun (hchar 0 h0).2.2.2.2.2.1 2
  have hω_eq : deriv φ 0 = helicalAzimuthRate P M₁ θ₀ := by
    have hd0 := deriv_eq_zero_of_eq_zero_Icc cfg.hL h0
      ((hparam.differentiable_φ 0).sub (hasDerivAt_helicalPhi P M₁ θ₀ 0).differentiableAt)
      (fun t ht ↦ sub_eq_zero.mpr (hchar t ht).2.2.1)
    exact sub_eq_zero.mp ((((hparam.differentiable_φ 0).hasDerivAt.sub
      (hasDerivAt_helicalPhi P M₁ θ₀ 0)).deriv).symm.trans hd0)
  have hr_eq : ∀ s ∈ Set.Icc 0 cfg.L, cfg.r s = helicalCenterline P g (cfg.r 0) θ₀ M₁ s := by
    intro s hs
    have hd_zero : ∀ t ∈ Set.Icc 0 cfg.L,
        deriv (cfg.r - helicalCenterline P g (cfg.r 0) θ₀ M₁) t = 0 := fun t ht ↦ by
      have hdr := (hchar t ht).2.2.2.2.2.2.2
      have hvt : cfg.strainV t 2 = helicalDilatationV3 P M₁ θ₀ :=
        congr_fun (hchar t ht).2.2.2.2.2.1 2
      rw [hvt, (hchar t ht).2.2.1] at hdr
      rw [((cfg.differentiable_r t).hasDerivAt.sub
        (hasDerivAt_helicalCenterline P g (cfg.r 0) hsin_ne hM1_ne t)).deriv, hdr, eulerE_two]
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul]; ring
    have heq := eq_const_of_deriv_eq_zero_Icc
      (cfg.differentiable_r.sub (differentiable_helicalCenterline P g (cfg.r 0) θ₀ M₁))
      hd_zero hs h0
    have hc0 : helicalCenterline P g (cfg.r 0) θ₀ M₁ 0 = cfg.r 0 := by
      simp [helicalCenterline, helicalPhi]
    dsimp at heq; rw [hc0, sub_self] at heq; exact sub_eq_zero.mp heq
  intro s hs
  set a := cfg.strainV 0 2 * Real.sin θ₀ / deriv φ 0
  set b := cfg.strainV 0 2 * Real.cos θ₀; set c := cfg.r 0 + a • g 1
  have ha_eq : a = helicalSignedRadius P M₁ θ₀ := by dsimp [a]; rw [hv3_eq, hω_eq]; rfl
  have hb_eq : b = helicalAxialRate P M₁ θ₀ := by dsimp [b]; rw [hv3_eq]; rfl
  have hrel1 : cfg.r s - cfg.r 0 =
      (a * Real.sin (φ s)) • g 0 + (a * (1 - Real.cos (φ s))) • g 1 + (b * s) • g 2 := by
    rw [hr_eq s hs, helicalCenterline_def, ← ha_eq, ← hb_eq, ((hchar s hs).2.2.1).symm]; abel
  have hrel2 : cfg.r s - c =
      (a * Real.sin (φ s)) • g 0 - (a * Real.cos (φ s)) • g 1 + (b * s) • g 2 := by
    rw [show cfg.r s - c = (cfg.r s - cfg.r 0) - a • g 1 by dsimp [c]; abel, hrel1]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨hrel1, hrel2, ?_, ?_⟩
  · rw [hrel2, add_sub_cancel_right, sub_eq_add_neg, ← neg_smul,
      ← Real.sqrt_sq (norm_nonneg _), norm_sq_span_zero_one hparam.hg]
    have hsq : (a * Real.sin (φ s)) ^ 2 + (- (a * Real.cos (φ s))) ^ 2 = a ^ 2 := by
      linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (φ s)
    rw [hsq, Real.sqrt_sq_eq_abs]
  · rw [hrel2, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hparam.hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
      hparam.hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), hparam.hg.inner_self 2]; ring

/-! ## Explicit Helical Equilibrium, Circular Pure Bending, and Prop 4.6 Counterexamples -/

/-- Explicit Cosserat rod configuration for a helical isolated-couple state of length `L > 0`,
ambient frame `g`, initial position `r₀`, polar angle `θ₀`, initial twist angle `ψ₀`, and couple
component `M₁`. -/
noncomputable def helicalCoupleConfig (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₁ : ℝ) :
    RodConfiguration :=
  eulerRodConfiguration L hL g hg (helicalCenterline P g r₀ θ₀ M₁)
    (helicalPhi P M₁ θ₀) (fun _ ↦ θ₀) (helicalPsi P M₁ θ₀ ψ₀)
    (differentiable_helicalCenterline P g r₀ θ₀ M₁)
    (fun s ↦ (hasDerivAt_helicalPhi P M₁ θ₀ s).differentiableAt) (differentiable_const θ₀)
    (fun s ↦ (hasDerivAt_helicalPsi P M₁ θ₀ ψ₀ s).differentiableAt)

/-- Explicit static equilibrium state associated with `helicalCoupleConfig` under the constant
spatial couple `m(s) = -(M₁ / sin θ₀) • g₃ = M₁ e₁(s) - M₁ cot θ₀ e₃(s)` and zero contact force
and body loads. -/
noncomputable def helicalCoupleEquilibrium (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₁ : ℝ) :
    RodEquilibrium (helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁) where
  n := fun _ ↦ 0
  m := fun _ ↦ -(M₁ / Real.sin θ₀) • g 2
  f := fun _ ↦ 0
  l := fun _ ↦ 0
  differentiable_n := differentiable_const 0
  differentiable_m := differentiable_const _
  linear_momentum := fun _ _ ↦ by simp
  angular_momentum := fun _ _ ↦ by simp

@[simp]
theorem helicalCoupleConfig_L (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₁ : ℝ) :
    (helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁).L = L := by
  exact eulerRodConfiguration_L _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem helicalCoupleConfig_r (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₁ : ℝ) :
    (helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁).r = helicalCenterline P g r₀ θ₀ M₁ := by
  exact eulerRodConfiguration_r _ _ _ _ _ _ _ _ _ _ _ _

/-- When `P.γ = 1`, `θ₀ ∈ (0, π / 2]`, and `M₁ ≠ 0`, `helicalCoupleConfig` and
`helicalCoupleEquilibrium` form a genuine strain-limited equilibrium satisfying
`eulerCoupleM = ![M₁, 0, -M₁ * cot θ₀]` on `[0, L]`. -/
theorem helicalCouple_isStrainLimitedEquilibrium (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioc 0 (Real.pi / 2)) (ψ₀ : ℝ) {M₁ : ℝ}
    (hM₁ : M₁ ≠ 0) :
    let cfg := helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁
    let eq := helicalCoupleEquilibrium P L hL g hg r₀ θ₀ ψ₀ M₁
    IsStrainLimitedEquilibrium P cfg eq ∧
      HasEulerParameterization cfg g (helicalPhi P M₁ θ₀) (fun _ ↦ θ₀)
        (helicalPsi P M₁ θ₀ ψ₀) ∧
      ∀ s ∈ Set.Icc 0 L,
        eulerCoupleM eq g (helicalPhi P M₁ θ₀) (fun _ ↦ θ₀) s = ![M₁, 0, -M₁ * Real.cot θ₀] := by
  dsimp only
  let cfg := helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁
  let eq := helicalCoupleEquilibrium P L hL g hg r₀ θ₀ ψ₀ M₁
  let φ := helicalPhi P M₁ θ₀; let θ : ℝ → ℝ := fun _ ↦ θ₀; let ψ := helicalPsi P M₁ θ₀ ψ₀
  have hparam : HasEulerParameterization cfg g φ θ ψ :=
    eulerRodConfiguration_hasEulerParameterization L hL g hg _ _ _ _ _ _ _ _
  have hsin_ne : Real.sin θ₀ ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (lt_of_le_of_lt hθ₀.2 (half_lt_self Real.pi_pos)))
  have hm_euler : ∀ s : ℝ,
      eq.m s = M₁ • eulerE g (φ s) θ₀ 0 + (-M₁ * Real.cot θ₀) • eulerE g (φ s) θ₀ 2 := fun s ↦ by
    change -(M₁ / Real.sin θ₀) • g 2 = _
    rw [g2_eq_eulerE g (φ s) θ₀, Real.cot_eq_cos_div_sin]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  have heM : ∀ s : ℝ, eulerCoupleM eq g φ θ s = ![M₁, 0, -M₁ * Real.cot θ₀] := fun s ↦ by
    convert inner_basis02_eq (isRightHandedOrthonormalFrame_eulerE hg (φ s) θ₀) M₁
      (-M₁ * Real.cot θ₀) using 2 with k
    rw [eulerCoupleM_apply, hm_euler s]
  refine ⟨(isStrainLimitedEquilibrium_iff P cfg eq).mpr fun s hs ↦ ?_, hparam, fun s _ ↦ heM s⟩
  set C := helicalCompliancePrefactor P M₁ θ₀
  have hfc : eq.forceComp s = 0 := by
    funext k; rw [eq.forceComp_apply]; change ⟪(0 : Vec3), _⟫ = 0; simp
  have heF : eulerForceN eq g φ θ s = 0 := by
    funext k; rw [eulerForceN_apply]; change ⟪(0 : Vec3), _⟫ = 0; simp
  have hcf0 : complianceFactor P (eq.coupleComp s) 0 = C := by
    rw [← hfc, complianceFactor_euler_eq P eq hparam hs, heM s, heF]
    exact complianceFactor_helical_eq P hγ1 M₁ θ₀
  have hcc0 : eq.coupleComp s 0 = M₁ * Real.cos (ψ s) := by
    rw [coupleComp_zero_eq_eulerCoupleM eq hparam hs, heM s]; simp
  have hcc1 : eq.coupleComp s 1 = -M₁ * Real.sin (ψ s) := by
    rw [coupleComp_one_eq_eulerCoupleM eq hparam hs, heM s]; simp
  have hcc2 : eq.coupleComp s 2 = -M₁ * Real.cot θ₀ := by
    rw [coupleComp_two_eq_eulerCoupleM eq hparam hs, heM s]; rfl
  rcases strainFromStress_helical_eq P hcf0 hcc0 hcc1 hcc2 with ⟨hsu, hsv⟩
  have hdφ := (hasDerivAt_helicalPhi P M₁ θ₀ s).deriv
  have hdθ : deriv θ s = 0 := deriv_const s θ₀
  have hdψ := (hasDerivAt_helicalPsi P M₁ θ₀ ψ₀ s).deriv
  have hdr : deriv cfg.r s = helicalDilatationV3 P M₁ θ₀ • cfg.frame s 2 := by
    change deriv (helicalCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₁).r s = _
    rw [helicalCoupleConfig_r, (hasDerivAt_helicalCenterline P g r₀ hsin_ne hM₁ s).deriv,
      hparam.frame_eq hs, eulerFrame_two]
  have hfr := cfg.frame_isRightHandedOrthonormal hs
  rw [hfc, hsu, hsv]
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, hdθ, hdφ]
      dsimp [helicalAzimuthRate, θ]; field_simp; ring
    · rw [Fin.mk_one, strainU_one_euler hparam hs, hdθ, hdφ]
      dsimp [helicalAzimuthRate, θ]; field_simp; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [strainU_two_euler hparam hs]; dsimp only [φ, ψ, θ]; rw [hdψ, hdφ]
      dsimp [C, helicalAzimuthRate]; rw [Real.cot_eq_cos_div_sin]
      have hα_ne := ne_of_gt P.hα; have hη_ne := ne_of_gt P.hη; have hΔ_ne := ne_of_gt P.det23_pos
      generalize P.det23 = D at hΔ_ne ⊢; field_simp; ring
  · convert inner_basis2_eq hfr (helicalDilatationV3 P M₁ θ₀) using 2 with k
    · rw [cfg.strainV_apply, hdr]
    · rfl

/-- Circular centerline `r(s)` in `span {g 0, g 1}` for the pure-bending specialization
`θ = π / 2`, `M₃ = 0`, `M₁ ≠ 0`. -/
noncomputable def circularBendingCenterline (P : RodMaterialConstants) (g : Fin 3 → Vec3)
    (M₁ s : ℝ) : Vec3 :=
  (((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) *
      Real.sin ((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s)) • g 0 +
    (((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) *
      Real.cos ((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s)) • g 1

/-- Definitional formula for `circularBendingCenterline`. -/
theorem circularBendingCenterline_def (P : RodMaterialConstants) (g : Fin 3 → Vec3)
    (M₁ s : ℝ) :
    circularBendingCenterline P g M₁ s =
      (((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) *
          Real.sin
            ((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s)) • g 0 +
        (((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) *
          Real.cos ((1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s)) •
          g 1 := by rfl

/-- First constant flexural strain `u₁` in circular pure bending (`θ = π / 2`, `M₃ = 0`). -/
noncomputable def circularBendingU1 (P : RodMaterialConstants) (ψ₀ M₁ : ℝ) : ℝ :=
  (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁ * Real.cos ψ₀

/-- Definitional formula for `circularBendingU1`. -/
theorem circularBendingU1_def (P : RodMaterialConstants) (ψ₀ M₁ : ℝ) :
    circularBendingU1 P ψ₀ M₁ =
      (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁ * Real.cos ψ₀ := by rfl

/-- Second constant flexural strain `u₂` in circular pure bending (`θ = π / 2`, `M₃ = 0`). -/
noncomputable def circularBendingU2 (P : RodMaterialConstants) (ψ₀ M₁ : ℝ) : ℝ :=
  -(1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁ * Real.sin ψ₀

/-- Definitional formula for `circularBendingU2`. -/
theorem circularBendingU2_def (P : RodMaterialConstants) (ψ₀ M₁ : ℝ) :
    circularBendingU2 P ψ₀ M₁ =
      -(1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁ * Real.sin ψ₀ := by rfl

private theorem cot_pi_div_two : Real.cot (Real.pi / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

private theorem helicalCompliancePrefactor_pi_div_two (P : RodMaterialConstants) (M₁ : ℝ) :
    helicalCompliancePrefactor P M₁ (Real.pi / 2) =
      (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) := by
  have hαp : (1 / P.α ^ 2) ^ (P.p / 2) = P.α ^ (-P.p) := by
    rw [one_div, inv_rpow (sq_nonneg P.α), ← rpow_natCast P.α 2,
      ← rpow_mul (le_of_lt P.hα), ← rpow_neg (le_of_lt P.hα)]
    congr 1; push_cast; ring
  rw [helicalCompliancePrefactor_def, cot_pi_div_two, zero_pow two_ne_zero, mul_zero, add_zero]
  rw [hαp]

/-- For `M₁ ≠ 0`, `circularBendingCenterline` coincides with `helicalCenterline` at `θ₀ = π / 2`
centered at the origin, lies in `span {g 0, g 1}` orthogonal to `g 2`, and has constant Euclidean
radius `(1 + |M₁|^p α^(-p))^(1 / p) α² / |M₁|`. -/
theorem circularBendingCenterline_geometry (P : RodMaterialConstants) {g : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) {M₁ : ℝ} (hM₁ : M₁ ≠ 0) (s : ℝ) :
    circularBendingCenterline P g M₁ s =
        helicalCenterline P g (-helicalSignedRadius P M₁ (Real.pi / 2) • g 1) (Real.pi / 2) M₁ s ∧
      circularBendingCenterline P g M₁ s ∈ Submodule.span ℝ ({g 0, g 1} : Set Vec3) ∧
      ⟪circularBendingCenterline P g M₁ s, g 2⟫ = 0 ∧
      ‖circularBendingCenterline P g M₁ s‖ =
        (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (1 / P.p) * P.α ^ 2 / |M₁| := by
  set A := 1 + |M₁| ^ P.p * P.α ^ (-P.p)
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (rpow_nonneg (abs_nonneg M₁) _) (rpow_nonneg (le_of_lt P.hα) _))
  have hC : helicalCompliancePrefactor P M₁ (Real.pi / 2) = A ^ (-(1 / P.p)) :=
    helicalCompliancePrefactor_pi_div_two P M₁
  have hv3 : helicalDilatationV3 P M₁ (Real.pi / 2) = 1 := by
    simp [helicalDilatationV3, cot_pi_div_two]
  have hb : helicalAxialRate P M₁ (Real.pi / 2) = 0 := by
    simp [helicalAxialRate, Real.cos_pi_div_two]
  have hω : helicalAzimuthRate P M₁ (Real.pi / 2) = -(A ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁) := by
    simp [helicalAzimuthRate, hC, Real.sin_pi_div_two]
  have ha : helicalSignedRadius P M₁ (Real.pi / 2) = -(A ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) := by
    rw [helicalSignedRadius, hv3, Real.sin_pi_div_two, mul_one, hω]
    have hAp_inv : (A ^ (-(1 / P.p)))⁻¹ = A ^ (1 / P.p) := by
      rw [← rpow_neg (le_of_lt hA_pos), neg_neg]
    have hα_ne := pow_ne_zero 2 (ne_of_gt P.hα)
    have hAp_ne : A ^ (-(1 / P.p)) ≠ 0 := ne_of_gt (rpow_pos_of_pos hA_pos _)
    calc 1 / -(A ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁) =
          -((A ^ (-(1 / P.p)))⁻¹ * ((P.α ^ 2)⁻¹)⁻¹ * M₁⁻¹) := by field_simp
      _ = -(A ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹) := by rw [hAp_inv, inv_inv]
  have hφ : helicalPhi P M₁ (Real.pi / 2) s = -(A ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s) := by
    simp [helicalPhi, hC, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [helicalCenterline_def, circularBendingCenterline_def, ha, hb, hφ, Real.sin_neg,
      Real.cos_neg]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [circularBendingCenterline_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [circularBendingCenterline_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
      hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]; ring
  · set R := A ^ (1 / P.p) * P.α ^ 2 * M₁⁻¹
    set θs := A ^ (-(1 / P.p)) * (P.α ^ 2)⁻¹ * M₁ * s
    have hsq : ‖(R * Real.sin θs) • g 0 + (R * Real.cos θs) • g 1‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_span_zero_one hg]; linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θs
    have hpos : 0 ≤ A ^ (1 / P.p) * P.α ^ 2 :=
      mul_nonneg (rpow_nonneg (le_of_lt hA_pos) _) (sq_nonneg P.α)
    rw [circularBendingCenterline_def, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    dsimp [R]; rw [abs_mul, abs_of_nonneg hpos, abs_inv, ← div_eq_mul_inv]

/-- At `θ₀ = π / 2` and `γ = 1`, the circular helical configuration for `M₁ ≠ 0` is an
orientation-preserving pure-bending equilibrium (`u₃ = 0`, `v₁ = v₂ = v₃ - 1 = 0`). -/
theorem circularBending_pure_bending_strains (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (ψ₀ : ℝ) {M₁ : ℝ} (hM₁ : M₁ ≠ 0) :
    let r₀ := -helicalSignedRadius P M₁ (Real.pi / 2) • g 1
    let cfg := helicalCoupleConfig P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁
    let eq := helicalCoupleEquilibrium P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁
    IsStrainLimitedEquilibrium P cfg eq ∧ cfg.IsOrientationPreserving ∧
      ∀ s ∈ Set.Icc 0 L, cfg.r s = circularBendingCenterline P g M₁ s ∧
        cfg.strainU s = ![circularBendingU1 P ψ₀ M₁, circularBendingU2 P ψ₀ M₁, 0] ∧
        cfg.strainV s = ![0, 0, 1] := by
  dsimp only
  let r₀ := -helicalSignedRadius P M₁ (Real.pi / 2) • g 1
  let cfg := helicalCoupleConfig P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁
  let eq := helicalCoupleEquilibrium P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁
  have hcfgL : cfg.L = L := helicalCoupleConfig_L P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁
  have hθ_mem : Real.pi / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨half_pos Real.pi_pos, le_rfl⟩
  rcases helicalCouple_isStrainLimitedEquilibrium P hγ1 L hL g hg r₀ hθ_mem ψ₀ hM₁ with
    ⟨hconst, hparam, heM⟩
  have h0L : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, le_of_lt hL⟩
  have hM1_0 : eulerCoupleM eq g (helicalPhi P M₁ (Real.pi / 2)) (fun _ ↦ Real.pi / 2) 0 0 = M₁ :=
    congr_fun (heM 0 h0L) 0
  have hM3_0 : eulerCoupleM eq g (helicalPhi P M₁ (Real.pi / 2)) (fun _ ↦ Real.pi / 2) 0 2 =
      -eulerCoupleM eq g (helicalPhi P M₁ (Real.pi / 2)) (fun _ ↦ Real.pi / 2) 0 0 *
        Real.cot (Real.pi / 2) := by rw [congr_fun (heM 0 h0L) 2, hM1_0]; rfl
  have hchar := helical_couple_equilibrium_characterization hγ1 hconst hparam
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (fun s hs ↦ congr_fun (heM s (by rwa [← hcfgL])) 1)
    (by rw [hM1_0]; exact hM₁) hθ_mem hM3_0 (by simp [helicalPhi])
  have hv_all : ∀ s ∈ Set.Icc 0 L, cfg.strainV s = ![0, 0, 1] := fun s hs ↦ by
    rw [(hchar s (by rwa [hcfgL])).2.2.2.2.2.1, cot_pi_div_two]; simp
  have horient : cfg.IsOrientationPreserving := by
    rw [cfg.isOrientationPreserving_iff]; intro s hs; rw [hv_all s (by rwa [← hcfgL])]; norm_num
  refine ⟨hconst, horient, fun s hs ↦ ⟨?_, ?_, hv_all s hs⟩⟩
  · rw [show cfg.r = helicalCenterline P g r₀ (Real.pi / 2) M₁ from
      helicalCoupleConfig_r P L hL g hg r₀ (Real.pi / 2) ψ₀ M₁]
    exact (circularBendingCenterline_geometry P hg hM₁ s).1.symm
  · have hψ_c : helicalPsi P M₁ (Real.pi / 2) ψ₀ s = ψ₀ := by
      simp [helicalPsi, cot_pi_div_two]
    rw [(hchar s (by rwa [hcfgL])).2.2.2.2.1, hM1_0, helicalCompliancePrefactor_pi_div_two,
      hψ_c, cot_pi_div_two]
    funext k; fin_cases k <;> simp [circularBendingU1_def, circularBendingU2_def]

private theorem tendsto_circularBending_scalar_atTop (P : RodMaterialConstants) :
    Filter.Tendsto
      (fun M₁ : ℝ ↦ (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁)
      Filter.atTop (nhds (1 / P.α)) := by
  have hlim :=
    (tendsto_compliance_mul_atTop P (rpow_pos_of_pos P.hα (-P.p))).mul_const (1 / P.α ^ 2)
  have hp_ne := ne_of_gt P.hp; have hα_ne := ne_of_gt P.hα
  have hval : (P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) = 1 / P.α := by
    rw [← rpow_mul (le_of_lt P.hα), show (-P.p) * (-(1 / P.p)) = 1 by field_simp, rpow_one]
    field_simp
  rw [hval] at hlim
  exact hlim.congr fun M₁ ↦ by rw [mul_comm (|M₁| ^ P.p) (P.α ^ (-P.p))]; ring

private theorem tendsto_circularBending_scalar_atBot (P : RodMaterialConstants) :
    Filter.Tendsto
      (fun M₁ : ℝ ↦ (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁)
      Filter.atBot (nhds (-(1 / P.α))) := by
  refine (((tendsto_circularBending_scalar_atTop P).comp
    Filter.tendsto_neg_atBot_atTop).neg).congr fun M₁ ↦ ?_
  simp only [Function.comp_apply, abs_neg]; ring

/-- Asymptotic limit of `circularBendingU1 P ψ₀ M₁` as `M₁ → +∞`. -/
theorem tendsto_circularBendingU1_atTop (P : RodMaterialConstants) (ψ₀ : ℝ) :
    Filter.Tendsto (circularBendingU1 P ψ₀) Filter.atTop (nhds ((1 / P.α) * Real.cos ψ₀)) :=
  (tendsto_circularBending_scalar_atTop P).mul_const (Real.cos ψ₀)

/-- Asymptotic limit of `circularBendingU1 P ψ₀ M₁` as `M₁ → -∞`. -/
theorem tendsto_circularBendingU1_atBot (P : RodMaterialConstants) (ψ₀ : ℝ) :
    Filter.Tendsto (circularBendingU1 P ψ₀) Filter.atBot (nhds (-(1 / P.α) * Real.cos ψ₀)) :=
  (tendsto_circularBending_scalar_atBot P).mul_const (Real.cos ψ₀)

/-- Asymptotic limit of `circularBendingU2 P ψ₀ M₁` as `M₁ → +∞`. -/
theorem tendsto_circularBendingU2_atTop (P : RodMaterialConstants) (ψ₀ : ℝ) :
    Filter.Tendsto (circularBendingU2 P ψ₀) Filter.atTop (nhds (-(1 / P.α) * Real.sin ψ₀)) :=
  (((tendsto_circularBending_scalar_atTop P).neg).mul_const (Real.sin ψ₀)).congr
    fun M₁ ↦ by rw [circularBendingU2_def]; ring

/-- Asymptotic limit of `circularBendingU2 P ψ₀ M₁` as `M₁ → -∞`. -/
theorem tendsto_circularBendingU2_atBot (P : RodMaterialConstants) (ψ₀ : ℝ) :
    Filter.Tendsto (circularBendingU2 P ψ₀) Filter.atBot (nhds ((1 / P.α) * Real.sin ψ₀)) := by
  have hlim := ((tendsto_circularBending_scalar_atBot P).neg).mul_const (Real.sin ψ₀)
  rw [neg_neg] at hlim; exact hlim.congr fun M₁ ↦ by rw [circularBendingU2_def]; ring

/-- Asymptotic limit `√(u₁² + u₂²) → 1 / α` of the circular pure-bending curvature as
`M₁ → +∞` and as `M₁ → -∞`. -/
theorem tendsto_circularBending_curvature_atTop_and_atBot (P : RodMaterialConstants) (ψ₀ : ℝ) :
    Filter.Tendsto
        (fun M₁ ↦ Real.sqrt (circularBendingU1 P ψ₀ M₁ ^ 2 + circularBendingU2 P ψ₀ M₁ ^ 2))
        Filter.atTop (nhds (1 / P.α)) ∧
      Filter.Tendsto
        (fun M₁ ↦ Real.sqrt (circularBendingU1 P ψ₀ M₁ ^ 2 + circularBendingU2 P ψ₀ M₁ ^ 2))
        Filter.atBot (nhds (1 / P.α)) := by
  have hnorm : ∀ M₁ : ℝ,
      Real.sqrt (circularBendingU1 P ψ₀ M₁ ^ 2 + circularBendingU2 P ψ₀ M₁ ^ 2) =
        |(1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁| := fun M₁ ↦ by
    set B := (1 + |M₁| ^ P.p * P.α ^ (-P.p)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) * M₁
    have hsq : circularBendingU1 P ψ₀ M₁ ^ 2 + circularBendingU2 P ψ₀ M₁ ^ 2 = B ^ 2 := by
      rw [circularBendingU1_def, circularBendingU2_def]
      linear_combination B ^ 2 * Real.cos_sq_add_sin_sq ψ₀
    rw [hsq, Real.sqrt_sq_eq_abs]
  have hpos : 0 < 1 / P.α := one_div_pos.mpr P.hα
  refine ⟨?_, ?_⟩
  · have htop := (tendsto_circularBending_scalar_atTop P).abs
    rw [abs_of_pos hpos] at htop; exact htop.congr fun M₁ ↦ (hnorm M₁).symm
  · have hbot := (tendsto_circularBending_scalar_atBot P).abs
    rw [abs_neg, abs_of_pos hpos] at hbot; exact hbot.congr fun M₁ ↦ (hnorm M₁).symm

private def prop46CounterexampleMat (α : ℝ) (hα : 0 < α) : RodMaterialConstants :=
  { p := 2, α := α, β := 1, γ := 1, ζ := 1, η := 2, ι := 0
    hp := by norm_num, hα := hα, hβ := one_pos, hγ := one_pos, hζ := one_pos
    hη := by norm_num, hΔ := by norm_num }

private theorem prop46_counterexample_base (α : ℝ) (hα : 0 < α) :
    let P := prop46CounterexampleMat α hα
    let r₀ := -helicalSignedRadius P 1 (Real.pi / 2) • stdBasis3 1
    let cfg := helicalCoupleConfig P 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
      r₀ (Real.pi / 2) 0 1
    let eq := helicalCoupleEquilibrium P 1 one_pos stdBasis3
      isRightHandedOrthonormalFrame_stdBasis3 r₀ (Real.pi / 2) 0 1
    let φ := helicalPhi P 1 (Real.pi / 2)
    let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let ψ := helicalPsi P 1 (Real.pi / 2) 0
    cfg.L = 1 ∧ P.γ = 1 ∧ cfg.IsOrientationPreserving ∧ IsStrainLimitedEquilibrium P cfg eq ∧
      HasEulerParameterization cfg stdBasis3 φ θ ψ ∧ (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
      (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧ eq.n cfg.L = 0 ∧
      (∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq stdBasis3 φ θ s 1 = 0) ∧
      eulerCoupleM eq stdBasis3 φ θ 0 0 = 1 ∧ θ 0 ∈ Set.Ioc 0 (Real.pi / 2) ∧
      eulerCoupleM eq stdBasis3 φ θ 0 2 =
        -eulerCoupleM eq stdBasis3 φ θ 0 0 * Real.cot (θ 0) ∧ φ 0 = 0 ∧
      ∀ s ∈ Set.Icc 0 cfg.L, cfg.strainV s = ![0, 0, 1] ∧
        deriv cfg.r s =
          (cfg.strainV s 2 * Real.sin (θ 0) * Real.cos (φ s)) • stdBasis3 0 +
            (cfg.strainV s 2 * Real.sin (θ 0) * Real.sin (φ s)) • stdBasis3 1 +
            (cfg.strainV s 2 * Real.cos (θ 0)) • stdBasis3 2 := by
  dsimp only
  let P := prop46CounterexampleMat α hα
  let r₀ := -helicalSignedRadius P 1 (Real.pi / 2) • stdBasis3 1
  let cfg := helicalCoupleConfig P 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
    r₀ (Real.pi / 2) 0 1
  let eq := helicalCoupleEquilibrium P 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
    r₀ (Real.pi / 2) 0 1
  let φ := helicalPhi P 1 (Real.pi / 2); let θ : ℝ → ℝ := fun _ ↦ Real.pi / 2
  have hcfgL : cfg.L = 1 := helicalCoupleConfig_L P 1 one_pos stdBasis3
    isRightHandedOrthonormalFrame_stdBasis3 r₀ (Real.pi / 2) 0 1
  have hθ_mem : Real.pi / 2 ∈ Set.Ioc 0 (Real.pi / 2) := ⟨half_pos Real.pi_pos, le_rfl⟩
  rcases helicalCouple_isStrainLimitedEquilibrium P rfl 1 one_pos stdBasis3
    isRightHandedOrthonormalFrame_stdBasis3 r₀ hθ_mem 0 one_ne_zero with ⟨hconst, hparam, heM⟩
  rcases circularBending_pure_bending_strains P rfl 1 one_pos stdBasis3
    isRightHandedOrthonormalFrame_stdBasis3 0 one_ne_zero with ⟨_, horient, hcb⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 : ℝ) := ⟨le_rfl, zero_le_one⟩
  have hM0 : eulerCoupleM eq stdBasis3 φ θ 0 0 = 1 := congr_fun (heM 0 h0) 0
  have hM3 : eulerCoupleM eq stdBasis3 φ θ 0 2 =
      -eulerCoupleM eq stdBasis3 φ θ 0 0 * Real.cot (θ 0) := by
    rw [hM0]; exact congr_fun (heM 0 h0) 2
  have hφ0 : φ 0 = 0 := by simp [φ, helicalPhi]
  have hchar := helical_couple_equilibrium_characterization rfl hconst hparam (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl (fun s hs ↦ congr_fun (heM s (by rwa [← hcfgL])) 1)
    (by rw [hM0]; exact one_ne_zero) hθ_mem hM3 hφ0
  exact ⟨hcfgL, rfl, horient, hconst, hparam, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl,
    fun s hs ↦ congr_fun (heM s (by rwa [← hcfgL])) 1, hM0, hθ_mem, hM3, hφ0, fun s hs ↦
    ⟨(hcb s (by rwa [← hcfgL])).2.2, (hchar s hs).2.2.2.2.2.2.2⟩⟩

/-- Genuine orientation-preserving strain-limited equilibrium counterexample (`L = 1`, `γ = 1`,
`α = 2`, `N = 0`, `M₂ = 0`, `M₁ = 1 ≠ 0`, `θ(0) = π / 2`, `M₃ = 0`, `φ(0) = 0`) refuting the
printed formula for `φ(s)` that omits `1 / α ^ 2` at every `s ∈ (0, 1]`. -/
theorem exists_printed_prop46_phi_counterexample :
    ∃ (P : RodMaterialConstants) (cfg : RodConfiguration) (eq : RodEquilibrium cfg)
      (φ θ ψ : ℝ → ℝ),
      cfg.L = 1 ∧ P.γ = 1 ∧ cfg.IsOrientationPreserving ∧ IsStrainLimitedEquilibrium P cfg eq ∧
        HasEulerParameterization cfg stdBasis3 φ θ ψ ∧ (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧ eq.n cfg.L = 0 ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq stdBasis3 φ θ s 1 = 0) ∧
        eulerCoupleM eq stdBasis3 φ θ 0 0 ≠ 0 ∧ θ 0 ∈ Set.Ioc 0 (Real.pi / 2) ∧
        eulerCoupleM eq stdBasis3 φ θ 0 2 =
          -eulerCoupleM eq stdBasis3 φ θ 0 0 * Real.cot (θ 0) ∧ φ 0 = 0 ∧
        ∀ s ∈ Set.Ioc 0 cfg.L,
          φ s ≠ -helicalCompliancePrefactor P (eulerCoupleM eq stdBasis3 φ θ 0 0) (θ 0) *
            eulerCoupleM eq stdBasis3 φ θ 0 0 * (Real.sin (θ 0))⁻¹ * s := by
  let P := prop46CounterexampleMat 2 (by norm_num)
  rcases prop46_counterexample_base 2 (by norm_num) with
    ⟨hL, hγ, ho, hc, hp, hf, hl, hn, hM2, hM0, hθ, hM3, hφ0, _⟩
  refine ⟨P, _, _, _, _, _, hL, hγ, ho, hc, hp, hf, hl, hn, hM2, by rw [hM0]; exact one_ne_zero,
    hθ, hM3, hφ0, fun s hs hwrong ↦ ?_⟩
  rw [hM0] at hwrong
  change helicalPhi P 1 (Real.pi / 2) s =
    -helicalCompliancePrefactor P 1 (Real.pi / 2) * 1 * (Real.sin (Real.pi / 2))⁻¹ * s at hwrong
  rw [helicalPhi_def, Real.sin_pi_div_two,
    show (1 : ℝ) / P.α ^ 2 = 1 / 4 by norm_num [P, prop46CounterexampleMat]] at hwrong
  nlinarith [helicalCompliancePrefactor_pos P 1 (Real.pi / 2), hs.1]

/-- Genuine orientation-preserving strain-limited equilibrium counterexample (`L = 1`, `γ = 1`,
`N = 0`, `M₂ = 0`, `M₁ = 1 ≠ 0`, `θ(0) = π / 2`, `M₃ = 0`, `φ(0) = 0`) refuting the printed
`cos φ(s) • g 1` coefficient in the helical tangent formula at `s = 0`. -/
theorem exists_printed_prop46_rprimehelix_counterexample :
    ∃ (P : RodMaterialConstants) (cfg : RodConfiguration) (eq : RodEquilibrium cfg)
      (φ θ ψ : ℝ → ℝ),
      cfg.L = 1 ∧ P.γ = 1 ∧ cfg.IsOrientationPreserving ∧ IsStrainLimitedEquilibrium P cfg eq ∧
        HasEulerParameterization cfg stdBasis3 φ θ ψ ∧ (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧ eq.n cfg.L = 0 ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq stdBasis3 φ θ s 1 = 0) ∧
        eulerCoupleM eq stdBasis3 φ θ 0 0 ≠ 0 ∧ θ 0 ∈ Set.Ioc 0 (Real.pi / 2) ∧
        eulerCoupleM eq stdBasis3 φ θ 0 2 =
          -eulerCoupleM eq stdBasis3 φ θ 0 0 * Real.cot (θ 0) ∧ φ 0 = 0 ∧
        deriv cfg.r 0 ≠
          (cfg.strainV 0 2 * Real.sin (θ 0) * Real.cos (φ 0)) • stdBasis3 0 +
            (cfg.strainV 0 2 * Real.sin (θ 0) * Real.cos (φ 0)) • stdBasis3 1 +
            (cfg.strainV 0 2 * Real.cos (θ 0)) • stdBasis3 2 := by
  let P := prop46CounterexampleMat 1 one_pos
  rcases prop46_counterexample_base 1 one_pos with
    ⟨hL, hγ, ho, hc, hp, hf, hl, hn, hM2, hM0, hθ, hM3, hφ0, h0prop⟩
  refine ⟨P, _, _, _, _, _, hL, hγ, ho, hc, hp, hf, hl, hn, hM2, by rw [hM0]; exact one_ne_zero,
    hθ, hM3, hφ0, fun hwrong ↦ ?_⟩
  rcases h0prop 0 (by rw [hL]; exact ⟨le_rfl, zero_le_one⟩) with ⟨hv0_vec, hdr0⟩
  have hv0 : (helicalCoupleConfig P 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
      (-helicalSignedRadius P 1 (Real.pi / 2) • stdBasis3 1) (Real.pi / 2) 0 1).strainV 0 2 =
      1 := congr_fun hv0_vec 2
  have hstd := isRightHandedOrthonormalFrame_stdBasis3
  have hcoord := congr_arg (fun v : Vec3 ↦ ⟪v, stdBasis3 1⟫) (hdr0.symm.trans hwrong)
  rw [hv0, hφ0] at hcoord
  simp only [inner_add_left, real_inner_smul_left,
    hstd.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), hstd.inner_self 1,
    hstd.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_zero, Real.cos_zero] at hcoord
  norm_num at hcoord

end Papers.arxiv_2205_10875
