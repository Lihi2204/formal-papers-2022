module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.ModMaxMaxwell
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Three-Dimensional Hamiltonian Deduction of ModMax Electrodynamics

Second half of Appendix C of `arXiv:2209.06296v2` under standard Lean axioms: duality invariants
$(s, p)$ and $(\xi, \eta)$, reduction to the $(s, p)$ and $(u, v)$ Lorentz PDEs, the generalized
Born-Infeld-ModMax family, Born-Infeld ($\gamma = 0$), Bialynicki-Birula strong-field
($T \to 0^+$), and ModMax weak-field ($T \to \infty$) limits, and verification of conformal,
duality, and Lorentz boost symmetries for `modMaxHamiltonian3D`.

## Main declarations

* `Papers.arxiv_2209_06296.modMaxS`, `modMaxP`, `modMaxXi`, `modMaxEta`, `modMaxU`, `modMaxV`:
  rotational and duality invariants in three dimensions.
* `Papers.arxiv_2209_06296.hamiltonian_sp_constitutive_and_lorentz_iff`,
  `lorentz_pde_uv_iff`, `sqrt_ansatz_uv_iff`: nonlinear PDE reductions.
* `Papers.arxiv_2209_06296.genBornInfeldK`, `genBornInfeldH`, `bialynickiBirulaH`,
  `modMaxHamiltonian3D`, `modMaxHamiltonian3D_symmetries`: generalized Born-Infeld-ModMax
  solution, field-strength limits, and ModMax symmetries.

## Source correspondence

* Appendix C (`2209.06296v2.tex:1006-1050`): reduction to $(s, p)$ / $(u, v)$, generalized
  Born-Infeld family, limits, and ModMax Hamiltonian density.

## Formalization notes

None in the definitions and equations formalized in this module; see
`Papers/arxiv_2209_06296/README.md` for Appendix C momentum-continuity formalization notes.
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace
open ContinuousLinearMap (comp_apply fst snd coe_fst' coe_snd' inl inr inl_apply inr_apply)
open InnerProductSpace (toDual toDual_apply_apply)

/-- Duality-invariant energy-like scalar $s = \frac{1}{2}(\|\mathbf{D}\|^2 + \|\mathbf{B}\|^2)$. -/
noncomputable def modMaxS (D B : Vec3) : ℝ := (1 / 2 : ℝ) * (‖D‖ ^ 2 + ‖B‖ ^ 2)

theorem modMaxS_def : modMaxS = fun D B ↦ (1 / 2 : ℝ) * (‖D‖ ^ 2 + ‖B‖ ^ 2) := (rfl)

@[simp] theorem modMaxS_apply (D B : Vec3) :
    modMaxS D B = (1 / 2 : ℝ) * (‖D‖ ^ 2 + ‖B‖ ^ 2) := (rfl)

/-- Duality-invariant Poynting norm scalar $p = \|\mathbf{D} \times \mathbf{B}\|$. -/
noncomputable def modMaxP (D B : Vec3) : ℝ := ‖cross3 D B‖

theorem modMaxP_def : modMaxP = fun D B ↦ ‖cross3 D B‖ := (rfl)

@[simp] theorem modMaxP_apply (D B : Vec3) : modMaxP D B = ‖cross3 D B‖ := (rfl)

/-- Rotation-invariant scalar $\xi = \frac{1}{2}(\|\mathbf{D}\|^2 - \|\mathbf{B}\|^2)$. -/
noncomputable def modMaxXi (D B : Vec3) : ℝ := (1 / 2 : ℝ) * (‖D‖ ^ 2 - ‖B‖ ^ 2)

theorem modMaxXi_def : modMaxXi = fun D B ↦ (1 / 2 : ℝ) * (‖D‖ ^ 2 - ‖B‖ ^ 2) := (rfl)

@[simp] theorem modMaxXi_apply (D B : Vec3) :
    modMaxXi D B = (1 / 2 : ℝ) * (‖D‖ ^ 2 - ‖B‖ ^ 2) := (rfl)

/-- Rotation-invariant inner-product scalar $\eta = \langle \mathbf{D}, \mathbf{B} \rangle$. -/
noncomputable def modMaxEta (D B : Vec3) : ℝ := ⟪D, B⟫

theorem modMaxEta_def : modMaxEta = fun D B ↦ ⟪D, B⟫ := (rfl)

@[simp] theorem modMaxEta_apply (D B : Vec3) : modMaxEta D B = ⟪D, B⟫ := (rfl)

private theorem norm_sq_eq_three' (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

theorem isDualityInvariantH_modMaxS : IsDualityInvariantH modMaxS := by
  rw [isDualityInvariantH_iff]
  intro θ D B
  simp only [modMaxS_apply, norm_sq_eq_three', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (1 / 2 : ℝ) *
    (D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 + B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem isDualityInvariantH_modMaxP : IsDualityInvariantH modMaxP := by
  rw [isDualityInvariantH_iff]
  intro θ D B
  have h := cross3_linComb (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) D B
  have hcs : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ
  simp only [modMaxP_apply]
  rw [sub_eq_add_neg, ← neg_smul, h, hcs, one_smul]

/-- Lagrange identity $s^2 - p^2 = \xi^2 + \eta^2$. -/
theorem modMaxS_sq_sub_modMaxP_sq (D B : Vec3) :
    modMaxS D B ^ 2 - modMaxP D B ^ 2 = modMaxXi D B ^ 2 + modMaxEta D B ^ 2 := by
  simp only [modMaxS_apply, modMaxP_apply, modMaxXi_apply, modMaxEta_apply, norm_cross3_sq]
  ring

theorem modMaxS_sq_sub_modMaxP_sq_nonneg (D B : Vec3) : 0 ≤ modMaxS D B ^ 2 - modMaxP D B ^ 2 := by
  rw [modMaxS_sq_sub_modMaxP_sq]
  positivity

/-- The rotational invariant $\xi = \frac{1}{2}(\|\mathbf{D}\|^2 - \|\mathbf{B}\|^2)$ is not
invariant under $SO(2)$ electromagnetic duality rotations (`2209.06296v2.tex:1028`). -/
theorem not_isDualityInvariantH_modMaxXi : ¬ IsDualityInvariantH modMaxXi := by
  rw [isDualityInvariantH_iff]
  intro h
  have hpi := h (Real.pi / 2) (WithLp.toLp 2 ![1, 0, 0]) 0
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, smul_zero, sub_zero,
    modMaxXi_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_sq_eq_three'] at hpi
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hpi
  norm_num at hpi

/-- The rotational invariant $\eta = \mathbf{D} \cdot \mathbf{B}$ is not invariant under
$SO(2)$ electromagnetic duality rotations (`2209.06296v2.tex:1028`). -/
theorem not_isDualityInvariantH_modMaxEta : ¬ IsDualityInvariantH modMaxEta := by
  rw [isDualityInvariantH_iff]
  intro h
  have hpi := h (Real.pi / 2) (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![1, 0, 0])
  have hn : ‖(WithLp.toLp 2 ![1, 0, 0] : Vec3)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three']
    simp
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_sub, add_zero,
    modMaxEta_apply, inner_neg_left, real_inner_self_eq_norm_sq, hn] at hpi
  norm_num at hpi

private theorem fderiv_uncurry_two {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) (a b : ℝ) :
    fderiv ℝ (Function.uncurry f) (x, y) (a, b) =
      a * deriv (fun x' ↦ f x' y) x + b * deriv (fun y' ↦ f x y') y := by
  have hp1 : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x := by
    convert HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y) using 1
    simp
  have hp2 : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y := by
    convert HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y) using 1
    simp
  have h1 : HasDerivAt (fun x' ↦ f x' y) (fderiv ℝ (Function.uncurry f) (x, y) (1, 0)) x := by
    simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x hp1
  have h2 : HasDerivAt (fun y' ↦ f x y') (fderiv ℝ (Function.uncurry f) (x, y) (0, 1)) y := by
    simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt y hp2
  rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← h1.deriv, ← h2.deriv]

private theorem hasFDerivAt_modMaxP_uncurry {D B : Vec3} (hp : 0 < modMaxP D B) :
    HasFDerivAt (Function.uncurry modMaxP)
      ((toDual ℝ Vec3 ((modMaxP D B)⁻¹ • (‖B‖ ^ 2 • D - ⟪D, B⟫ • B))).comp (fst ℝ _ _) +
        (toDual ℝ Vec3 ((modMaxP D B)⁻¹ • (‖D‖ ^ 2 • B - ⟪D, B⟫ • D))).comp (snd ℝ _ _))
      (D, B) := by
  rw [show Function.uncurry modMaxP = fun x : Vec3 × Vec3 ↦ Real.sqrt (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 -
    ⟪x.1, x.2⟫ ^ 2) by ext ⟨u, v⟩; simp [← norm_cross3_sq, Real.sqrt_sq (norm_nonneg _)]]
  have hfst := (hasStrictFDerivAt_norm_sq D).hasFDerivAt.comp (D, B) (fst ℝ Vec3 Vec3).hasFDerivAt
  have hsnd := (hasStrictFDerivAt_norm_sq B).hasFDerivAt.comp (D, B) (snd ℝ Vec3 Vec3).hasFDerivAt
  have hinn := ((fst ℝ Vec3 Vec3).hasFDerivAt (x := (D, B))).inner ℝ
    ((snd ℝ Vec3 Vec3).hasFDerivAt (x := (D, B)))
  have hpos : ‖D‖ ^ 2 * ‖B‖ ^ 2 - ⟪D, B⟫ ^ 2 ≠ 0 := by
    rw [← norm_cross3_sq]
    exact ne_of_gt (pow_pos hp 2)
  have hrt : Real.sqrt (‖D‖ ^ 2 * ‖B‖ ^ 2 - ⟪D, B⟫ ^ 2) = modMaxP D B := by
    rw [← norm_cross3_sq, Real.sqrt_sq (norm_nonneg _), modMaxP_apply]
  refine (((hfst.mul hsnd).sub (hinn.pow 2)).sqrt hpos).congr_fderiv ?_
  ext w
  all_goals simp only [add_apply, sub_apply, smul_apply, comp_apply, coe_fst', coe_snd',
    inl_apply, inr_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    toDual_apply_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, inner_zero_right,
    inner_zero_left, add_zero, zero_add, smul_eq_mul]
  · rw [real_inner_comm B w, hrt]
    field_simp [ne_of_gt hp]
    ring
  · rw [hrt]
    field_simp [ne_of_gt hp]
    ring

/-- Duality relation and Lorentz boost PDE reduction
$\mathcal{H}_s^2 + \frac{2s}{p}\mathcal{H}_s\mathcal{H}_p + \mathcal{H}_p^2 = 1$ for
$\mathcal{H}(\mathbf{D}, \mathbf{B}) = f(s, p)$ with $p > 0$. -/
theorem hamiltonian_sp_constitutive_and_lorentz_iff {f : ℝ → ℝ → ℝ} {D B : Vec3}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (modMaxS D B, modMaxP D B))
    (hp : 0 < modMaxP D B) : let ℋ := fun D' B' ↦ f (modMaxS D' B') (modMaxP D' B')
    let s := modMaxS D B; let p := modMaxP D B
    let f_s := deriv (fun s' ↦ f s' p) s; let f_p := deriv (fun p' ↦ f s p') p
    ⟪constitutiveE ℋ D B, B⟫ = ⟪D, constitutiveH ℋ D B⟫ ∧
      cross3 (constitutiveE ℋ D B) (constitutiveH ℋ D B) =
        (f_s ^ 2 + 2 * s / p * f_s * f_p + f_p ^ 2) • cross3 D B ∧
      (SatisfiesLorentzCondition ℋ D B ↔ f_s ^ 2 + 2 * s / p * f_s * f_p + f_p ^ 2 = 1) := by
  intro ℋ s p f_s f_p
  have hsD : HasFDerivAt (fun D' ↦ modMaxS D' B) (innerSL ℝ D) D :=
    (((hasStrictFDerivAt_norm_sq D).hasFDerivAt.add (hasFDerivAt_const (‖B‖ ^ 2) D)).const_mul
      (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hsB : HasFDerivAt (fun B' ↦ modMaxS D B') (innerSL ℝ B) B :=
    (((hasFDerivAt_const (‖D‖ ^ 2) B).add (hasStrictFDerivAt_norm_sq B).hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hED := hf.hasFDerivAt.comp D
    (hsD.prodMk ((hasFDerivAt_modMaxP_uncurry hp).comp D (hasFDerivAt_prodMk_left (𝕜 := ℝ) D B)))
  have hHB := hf.hasFDerivAt.comp B
    (hsB.prodMk ((hasFDerivAt_modMaxP_uncurry hp).comp B (hasFDerivAt_prodMk_right (𝕜 := ℝ) D B)))
  have hE_eq : constitutiveE ℋ D B = (f_s + ‖B‖ ^ 2 / p * f_p) • D + (-(⟪D, B⟫ / p * f_p)) • B := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd := DFunLike.congr_fun hED.fderiv v
    change fderiv ℝ (fun D' ↦ ℋ D' B) D v = _ at hd
    rw [inner_constitutiveE, hd]
    simp only [comp_apply, ContinuousLinearMap.prod_apply, add_apply, coe_fst', coe_snd',
      inl_apply, toDual_apply_apply, map_zero, add_zero, innerSL_apply_apply, fderiv_uncurry_two hf,
      inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    dsimp [s, p, f_s, f_p]
    ring
  have hH_eq : constitutiveH ℋ D B = (-(⟪D, B⟫ / p * f_p)) • D + (f_s + ‖D‖ ^ 2 / p * f_p) • B := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd := DFunLike.congr_fun hHB.fderiv v
    change fderiv ℝ (fun B' ↦ ℋ D B') B v = _ at hd
    rw [inner_constitutiveH, hd]
    simp only [comp_apply, ContinuousLinearMap.prod_apply, add_apply, coe_fst', coe_snd',
      inr_apply, toDual_apply_apply, map_zero, zero_add, innerSL_apply_apply, fderiv_uncurry_two hf,
      inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    dsimp [s, p, f_s, f_p]
    ring
  have hdual : ⟪constitutiveE ℋ D B, B⟫ = ⟪D, constitutiveH ℋ D B⟫ := by
    rw [hE_eq, hH_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm B D]
    simp only [RCLike.conj_to_real]
    ring
  have hcr : cross3 (constitutiveE ℋ D B) (constitutiveH ℋ D B) =
      (f_s ^ 2 + 2 * s / p * f_s * f_p + f_p ^ 2) • cross3 D B := by
    rw [hE_eq, hH_eq, cross3_linComb]
    congr 1
    have hp_ne : p ≠ 0 := ne_of_gt hp
    have hp_sq : p ^ 2 = ‖D‖ ^ 2 * ‖B‖ ^ 2 - ⟪D, B⟫ ^ 2 := norm_cross3_sq D B
    have hs_two : 2 * s = ‖D‖ ^ 2 + ‖B‖ ^ 2 := by dsimp [s, modMaxS]; ring
    field_simp [hp_ne]
    linear_combination f_p ^ 2 * hp_sq.symm + p * f_s * f_p * hs_two.symm
  refine ⟨hdual, hcr, ?_⟩
  rw [satisfiesLorentzCondition_iff, hcr]
  constructor <;> intro h
  · rcases smul_eq_zero.mp (by rw [sub_smul, one_smul, h, sub_self] :
        (f_s ^ 2 + 2 * s / p * f_s * f_p + f_p ^ 2 - 1) • cross3 D B = 0) with hc | h0
    · linarith
    · exact absurd h0 (norm_pos_iff.mp hp)
  · rw [h, one_smul]

/-- Alternative duality-invariant scalar $u = \frac{1}{2}(s + \sqrt{s^2 - p^2})$. -/
noncomputable def modMaxU (s p : ℝ) : ℝ := (1 / 2 : ℝ) * (s + Real.sqrt (s ^ 2 - p ^ 2))

theorem modMaxU_def : modMaxU = fun s p ↦ (1 / 2 : ℝ) * (s + Real.sqrt (s ^ 2 - p ^ 2)) := (rfl)

@[simp] theorem modMaxU_apply (s p : ℝ) :
    modMaxU s p = (1 / 2 : ℝ) * (s + Real.sqrt (s ^ 2 - p ^ 2)) := (rfl)

/-- Alternative duality-invariant scalar $v = \frac{1}{2}(s - \sqrt{s^2 - p^2})$. -/
noncomputable def modMaxV (s p : ℝ) : ℝ := (1 / 2 : ℝ) * (s - Real.sqrt (s ^ 2 - p ^ 2))

theorem modMaxV_def : modMaxV = fun s p ↦ (1 / 2 : ℝ) * (s - Real.sqrt (s ^ 2 - p ^ 2)) := (rfl)

@[simp] theorem modMaxV_apply (s p : ℝ) :
    modMaxV s p = (1 / 2 : ℝ) * (s - Real.sqrt (s ^ 2 - p ^ 2)) := (rfl)

theorem modMaxU_add_modMaxV (s p : ℝ) : modMaxU s p + modMaxV s p = s := by
  simp
  ring

theorem four_mul_modMaxU_mul_modMaxV {s p : ℝ} (hp0 : 0 ≤ p) (hps : p ≤ s) :
    4 * modMaxU s p * modMaxV s p = p ^ 2 := by
  rw [show 4 * modMaxU s p * modMaxV s p = s ^ 2 - Real.sqrt (s ^ 2 - p ^ 2) ^ 2 by simp; ring,
    Real.sq_sqrt (by nlinarith)]
  ring

private theorem hasDerivAt_sqrt_sub_sq_left {s p : ℝ} (hpos : 0 < s ^ 2 - p ^ 2) :
    HasDerivAt (fun s' ↦ Real.sqrt (s' ^ 2 - p ^ 2)) (s / Real.sqrt (s ^ 2 - p ^ 2)) s := by
  refine ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp s
    (by simpa using (hasDerivAt_pow 2 s).sub_const (p ^ 2))).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

private theorem hasDerivAt_sqrt_sub_sq_right {s p : ℝ} (hpos : 0 < s ^ 2 - p ^ 2) :
    HasDerivAt (fun p' ↦ Real.sqrt (s ^ 2 - p' ^ 2)) (-p / Real.sqrt (s ^ 2 - p ^ 2)) p := by
  refine ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp p
    (by simpa using (hasDerivAt_pow 2 p).const_sub (s ^ 2))).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Change-of-variables equivalence between the $(s, p)$ Lorentz PDE and
$\mathcal{H}_u \mathcal{H}_v = 1$. -/
theorem lorentz_pde_uv_iff {g : ℝ → ℝ → ℝ} {s p : ℝ} (hp : 0 < p) (hps : p < s)
    (hg : DifferentiableAt ℝ (Function.uncurry g) (modMaxU s p, modMaxV s p)) :
    let f := fun s' p' ↦ g (modMaxU s' p') (modMaxV s' p')
    deriv (fun s' ↦ f s' p) s ^ 2 + 2 * s / p * deriv (fun s' ↦ f s' p) s *
        deriv (fun p' ↦ f s p') p + deriv (fun p' ↦ f s p') p ^ 2 = 1 ↔
      deriv (fun u' ↦ g u' (modMaxV s p)) (modMaxU s p) *
        deriv (fun v' ↦ g (modMaxU s p) v') (modMaxV s p) = 1 := by
  intro f
  set Δ := Real.sqrt (s ^ 2 - p ^ 2)
  have hsp : 0 < s ^ 2 - p ^ 2 := by nlinarith
  have hds := hasDerivAt_sqrt_sub_sq_left hsp
  have hdp := hasDerivAt_sqrt_sub_sq_right hsp
  have hfs := (hg.hasFDerivAt.comp_hasDerivAt s
    (((((hasDerivAt_id s).add hds).const_mul (1 / 2 : ℝ)).congr_deriv (by ring :
        _ = (1 / 2 : ℝ) * (1 + s / Δ))).prodMk
      ((((hasDerivAt_id s).sub hds).const_mul (1 / 2 : ℝ)).congr_deriv (by ring :
        _ = (1 / 2 : ℝ) * (1 - s / Δ))))).deriv
  have hfp := (hg.hasFDerivAt.comp_hasDerivAt p
    ((((hdp.const_add s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring :
        _ = (1 / 2 : ℝ) * (-p / Δ))).prodMk
      (((hdp.const_sub s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring :
        _ = (1 / 2 : ℝ) * (p / Δ))))).deriv
  change deriv (fun s' ↦ f s' p) s = _ at hfs
  change deriv (fun p' ↦ f s p') p = _ at hfp
  rw [hfs, hfp, fderiv_uncurry_two hg, fderiv_uncurry_two hg]
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsp)
  set gu := deriv (fun u' ↦ g u' (modMaxV s p)) (modMaxU s p)
  set gv := deriv (fun v' ↦ g (modMaxU s p) v') (modMaxV s p)
  rw [show (1 / 2 * (1 + s / Δ) * gu + 1 / 2 * (1 - s / Δ) * gv) ^ 2 + 2 * s / p * (1 / 2 *
      (1 + s / Δ) * gu + 1 / 2 * (1 - s / Δ) * gv) * (1 / 2 * (-p / Δ) * gu + 1 / 2 * (p / Δ) *
      gv) + (1 / 2 * (-p / Δ) * gu + 1 / 2 * (p / Δ) * gv) ^ 2 = gu * gv by
    field_simp [hp_ne, hΔ_ne]; linear_combination (gu - gv) ^ 2 * Real.sq_sqrt (le_of_lt hsp)]

/-- For $\mathcal{H}(u, v) = \sqrt{K(u, v)} + c$ with $K(u, v) > 0$,
$\mathcal{H}_u \mathcal{H}_v = 1$ iff $K_u K_v = 4 K$. -/
theorem sqrt_ansatz_uv_iff {K : ℝ → ℝ → ℝ} {c u v : ℝ} (hK : 0 < K u v)
    (hKu : DifferentiableAt ℝ (fun u' ↦ K u' v) u) (hKv : DifferentiableAt ℝ (fun v' ↦ K u v') v) :
    deriv (fun u' ↦ Real.sqrt (K u' v) + c) u * deriv (fun v' ↦ Real.sqrt (K u v') + c) v = 1 ↔
      deriv (fun u' ↦ K u' v) u * deriv (fun v' ↦ K u v') v = 4 * K u v := by
  rw [((hKu.hasDerivAt.sqrt (ne_of_gt hK)).add_const c).deriv,
    ((hKv.hasDerivAt.sqrt (ne_of_gt hK)).add_const c).deriv]
  have hrt_ne : Real.sqrt (K u v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
  constructor <;> intro h
  · field_simp [hrt_ne] at h; linear_combination h + 4 * Real.sq_sqrt (le_of_lt hK)
  · field_simp [hrt_ne]; linear_combination h - 4 * Real.sq_sqrt (le_of_lt hK)

/-- Quadratic function $K(u, v) = T^2 + 2T(e^{-\gamma} u + e^{\gamma} v) + 4uv$. -/
noncomputable def genBornInfeldK (T γ u v : ℝ) : ℝ :=
  T ^ 2 + 2 * T * (Real.exp (-γ) * u + Real.exp γ * v) + 4 * u * v

theorem genBornInfeldK_def : genBornInfeldK = fun T γ u v ↦
    T ^ 2 + 2 * T * (Real.exp (-γ) * u + Real.exp γ * v) + 4 * u * v := (rfl)

@[simp] theorem genBornInfeldK_apply (T γ u v : ℝ) : genBornInfeldK T γ u v =
    T ^ 2 + 2 * T * (Real.exp (-γ) * u + Real.exp γ * v) + 4 * u * v := (rfl)

/-- Generalized Born-Infeld-ModMax Hamiltonian density
$\mathcal{H} = \sqrt{T^2 + 2T(e^{-\gamma} u + e^{\gamma} v) + 4uv} - T$. -/
noncomputable def genBornInfeldH (T γ u v : ℝ) : ℝ := Real.sqrt (genBornInfeldK T γ u v) - T

theorem genBornInfeldH_def :
    genBornInfeldH = fun T γ u v ↦ Real.sqrt (genBornInfeldK T γ u v) - T := (rfl)

@[simp] theorem genBornInfeldH_apply (T γ u v : ℝ) :
    genBornInfeldH T γ u v = Real.sqrt (genBornInfeldK T γ u v) - T := (rfl)

/-- `genBornInfeldK` satisfies $K_u K_v = 4 K$. -/
theorem genBornInfeldK_pde (T γ u v : ℝ) : deriv (fun u' ↦ genBornInfeldK T γ u' v) u *
    deriv (fun v' ↦ genBornInfeldK T γ u v') v = 4 * genBornInfeldK T γ u v := by
  have hu : HasDerivAt (fun u' ↦ genBornInfeldK T γ u' v) (2 * T * Real.exp (-γ) + 4 * v) u := by
    rw [show (fun u' ↦ genBornInfeldK T γ u' v) = fun u' ↦ (2 * T * Real.exp (-γ) + 4 * v) * u' +
      (T ^ 2 + 2 * T * Real.exp γ * v) by ext u'; simp; ring]
    exact (((hasDerivAt_id u).const_mul _).add_const _).congr_deriv (by ring)
  have hv : HasDerivAt (fun v' ↦ genBornInfeldK T γ u v') (2 * T * Real.exp γ + 4 * u) v := by
    rw [show (fun v' ↦ genBornInfeldK T γ u v') = fun v' ↦ (2 * T * Real.exp γ + 4 * u) * v' +
      (T ^ 2 + 2 * T * Real.exp (-γ) * u) by ext v'; simp; ring]
    exact (((hasDerivAt_id v).const_mul _).add_const _).congr_deriv (by ring)
  rw [hu.deriv, hv.deriv, genBornInfeldK_apply]
  linear_combination 4 * T ^ 2 * (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] :
    Real.exp (-γ) * Real.exp γ = 1)

/-- Nonnegativity of `genBornInfeldK` on $T \ge 0$, $u \ge 0$, $v \ge 0$. -/
theorem genBornInfeldK_nonneg {T γ u v : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ genBornInfeldK T γ u v := by
  rw [genBornInfeldK_apply]
  have he1 : 0 ≤ Real.exp (-γ) * u := mul_nonneg (Real.exp_pos _).le hu
  have he2 : 0 ≤ Real.exp γ * v := mul_nonneg (Real.exp_pos _).le hv
  nlinarith

/-- Strict positivity of `genBornInfeldK` on $T > 0$, $u \ge 0$, $v \ge 0$. -/
theorem genBornInfeldK_pos {T γ u v : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < genBornInfeldK T γ u v := by
  rw [genBornInfeldK_apply]
  have he1 : 0 ≤ Real.exp (-γ) * u := mul_nonneg (Real.exp_pos _).le hu
  have he2 : 0 ≤ Real.exp γ * v := mul_nonneg (Real.exp_pos _).le hv
  nlinarith [sq_pos_of_pos hT]

/-- Zero vacuum energy `genBornInfeldH T γ 0 0 = 0` for $T \ge 0$. -/
theorem genBornInfeldH_zero_vacuum (T γ : ℝ) (hT : 0 ≤ T) : genBornInfeldH T γ 0 0 = 0 := by
  simp only [genBornInfeldH_apply, genBornInfeldK_apply, mul_zero, add_zero]
  rw [Real.sqrt_sq hT, sub_self]

/-- On $T > 0$, $s^2 - p^2 > 0$, and $p > 0$, the generalized Born–Infeld–ModMax Hamiltonian
density satisfies both electromagnetic duality and the Lorentz boost condition. -/
theorem genBornInfeldH_lorentz_condition {T γ : ℝ} (hT : 0 < T) {D B : Vec3}
    (hreg : 0 < modMaxS D B ^ 2 - modMaxP D B ^ 2) (hp : 0 < modMaxP D B) :
    let ℋ : Vec3 → Vec3 → ℝ := fun D' B' ↦
      genBornInfeldH T γ (modMaxU (modMaxS D' B') (modMaxP D' B'))
        (modMaxV (modMaxS D' B') (modMaxP D' B'))
    ⟪constitutiveE ℋ D B, B⟫ = ⟪D, constitutiveH ℋ D B⟫ ∧
      SatisfiesLorentzCondition ℋ D B := by
  intro ℋ
  set s := modMaxS D B; set p := modMaxP D B
  have hs_nn : 0 ≤ s := by simp only [s, modMaxS_apply]; positivity
  have hps : p < s := (sq_lt_sq₀ (le_of_lt hp) hs_nn).mp (by linarith)
  have hu_nn : 0 ≤ modMaxU s p := by simp only [modMaxU_apply]; positivity
  have hv_nn : 0 ≤ modMaxV s p := by
    have hrt : Real.sqrt (s ^ 2 - p ^ 2) ≤ s :=
      Real.sqrt_le_iff.mpr ⟨hs_nn, by nlinarith [sq_nonneg p]⟩
    simp only [modMaxV_apply]; linarith
  have hK : 0 < genBornInfeldK T γ (modMaxU s p) (modMaxV s p) :=
    genBornInfeldK_pos hT hu_nn hv_nn
  have hK_diff : DifferentiableAt ℝ (Function.uncurry (genBornInfeldK T γ))
      (modMaxU s p, modMaxV s p) := by
    have heq : Function.uncurry (genBornInfeldK T γ) = fun z : ℝ × ℝ ↦
        T ^ 2 + 2 * T * (Real.exp (-γ) * z.1 + Real.exp γ * z.2) + 4 * z.1 * z.2 := rfl
    rw [heq]
    exact (((differentiableAt_const (T ^ 2)).add
      ((((differentiableAt_fst (𝕜 := ℝ)).const_mul (Real.exp (-γ))).add
        ((differentiableAt_snd (𝕜 := ℝ)).const_mul (Real.exp γ))).const_mul (2 * T))).add
      (((differentiableAt_fst (𝕜 := ℝ)).const_mul 4).mul (differentiableAt_snd (𝕜 := ℝ))))
  have hg : DifferentiableAt ℝ (Function.uncurry (genBornInfeldH T γ))
      (modMaxU s p, modMaxV s p) :=
    (hK_diff.sqrt (ne_of_gt hK)).sub_const T
  have hrt_diff : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - z.2 ^ 2)) (s, p) :=
    (((differentiableAt_fst (𝕜 := ℝ)).pow 2).sub
      ((differentiableAt_snd (𝕜 := ℝ)).pow 2)).sqrt (ne_of_gt hreg)
  have hU_diff : DifferentiableAt ℝ (Function.uncurry modMaxU) (s, p) :=
    ((differentiableAt_fst (𝕜 := ℝ)).add hrt_diff).const_mul (1 / 2 : ℝ)
  have hV_diff : DifferentiableAt ℝ (Function.uncurry modMaxV) (s, p) :=
    ((differentiableAt_fst (𝕜 := ℝ)).sub hrt_diff).const_mul (1 / 2 : ℝ)
  have hf : DifferentiableAt ℝ
      (Function.uncurry fun s' p' ↦ genBornInfeldH T γ (modMaxU s' p') (modMaxV s' p')) (s, p) := by
    change DifferentiableAt ℝ
      (Function.uncurry (genBornInfeldH T γ) ∘
        fun z : ℝ × ℝ ↦ (Function.uncurry modMaxU z, Function.uncurry modMaxV z)) (s, p)
    exact hg.comp (s, p) (hU_diff.prodMk hV_diff)
  obtain ⟨hdual, _, hlor⟩ := hamiltonian_sp_constitutive_and_lorentz_iff hf hp
  refine ⟨hdual, hlor.mpr ((lorentz_pde_uv_iff hp hps hg).mpr ?_)⟩
  have hKu : DifferentiableAt ℝ
      (fun u' ↦ genBornInfeldK T γ u' (modMaxV s p)) (modMaxU s p) := by
    change DifferentiableAt ℝ
      (Function.uncurry (genBornInfeldK T γ) ∘ fun u' ↦ (u', modMaxV s p)) (modMaxU s p)
    exact hK_diff.comp (modMaxU s p) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hKv : DifferentiableAt ℝ
      (fun v' ↦ genBornInfeldK T γ (modMaxU s p) v') (modMaxV s p) := by
    change DifferentiableAt ℝ
      (Function.uncurry (genBornInfeldK T γ) ∘ fun v' ↦ (modMaxU s p, v')) (modMaxV s p)
    exact hK_diff.comp (modMaxV s p) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hsqrt_eq := sqrt_ansatz_uv_iff (c := -T) hK hKu hKv
  have hrew_u : (fun u' ↦ genBornInfeldH T γ u' (modMaxV s p)) =
      fun u' ↦ Real.sqrt (genBornInfeldK T γ u' (modMaxV s p)) + (-T) :=
    funext fun u' ↦ sub_eq_add_neg _ _
  have hrew_v : (fun v' ↦ genBornInfeldH T γ (modMaxU s p) v') =
      fun v' ↦ Real.sqrt (genBornInfeldK T γ (modMaxU s p) v') + (-T) :=
    funext fun v' ↦ sub_eq_add_neg _ _
  rw [hrew_u, hrew_v, hsqrt_eq]
  exact genBornInfeldK_pde T γ (modMaxU s p) (modMaxV s p)

/-- At $\gamma = 0$, `genBornInfeldH` reduces to Born-Infeld electrodynamics. -/
theorem genBornInfeldH_zero_gamma {T s p : ℝ} (hp0 : 0 ≤ p) (hps : p ≤ s) :
    genBornInfeldH T 0 (modMaxU s p) (modMaxV s p) = Real.sqrt (T ^ 2 + 2 * T * s + p ^ 2) - T := by
  simp only [genBornInfeldH_apply, genBornInfeldK_apply, neg_zero, Real.exp_zero, one_mul]
  rw [modMaxU_add_modMaxV, four_mul_modMaxU_mul_modMaxV hp0 hps]

/-- Strong-field limit $T \to 0^+$ of `genBornInfeldH` yields $\mathcal{H} = p$. -/
theorem tendsto_genBornInfeldH_strong_field {γ s p : ℝ} (hp0 : 0 ≤ p) (hps : p ≤ s) :
    Filter.Tendsto (fun T ↦ genBornInfeldH T γ (modMaxU s p) (modMaxV s p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
  have hcont : Continuous (fun T ↦ genBornInfeldH T γ (modMaxU s p) (modMaxV s p)) := by
    simp only [genBornInfeldH_apply, genBornInfeldK_apply]
    fun_prop
  have hval : genBornInfeldH 0 γ (modMaxU s p) (modMaxV s p) = p := by
    simp only [genBornInfeldH_apply, genBornInfeldK_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_add, sub_zero]
    rw [four_mul_modMaxU_mul_modMaxV hp0 hps, Real.sqrt_sq hp0]
  have hten : Filter.Tendsto (fun T ↦ genBornInfeldH T γ (modMaxU s p) (modMaxV s p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (genBornInfeldH 0 γ (modMaxU s p) (modMaxV s p))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  rwa [hval] at hten

/-- Bialynicki-Birula Hamiltonian density
$\mathcal{H}_{\mathrm{BB}}(\mathbf{D}, \mathbf{B}) = p$. -/
noncomputable def bialynickiBirulaH (D B : Vec3) : ℝ := modMaxP D B

theorem bialynickiBirulaH_def : bialynickiBirulaH = modMaxP := (rfl)

@[simp] theorem bialynickiBirulaH_apply (D B : Vec3) : bialynickiBirulaH D B = modMaxP D B := (rfl)

/-- Legendre degeneracy $\mathbf{D} \cdot \mathbf{E} - \mathcal{H} = 0$ for Bialynicki-Birula
electrodynamics wherever $p > 0$. -/
theorem bialynickiBirulaH_legendre_degenerate {D B : Vec3} (hp : 0 < modMaxP D B) :
    ⟪D, constitutiveE bialynickiBirulaH D B⟫ - bialynickiBirulaH D B = 0 := by
  have hd := DFunLike.congr_fun ((hasFDerivAt_modMaxP_uncurry hp).comp D
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) D B)).fderiv D
  change fderiv ℝ (fun e ↦ modMaxP e B) D D = _ at hd
  rw [real_inner_comm, inner_constitutiveE, bialynickiBirulaH_def, hd]
  simp only [comp_apply, add_apply, coe_fst', coe_snd', inl_apply, toDual_apply_apply, map_zero,
    add_zero, inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    modMaxP_apply]
  rw [real_inner_comm B D, ← sq, mul_comm (‖B‖ ^ 2), real_inner_comm D B, ← norm_cross3_sq D B,
    sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (modMaxP_apply D B ▸ hp)), one_mul, sub_self]

/-- Weak-field limit $T \to +\infty$ of `genBornInfeldH` yields the ModMax Hamiltonian density. -/
theorem tendsto_genBornInfeldH_weak_field (γ s p : ℝ) :
    Filter.Tendsto (fun T ↦ genBornInfeldH T γ (modMaxU s p) (modMaxV s p))
      Filter.atTop (nhds (Real.cosh γ * s - Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2))) := by
  set a := Real.exp (-γ) * modMaxU s p + Real.exp γ * modMaxV s p
  set b := 4 * modMaxU s p * modMaxV s p
  rw [← show a = Real.cosh γ * s - Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2) by
    dsimp [a, modMaxU, modMaxV]; rw [Real.cosh_eq, Real.sinh_eq]; ring]
  have hev : (fun T : ℝ ↦ genBornInfeldH T γ (modMaxU s p) (modMaxV s p)) =ᶠ[Filter.atTop]
      fun T : ℝ ↦ (2 * a + b * T⁻¹) / (Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) + 1) := by
    filter_upwards [Filter.eventually_gt_atTop (2 * |a| + |b| + 1)] with T hT
    have hT_pos : 0 < T := by linarith [abs_nonneg a, abs_nonneg b]
    have hT_ne : T ≠ 0 := ne_of_gt hT_pos
    have hK_nn : 0 ≤ T ^ 2 + 2 * T * a + b := by
      have : -(|a| * T) ≤ a * T := by nlinarith [neg_abs_le a]
      have : T * (T - 2 * |a|) ≥ (|b| + 1) ^ 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
      nlinarith [neg_abs_le b, sq_nonneg |b|]
    have h1_nn : 0 ≤ 1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2 := by
      rw [show 1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2 = (T ^ 2 + 2 * T * a + b) / T ^ 2 by
        field_simp [hT_ne]]
      exact div_nonneg hK_nn (sq_nonneg T)
    have hsc : Real.sqrt (T ^ 2 + 2 * T * a + b) =
        T * Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) := by
      rw [show T ^ 2 + 2 * T * a + b = T ^ 2 * (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) by
        field_simp [hT_ne], Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq (le_of_lt hT_pos)]
    simp only [genBornInfeldH_apply, genBornInfeldK_apply]
    change (Real.sqrt (T ^ 2 + 2 * T * a + b) - T) = _
    rw [eq_div_iff (ne_of_gt (by linarith [Real.sqrt_nonneg (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2)] :
        0 < Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) + 1)),
      show (Real.sqrt (T ^ 2 + 2 * T * a + b) - T) *
        (Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) + 1) =
        T * (Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) ^ 2 - 1) by rw [hsc]; ring,
      Real.sq_sqrt h1_nn]
    field_simp [hT_ne]
    ring
  rw [Filter.tendsto_congr' hev]
  have hinv : Filter.Tendsto (fun T : ℝ ↦ T⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Filter.Tendsto (fun T : ℝ ↦ 2 * a + b * T⁻¹) Filter.atTop (nhds (2 * a)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  have hrad : Filter.Tendsto (fun T : ℝ ↦ 1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) Filter.atTop (nhds 1) :=
    by simpa using (tendsto_const_nhds.add (hinv.const_mul (2 * a))).add ((hinv.pow 2).const_mul b)
  have hden : Filter.Tendsto (fun T : ℝ ↦ Real.sqrt (1 + 2 * a * T⁻¹ + b * (T⁻¹) ^ 2) + 1)
      Filter.atTop (nhds 2) := by
    simpa [Real.sqrt_one, one_add_one_eq_two] using
      ((Real.continuous_sqrt.tendsto 1).comp hrad).add (tendsto_const_nhds (x := (1 : ℝ)))
  convert hnum.div hden two_ne_zero using 2
  ring

/-- Three-dimensional ModMax Hamiltonian density
$\mathcal{H}_{\mathrm{ModMax}} = (\cosh\gamma)\, s - (\sinh\gamma)\sqrt{s^2 - p^2}$. -/
noncomputable def modMaxHamiltonian3D (γ : ℝ) (D B : Vec3) : ℝ :=
  Real.cosh γ * modMaxS D B - Real.sinh γ * Real.sqrt (modMaxS D B ^ 2 - modMaxP D B ^ 2)

theorem modMaxHamiltonian3D_def : modMaxHamiltonian3D = fun γ D B ↦
    Real.cosh γ * modMaxS D B - Real.sinh γ * Real.sqrt (modMaxS D B ^ 2 - modMaxP D B ^ 2) := (rfl)

@[simp] theorem modMaxHamiltonian3D_apply (γ : ℝ) (D B : Vec3) : modMaxHamiltonian3D γ D B =
    Real.cosh γ * modMaxS D B - Real.sinh γ * Real.sqrt (modMaxS D B ^ 2 - modMaxP D B ^ 2) := (rfl)

theorem modMaxHamiltonian3D_eq_inner_form (γ : ℝ) (D B : Vec3) :
    modMaxHamiltonian3D γ D B = (1 / 2 : ℝ) * Real.cosh γ * (‖D‖ ^ 2 + ‖B‖ ^ 2) -
      (1 / 2 : ℝ) * Real.sinh γ * Real.sqrt ((‖D‖ ^ 2 - ‖B‖ ^ 2) ^ 2 + 4 * ⟪D, B⟫ ^ 2) := by
  rw [modMaxHamiltonian3D_apply, modMaxS_sq_sub_modMaxP_sq, modMaxS_apply, modMaxXi_apply,
    modMaxEta_apply, show ((1 / 2 : ℝ) * (‖D‖ ^ 2 - ‖B‖ ^ 2)) ^ 2 + ⟪D, B⟫ ^ 2 =
      (1 / 2 : ℝ) ^ 2 * ((‖D‖ ^ 2 - ‖B‖ ^ 2) ^ 2 + 4 * ⟪D, B⟫ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

theorem modMaxHamiltonian3D_eq_cross_form (γ : ℝ) (D B : Vec3) :
    modMaxHamiltonian3D γ D B = (1 / 2 : ℝ) * Real.cosh γ * (‖D‖ ^ 2 + ‖B‖ ^ 2) -
      (1 / 2 : ℝ) * Real.sinh γ * Real.sqrt ((‖D‖ ^ 2 + ‖B‖ ^ 2) ^ 2 - 4 * ‖cross3 D B‖ ^ 2) := by
  rw [modMaxHamiltonian3D_apply, modMaxS_apply, modMaxP_apply,
    show ((1 / 2 : ℝ) * (‖D‖ ^ 2 + ‖B‖ ^ 2)) ^ 2 - ‖cross3 D B‖ ^ 2 =
      (1 / 2 : ℝ) ^ 2 * ((‖D‖ ^ 2 + ‖B‖ ^ 2) ^ 2 - 4 * ‖cross3 D B‖ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- `modMaxHamiltonian3D γ` is rotationally invariant for all $\gamma \in \mathbb{R}$. -/
theorem isRotationInvariantH_modMaxHamiltonian3D (γ : ℝ) :
    IsRotationInvariantH (modMaxHamiltonian3D γ) := by
  rw [isRotationInvariantH_iff]
  intro Q hQ D B
  rw [modMaxHamiltonian3D_eq_cross_form, modMaxHamiltonian3D_eq_cross_form,
    ← hQ D B, Q.norm_map, Q.norm_map, Q.norm_map]

/-- `modMaxHamiltonian3D γ` is $SO(2)$ electromagnetic duality invariant for all
$\gamma \in \mathbb{R}$. -/
theorem isDualityInvariantH_modMaxHamiltonian3D (γ : ℝ) :
    IsDualityInvariantH (modMaxHamiltonian3D γ) := by
  rw [isDualityInvariantH_iff]
  intro θ D B
  rw [modMaxHamiltonian3D_apply, modMaxHamiltonian3D_apply,
    (isDualityInvariantH_iff modMaxS).mp isDualityInvariantH_modMaxS θ D B,
    (isDualityInvariantH_iff modMaxP).mp isDualityInvariantH_modMaxP θ D B]

/-- On $s^2 - p^2 > 0$ and $p > 0$, `modMaxHamiltonian3D` satisfies conformal homogeneity,
$SO(2)$ electromagnetic duality, and Lorentz boost invariance. -/
theorem modMaxHamiltonian3D_symmetries (γ : ℝ) {D B : Vec3}
    (hreg : 0 < modMaxS D B ^ 2 - modMaxP D B ^ 2) (hp : 0 < modMaxP D B) :
    ⟪D, constitutiveE (modMaxHamiltonian3D γ) D B⟫ +
        ⟪constitutiveH (modMaxHamiltonian3D γ) D B, B⟫ = 2 * modMaxHamiltonian3D γ D B ∧
      ⟪constitutiveE (modMaxHamiltonian3D γ) D B, B⟫ =
        ⟪D, constitutiveH (modMaxHamiltonian3D γ) D B⟫ ∧
      SatisfiesLorentzCondition (modMaxHamiltonian3D γ) D B := by
  let f : ℝ → ℝ → ℝ := fun s p ↦ Real.cosh γ * s - Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)
  set s := modMaxS D B
  set p := modMaxP D B
  have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2) (s, p) :=
    (differentiableAt_fst (𝕜 := ℝ)).pow 2
  have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 ^ 2) (s, p) :=
    (differentiableAt_snd (𝕜 := ℝ)).pow 2
  have hdf : DifferentiableAt ℝ (Function.uncurry f) (s, p) :=
    ((differentiableAt_fst (𝕜 := ℝ)).const_mul (Real.cosh γ)).sub
      (((hd1.sub hd2).sqrt (ne_of_gt hreg)).const_mul (Real.sinh γ))
  have hdℋ : DifferentiableAt ℝ (Function.uncurry (modMaxHamiltonian3D γ)) (D, B) := by
    have hn1 := ((hasStrictFDerivAt_norm_sq D).comp (D, B)
      (fst ℝ Vec3 Vec3).hasStrictFDerivAt).differentiableAt
    have hn2 := ((hasStrictFDerivAt_norm_sq B).comp (D, B)
      (snd ℝ Vec3 Vec3).hasStrictFDerivAt).differentiableAt
    have hs : DifferentiableAt ℝ (Function.uncurry modMaxS) (D, B) :=
      (hn1.add hn2).const_mul (1 / 2 : ℝ)
    exact hdf.comp (D, B) (hs.prodMk (hasFDerivAt_modMaxP_uncurry hp).differentiableAt)
  have hhom (c : ℝ) (hc : 0 < c) :
      modMaxHamiltonian3D γ (c • D) (c • B) = c ^ 2 * modMaxHamiltonian3D γ D B := by
    rw [modMaxHamiltonian3D_eq_inner_form, modMaxHamiltonian3D_eq_inner_form, norm_smul, norm_smul,
      Real.norm_of_nonneg (le_of_lt hc), inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      show ((c * ‖D‖) ^ 2 - (c * ‖B‖) ^ 2) ^ 2 + 4 * (c * (c * ⟪D, B⟫)) ^ 2 =
        (c ^ 2) ^ 2 * ((‖D‖ ^ 2 - ‖B‖ ^ 2) ^ 2 + 4 * ⟪D, B⟫ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  obtain ⟨hdual, _, hlor⟩ := hamiltonian_sp_constitutive_and_lorentz_iff hdf hp
  refine ⟨conformal_condition_of_homogeneous_deg2 hdℋ hhom, hdual, hlor.mpr ?_⟩
  set Δ := Real.sqrt (s ^ 2 - p ^ 2)
  have hfs := (((hasDerivAt_id s).const_mul (Real.cosh γ)).sub
    ((hasDerivAt_sqrt_sub_sq_left hreg).const_mul (Real.sinh γ))).congr_deriv
    (by ring : _ = Real.cosh γ - Real.sinh γ * (s / Δ))
  have hfp := (((hasDerivAt_sqrt_sub_sq_right hreg).const_mul (Real.sinh γ)).const_sub
    (Real.cosh γ * s)).congr_deriv (by ring : _ = Real.sinh γ * (p / Δ))
  change HasDerivAt (fun s' ↦ f s' p) _ s at hfs
  change HasDerivAt (fun p' ↦ f s p') _ p at hfp
  change deriv (fun s' ↦ f s' p) s ^ 2 + 2 * s / p * deriv (fun s' ↦ f s' p) s *
    deriv (fun p' ↦ f s p') p + deriv (fun p' ↦ f s p') p ^ 2 = 1
  rw [hfs.deriv, hfp.deriv]
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hreg)
  have hΔ_sq : Δ ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt (le_of_lt hreg)
  field_simp [hp_ne, hΔ_ne]
  linear_combination Δ ^ 2 * Real.cosh_sq_sub_sinh_sq γ + Real.sinh γ ^ 2 * hΔ_sq

end Papers.arxiv_2209_06296
