module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2203_14745.DualAnomalousTowers
public import Papers.arxiv_2203_14745.NonlocalCharges
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 2 & Section 3 Statement-Discrepancy Counterexamples

Smooth (`ContDiff ℝ (⊤ : ℕ∞)`), nowhere-vanishing `IsMaknsSolution` configurations satisfying all
parity and MNLS-reduction assumptions of `arXiv:2203.14745v2` that witness the six discrepancies
repaired in `DualAnomalousTowers`, `LinearSystem`, and `NonlocalCharges`.

## Main declarations

* `Papers.arxiv_2203_14745.solitonQ`, `Papers.arxiv_2203_14745.solitonQb`,
  `Papers.arxiv_2203_14745.solitonU`, `Papers.arxiv_2203_14745.solitonUb`
* `Papers.arxiv_2203_14745.erratum_and1_zeta_sign_counterexample`,
  `Papers.arxiv_2203_14745.erratum_nor1_k2_n4_counterexample`,
  `Papers.arxiv_2203_14745.erratum_nor1_k2_n5_counterexample`
* `Papers.arxiv_2203_14745.erratum_linAt_and_b2_and_pol_counterexample`,
  `Papers.arxiv_2203_14745.erratum_dakns21_spatial_const_counterexample`,
  `Papers.arxiv_2203_14745.erratum_gauge_omega_and_nlcl_counterexample`

## Source correspondence

* Section 2 (`sec:dual1`) and Section 3 (`linear`, `sec:nonlocal`) of `arXiv:2203.14745v2`.

## Formalization Notes

* Smooth nonvanishing counterexamples for `and1` (`main.tex:771–772`), `nor1` at `k = 2, n = 4`
  (`main.tex:788`) and `k = 2, n = 5` (`main.tex:795–798`), `AA2`/`b₂`/`pol11`–`pol31`
  (`main.tex:911–973`), `dakns21`/`dakns2` (`main.tex:942, 981`), and the `Ω` gauge Riccati
  equation (`main.tex:1018`) and `nlcl` index convention (`main.tex:1049`).
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

private lemma dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p
private lemma dt {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p
private lemma cd_cmul (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ c * f p) := (contDiff_const (𝕜 := ℝ)).mul hf
private lemma cdiff_inv {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h0 : ∀ p, f p ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ (f p)⁻¹) := contDiff_iff_contDiffAt.mpr fun z ↦
  ((contDiffAt_inv ℂ (h0 z)).restrict_scalars ℝ).comp z hf.contDiffAt
private lemma cdiff_div {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : ∀ p, g p ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ f p / g p) := by
  simpa only [div_eq_mul_inv] using hf.mul (cdiff_inv hg hg0)
private lemma partialX_div_at {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) (hg0 : g p ≠ 0) :
    partialX (fun z ↦ f z / g z) p = (partialX f p * g p - f p * partialX g p) / g p ^ 2 := by
  simp only [partialX_apply]; exact (hf.hasDerivAt.div hg.hasDerivAt hg0).deriv
private lemma partialX_sq_at {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by rw [partialX_pow hf 2]; norm_num
private lemma I_pow3 : (I : ℂ) ^ 3 = -I := by rw [show (I : ℂ) ^ 3 = I ^ 2 * I by ring, I_sq]; ring
private lemma I_pow4 : (I : ℂ) ^ 4 = 1 := by rw [show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; ring
private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x :=
  (ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
private noncomputable def expAff (α β : ℂ) (p : ℝ × ℝ) : ℂ := exp (α * (p.1 : ℂ) + β * (p.2 : ℂ))
private lemma contDiff_expAff (α β : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (expAff α β) :=
  (contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp
    ((cd_cmul α (ofRealCLM.contDiff.comp contDiff_fst)).add
      (cd_cmul β (ofRealCLM.contDiff.comp contDiff_snd)))
private lemma partialX_expAff (α β : ℂ) : partialX (expAff α β) = fun p ↦ α * expAff α β p := by
  ext p; rw [partialX_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ α * (y : ℂ) + β * (p.2 : ℂ)) α p.1 := by
    simpa only [mul_one] using ((hasDerivAt_ofReal p.1).const_mul α).add_const (β * (p.2 : ℂ))
  change deriv (fun y : ℝ ↦ exp (α * (y : ℂ) + β * (p.2 : ℂ))) p.1 = _
  simpa only [Function.comp_def, smul_eq_mul, mul_comm, expAff] using
    ((hasDerivAt_exp (α * (p.1 : ℂ) + β * (p.2 : ℂ))).scomp p.1 h1).deriv
private lemma partialT_expAff (α β : ℂ) : partialT (expAff α β) = fun p ↦ β * expAff α β p := by
  ext p; rw [partialT_apply]
  have h2 : HasDerivAt (fun s : ℝ ↦ α * (p.1 : ℂ) + β * (s : ℂ)) β p.2 := by
    simpa only [mul_one] using ((hasDerivAt_ofReal p.2).const_mul β).const_add (α * (p.1 : ℂ))
  change deriv (fun s : ℝ ↦ exp (α * (p.1 : ℂ) + β * (s : ℂ))) p.2 = _
  simpa only [Function.comp_def, smul_eq_mul, mul_comm, expAff] using
    ((hasDerivAt_exp (α * (p.1 : ℂ) + β * (p.2 : ℂ))).scomp p.2 h2).deriv
private lemma star_exp_im (r : ℝ) : star (exp (I * (r : ℂ))) = exp (-I * (r : ℂ)) := by
  rw [Complex.star_def, ← exp_conj]; congr 1; simp [conj_ofReal]

private noncomputable def sechC (p : ℝ × ℝ) : ℂ := ((Real.cosh p.1 : ℂ))⁻¹
private noncomputable def tanhC (p : ℝ × ℝ) : ℂ := (Real.tanh p.1 : ℂ)
private lemma coshC_ne_zero (x : ℝ) : (Real.cosh x : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
private lemma contDiff_sechC : ContDiff ℝ (⊤ : ℕ∞) sechC :=
  cdiff_inv (ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp contDiff_fst)) fun p ↦
    coshC_ne_zero p.1
private lemma contDiff_tanhC : ContDiff ℝ (⊤ : ℕ∞) tanhC := by
  rw [show tanhC = fun p ↦ (Real.sinh p.1 : ℂ) / (Real.cosh p.1 : ℂ) by
    ext p; simp [tanhC, Real.tanh_eq_sinh_div_cosh]]
  exact cdiff_div (ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp contDiff_fst))
    (ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp contDiff_fst)) fun p ↦ coshC_ne_zero p.1
private lemma sechC_sq_eq (p : ℝ × ℝ) : sechC p ^ 2 = 1 - tanhC p ^ 2 := by
  have hc0 : (Real.cosh p.1 : ℂ) ≠ 0 := coshC_ne_zero p.1
  have hidC : (Real.cosh p.1 : ℂ) ^ 2 - (Real.sinh p.1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq p.1
  simp only [sechC, tanhC, Real.tanh_eq_sinh_div_cosh, ofReal_div]; field_simp [hc0]
  linear_combination -hidC
private lemma partialX_sechC (p : ℝ × ℝ) : partialX sechC p = -sechC p * tanhC p := by
  have hc0 : (Real.cosh p.1 : ℂ) ≠ 0 := coshC_ne_zero p.1
  have hc := ((ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (Real.hasDerivAt_cosh p.1)).fun_inv
    hc0).deriv
  rw [partialX_apply]; change deriv (fun y : ℝ ↦ ((Real.cosh y : ℂ))⁻¹) p.1 = _
  rw [show deriv (fun y : ℝ ↦ ((Real.cosh y : ℂ))⁻¹) p.1 =
    -(Real.sinh p.1 : ℂ) / (Real.cosh p.1 : ℂ) ^ 2 by simpa [Function.comp_def] using hc]
  simp only [sechC, tanhC, Real.tanh_eq_sinh_div_cosh, ofReal_div]; field_simp [hc0]
private lemma partialT_sechC (p : ℝ × ℝ) : partialT sechC p = 0 := by simp [partialT_apply, sechC]
private lemma partialX_tanhC (p : ℝ × ℝ) : partialX tanhC p = sechC p ^ 2 := by
  have htR : HasDerivAt Real.tanh (1 / Real.cosh p.1 ^ 2) p.1 := by
    have hq := (Real.hasDerivAt_sinh p.1).fun_div (Real.hasDerivAt_cosh p.1) (Real.cosh_pos p.1).ne'
    rwa [show (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh from funext fun x ↦
      (Real.tanh_eq_sinh_div_cosh x).symm, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at hq
  rw [partialX_apply]; change deriv (fun y : ℝ ↦ (Real.tanh y : ℂ)) p.1 = _
  simpa only [Function.comp_def, ofRealCLM_apply, sechC, one_div, inv_pow, ofReal_inv,
    ofReal_pow] using (ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 htR).deriv

/-- Bright 1-soliton field `q(x, t) = (cosh x)⁻¹ exp(i t)` for `aknsPotential`. -/
noncomputable def solitonQ (p : ℝ × ℝ) : ℂ := ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (I * p.2)
/-- Unfolding lemma for `solitonQ`. -/
theorem solitonQ_def : solitonQ = fun p ↦ ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (I * p.2) := (rfl)
/-- Pointwise evaluation lemma for `solitonQ`. -/
@[simp] theorem solitonQ_apply (p : ℝ × ℝ) :
    solitonQ p = ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (I * p.2) := (rfl)
/-- Conjugate bright 1-soliton field `q̄(x, t) = (cosh x)⁻¹ exp(-i t)` for `aknsPotential`. -/
noncomputable def solitonQb (p : ℝ × ℝ) : ℂ := ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (-I * p.2)
/-- Unfolding lemma for `solitonQb`. -/
theorem solitonQb_def :
    solitonQb = fun p ↦ ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (-I * p.2) := (rfl)
/-- Pointwise evaluation lemma for `solitonQb`. -/
@[simp] theorem solitonQb_apply (p : ℝ × ℝ) :
    solitonQb p = ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (-I * p.2) := (rfl)
/-- Closed-form Riccati pseudo-potential `u(x, t) = exp(i t) (cosh x)⁻¹ / (2 i - tanh x)` at
`ζ = 1` for (`solitonQ`, `solitonQb`). -/
noncomputable def solitonU (p : ℝ × ℝ) : ℂ :=
  Complex.exp (I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I - (Real.tanh p.1 : ℂ))
/-- Unfolding lemma for `solitonU`. -/
theorem solitonU_def : solitonU = fun p ↦
    Complex.exp (I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I - (Real.tanh p.1 : ℂ)) := (rfl)
/-- Pointwise evaluation lemma for `solitonU`. -/
@[simp] theorem solitonU_apply (p : ℝ × ℝ) : solitonU p =
    Complex.exp (I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I - (Real.tanh p.1 : ℂ)) := (rfl)
/-- Closed-form dual Riccati pseudo-potential `ū(x, t) = -exp(-i t) (cosh x)⁻¹ / (2 i + tanh x)`
at `ζ = 1` for (`solitonQ`, `solitonQb`). -/
noncomputable def solitonUb (p : ℝ × ℝ) : ℂ :=
  -Complex.exp (-I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I + (Real.tanh p.1 : ℂ))
/-- Unfolding lemma for `solitonUb`. -/
theorem solitonUb_def : solitonUb = fun p ↦
    -Complex.exp (-I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I + (Real.tanh p.1 : ℂ)) := (rfl)
/-- Pointwise evaluation lemma for `solitonUb`. -/
@[simp] theorem solitonUb_apply (p : ℝ × ℝ) : solitonUb p =
    -Complex.exp (-I * p.2) * ((Real.cosh p.1 : ℂ))⁻¹ / (2 * I + (Real.tanh p.1 : ℂ)) := (rfl)

private lemma contDiff_solitonQ : ContDiff ℝ (⊤ : ℕ∞) solitonQ := by
  rw [show solitonQ = fun p ↦ sechC p * expAff 0 I p by ext p; simp [sechC, expAff]]
  exact contDiff_sechC.mul (contDiff_expAff 0 I)
private lemma contDiff_solitonQb : ContDiff ℝ (⊤ : ℕ∞) solitonQb := by
  rw [show solitonQb = fun p ↦ sechC p * expAff 0 (-I) p by ext p; simp [sechC, expAff]]
  exact contDiff_sechC.mul (contDiff_expAff 0 (-I))
private lemma contDiff_solitonU : ContDiff ℝ (⊤ : ℕ∞) solitonU := by
  rw [show solitonU = fun p ↦ solitonQ p / (2 * I - tanhC p) by ext p; simp [tanhC, mul_comm]]
  exact cdiff_div contDiff_solitonQ ((contDiff_const (𝕜 := ℝ)).sub contDiff_tanhC)
    fun p h ↦ by have him := congrArg im h; simp [tanhC] at him
private lemma contDiff_solitonUb : ContDiff ℝ (⊤ : ℕ∞) solitonUb := by
  rw [show solitonUb = fun p ↦ -solitonQb p / (2 * I + tanhC p) by ext p; simp [tanhC]; ring]
  exact cdiff_div contDiff_solitonQb.neg ((contDiff_const (𝕜 := ℝ)).add contDiff_tanhC)
    fun p h ↦ by have him := congrArg im h; simp [tanhC] at him

private lemma soliton_derivs (p : ℝ × ℝ) :
    partialX solitonQ p = -tanhC p * solitonQ p ∧ partialT solitonQ p = I * solitonQ p ∧
      partialX solitonQb p = -tanhC p * solitonQb p ∧ partialT solitonQb p = -I * solitonQb p ∧
      solitonQb p * solitonQ p = sechC p ^ 2 := by
  have hq : solitonQ = fun z ↦ sechC z * expAff 0 I z := by ext z; simp [sechC, expAff]
  have hqb : solitonQb = fun z ↦ sechC z * expAff 0 (-I) z := by ext z; simp [sechC, expAff]
  refine ⟨by rw [hq, partialX_mul (dx contDiff_sechC p) (dx (contDiff_expAff 0 I) p),
      partialX_sechC, partialX_expAff]; ring,
    by rw [hq, partialT_mul (dt contDiff_sechC p) (dt (contDiff_expAff 0 I) p), partialT_sechC,
      partialT_expAff]; ring,
    by rw [hqb, partialX_mul (dx contDiff_sechC p) (dx (contDiff_expAff 0 (-I)) p), partialX_sechC,
      partialX_expAff]; ring,
    by rw [hqb, partialT_mul (dt contDiff_sechC p) (dt (contDiff_expAff 0 (-I)) p), partialT_sechC,
      partialT_expAff]; ring, ?_⟩
  simp only [solitonQ_apply, solitonQb_apply, sechC]
  have hexp : exp (-I * (p.2 : ℂ)) * exp (I * (p.2 : ℂ)) = 1 := by
    rw [← exp_add]; convert exp_zero using 2; ring
  linear_combination ((Real.cosh p.1 : ℂ))⁻¹ ^ 2 * hexp

private lemma soliton_makns : IsMaknsSolution (deriv aknsPotential) solitonQ solitonQb := by
  rw [isMaknsSolution_iff]; intro p; have hd := soliton_derivs p
  have hqxx : partialX (partialX solitonQ) p = (-sechC p ^ 2 + tanhC p ^ 2) * solitonQ p := by
    rw [show partialX solitonQ = fun z ↦ -tanhC z * solitonQ z from funext fun z ↦
      (soliton_derivs z).1, partialX_mul (dx contDiff_tanhC.neg p) (dx contDiff_solitonQ p),
      partialX_neg, partialX_tanhC, hd.1]; ring
  have hqbxx : partialX (partialX solitonQb) p = (-sechC p ^ 2 + tanhC p ^ 2) * solitonQb p := by
    rw [show partialX solitonQb = fun z ↦ -tanhC z * solitonQb z from funext fun z ↦
      (soliton_derivs z).2.2.1, partialX_mul (dx contDiff_tanhC.neg p) (dx contDiff_solitonQb p),
      partialX_neg, partialX_tanhC, hd.2.2.1]; ring
  rw [hd.2.1, hd.2.2.2.1, hqxx, hqbxx, hd.2.2.2.2, deriv_aknsPotential, sechC_sq_eq p]
  exact ⟨by ring_nf; simp only [I_sq]; ring, by ring_nf; simp only [I_sq]; ring⟩

private lemma soliton_chiRiccati :
    IsChiRiccatiSystem (deriv aknsPotential) solitonQ solitonQb solitonU (fun _ ↦ 0) 1 := by
  rw [isChiRiccatiSystem_iff]; intro p; have hd := soliton_derivs p
  have hD : 2 * I - tanhC p ≠ 0 := fun h ↦ by have him := congrArg im h; simp [tanhC] at him
  have hu_fn : solitonU = fun z ↦ solitonQ z / (2 * I - tanhC z) := by ext; simp [tanhC, mul_comm]
  have hux : partialX solitonU p =
      ((-tanhC p * solitonQ p) * (2 * I - tanhC p) - solitonQ p * (-sechC p ^ 2)) /
        (2 * I - tanhC p) ^ 2 := by
    rw [hu_fn, partialX_div_at (dx contDiff_solitonQ p)
      (dx ((contDiff_const (𝕜 := ℝ)).sub contDiff_tanhC) p) hD, hd.1,
      partialX_sub (differentiableAt_const _) (dx contDiff_tanhC p), partialX_const,
      partialX_tanhC]; ring
  have hut : partialT solitonU p = I * solitonU p := by
    rw [show solitonU = fun z ↦ solitonQ z * (2 * I - tanhC z)⁻¹ by
      ext z; simp only [congrFun hu_fn z, div_eq_mul_inv], partialT_mul (dt contDiff_solitonQ p)
      (differentiableAt_const ((2 * I - tanhC p)⁻¹)), hd.2.1,
      show partialT (fun z ↦ (2 * I - tanhC z)⁻¹) p = 0 by simp [partialT_apply, tanhC]]; ring
  refine ⟨?_, ?_, by rw [partialX_const, deformationAnomalyX_aknsPotential]; ring⟩
  · rw [hux, congrFun hu_fn p]; field_simp [hD]
    rw [show solitonQ p * solitonQb p = sechC p ^ 2 by rw [mul_comm]; exact hd.2.2.2.2,
      sechC_sq_eq p]; ring_nf
  · simp only [maknsA_apply, maknsB_apply, maknsC_apply, deriv_aknsPotential]
    rw [hut, congrFun hu_fn p, hd.1, hd.2.2.1]
    field_simp [hD, show I * 2 - tanhC p ≠ 0 by rw [mul_comm]; exact hD]
    rw [show solitonQb p * I * solitonQ p * (I * 2 - tanhC p) = (solitonQb p * solitonQ p) * I *
      (I * 2 - tanhC p) by ring, hd.2.2.2.2.trans (sechC_sq_eq p)]
    ring_nf; simp only [I_pow3, I_sq]; ring

/-- Globally smooth bright 1-soliton counterexample witnessing that the leading spectral term in
`dualAnomalyBase` carries sign `-4 ζ` rather than `+4 ζ`, even in the undeformed integrable AKNS
limit `V = aknsPotential` (`χ = χ̄ = 0`) at `ζ = 1`. -/
theorem erratum_and1_zeta_sign_counterexample :
    let p_sol : ℝ × ℝ := (Real.log 2, 0)
    ContDiff ℝ (⊤ : ℕ∞) solitonQ ∧ ContDiff ℝ (⊤ : ℕ∞) solitonQb ∧
      ContDiff ℝ (⊤ : ℕ∞) solitonU ∧ ContDiff ℝ (⊤ : ℕ∞) solitonUb ∧
      (∀ p : ℝ × ℝ, solitonQ p ≠ 0 ∧ solitonQb p ≠ 0) ∧
      IsParityConjugatePair 0 0 solitonQ solitonQb ∧ IsMnlsReduction 1 solitonQ solitonQb ∧
      (∀ p : ℝ × ℝ, solitonU (shiftedParity 0 0 p) = -solitonUb p) ∧
      IsMaknsSolution (deriv aknsPotential) solitonQ solitonQb ∧
      IsChiRiccatiSystem (deriv aknsPotential) solitonQ solitonQb solitonU (fun _ ↦ 0) 1 ∧
      IsDualRiccatiSystem (deriv aknsPotential) solitonQ solitonQb solitonUb (fun _ ↦ 0) 1 ∧
      partialT (fun z ↦ solitonUb z * solitonU z) p_sol - partialX (fun z ↦
          I * (solitonUb z * partialX solitonU z - solitonU z * partialX solitonUb z)) p_sol ≠
        4 * (1 : ℂ) * solitonUb p_sol * solitonU p_sol *
            (solitonQb p_sol * solitonU p_sol + solitonQ p_sol * solitonUb p_sol) +
          2 * I * solitonUb p_sol * solitonU p_sol * (solitonUb p_sol * partialX solitonQ p_sol -
            solitonU p_sol * partialX solitonQb p_sol) -
          2 * I * solitonUb p_sol * solitonU p_sol * (solitonQb p_sol ^ 2 * solitonU p_sol ^ 2 -
            solitonQ p_sol ^ 2 * solitonUb p_sol ^ 2) := by
  intro p_sol
  have hnz : ∀ p : ℝ × ℝ, solitonQ p ≠ 0 ∧ solitonQb p ≠ 0 := fun p ↦
    ⟨mul_ne_zero (inv_ne_zero (coshC_ne_zero p.1)) (exp_ne_zero _),
      mul_ne_zero (inv_ne_zero (coshC_ne_zero p.1)) (exp_ne_zero _)⟩
  have hpar : IsParityConjugatePair 0 0 solitonQ solitonQb := by
    rw [isParityConjugatePair_iff]; intro p
    simp only [solitonQ_apply, solitonQb_apply, shiftedParity_apply, mul_zero, zero_sub,
      Real.cosh_neg, ofReal_neg, mul_neg, neg_mul]
  have hu_par : ∀ p : ℝ × ℝ, solitonU (shiftedParity 0 0 p) = -solitonUb p := fun p ↦ by
    simp only [solitonU_apply, solitonUb_apply, shiftedParity_apply, mul_zero, zero_sub,
      Real.cosh_neg, Real.tanh_neg, ofReal_neg, mul_neg, neg_mul]; ring
  have hV'cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv aknsPotential (solitonQb p * solitonQ p)) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv aknsPotential (solitonQb p * solitonQ p)) =
      fun p ↦ -2 * (solitonQb p * solitonQ p) from funext fun _ ↦ deriv_aknsPotential _]
    exact cd_cmul (-2) (contDiff_solitonQb.mul contDiff_solitonQ)
  have hdual : IsDualRiccatiSystem (deriv aknsPotential) solitonQ solitonQb solitonUb
      (fun _ ↦ 0) 1 := by
    have hd0 := (hpar.isChiRiccatiSystem_iff_isDualRiccatiSystem contDiff_solitonQ
      contDiff_solitonQb contDiff_solitonU contDiff_const hV'cd).mp soliton_chiRiccati
    rwa [show (fun p ↦ -solitonU (shiftedParity 0 0 p)) = solitonUb from funext fun p ↦ by
      rw [hu_par p, neg_neg], show (fun _ : ℝ × ℝ ↦ -(0 : ℂ)) = fun _ ↦ 0 by ext; simp] at hd0
  refine ⟨contDiff_solitonQ, contDiff_solitonQb, contDiff_solitonU, contDiff_solitonUb, hnz, hpar,
    by rw [isMnlsReduction_iff]; intro p
       simp only [solitonQ_apply, solitonQb_apply, one_mul, star_mul', star_inv₀]
       rw [star_exp_im p.2]; congr 2; exact (conj_ofReal (Real.cosh p.1)).symm,
    hu_par, soliton_makns, soliton_chiRiccati, hdual, ?_⟩
  have hnor := riccati_nor1 contDiff_solitonQ contDiff_solitonQb contDiff_solitonU
    contDiff_solitonUb soliton_chiRiccati hdual le_rfl (hnz p_sol).1 (hnz p_sol).2
  rw [show (fun z ↦ (1 / ((1 : ℕ) : ℂ)) * (solitonUb z * solitonU z) ^ 1) =
      fun z ↦ solitonUb z * solitonU z by ext; simp,
    show (fun z ↦ I * (solitonUb z * solitonU z) ^ (1 - 1) * (solitonUb z * partialX solitonU z -
      solitonU z * partialX solitonUb z)) = fun z ↦ I * (solitonUb z * partialX solitonU z -
      solitonU z * partialX solitonUb z) by ext; simp, dualAnomalyPow_apply] at hnor
  simp only [Nat.sub_self, pow_zero, one_mul, dualAnomalyBase_apply] at hnor
  intro hbad; have hdiff : -8 * solitonUb p_sol * solitonU p_sol *
      (solitonQb p_sol * solitonU p_sol + solitonQ p_sol * solitonUb p_sol) = 0 := by
    linear_combination hbad - hnor
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log zero_lt_two
  have hexp_n2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hexp2, one_div]
  have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by rw [Real.cosh_eq, hexp2, hexp_n2]; norm_num
  have htanh : Real.tanh (Real.log 2) = 3 / 5 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, hcosh, hexp2, hexp_n2]; norm_num
  simp only [solitonQ_apply, solitonQb_apply, solitonU_apply, solitonUb_apply, p_sol] at hdiff
  rw [show (Real.cosh (Real.log 2) : ℂ) = 5 / 4 by rw [hcosh]; push_cast; norm_num,
    show (Real.tanh (Real.log 2) : ℂ) = 3 / 5 by rw [htanh]; push_cast; norm_num] at hdiff
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul, neg_one_mul] at hdiff
  have hd1 : (5 * 2 * I - (3 : ℂ)) ≠ 0 := fun h ↦ by have := congrArg im h; norm_num at this
  have hd2 : (5 * 2 * I + (3 : ℂ)) ≠ 0 := fun h ↦ by have := congrArg im h; norm_num at this
  have hd3 : (2 * I - (3 / 5 : ℂ)) ≠ 0 := fun h ↦ by have := congrArg im h; norm_num at this
  have hd4 : (2 * I + (3 / 5 : ℂ)) ≠ 0 := fun h ↦ by have := congrArg im h; norm_num at this
  field_simp [hd1, hd2, hd3, hd4] at hdiff
  exact absurd (by linear_combination hdiff : (12288 : ℂ) = 0) (by norm_num)

private noncomputable def twoWaveQ (p : ℝ × ℝ) : ℂ :=
  exp (I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) + 2 * exp (I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
private noncomputable def twoWaveQb (p : ℝ × ℝ) : ℂ :=
  exp (-I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) + 2 * exp (-I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
private lemma twoWaveQ_eq :
    twoWaveQ = fun p ↦ expAff I (-2 * I) p + 2 * expAff (2 * I) (-5 * I) p := by
  ext p; simp only [twoWaveQ, expAff]; congr 1 <;> [congr 1; congr 2] <;> ring
private lemma twoWaveQb_eq :
    twoWaveQb = fun p ↦ expAff (-I) (2 * I) p + 2 * expAff (-2 * I) (5 * I) p := by
  ext p; simp only [twoWaveQb, expAff]; congr 1 <;> [congr 1; congr 2] <;> ring
private lemma contDiff_twoWaveQ : ContDiff ℝ (⊤ : ℕ∞) twoWaveQ :=
  twoWaveQ_eq ▸ (contDiff_expAff I (-2 * I)).add (cd_cmul 2 (contDiff_expAff _ _))
private lemma contDiff_twoWaveQb : ContDiff ℝ (⊤ : ℕ∞) twoWaveQb :=
  twoWaveQb_eq ▸ (contDiff_expAff (-I) (2 * I)).add (cd_cmul 2 (contDiff_expAff _ _))

private lemma twoExp_derivs (α₁ β₁ α₂ β₂ c : ℂ) :
    let f : ℝ × ℝ → ℂ := fun p ↦ expAff α₁ β₁ p + c * expAff α₂ β₂ p
    partialX f = (fun p ↦ α₁ * expAff α₁ β₁ p + c * α₂ * expAff α₂ β₂ p) ∧
      partialX (partialX f) = (fun p ↦ α₁ ^ 2 * expAff α₁ β₁ p + c * α₂ ^ 2 * expAff α₂ β₂ p) ∧
      partialT f = (fun p ↦ β₁ * expAff α₁ β₁ p + c * β₂ * expAff α₂ β₂ p) ∧
      partialT (partialX f) =
        (fun p ↦ α₁ * β₁ * expAff α₁ β₁ p + c * α₂ * β₂ * expAff α₂ β₂ p) := by
  intro f
  have hfx : partialX f = fun p ↦ α₁ * expAff α₁ β₁ p + c * α₂ * expAff α₂ β₂ p := by
    ext p; rw [partialX_add (dx (contDiff_expAff α₁ β₁) p) (dx (cd_cmul c (contDiff_expAff _ _)) p),
      partialX_const_mul, partialX_expAff, partialX_expAff]; ring
  exact ⟨hfx,
    by ext p; rw [hfx, partialX_add (dx (cd_cmul α₁ (contDiff_expAff _ _)) p)
        (dx (cd_cmul (c * α₂) (contDiff_expAff _ _)) p),
        partialX_const_mul, partialX_const_mul, partialX_expAff, partialX_expAff]; ring,
    by ext p; rw [partialT_add (dt (contDiff_expAff α₁ β₁) p)
        (dt (cd_cmul c (contDiff_expAff _ _)) p), partialT_const_mul, partialT_expAff,
        partialT_expAff]; ring,
    by ext p; rw [hfx, partialT_add (dt (cd_cmul α₁ (contDiff_expAff _ _)) p)
        (dt (cd_cmul (c * α₂) (contDiff_expAff _ _)) p),
        partialT_const_mul, partialT_const_mul, partialT_expAff, partialT_expAff]; ring⟩

private lemma twoWave_props :
    (∀ p : ℝ × ℝ, twoWaveQ p ≠ 0 ∧ twoWaveQb p ≠ 0) ∧
      IsParityConjugatePair 0 0 twoWaveQ twoWaveQb ∧ IsMnlsReduction 1 twoWaveQ twoWaveQb ∧
      IsMaknsSolution (fun _ ↦ 1) twoWaveQ twoWaveQb := by
  have hn1 : ∀ r1 r2 : ℝ, exp ((r1 : ℂ) * I) + 2 * exp ((r2 : ℂ) * I) ≠ 0 := fun r1 r2 h0 ↦ by
    have hnm := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, norm_neg, norm_exp, norm_exp] at hnm; simp at hnm
  refine ⟨fun p ↦ ⟨by convert hn1 (p.1 - 2 * p.2) (2 * p.1 - 5 * p.2) using 1
                      simp only [twoWaveQ]; congr 1 <;> [congr 1; congr 2] <;> push_cast <;> ring,
      by convert hn1 (-(p.1 - 2 * p.2)) (-(2 * p.1 - 5 * p.2)) using 1
         simp only [twoWaveQb]; congr 1 <;> [congr 1; congr 2] <;> push_cast <;> ring⟩,
    by rw [isParityConjugatePair_iff]; intro p; simp only [twoWaveQ, twoWaveQb, shiftedParity_apply]
       congr 1 <;> [congr 1; congr 2] <;> push_cast <;> ring, ?_, ?_⟩
  · rw [isMnlsReduction_iff]; intro p
    simp only [twoWaveQ, twoWaveQb, one_mul, star_add, star_mul', star_ofNat]
    rw [show I * ((p.1 : ℂ) - 2 * (p.2 : ℂ)) = I * (((p.1 - 2 * p.2 : ℝ) : ℂ)) by push_cast; ring,
      show I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)) = I * (((2 * p.1 - 5 * p.2 : ℝ) : ℂ)) by
        push_cast; ring, star_exp_im, star_exp_im]
    congr 1 <;> [congr 1; congr 2] <;> push_cast <;> ring
  · rw [isMaknsSolution_iff]; intro p
    have dq := twoExp_derivs I (-2 * I) (2 * I) (-5 * I) 2
    have dqb := twoExp_derivs (-I) (2 * I) (-2 * I) (5 * I) 2
    rw [twoWaveQ_eq, twoWaveQb_eq, congrFun dq.2.1 p, congrFun dq.2.2.1 p,
      congrFun dqb.2.1 p, congrFun dqb.2.2.1 p]
    exact ⟨by ring_nf; simp only [I_sq]; ring, by ring_nf; simp only [I_sq]; ring⟩

private lemma twoWave_jets_p0 :
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0)
    twoWaveQ p₀ = -2 + I ∧ twoWaveQb p₀ = -2 - I ∧
      partialX twoWaveQ p₀ = -1 - 4 * I ∧ partialX twoWaveQb p₀ = -1 + 4 * I ∧
      partialX (partialX twoWaveQ) p₀ = 8 - I ∧ partialX (partialX twoWaveQb) p₀ = 8 + I ∧
      partialT twoWaveQ p₀ = 2 + 10 * I ∧ partialT twoWaveQb p₀ = 2 - 10 * I ∧
      partialT (partialX twoWaveQ) p₀ = -20 + 2 * I ∧
      partialT (partialX twoWaveQb) p₀ = -20 - 2 * I := by
  intro p₀; have h1 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have he1 : expAff I (-2 * I) p₀ = I := by
    simp only [p₀, expAff, ofReal_zero, mul_zero, add_zero]; convert h1 using 2; push_cast; ring
  have he2 : expAff (2 * I) (-5 * I) p₀ = -1 := by
    simp only [p₀, expAff, ofReal_zero, mul_zero, add_zero]
    convert exp_pi_mul_I using 2; push_cast; ring
  have heb1 : expAff (-I) (2 * I) p₀ = -I := by
    simp only [p₀, expAff, ofReal_zero, mul_zero, add_zero]
    rw [show -I * ↑(Real.pi / 2) = -(((Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      exp_neg, h1, inv_I]
  have heb2 : expAff (-2 * I) (5 * I) p₀ = -1 := by
    simp only [p₀, expAff, ofReal_zero, mul_zero, add_zero]
    rw [show -2 * I * ↑(Real.pi / 2) = -((Real.pi : ℂ) * I) by push_cast; ring, exp_neg,
      exp_pi_mul_I]; norm_num
  have dq := twoExp_derivs I (-2 * I) (2 * I) (-5 * I) 2
  have dqb := twoExp_derivs (-I) (2 * I) (-2 * I) (5 * I) 2
  rw [twoWaveQ_eq, twoWaveQb_eq, dq.2.2.2, dq.2.1, dq.2.2.1, dq.1,
    dqb.2.2.2, dqb.2.1, dqb.2.2.1, dqb.1]; dsimp only; rw [he1, he2, heb1, heb2]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ring_nf; simp only [I_pow3, I_sq]; ring)

/-- Globally smooth nowhere-vanishing two-wave counterexample witnessing the `1/2` time-derivative
prefactor and the absence of the extra overall `q̄ q` factor in the `k = 2, n = 4`
quasi-conservation law on `IsMaknsSolution`. -/
theorem erratum_nor1_k2_n4_counterexample :
    let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) +
      2 * Complex.exp (I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
    let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) +
      2 * Complex.exp (-I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0)
    ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧ (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧ IsMnlsReduction 1 q qb ∧ IsMaknsSolution (fun _ ↦ 1) q qb ∧
      partialT (fun z ↦ (qb z * q z) ^ 2) p₀ -
          partialX (fun z ↦ I * qb z * q z * (qb z * partialX q z - q z * partialX qb z)) p₀ ≠
        -I * qb p₀ * q p₀ * ((qb p₀ * partialX q p₀) ^ 2 - (q p₀ * partialX qb p₀) ^ 2) := by
  intro q qb p₀; rw [show q = twoWaveQ from rfl, show qb = twoWaveQb from rfl]
  obtain ⟨hnz, hpar, hmnls, hmak⟩ := twoWave_props
  refine ⟨contDiff_twoWaveQ, contDiff_twoWaveQb, hnz, hpar, hmnls, hmak, ?_⟩
  have hrep := makns_nor1_k2_n4 contDiff_twoWaveQ contDiff_twoWaveQb hmak p₀
  rw [partialT_const_mul] at hrep; intro hbad
  have ht_sq : partialT (fun z ↦ (twoWaveQb z * twoWaveQ z) ^ 2) p₀ =
      2 * (twoWaveQb p₀ * twoWaveQ p₀) *
        (partialT twoWaveQb p₀ * twoWaveQ p₀ + twoWaveQb p₀ * partialT twoWaveQ p₀) := by
    rw [partialT_pow ((dt contDiff_twoWaveQb p₀).mul (dt contDiff_twoWaveQ p₀)) 2,
      partialT_mul (dt contDiff_twoWaveQb p₀) (dt contDiff_twoWaveQ p₀)]; norm_num
  have hdiff : (1 / 2 : ℂ) * partialT (fun z ↦ (twoWaveQb z * twoWaveQ z) ^ 2) p₀ +
      (-I * (1 - twoWaveQb p₀ * twoWaveQ p₀) * ((twoWaveQb p₀ * partialX twoWaveQ p₀) ^ 2 -
        (twoWaveQ p₀ * partialX twoWaveQb p₀) ^ 2)) = 0 := by linear_combination hbad - hrep
  obtain ⟨hq0, hqb0, hqx0, hqbx0, _, _, hqt0, hqbt0, _, _⟩ := twoWave_jets_p0
  rw [ht_sq, hq0, hqb0, hqx0, hqbx0, hqt0, hqbt0] at hdiff
  ring_nf at hdiff; simp only [I_pow4, I_sq] at hdiff
  have hre := congrArg re hdiff; simp at hre; norm_num at hre

/-- Globally smooth nowhere-vanishing two-wave counterexample witnessing the `1/2` time-derivative
prefactor and the `+` sign inside `-((q̄ ∂ₓ q)² + (q ∂ₓ q̄)²)` in the spatial flux of the
`k = 2, n = 5` quasi-conservation law on `IsMaknsSolution`. -/
theorem erratum_nor1_k2_n5_counterexample :
    let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) +
      2 * Complex.exp (I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
    let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((p.1 : ℂ) - 2 * (p.2 : ℂ))) +
      2 * Complex.exp (-I * (2 * (p.1 : ℂ) - 5 * (p.2 : ℂ)))
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0)
    ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧ (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧ IsMnlsReduction 1 q qb ∧ IsMaknsSolution (fun _ ↦ 1) q qb ∧
      partialT (fun z ↦ I * qb z * q z * (qb z * partialX q z - q z * partialX qb z)) p₀ -
          partialX (fun z ↦ (1 / 2 : ℂ) *
            (partialX (fun w ↦ q w ^ 2) z * partialX (fun w ↦ qb w ^ 2) z -
              ((qb z * partialX q z) ^ 2 - (q z * partialX qb z) ^ 2) -
              qb z * q z * (qb z * partialX (partialX q) z + q z * partialX (partialX qb) z) -
              (4 / 3 : ℂ) * (qb z * q z) ^ 3)) p₀ ≠
        (qb p₀ ^ 2 * partialX q p₀ * partialX (partialX q) p₀ +
            q p₀ ^ 2 * partialX qb p₀ * partialX (partialX qb) p₀) -
          (qb p₀ * partialX q p₀ ^ 2 * partialX qb p₀ + q p₀ * partialX q p₀ * partialX qb p₀ ^ 2) -
          2 * (qb p₀ * q p₀) ^ 2 * deformationAnomalyX (fun _ ↦ 1) q qb p₀ := by
  intro q qb p₀; rw [show q = twoWaveQ from rfl, show qb = twoWaveQb from rfl]
  obtain ⟨hnz, hpar, hmnls, hmak⟩ := twoWave_props
  refine ⟨contDiff_twoWaveQ, contDiff_twoWaveQb, hnz, hpar, hmnls, hmak, ?_⟩
  have hrep := makns_nor1_k2_n5 contDiff_twoWaveQ contDiff_twoWaveQb (differentiable_const _) hmak
    p₀
  let dens : ℝ × ℝ → ℂ := fun z ↦ I * twoWaveQb z * twoWaveQ z *
    (twoWaveQb z * partialX twoWaveQ z - twoWaveQ z * partialX twoWaveQb z)
  rw [show (fun z ↦ (1 / 2 : ℂ) * I * twoWaveQb z * twoWaveQ z *
      (twoWaveQb z * partialX twoWaveQ z - twoWaveQ z * partialX twoWaveQb z)) =
      fun z ↦ (1 / 2 : ℂ) * dens z by ext z; simp only [dens]; ring, partialT_const_mul] at hrep
  let fluxRep : ℝ × ℝ → ℂ := fun z ↦ (1 / 2 : ℂ) *
    (partialX (fun w ↦ twoWaveQ w ^ 2) z * partialX (fun w ↦ twoWaveQb w ^ 2) z -
      ((twoWaveQb z * partialX twoWaveQ z) ^ 2 + (twoWaveQ z * partialX twoWaveQb z) ^ 2) -
      twoWaveQb z * twoWaveQ z * (twoWaveQb z * partialX (partialX twoWaveQ) z +
        twoWaveQ z * partialX (partialX twoWaveQb) z) -
      (4 / 3 : ℂ) * (twoWaveQb z * twoWaveQ z) ^ 3)
  let fluxDiff : ℝ × ℝ → ℂ := fun z ↦ (twoWaveQ z * partialX twoWaveQb z) ^ 2
  have hqx := contDiff_partialX_infty contDiff_twoWaveQ
  have hqbx := contDiff_partialX_infty contDiff_twoWaveQb
  have hcd_fluxRep : ContDiff ℝ (⊤ : ℕ∞) fluxRep :=
    cd_cmul (1 / 2) (((((contDiff_partialX_infty (contDiff_twoWaveQ.pow 2)).mul
      (contDiff_partialX_infty (contDiff_twoWaveQb.pow 2))).sub
      (((contDiff_twoWaveQb.mul hqx).pow 2).add ((contDiff_twoWaveQ.mul hqbx).pow 2))).sub
      ((contDiff_twoWaveQb.mul contDiff_twoWaveQ).mul
        ((contDiff_twoWaveQb.mul (contDiff_partialX_infty hqx)).add
          (contDiff_twoWaveQ.mul (contDiff_partialX_infty hqbx))))).sub
      (cd_cmul (4 / 3) ((contDiff_twoWaveQb.mul contDiff_twoWaveQ).pow 3)))
  rw [show (fun z ↦ (1 / 2 : ℂ) *
      (partialX (fun w ↦ twoWaveQ w ^ 2) z * partialX (fun w ↦ twoWaveQb w ^ 2) z -
        ((twoWaveQb z * partialX twoWaveQ z) ^ 2 - (twoWaveQ z * partialX twoWaveQb z) ^ 2) -
        twoWaveQb z * twoWaveQ z * (twoWaveQb z * partialX (partialX twoWaveQ) z +
          twoWaveQ z * partialX (partialX twoWaveQb) z) -
        (4 / 3 : ℂ) * (twoWaveQb z * twoWaveQ z) ^ 3)) =
      fun z ↦ fluxRep z + fluxDiff z by ext z; simp only [fluxRep, fluxDiff]; ring,
    partialX_add (dx hcd_fluxRep p₀) (dx ((contDiff_twoWaveQ.mul hqbx).pow 2) p₀)]
  intro hbad; have hdiff : (1 / 2 : ℂ) * partialT dens p₀ - partialX fluxDiff p₀ = 0 := by
    linear_combination hbad - hrep
  have ht_dens : partialT dens p₀ =
      (I * (partialT twoWaveQb p₀ * twoWaveQ p₀ + twoWaveQb p₀ * partialT twoWaveQ p₀)) *
        (twoWaveQb p₀ * partialX twoWaveQ p₀ - twoWaveQ p₀ * partialX twoWaveQb p₀) +
      (I * twoWaveQb p₀ * twoWaveQ p₀) *
        ((partialT twoWaveQb p₀ * partialX twoWaveQ p₀ +
            twoWaveQb p₀ * partialT (partialX twoWaveQ) p₀) -
          (partialT twoWaveQ p₀ * partialX twoWaveQb p₀ +
            twoWaveQ p₀ * partialT (partialX twoWaveQb) p₀)) := by
    have hd1 := ((dt contDiff_twoWaveQb p₀).const_mul I).mul (dt contDiff_twoWaveQ p₀)
    have hd2a := (dt contDiff_twoWaveQb p₀).mul (dt hqx p₀)
    have hd2b := (dt contDiff_twoWaveQ p₀).mul (dt hqbx p₀)
    simp only [dens]; rw [partialT_mul hd1 (hd2a.sub hd2b),
      partialT_mul ((dt contDiff_twoWaveQb p₀).const_mul I) (dt contDiff_twoWaveQ p₀),
      partialT_const_mul, partialT_sub hd2a hd2b,
      partialT_mul (dt contDiff_twoWaveQb p₀) (dt hqx p₀),
      partialT_mul (dt contDiff_twoWaveQ p₀) (dt hqbx p₀)]; ring
  have hx_fdiff : partialX fluxDiff p₀ = 2 * (twoWaveQ p₀ * partialX twoWaveQb p₀) *
      (partialX twoWaveQ p₀ * partialX twoWaveQb p₀ +
        twoWaveQ p₀ * partialX (partialX twoWaveQb) p₀) := by
    simp only [fluxDiff]; rw [partialX_sq_at ((dx contDiff_twoWaveQ p₀).mul (dx hqbx p₀)),
      partialX_mul (dx contDiff_twoWaveQ p₀) (dx hqbx p₀)]
  obtain ⟨hq0, hqb0, hqx0, hqbx0, _, hqbxx0, hqt0, hqbt0, hqtx0, hqbtx0⟩ := twoWave_jets_p0
  rw [ht_dens, hx_fdiff] at hdiff; dsimp only [p₀] at hdiff
  rw [hq0, hqb0, hqx0, hqbx0, hqbxx0, hqt0, hqbt0, hqtx0, hqbtx0] at hdiff
  ring_nf at hdiff; simp only [I_pow4, I_pow3, I_sq] at hdiff
  have hre := congrArg re hdiff; simp at hre; norm_num at hre

private noncomputable def pwQ (p : ℝ × ℝ) : ℂ := exp (I * ((p.1 : ℂ) - (p.2 : ℂ)))
private noncomputable def pwQb (p : ℝ × ℝ) : ℂ := exp (-I * ((p.1 : ℂ) - (p.2 : ℂ)))
private lemma pwQ_eq : pwQ = expAff I (-I) := by ext p; simp only [pwQ, expAff]; congr 1; ring
private lemma pwQb_eq : pwQb = expAff (-I) I := by ext p; simp only [pwQb, expAff]; congr 1; ring
private lemma contDiff_pwQ : ContDiff ℝ (⊤ : ℕ∞) pwQ := pwQ_eq ▸ contDiff_expAff I (-I)
private lemma contDiff_pwQb : ContDiff ℝ (⊤ : ℕ∞) pwQb := pwQb_eq ▸ contDiff_expAff (-I) I

private lemma pw_derivs :
    partialX pwQ = (fun p ↦ I * pwQ p) ∧ partialX (partialX pwQ) = (fun p ↦ -pwQ p) ∧
      partialT pwQ = (fun p ↦ -I * pwQ p) ∧ partialX pwQb = (fun p ↦ -I * pwQb p) ∧
      partialX (partialX pwQb) = (fun p ↦ -pwQb p) ∧
      partialX (partialX (partialX pwQb)) = (fun p ↦ I * pwQb p) ∧
      partialT pwQb = (fun p ↦ I * pwQb p) ∧
      partialX (fun z ↦ pwQb z ^ 2) = (fun p ↦ -2 * I * pwQb p ^ 2) := by
  have hqx : partialX pwQ = fun p ↦ I * pwQ p := by rw [pwQ_eq, partialX_expAff]
  have hqxx : partialX (partialX pwQ) = fun p ↦ -pwQ p := by
    ext p; rw [hqx, partialX_const_mul, congrFun hqx p]; ring_nf; simp only [I_sq]; ring
  have hqbx : partialX pwQb = fun p ↦ -I * pwQb p := by rw [pwQb_eq, partialX_expAff]
  have hqbxx : partialX (partialX pwQb) = fun p ↦ -pwQb p := by
    ext p; rw [hqbx, partialX_const_mul, congrFun hqbx p]; ring_nf; simp only [I_sq]; ring
  exact ⟨hqx, hqxx, by rw [pwQ_eq, partialT_expAff], hqbx, hqbxx,
    by ext p; rw [hqbxx, partialX_neg, congrFun hqbx p]; ring, by rw [pwQb_eq, partialT_expAff],
    by ext p; rw [partialX_sq_at (dx contDiff_pwQb p), congrFun hqbx p]; ring⟩

private lemma pw_props :
    (∀ p : ℝ × ℝ, pwQ p ≠ 0 ∧ pwQb p ≠ 0) ∧
      (∀ p : ℝ × ℝ, partialX pwQ p ≠ 0 ∧ partialX pwQb p ≠ 0) ∧
      IsParityConjugatePair 0 0 pwQ pwQb ∧ IsMnlsReduction 1 pwQ pwQb ∧
      IsMaknsSolution (fun _ ↦ 0) pwQ pwQb ∧
      (∀ p : ℝ × ℝ, 2 * (1 : ℂ) * pwQb p + I * partialX pwQb p = 3 * pwQb p ∧
        2 * I * (1 : ℂ) ^ 2 * pwQb p - (1 : ℂ) * partialX pwQb p = 3 * I * pwQb p) := by
  obtain ⟨hqx, hqxx, hqt, hqbx, hqbxx, _, hqbt, _⟩ := pw_derivs
  refine ⟨fun _ ↦ ⟨exp_ne_zero _, exp_ne_zero _⟩, fun p ↦ ?_, ?_, ?_, ?_,
    fun p ↦ by rw [congrFun hqbx p]; exact ⟨by ring_nf; simp only [I_sq]; ring, by ring⟩⟩
  · rw [congrFun hqx p, congrFun hqbx p]; exact ⟨mul_ne_zero I_ne_zero (exp_ne_zero _),
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (exp_ne_zero _)⟩
  · rw [isParityConjugatePair_iff]; intro p; simp only [pwQ, pwQb, shiftedParity_apply]
    congr 1; push_cast; ring
  · rw [isMnlsReduction_iff]; intro p; simp only [pwQ, pwQb, one_mul]
    rw [show I * ((p.1 : ℂ) - (p.2 : ℂ)) = I * (((p.1 - p.2 : ℝ) : ℂ)) by push_cast; ring,
      star_exp_im]; congr 1; push_cast; ring
  · rw [isMaknsSolution_iff]; intro p
    rw [congrFun hqt p, congrFun hqxx p, congrFun hqbt p, congrFun hqbxx p]
    exact ⟨by ring_nf; simp only [I_sq]; ring, by ring_nf; simp only [I_sq]; ring⟩

private lemma contDiff_linB_zero {q qb a0 a1 : ℝ × ℝ → ℂ}
    (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1) :
    ContDiff ℝ (⊤ : ℕ∞) (linB0 (fun _ ↦ 0) q qb a0) ∧
      ContDiff ℝ (⊤ : ℕ∞) (linB1 (fun _ ↦ 0) q qb a0 a1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (linB2 (fun _ ↦ 0) q qb a1) := by
  have hqbx := contDiff_partialX_infty hqb; have hqbxx := contDiff_partialX_infty hqbx
  have hqbxxx := contDiff_partialX_infty hqbxx; have hqb2x := contDiff_partialX_infty (hqb.pow 2)
  have ha0t := contDiff_partialT_infty ha0; have ha1t := contDiff_partialT_infty ha1
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (partialX (fun _ : ℝ × ℝ ↦ (0 : ℂ))) := by
    rw [funext (partialX_const 0)]; exact contDiff_const
  refine ⟨?_, ?_, ?_⟩
  · rw [linB0_def]; exact (((cd_cmul _ hqb2x).mul ((cd_cmul 2 ha0t).add (hc0.mul hqbx))).add
      ((cd_cmul I (hqbx.pow 2)).mul ((cd_cmul 0 hqbx).sub hqbxxx))).add
      ((cd_cmul 2 ha0).mul ((((hqb.pow 2).mul hc0).add (hqbx.mul hqbxx)).sub (hqb.mul hqbxxx)))
  · rw [linB1_def]; exact (((cd_cmul 2 (hqb.pow 2)).mul ((cd_cmul 2 ha0t).add
      (hc0.mul (ha1.add (cd_cmul 2 hqbx))))).add (((cd_cmul 2 ha1).mul hqbx).mul hqbxx)).add
      (hqb.mul ((((cd_cmul _ ha1t).mul hqbx).add (cd_cmul _ (hqbx.pow 2))).sub
        ((cd_cmul 2 (ha1.add (cd_cmul 2 hqbx))).mul hqbxxx)))
  · rw [linB2_def]; exact (cd_cmul 4 (hqb.pow 2)).mul (ha1t.sub
      (cd_cmul I (((hqb.mul hc0).add (cd_cmul 0 hqbx)).sub hqbxxx)))

private lemma hasDerivAt_integral_slice {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (p : ℝ × ℝ) : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) * ∫ y in (0 : ℝ)..u, F (y, p.2)) (F p) p.1 := by
  have hc : Continuous (fun y : ℝ ↦ F (y, p.2)) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  simpa only [one_mul] using (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 p.1) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).const_mul (1 : ℂ)

/-- Smooth plane-wave counterexamples for Section 3 linear-system formulas: (a) adding the
pre-integral rational term to `linAt` breaks zero curvature; (b) doubling `linB2` (prefactor `8`
vs `4`) breaks zero curvature; (c) sign `+i ∂ₜ q` vs `-i ∂ₜ q` makes
`∂ₓ(V'(q̄ q) q + i ∂ₜ q - ∂ₓ² q)` non-zero on `IsMaknsSolution`. -/
theorem erratum_linAt_and_b2_and_pol_counterexample :
    let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((p.1 : ℂ) - (p.2 : ℂ)))
    let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((p.1 : ℂ) - (p.2 : ℂ)))
    let a0_a : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ))
    let a1_a : ℝ × ℝ → ℂ := fun _ ↦ 1
    let linAt_paper : ℝ × ℝ → ℂ := fun p ↦
      (linB0 (fun _ ↦ 0) q qb a0_a p + (1 : ℂ) * linB1 (fun _ ↦ 0) q qb a0_a a1_a p) /
        (2 * I * (1 : ℂ) ^ 2 * qb p - (1 : ℂ) * partialX qb p) +
        linAt (fun _ ↦ 0) q qb a0_a a1_a 1 p
    let a0_b : ℝ × ℝ → ℂ := fun _ ↦ 1; let a1_b : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (2 * (p.2 : ℂ))
    let linAt_b2_eight : ℝ × ℝ → ℂ := fun p ↦ (1 : ℂ) * ∫ y in (0 : ℝ)..p.1,
      (linB0 (fun _ ↦ 0) q qb a0_b (y, p.2) + linB1 (fun _ ↦ 0) q qb a0_b a1_b (y, p.2) * (1 : ℂ) +
        2 * linB2 (fun _ ↦ 0) q qb a1_b (y, p.2) * (1 : ℂ) ^ 2) /
      (2 * (1 : ℂ) * qb (y, p.2) + I * partialX qb (y, p.2)) ^ 2
    ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧ (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0) ∧
      (∀ p : ℝ × ℝ, partialX q p ≠ 0 ∧ partialX qb p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧ IsMnlsReduction 1 q qb ∧ IsMaknsSolution (fun _ ↦ 0) q qb ∧
      (∀ p : ℝ × ℝ, 2 * (1 : ℂ) * qb p + I * partialX qb p ≠ 0 ∧
        2 * I * (1 : ℂ) ^ 2 * qb p - (1 : ℂ) * partialX qb p ≠ 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) a0_a ∧ ContDiff ℝ (⊤ : ℕ∞) a1_a ∧
      (∀ p : ℝ × ℝ, a0_a p ≠ 0 ∧ a1_a p ≠ 0) ∧
      partialT (linAx qb a0_a a1_a 1) (0, 0) - partialX linAt_paper (0, 0) ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) a0_b ∧ ContDiff ℝ (⊤ : ℕ∞) a1_b ∧
      (∀ p : ℝ × ℝ, a0_b p ≠ 0 ∧ a1_b p ≠ 0) ∧
      partialT (linAx qb a0_b a1_b 1) (0, 0) - partialX linAt_b2_eight (0, 0) ≠ 0 ∧
      partialX (fun z ↦ (0 : ℂ) * q z + I * partialT q z - partialX (partialX q) z) (0, 0) ≠ 0 := by
  intro q qb a0_a a1_a linAt_paper a0_b a1_b linAt_b2_eight
  rw [show q = pwQ from rfl, show qb = pwQb from rfl]
  obtain ⟨hnz, hdx_nz, hpar, hmnls, hmakns, hden_eq⟩ := pw_props
  obtain ⟨hqx, hqxx, hqt, hqbx, hqbxx, hqbxxx, _, hqb2x⟩ := pw_derivs
  have hden : ∀ p : ℝ × ℝ, 2 * (1 : ℂ) * pwQb p + I * partialX pwQb p ≠ 0 ∧
      2 * I * (1 : ℂ) ^ 2 * pwQb p - (1 : ℂ) * partialX pwQb p ≠ 0 := fun p ↦ by
    rw [(hden_eq p).1, (hden_eq p).2]; exact ⟨mul_ne_zero (by norm_num) (hnz p).2,
      mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (hnz p).2⟩
  have ha0_a_eq : a0_a = expAff 1 1 := by ext p; simp [a0_a, expAff]
  have hcd_a0a : ContDiff ℝ (⊤ : ℕ∞) a0_a := ha0_a_eq ▸ contDiff_expAff 1 1
  have ha1_b_eq : a1_b = expAff 0 2 := by ext p; simp [a1_b, expAff]
  have hcd_a1b : ContDiff ℝ (⊤ : ℕ∞) a1_b := ha1_b_eq ▸ contDiff_expAff 0 2
  have hden_sq_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ ↦ (2 * (1 : ℂ) * pwQb z + I * partialX pwQb z) ^ 2) :=
    ((cd_cmul (2 * 1) contDiff_pwQb).add (cd_cmul I (contDiff_partialX_infty contDiff_pwQb))).pow 2
  refine ⟨contDiff_pwQ, contDiff_pwQb, hnz, hdx_nz, hpar, hmnls, hmakns, hden,
    hcd_a0a, contDiff_const, fun _ ↦ ⟨exp_ne_zero _, one_ne_zero⟩, ?_,
    contDiff_const, hcd_a1b, fun _ ↦ ⟨one_ne_zero, exp_ne_zero _⟩, ?_, ?_⟩
  · let rat : ℝ × ℝ → ℂ := fun p ↦
      (linB0 (fun _ ↦ 0) pwQ pwQb a0_a p + (1 : ℂ) * linB1 (fun _ ↦ 0) pwQ pwQb a0_a a1_a p) /
        (2 * I * (1 : ℂ) ^ 2 * pwQb p - (1 : ℂ) * partialX pwQb p)
    have hrat_simp : rat = fun p ↦ -2 * I * a0_a p * pwQb p + (5 / 3 : ℂ) * I * pwQb p ^ 2 := by
      ext p; simp only [rat, linB0_apply, linB1_apply, partialX_const]
      rw [(hden_eq p).2, congrFun hqb2x p, congrFun hqbx p, congrFun hqbxx p, congrFun hqbxxx p,
        show partialT a0_a p = a0_a p by rw [ha0_a_eq, partialT_expAff]; dsimp only; rw [one_mul],
        partialT_const 1 p]; have hqb0 : pwQb p ≠ 0 := (hnz p).2
      dsimp only [a1_a]; field_simp [hqb0, I_ne_zero]; ring_nf; simp only [I_pow4, I_sq]; ring
    have hcd_rat : ContDiff ℝ (⊤ : ℕ∞) rat := hrat_simp ▸
      ((cd_cmul _ hcd_a0a).mul contDiff_pwQb).add (cd_cmul _ (contDiff_pwQb.pow 2))
    obtain ⟨hb0_cd, hb1_cd, hb2_cd⟩ :=
      contDiff_linB_zero (q := pwQ) contDiff_pwQb hcd_a0a contDiff_const
    have hcd_int_a : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦
        (linB0 (fun _ ↦ 0) pwQ pwQb a0_a z + linB1 (fun _ ↦ 0) pwQ pwQb a0_a a1_a z * (1 : ℂ) +
          linB2 (fun _ ↦ 0) pwQ pwQb a1_a z * (1 : ℂ) ^ 2) /
        (2 * (1 : ℂ) * pwQb z + I * partialX pwQb z) ^ 2) :=
      cdiff_div ((hb0_cd.add (hb1_cd.mul (contDiff_const (c := (1 : ℂ))))).add
        (hb2_cd.mul (contDiff_const (c := (1 : ℂ) ^ 2)))) hden_sq_cd
        (fun z ↦ pow_ne_zero 2 (hden z).1)
    have hzc := linAt_zeroCurvature_of_makns contDiff_pwQb hcd_a0a (contDiff_const (c := (1 : ℂ)))
      (contDiff_const (c := (0 : ℂ))) hmakns (0, 0) (fun y _ ↦ (hden (y, 0)).1)
    change partialT (linAx pwQb a0_a a1_a 1) (0, 0) -
      partialX (fun p ↦ rat p + linAt (fun _ ↦ 0) pwQ pwQb a0_a a1_a 1 p) (0, 0) ≠ 0
    rw [partialX_add (dx hcd_rat (0, 0)) (by
      rw [linAt_def]; exact (hasDerivAt_integral_slice hcd_int_a (0, 0)).differentiableAt)]
    have hrat_x : partialX rat (0, 0) = 4 / 3 - 2 * I := by
      have d1 := ((dx hcd_a0a (0, 0)).const_mul (-2 * I)).mul (dx contDiff_pwQb (0, 0))
      have d2 := ((dx contDiff_pwQb (0, 0)).pow 2).const_mul ((5 / 3 : ℂ) * I)
      rw [hrat_simp, partialX_add d1 d2,
        partialX_mul ((dx hcd_a0a (0, 0)).const_mul (-2 * I)) (dx contDiff_pwQb (0, 0)),
        partialX_const_mul, partialX_const_mul, congrFun hqb2x (0, 0), congrFun hqbx (0, 0),
        show partialX a0_a (0, 0) = 1 by rw [ha0_a_eq, partialX_expAff]; simp [expAff],
        show a0_a (0, 0) = 1 by simp [a0_a], show pwQb (0, 0) = 1 by simp [pwQb]]
      ring_nf; simp only [I_sq]; ring
    intro hbad; have h0 : -(4 / 3 - 2 * I : ℂ) = 0 := by linear_combination hbad - hzc + hrat_x
    have hre := congrArg re h0; norm_num at hre
  · obtain ⟨hb0_cd, hb1_cd, hb2_cd⟩ :=
      contDiff_linB_zero (q := pwQ) contDiff_pwQb contDiff_const hcd_a1b
    have hcd_int_b : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦
        (linB0 (fun _ ↦ 0) pwQ pwQb a0_b z + linB1 (fun _ ↦ 0) pwQ pwQb a0_b a1_b z * (1 : ℂ) +
          2 * linB2 (fun _ ↦ 0) pwQ pwQb a1_b z * (1 : ℂ) ^ 2) /
        (2 * (1 : ℂ) * pwQb z + I * partialX pwQb z) ^ 2) :=
      cdiff_div ((hb0_cd.add (hb1_cd.mul (contDiff_const (c := (1 : ℂ))))).add
        ((cd_cmul 2 hb2_cd).mul (contDiff_const (c := (1 : ℂ) ^ 2)))) hden_sq_cd
        (fun z ↦ pow_ne_zero 2 (hden z).1)
    have hftc8 : partialX linAt_b2_eight (0, 0) =
        (linB0 (fun _ ↦ 0) pwQ pwQb a0_b (0, 0) + linB1 (fun _ ↦ 0) pwQ pwQb a0_b a1_b (0, 0) * 1 +
          2 * linB2 (fun _ ↦ 0) pwQ pwQb a1_b (0, 0) * 1 ^ 2) /
        (2 * (1 : ℂ) * pwQb (0, 0) + I * partialX pwQb (0, 0)) ^ 2 := by
      change partialX (fun p : ℝ × ℝ ↦ (1 : ℂ) * ∫ y in (0 : ℝ)..p.1, _) (0, 0) = _
      rw [partialX_apply]; exact (hasDerivAt_integral_slice hcd_int_b (0, 0)).deriv
    have hzc := linAt_zeroCurvature_of_makns contDiff_pwQb (contDiff_const (c := (1 : ℂ))) hcd_a1b
      (contDiff_const (c := (0 : ℂ))) hmakns (0, 0) (fun y _ ↦ (hden (y, 0)).1)
    have hftc4 := partialX_linAt_eq (V' := fun _ ↦ 0) (q := pwQ) (ζ := 1) contDiff_pwQb
      (contDiff_const (c := (1 : ℂ))) hcd_a1b (contDiff_const (c := (0 : ℂ))) (0, 0)
      (fun y _ ↦ (hden (y, 0)).1)
    have hqb_0 : pwQb (0, 0) = 1 := by simp [pwQb]
    have hb2_0 : linB2 (fun _ ↦ 0) pwQ pwQb a1_b (0, 0) = 4 := by
      rw [linB2_apply, partialX_const, congrFun hqbxxx (0, 0),
        show partialT a1_b (0, 0) = 2 by rw [ha1_b_eq, partialT_expAff]; simp [expAff], hqb_0]
      ring_nf; simp only [I_sq]; ring
    intro hbad; rw [hftc4] at hzc; rw [hftc8] at hbad
    have hsub : -linB2 (fun _ ↦ 0) pwQ pwQb a1_b (0, 0) /
        (2 * (1 : ℂ) * pwQb (0, 0) + I * partialX pwQb (0, 0)) ^ 2 = 0 := by
      linear_combination hbad - hzc
    rw [hb2_0, (hden_eq (0, 0)).1, hqb_0] at hsub; norm_num at hsub
  · rw [show (fun z ↦ (0 : ℂ) * pwQ z + I * partialT pwQ z - partialX (partialX pwQ) z) =
      fun z ↦ 2 * pwQ z by ext z; rw [congrFun hqt z, congrFun hqxx z]; ring_nf; simp [I_sq]; ring,
      partialX_const_mul, congrFun hqx (0, 0), show pwQ (0, 0) = 1 by simp [pwQ], mul_one]
    exact mul_ne_zero two_ne_zero I_ne_zero

/-- Spatially constant oscillatory counterexample `q(x, t) = exp(-2 i t)`,
`q̄(x, t) = exp(2 i t)`, `V' = 0`, `a₀ = a₁ = 1` witnessing that recovering `IsMaknsSolution` from
zero curvature of `(linAx, linAt)` or `(linTildeAx, linTildeAt)` fails when `∂ₓ q̄ = ∂ₓ q = 0`. -/
theorem erratum_dakns21_spatial_const_counterexample :
    let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-2 * I * (p.2 : ℂ))
    let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (2 * I * (p.2 : ℂ))
    let a0 : ℝ × ℝ → ℂ := fun _ ↦ 1; let a1 : ℝ × ℝ → ℂ := fun _ ↦ 1
    ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧
      ContDiff ℝ (⊤ : ℕ∞) a0 ∧ ContDiff ℝ (⊤ : ℕ∞) a1 ∧
      (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0 ∧ a0 p ≠ 0 ∧ a1 p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧ IsMnlsReduction 1 q qb ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ∀ p : ℝ × ℝ,
        2 * ζ * qb p + I * partialX qb p ≠ 0 ∧ 2 * ζ * q p - I * partialX q p ≠ 0) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ∀ p : ℝ × ℝ, linAt (fun _ ↦ 0) q qb a0 a1 ζ p = 0 ∧
        (linB0 (fun _ ↦ 0) q qb a0 p + ζ * linB1 (fun _ ↦ 0) q qb a0 a1 p) /
          (2 * I * ζ ^ 2 * qb p - ζ * partialX qb p) = 0 ∧
        linTildeAt (fun _ ↦ 0) q qb a0 a1 ζ p = 0) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ∀ p : ℝ × ℝ,
        partialT (linAx qb a0 a1 ζ) p - partialX (linAt (fun _ ↦ 0) q qb a0 a1 ζ) p = 0 ∧
          partialT (linTildeAx q a0 a1 ζ) p -
            partialX (linTildeAt (fun _ ↦ 0) q qb a0 a1 ζ) p = 0) ∧
      a0 (0, 0) * (-I * partialT qb (0, 0) + partialX (partialX qb) (0, 0) -
          (0 : ℂ) * qb (0, 0)) ≠ 0 ∧
      a0 (0, 0) * (I * partialT q (0, 0) + partialX (partialX q) (0, 0) -
          (0 : ℂ) * q (0, 0)) ≠ 0 := by
  intro q qb a0 a1
  have hq_eq : q = expAff 0 (-2 * I) := by ext p; simp [q, expAff]
  have hqb_eq : qb = expAff 0 (2 * I) := by ext p; simp [qb, expAff]
  have hqx : partialX q = fun _ ↦ 0 := by ext p; simp [partialX_apply, q]
  have hqbx : partialX qb = fun _ ↦ 0 := by ext p; simp [partialX_apply, qb]
  have hq2x : partialX (fun z ↦ q z ^ 2) = fun _ ↦ 0 := by ext p; simp [partialX_apply, q]
  have hqb2x : partialX (fun z ↦ qb z ^ 2) = fun _ ↦ 0 := by ext p; simp [partialX_apply, qb]
  have h0x : partialX (fun _ : ℝ × ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext (partialX_const 0)
  have ha0t : partialT a0 = fun _ ↦ 0 := funext (partialT_const 1)
  have hb0 : linB0 (fun _ ↦ 0) q qb a0 = fun _ ↦ 0 := by
    ext p; rw [linB0_apply, hqbx, h0x, h0x, hqb2x, ha0t]; ring
  have hb1 : linB1 (fun _ ↦ 0) q qb a0 a1 = fun _ ↦ 0 := by
    ext p; rw [linB1_apply, hqbx, h0x, h0x, ha0t]; ring
  have hb2 : linB2 (fun _ ↦ 0) q qb a1 = fun _ ↦ 0 := by
    ext p; rw [linB2_apply, hqbx, h0x, h0x, ha0t]; ring
  have htb0 : linTildeB0 (fun _ ↦ 0) q qb a0 = fun _ ↦ 0 := by
    ext p; rw [linTildeB0_apply, hqx, h0x, h0x, hq2x, ha0t]; ring
  have htb1 : linTildeB1 (fun _ ↦ 0) q qb a0 a1 = fun _ ↦ 0 := by
    ext p; rw [linTildeB1_apply, hqx, h0x, h0x, ha0t]; ring
  have htb2 : linTildeB2 (fun _ ↦ 0) q qb a1 = fun _ ↦ 0 := by
    ext p; rw [linTildeB2_apply, hqx, h0x, h0x, ha0t]; ring
  have hAt0 : ∀ ζ : ℂ, linAt (fun _ ↦ 0) q qb a0 a1 ζ = fun _ ↦ 0 := fun ζ ↦ by
    ext p; simp only [linAt_apply, hb0, hb1, hb2, zero_mul, add_zero, zero_div,
      intervalIntegral.integral_zero, mul_zero]
  have htAt0 : ∀ ζ : ℂ, linTildeAt (fun _ ↦ 0) q qb a0 a1 ζ = fun _ ↦ 0 := fun ζ ↦ by
    ext p; simp only [linTildeAt_apply, htb0, htb1, htb2, zero_mul, add_zero, zero_div,
      intervalIntegral.integral_zero, mul_zero]
  refine ⟨hq_eq ▸ contDiff_expAff _ _, hqb_eq ▸ contDiff_expAff _ _, contDiff_const, contDiff_const,
    fun _ ↦ ⟨exp_ne_zero _, exp_ne_zero _, one_ne_zero, one_ne_zero⟩, ?_, ?_,
    fun ζ hζ p ↦ by rw [congrFun hqbx p, congrFun hqx p]; simp only [mul_zero, add_zero, sub_zero]
                    exact ⟨mul_ne_zero (mul_ne_zero two_ne_zero hζ) (exp_ne_zero _),
                      mul_ne_zero (mul_ne_zero two_ne_zero hζ) (exp_ne_zero _)⟩,
    fun ζ _ p ↦ by rw [congrFun (hAt0 ζ) p, congrFun (htAt0 ζ) p, congrFun hb0 p, congrFun hb1 p]
                   simp,
    fun ζ hζ p ↦ ?_, ?_, ?_⟩
  · rw [isParityConjugatePair_iff]; intro p; simp [q, qb, shiftedParity_apply]
  · rw [isMnlsReduction_iff]; intro p; simp only [q, qb, one_mul]
    rw [show -2 * I * (p.2 : ℂ) = I * (((-2 * p.2 : ℝ) : ℂ)) by push_cast; ring, star_exp_im]
    congr 1; push_cast; ring
  · have hAx_c : linAx qb a0 a1 ζ = fun _ ↦ 1 + ζ := by
      ext z; rw [linAx_apply, congrFun hqbx z]; dsimp only [a0, a1]
      have hqb0 : qb z ≠ 0 := exp_ne_zero _; simp; field_simp [hζ, hqb0]
    have htAx_c : linTildeAx q a0 a1 ζ = fun _ ↦ 1 + ζ := by
      ext z; rw [linTildeAx_apply, congrFun hqx z]; dsimp only [a0, a1]
      have hq0 : q z ≠ 0 := exp_ne_zero _; simp; field_simp [hζ, hq0]
    rw [hAx_c, htAx_c, hAt0 ζ, htAt0 ζ, partialT_const, partialX_const, sub_self]; exact ⟨rfl, rfl⟩
  · rw [show partialT qb (0, 0) = 2 * I by rw [hqb_eq, partialT_expAff]; simp [expAff], hqbx, h0x]
    intro h0; have hre := congrArg re h0; simp [a0] at hre
  · rw [show partialT q (0, 0) = -2 * I by rw [hq_eq, partialT_expAff]; simp [expAff], hqx, h0x]
    intro h0; have hre := congrArg re h0; simp [a0] at hre

/-- Smooth counterexamples for the gauge-transformation Riccati equation and the Brézin non-local
current conservation law: (a) on `q = exp(2 i t)`, `q̄ = exp(-2 i t)` with `𝒜ₓ = i` (`ζ = 0`) and
`Λ(x, t) = x` (`Ω = 1`), the un-repaired `Ω` Riccati equation fails at `(0, 0)`; (b) on
`q = exp(i(x - t))`, `q̄ = exp(-i(x - t))` with `a₀ = a₁ = 3 exp x` (`ζ = 1`), `χ₁` satisfies
`∂ₜ(∂ₓ χ₁) - ∂ₓ(∂ₜ χ₁) = 0` while refuting `∂ₜ(∂ₜ χ₁) - ∂ₓ(∂ₓ χ₁) = 0`. -/
theorem erratum_gauge_omega_and_nlcl_counterexample :
    let q_g : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (2 * I * (p.2 : ℂ))
    let qb_g : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-2 * I * (p.2 : ℂ))
    let calAx : ℝ × ℝ → ℂ := fun _ ↦ I; let calAt : ℝ × ℝ → ℂ := fun _ ↦ I
    let φ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * (p.1 : ℂ) + I * (p.2 : ℂ))
    let Λ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ); let Ω : ℝ × ℝ → ℂ := partialX Λ
    let Ax : ℝ × ℝ → ℂ := fun p ↦ calAx p + Ω p
    let At : ℝ × ℝ → ℂ := fun p ↦ calAt p + partialT Λ p
    let Φ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Λ p) * φ p
    let q_b : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((p.1 : ℂ) - (p.2 : ℂ)))
    let qb_b : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((p.1 : ℂ) - (p.2 : ℂ)))
    let a0_b : ℝ × ℝ → ℂ := fun p ↦ 3 * Complex.exp (p.1 : ℂ)
    let a1_b : ℝ × ℝ → ℂ := fun p ↦ 3 * Complex.exp (p.1 : ℂ)
    let χ₁ : ℝ × ℝ → ℂ := fun p ↦ -Complex.exp (-I * ((p.1 : ℂ) - (p.2 : ℂ))) +
      4 * Complex.exp (p.1 : ℂ) - 4 + Complex.exp (I * (p.2 : ℂ))
    ContDiff ℝ (⊤ : ℕ∞) q_g ∧ ContDiff ℝ (⊤ : ℕ∞) qb_g ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) Λ ∧
      (∀ p : ℝ × ℝ, q_g p ≠ 0 ∧ qb_g p ≠ 0 ∧ φ p ≠ 0 ∧ Φ p ≠ 0) ∧
      IsParityConjugatePair 0 0 q_g qb_g ∧ IsMnlsReduction 1 q_g qb_g ∧
      IsMaknsSolution (deriv aknsPotential) q_g qb_g ∧
      IsLinearConnection φ calAx calAt ∧ IsLinearConnection Φ Ax At ∧
      (∀ p : ℝ × ℝ, partialX calAx p = -2 * I * (0 : ℂ) * calAx p - calAx p ^ 2 - qb_g p * q_g p +
        (partialX qb_g p / qb_g p) * calAx p) ∧
      partialX Ω (0, 0) ≠ 2 * Ω (0, 0) ^ 2 -
        (2 * I * (0 : ℂ) + 2 * Ax (0, 0) - partialX qb_g (0, 0) / qb_g (0, 0)) * Ω (0, 0) +
        I * (0 : ℂ) * Ax (0, 0) + (1 / 2 : ℂ) * Ax (0, 0) ^ 2 +
        (1 / 2 : ℂ) * qb_g (0, 0) * q_g (0, 0) + (1 / 2 : ℂ) * partialX Ax (0, 0) -
        (1 / 2 : ℂ) * Ax (0, 0) * (partialX qb_g (0, 0) / qb_g (0, 0)) ∧
      ContDiff ℝ (⊤ : ℕ∞) q_b ∧ ContDiff ℝ (⊤ : ℕ∞) qb_b ∧
      ContDiff ℝ (⊤ : ℕ∞) a0_b ∧ ContDiff ℝ (⊤ : ℕ∞) a1_b ∧ ContDiff ℝ (⊤ : ℕ∞) χ₁ ∧
      (∀ p : ℝ × ℝ, q_b p ≠ 0 ∧ qb_b p ≠ 0 ∧ a0_b p ≠ 0 ∧ a1_b p ≠ 0 ∧
        2 * (1 : ℂ) * qb_b p + I * partialX qb_b p ≠ 0) ∧
      IsParityConjugatePair 0 0 q_b qb_b ∧ IsMnlsReduction 1 q_b qb_b ∧
      IsMaknsSolution (fun _ ↦ 0) q_b qb_b ∧
      (∀ p : ℝ × ℝ, linAx qb_b a0_b a1_b 1 p =
          I * Complex.exp (-I * ((p.1 : ℂ) - (p.2 : ℂ))) + 4 * Complex.exp (p.1 : ℂ) ∧
        linAt (fun _ ↦ 0) q_b qb_b a0_b a1_b 1 p =
          -I * (Complex.exp (-I * ((p.1 : ℂ) - (p.2 : ℂ))) - Complex.exp (I * (p.2 : ℂ)))) ∧
      (∀ p : ℝ × ℝ, partialX χ₁ p = linAx qb_b a0_b a1_b 1 p ∧
        partialT χ₁ p = linAt (fun _ ↦ 0) q_b qb_b a0_b a1_b 1 p) ∧
      partialT (fun z ↦ partialX χ₁ z) (0, 0) - partialX (fun z ↦ partialT χ₁ z) (0, 0) = 0 ∧
      partialT (fun z ↦ partialT χ₁ z) (0, 0) - partialX (fun z ↦ partialX χ₁ z) (0, 0) ≠ 0 := by
  intro q_g qb_g calAx calAt φ Λ Ω Ax At Φ q_b qb_b a0_b a1_b χ₁
  have hqg_eq : q_g = expAff 0 (2 * I) := by ext p; simp [q_g, expAff]
  have hqbg_eq : qb_g = expAff 0 (-2 * I) := by ext p; simp [qb_g, expAff]
  have hφ_eq : φ = expAff I I := by ext p; simp [φ, expAff]
  have hcd_φ : ContDiff ℝ (⊤ : ℕ∞) φ := hφ_eq ▸ contDiff_expAff _ _
  have hcd_Λ : ContDiff ℝ (⊤ : ℕ∞) Λ := ofRealCLM.contDiff.comp contDiff_fst
  have hqgx : partialX q_g = fun _ ↦ 0 := by ext p; simp [partialX_apply, q_g]
  have hqbgx : partialX qb_g = fun _ ↦ 0 := by ext p; simp [partialX_apply, qb_g]
  have hqg_prod : ∀ p : ℝ × ℝ, qb_g p * q_g p = 1 := fun p ↦ by
    simp only [q_g, qb_g, ← exp_add]; convert exp_zero using 2; ring
  have hΩ_eq : Ω = fun _ ↦ 1 := funext fun p ↦
    (partialX_apply Λ p).trans (hasDerivAt_ofReal p.1).deriv
  have hconn_φ : IsLinearConnection φ calAx calAt := by
    rw [isLinearConnection_iff]
    exact fun _ ↦ ⟨by rw [hφ_eq, partialX_expAff], by rw [hφ_eq, partialT_expAff]⟩
  obtain ⟨hnz_pw, _, hpar_pw, hmnls_pw, hmakns_pw, hden_pw⟩ := pw_props
  obtain ⟨_, _, _, hqbx, hqbxx, hqbxxx, hqbt, hqb2x⟩ := pw_derivs
  have hcd_a0b : ContDiff ℝ (⊤ : ℕ∞) a0_b :=
    (show a0_b = fun p ↦ 3 * expAff 1 0 p by ext p; simp [a0_b, expAff]) ▸
      cd_cmul 3 (contDiff_expAff _ _)
  have hχ1_eq : χ₁ = fun p ↦ -pwQb p + 4 * expAff 1 0 p - 4 + expAff 0 I p := by
    ext p; simp [χ₁, pwQb, expAff]
  have hcd_4exp : ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ (4 : ℂ) * expAff 1 0 p) :=
    cd_cmul 4 (contDiff_expAff 1 0)
  have hcd_χ1 : ContDiff ℝ (⊤ : ℕ∞) χ₁ := hχ1_eq ▸
    ((contDiff_pwQb.neg.add hcd_4exp).sub contDiff_const).add (contDiff_expAff 0 I)
  have hχ1_x : partialX χ₁ = fun p ↦ I * pwQb p + 4 * expAff 1 0 p := by
    ext p; have d1 := (dx contDiff_pwQb.neg p).add (dx hcd_4exp p)
    rw [hχ1_eq, partialX_add (d1.sub (differentiableAt_const 4)) (dx (contDiff_expAff 0 I) p),
      partialX_sub d1 (differentiableAt_const 4), partialX_add (dx contDiff_pwQb.neg p)
      (dx hcd_4exp p), partialX_neg, congrFun hqbx p, partialX_const_mul, partialX_expAff,
      partialX_const, partialX_expAff]; ring
  have hχ1_t : partialT χ₁ = fun p ↦ -I * (pwQb p - expAff 0 I p) := by
    ext p; have d1 := (dt contDiff_pwQb.neg p).add (dt hcd_4exp p)
    rw [hχ1_eq, partialT_add (d1.sub (differentiableAt_const 4)) (dt (contDiff_expAff 0 I) p),
      partialT_sub d1 (differentiableAt_const 4), partialT_add (dt contDiff_pwQb.neg p)
      (dt hcd_4exp p), partialT_neg, congrFun hqbt p, partialT_const_mul, partialT_expAff,
      partialT_const, partialT_expAff]; ring
  have hAx_b : linAx qb_b a0_b a1_b 1 = partialX χ₁ := by
    ext p; rw [linAx_apply, show qb_b = pwQb from rfl, (hden_pw p).1, congrFun hqbx p, hχ1_x]
    have hqb0 : pwQb p ≠ 0 := (hnz_pw p).2
    simp only [a1_b, a0_b, expAff, zero_mul, add_zero, one_mul]; field_simp [hqb0]; ring
  have hAt_b : linAt (fun _ ↦ 0) q_b qb_b a0_b a1_b 1 = partialT χ₁ := by
    ext p; have ha0t : partialT a0_b = fun _ ↦ 0 := by ext z; simp [partialT_apply, a0_b]
    have hint_eq : ∀ y : ℝ, (linB0 (fun _ ↦ 0) q_b qb_b a0_b (y, p.2) +
        linB1 (fun _ ↦ 0) q_b qb_b a0_b a1_b (y, p.2) * 1 +
        linB2 (fun _ ↦ 0) q_b qb_b a1_b (y, p.2) * 1 ^ 2) /
      (2 * (1 : ℂ) * qb_b (y, p.2) + I * partialX qb_b (y, p.2)) ^ 2 = -pwQb (y, p.2) := fun y ↦ by
      rw [show qb_b = pwQb from rfl, show q_b = pwQ from rfl, show a1_b = a0_b from rfl,
        (hden_pw (y, p.2)).1, linB0_apply, linB1_apply, linB2_apply, congrFun hqb2x (y, p.2),
        congrFun hqbx (y, p.2), congrFun hqbxx (y, p.2), congrFun hqbxxx (y, p.2),
        congrFun ha0t (y, p.2), partialX_const]
      have hqb0 : pwQb (y, p.2) ≠ 0 := (hnz_pw (y, p.2)).2
      field_simp [hqb0]; ring_nf; simp only [I_pow4, I_sq]; ring
    have hprim : ∀ y ∈ Set.uIcc (0 : ℝ) p.1,
        HasDerivAt (fun u : ℝ ↦ -I * pwQb (u, p.2)) (-pwQb (y, p.2)) y := fun y _ ↦ by
      have h1 := (dx contDiff_pwQb (y, p.2)).hasDerivAt
      rw [← partialX_apply, congrFun hqbx (y, p.2)] at h1
      convert h1.const_mul (-I) using 1; ring_nf; simp only [I_sq]; ring
    rw [linAt_apply, one_mul, hχ1_t, intervalIntegral.integral_congr (fun y _ ↦ hint_eq y),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((contDiff_pwQb.neg.continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable 0 p.1),
      show pwQb (0, p.2) = expAff 0 I p by simp only [pwQb, expAff, ofReal_zero]; ring_nf]; ring
  refine ⟨hqg_eq ▸ contDiff_expAff _ _, hqbg_eq ▸ contDiff_expAff _ _, hcd_φ, hcd_Λ,
    fun _ ↦ ⟨exp_ne_zero _, exp_ne_zero _, exp_ne_zero _, mul_ne_zero (exp_ne_zero _)
      (exp_ne_zero _)⟩, ?_, ?_, ?_, hconn_φ, gauge_transformation_connection hcd_φ hcd_Λ hconn_φ,
    fun p ↦ by simp only [calAx]; rw [partialX_const, hqg_prod p, congrFun hqbgx p]
               ring_nf; simp only [I_sq]; ring,
    ?_, contDiff_pwQ, contDiff_pwQb, hcd_a0b, hcd_a0b, hcd_χ1,
    fun p ↦ ⟨(hnz_pw p).1, (hnz_pw p).2, mul_ne_zero (by norm_num) (exp_ne_zero _),
      mul_ne_zero (by norm_num) (exp_ne_zero _), by
        rw [show qb_b = pwQb from rfl, (hden_pw p).1]
        exact mul_ne_zero (by norm_num) (hnz_pw p).2⟩,
    hpar_pw, hmnls_pw, hmakns_pw,
    fun p ↦ by rw [congrFun hAx_b p, congrFun hAt_b p, congrFun hχ1_x p, congrFun hχ1_t p]
               simp [pwQb, expAff],
    fun p ↦ ⟨(congrFun hAx_b p).symm, (congrFun hAt_b p).symm⟩,
    by change partialT (partialX χ₁) (0, 0) - partialX (partialT χ₁) (0, 0) = 0
       rw [partialT_partialX_eq (hcd_χ1.of_le (by simp)) (0, 0), sub_self], ?_⟩
  · rw [isParityConjugatePair_iff]; intro p; simp [q_g, qb_g, shiftedParity_apply]
  · rw [isMnlsReduction_iff]; intro p; simp only [q_g, qb_g, one_mul]
    rw [show 2 * I * (p.2 : ℂ) = I * (((2 * p.2 : ℝ) : ℂ)) by push_cast; ring, star_exp_im]
    congr 1; push_cast; ring
  · rw [isMaknsSolution_iff]; intro p
    rw [show partialT q_g p = 2 * I * q_g p by rw [hqg_eq, partialT_expAff],
      show partialT qb_g p = -2 * I * qb_g p by rw [hqbg_eq, partialT_expAff],
      hqgx, hqbgx, partialX_const, hqg_prod p, deriv_aknsPotential]
    exact ⟨by ring_nf; simp only [I_sq]; ring, by ring_nf; simp only [I_sq]; ring⟩
  · rw [hΩ_eq, show Ax = fun _ ↦ I + 1 by ext p; simp [Ax, calAx, hΩ_eq], partialX_const,
      partialX_const, congrFun hqbgx (0, 0), show (1 / 2 : ℂ) * qb_g (0, 0) * q_g (0, 0) =
        (1 / 2 : ℂ) * (qb_g (0, 0) * q_g (0, 0)) by ring, hqg_prod (0, 0)]
    intro hbad; dsimp only at hbad; ring_nf at hbad; simp only [I_sq] at hbad
    have hre := congrArg re hbad; simp at hre; norm_num at hre
  · have htt : partialT (fun z ↦ partialT χ₁ z) (0, 0) = 0 := by
      change partialT (partialT χ₁) (0, 0) = 0; rw [hχ1_t, partialT_const_mul,
        partialT_sub (dt contDiff_pwQb (0, 0)) (dt (contDiff_expAff 0 I) (0, 0)),
        congrFun hqbt (0, 0), partialT_expAff]; simp [pwQb, expAff]
    have hxx : partialX (fun z ↦ partialX χ₁ z) (0, 0) = 5 := by
      change partialX (partialX χ₁) (0, 0) = 5; rw [hχ1_x,
        partialX_add (dx (cd_cmul I contDiff_pwQb) (0, 0)) (dx hcd_4exp (0, 0)), partialX_const_mul,
        partialX_const_mul, congrFun hqbx (0, 0), partialX_expAff]; dsimp only
      rw [show pwQb (0, 0) = 1 by simp [pwQb], show expAff 1 0 (0, 0) = 1 by simp [expAff]]
      ring_nf; simp only [I_sq]; ring
    rw [htt, hxx]; norm_num

end Papers.arxiv_2203_14745
