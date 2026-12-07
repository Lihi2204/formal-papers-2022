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

public import Papers.arxiv_2203_14745.Defs
public import Papers.arxiv_2203_14745.RiccatiMakns
public import Papers.arxiv_2203_14745.RiccatiTower
public import Papers.arxiv_2203_14745.ExpansionCoefficients
public import Papers.arxiv_2203_14745.RiccatiCharges
public import Papers.arxiv_2203_14745.NonlocalCharges
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 2 Statement Discrepancy Counterexamples

Explicit, globally smooth (`ContDiff ℝ (⊤ : ℕ∞)`), nowhere-vanishing, parity-conjugate
(`IsParityConjugatePair 0 0`), MNLS-reduced (`IsMnlsReduction 1`) solutions of the modified AKNS
system (`IsMaknsSolution`) witnessing all six statement discrepancies in Section 2 (`sec:riccati`)
of `arXiv:2203.14745v2`.

## Main declarations

* `Papers.arxiv_2203_14745.potderWavePsi`, `Papers.arxiv_2203_14745.twoWaveQ`,
  `Papers.arxiv_2203_14745.twoWaveQb`, `Papers.arxiv_2203_14745.threeWaveQ`,
  `Papers.arxiv_2203_14745.threeWaveQb`, `Papers.arxiv_2203_14745.chi3xPaper`,
  `Papers.arxiv_2203_14745.chi4xPaper`: smooth multi-wave witnesses and un-repaired potentials.
* `Papers.arxiv_2203_14745.erratum_potder_sign_counterexample`,
  `Papers.arxiv_2203_14745.erratum_chixt_counterexample`,
  `Papers.arxiv_2203_14745.erratum_chi3xt_counterexample`,
  `Papers.arxiv_2203_14745.erratum_charge4a_prefactor_counterexample`,
  `Papers.arxiv_2203_14745.erratum_chi4xt_counterexample`,
  `Papers.arxiv_2203_14745.erratum_anomaly11_prefactor_counterexample`: discrepancy witnesses.

## Source correspondence

* Section 2 (`sec:riccati`): `potder`, `chixt`, `chi3x`, `charge4a` & `qa44`–`qa441`, `chi4x`,
  and `anomaly11` in `arXiv:2203.14745v2`.

## Formalization Notes

* Smooth nonvanishing counterexamples for `potder` (`main.tex:486–497`), `chixt`
  (`main.tex:596–597`), `chi3x` (`main.tex:619–624`), `charge4a` & `qa44`–`qa441`
  (`main.tex:630–637`), `chi4x` (`main.tex:657–659`), and `anomaly11` (`main.tex:675`).
-/

public section
namespace Papers.arxiv_2203_14745
open Complex

/-! ### Private Plane-Mode and Spacetime Calculus Helpers -/

private lemma i3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
private lemma i4 : (I : ℂ) ^ 4 = 1 := by
  rw [show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
private lemma i5 : (I : ℂ) ^ 5 = I := by rw [pow_succ, i4]; ring

private lemma cdX {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX f) := contDiff_partialX_infty hf
private lemma cdX_iter {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using cdX ih
private lemma cdXS {f : ℝ × ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ partialX^[k + 1] f z) := cdX_iter hf (k + 1)
private lemma cdT {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialT f) := contDiff_partialT_infty hf
private lemma daX {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p
private lemma daP {F : ℝ → ℂ} {x : ℝ} {n : ℕ} (hf : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y ↦ F y ^ n) x := hf.pow n
private lemma px_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by rw [partialX_pow hf 2]; norm_num
private lemma px_cube {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 3) p = 3 * f p ^ 2 * partialX f p := by rw [partialX_pow hf 3]; norm_num
private lemma px_iter (f : ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) :
    partialX (partialX^[k] f) p = partialX^[k + 1] f p :=
  congrFun (Function.iterate_succ_apply' partialX k f).symm p
private lemma px_px (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : partialX (partialX f) p = partialX^[2] f p := by
  simpa only [Function.iterate_one] using px_iter f 1 p

private lemma cdC {c : ℂ} : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ ↦ c) := contDiff_const
private lemma cdA {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f z + g z) := hf.add hg
private lemma cdS {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f z - g z) := hf.sub hg
private lemma cdM {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f z * g z) := hf.mul hg
private lemma daC {c : ℂ} {x : ℝ} : DifferentiableAt ℝ (fun _ : ℝ ↦ c) x :=
  differentiableAt_const _
private lemma daA {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.fun_add hg
private lemma daS {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y - g y) x := hf.fun_sub hg
private lemma daN {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ -f y) x := hf.fun_neg
private lemma daCM {c : ℂ} {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ c * f y) x := hf.const_mul c
private lemma daM {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.fun_mul hg

private noncomputable def planeMode (k ω : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (I * ((k : ℂ) * p.1 - (ω : ℂ) * p.2))
private lemma contDiff_planeMode (k ω : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (planeMode k ω) :=
  (Complex.contDiff_exp (𝕜 := ℝ) (n := (⊤ : ℕ∞))).comp (contDiff_const.mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))))
private lemma cd_cmul_mode (c : ℂ) (k ω : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun q ↦ c * planeMode k ω q := contDiff_const.mul (contDiff_planeMode k ω)
private lemma partialX_planeMode (k ω : ℝ) (p : ℝ × ℝ) :
    partialX (planeMode k ω) p = I * (k : ℂ) * planeMode k ω p := by
  have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_id p.1)
  have h1 : HasDerivAt (fun y : ℝ ↦ I * ((k : ℂ) * y - (ω : ℂ) * p.2)) (I * (k : ℂ)) p.1 := by
    simpa using ((hid.const_mul (k : ℂ)).sub_const ((ω : ℂ) * p.2)).const_mul I
  rw [partialX_apply]; simpa [planeMode, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm,
    mul_assoc] using ((Complex.hasDerivAt_exp _).scomp p.1 h1).deriv
private lemma partialX_iter_planeMode (k ω : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    partialX^[m] (planeMode k ω) p = (I * (k : ℂ)) ^ m * planeMode k ω p := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [← px_iter, show partialX^[m] (planeMode k ω) = fun z ↦ (I * (k : ℂ)) ^ m * planeMode k ω z
      from funext (ih ·), partialX_const_mul, partialX_planeMode, pow_succ]; ring
private lemma partialT_planeMode (k ω : ℝ) (p : ℝ × ℝ) :
    partialT (planeMode k ω) p = -I * (ω : ℂ) * planeMode k ω p := by
  have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
  have h1 : HasDerivAt (fun s : ℝ ↦ I * ((k : ℂ) * p.1 - (ω : ℂ) * s)) (-I * (ω : ℂ)) p.2 := by
    simpa using ((hid.const_mul (ω : ℂ)).const_sub ((k : ℂ) * p.1)).const_mul I
  rw [partialT_apply]; simpa [planeMode, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm,
    mul_assoc] using ((Complex.hasDerivAt_exp _).scomp p.2 h1).deriv
private lemma star_planeMode (k ω : ℝ) (p : ℝ × ℝ) :
    star (planeMode k ω p) = planeMode (-k) (-ω) p := by
  simp only [planeMode, Complex.star_def, ← Complex.exp_conj, map_mul, map_sub,
    Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
private lemma planeMode_neg_inv (k ω : ℝ) (p : ℝ × ℝ) :
    planeMode (-k) (-ω) p = (planeMode k ω p)⁻¹ := by
  rw [planeMode, planeMode, ← Complex.exp_neg]; congr 1; push_cast; ring
private lemma planeMode_shiftedParity (k ω : ℝ) (p : ℝ × ℝ) :
    planeMode k ω (shiftedParity 0 0 p) = planeMode (-k) (-ω) p := by
  simp only [planeMode, shiftedParity_apply]; congr 1; push_cast; ring
private lemma norm_planeMode (k ω : ℝ) (p : ℝ × ℝ) : ‖planeMode k ω p‖ = 1 := by
  rw [planeMode, show I * ((k : ℂ) * p.1 - (ω : ℂ) * p.2) = (((k * p.1 - ω * p.2 : ℝ) : ℂ) * I)
    by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
private lemma partialX_iter_add {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (m : ℕ) (p : ℝ × ℝ) :
    partialX^[m] (fun z ↦ f z + g z) p = partialX^[m] f p + partialX^[m] g p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [← px_iter, ← px_iter, ← px_iter, show partialX^[m] (fun z ↦ f z + g z) =
      fun z ↦ partialX^[m] f z + partialX^[m] g z from funext (ih ·),
      partialX_add (differentiableAt_x_of_contDiff (cdX_iter hf m) p)
        (differentiableAt_x_of_contDiff (cdX_iter hg m) p)]

private noncomputable def modeSum (s : ℝ) (c₁ c₂ c₃ : ℂ) (p : ℝ × ℝ) : ℂ :=
  c₁ * planeMode s (2 * s) p + c₂ * planeMode (2 * s) (5 * s) p + c₃ * planeMode (3 * s) (10 * s) p
private lemma contDiff_modeSum (s : ℝ) (c₁ c₂ c₃ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (modeSum s c₁ c₂ c₃) :=
  ((cd_cmul_mode c₁ s (2 * s)).add (cd_cmul_mode c₂ (2 * s) (5 * s))).add
    (cd_cmul_mode c₃ (3 * s) (10 * s))
private lemma modeSum_neg_eq_star (r₁ r₂ r₃ : ℝ) (p : ℝ × ℝ) :
    modeSum (-1) r₁ r₂ r₃ p = star (modeSum 1 r₁ r₂ r₃ p) := by
  simp only [modeSum, star_add, star_mul, star_planeMode, Complex.star_def, Complex.conj_ofReal]
  norm_num; ring
private lemma isParityConjugatePair_modeSum (r₁ r₂ r₃ : ℝ) :
    IsParityConjugatePair 0 0 (modeSum 1 r₁ r₂ r₃) (modeSum (-1) r₁ r₂ r₃) := by
  rw [isParityConjugatePair_iff]; intro p; simp only [modeSum, planeMode_shiftedParity]; norm_num
private lemma partialX_iter_modeSum (s : ℝ) (c₁ c₂ c₃ : ℂ) (m : ℕ) (p : ℝ × ℝ) :
    partialX^[m] (modeSum s c₁ c₂ c₃) p = c₁ * (I * s) ^ m * planeMode s (2 * s) p +
      c₂ * (2 * I * s) ^ m * planeMode (2 * s) (5 * s) p +
      c₃ * (3 * I * s) ^ m * planeMode (3 * s) (10 * s) p := by
  unfold modeSum
  rw [partialX_iter_add ((cd_cmul_mode c₁ s _).add (cd_cmul_mode c₂ _ _)) (cd_cmul_mode c₃ _ _),
    partialX_iter_add (cd_cmul_mode c₁ _ _) (cd_cmul_mode c₂ _ _), partialX_iter_const_mul,
    partialX_iter_const_mul, partialX_iter_const_mul, partialX_iter_planeMode,
    partialX_iter_planeMode, partialX_iter_planeMode]; push_cast; ring
private lemma partialT_modeSum (s : ℝ) (c₁ c₂ c₃ : ℂ) : partialT (modeSum s c₁ c₂ c₃) =
    modeSum s (-2 * I * s * c₁) (-5 * I * s * c₂) (-10 * I * s * c₃) := by
  ext p; unfold modeSum; rw [partialT_add
      (differentiableAt_t_of_contDiff ((cd_cmul_mode c₁ s _).add (cd_cmul_mode c₂ _ _)) p)
      (differentiableAt_t_of_contDiff (cd_cmul_mode c₃ _ _) p),
    partialT_add (differentiableAt_t_of_contDiff (cd_cmul_mode c₁ _ _) p)
      (differentiableAt_t_of_contDiff (cd_cmul_mode c₂ _ _) p), partialT_const_mul,
    partialT_const_mul, partialT_const_mul, partialT_planeMode, partialT_planeMode,
    partialT_planeMode]; push_cast; ring
private lemma isMaknsSolution_modeSum (r₁ r₂ r₃ : ℝ) :
    IsMaknsSolution (fun _ ↦ 1) (modeSum 1 r₁ r₂ r₃) (modeSum (-1) r₁ r₂ r₃) := by
  rw [isMaknsSolution_iff]; intro p; rw [px_px, px_px, partialT_modeSum, partialT_modeSum,
    partialX_iter_modeSum, partialX_iter_modeSum]; simp only [modeSum]
  constructor <;> (push_cast; ring_nf; simp only [Complex.I_sq]; ring)

/-! ### Discrepancy 1: MNLS Potential Derivative Sign (`potder`) -/

/-- Smooth nonvanishing scalar plane wave `ψ(x, t) = -i exp(i(x + t))` witnessing the reduced
MNLS potential sign in the standard AKNS limit. -/
noncomputable def potderWavePsi (p : ℝ × ℝ) : ℂ := -I * Complex.exp (I * (p.1 + p.2))
/-- Function-level unfolding of `potderWavePsi`. -/
theorem potderWavePsi_def : potderWavePsi = fun p : ℝ × ℝ ↦ -I * Complex.exp (I * (p.1 + p.2)) :=
  (rfl)
/-- Pointwise evaluation of `potderWavePsi`. -/
@[simp] theorem potderWavePsi_apply (p : ℝ × ℝ) :
    potderWavePsi p = -I * Complex.exp (I * (p.1 + p.2)) := (rfl)
private lemma potderWavePsi_eq_mode : potderWavePsi = fun p ↦ -I * planeMode 1 (-1) p := by
  ext p; rw [potderWavePsi_apply, planeMode]; congr 2; push_cast; ring

/-- Counterexample on a smooth, nowhere-vanishing, parity-conjugate, MNLS-reduced solution of the
standard AKNS system (`V_NLS(ρ) = -ρ²`): with `η = -1`, `c = 1` (`c² = -η`), `q = i c ψ`, and
`q̄ = -i c ψ*`, the field `ψ = potderWavePsi` satisfies the repaired MNLS equation with
`V'_MNLS(I) = +2 η I`, whereas `-2 η I` fails (`4 i ≠ 0` at `(0, 0)`). -/
theorem erratum_potder_sign_counterexample :
    let η : ℝ := -1; let c : ℝ := 1;
    let q : ℝ × ℝ → ℂ := fun p ↦ I * (c : ℂ) * potderWavePsi p;
    let qb : ℝ × ℝ → ℂ := fun p ↦ -I * (c : ℂ) * star (potderWavePsi p);
    c ^ 2 = -η ∧ c ≠ 0 ∧ ContDiff ℝ (⊤ : ℕ∞) potderWavePsi ∧
      (∀ p : ℝ × ℝ, potderWavePsi p ≠ 0) ∧ IsParityConjugatePair 0 0 q qb ∧
      IsMnlsReduction 1 q qb ∧ IsMaknsSolution (deriv aknsPotential) q qb ∧
      IsMnlsSolution (fun Ival ↦ 2 * (η : ℂ) * Ival) potderWavePsi ∧
      ¬ IsMnlsSolution (fun Ival ↦ -2 * (η : ℂ) * Ival) potderWavePsi := by
  intro η c q qb; have hη : c ^ 2 = -η := by norm_num [c, η]
  have hc : c ≠ 0 := by norm_num [c]
  have hq_eq : q = planeMode 1 (-1) := by
    ext p; dsimp only [q, c]; rw [congrFun potderWavePsi_eq_mode p]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hqb_eq : qb = planeMode (-1) 1 := by
    ext p; dsimp only [qb, c]; rw [congrFun potderWavePsi_eq_mode p, star_mul, star_planeMode]
    simp only [Complex.star_def, map_neg, Complex.conj_I]; norm_num
    ring_nf; simp only [Complex.I_sq]; ring
  have hmakns : IsMaknsSolution (deriv aknsPotential) q qb := by
    rw [isMaknsSolution_iff]; intro p; rw [hq_eq, hqb_eq]
    have hprod : planeMode (-1) 1 p * planeMode 1 (-1) p = 1 := by
      simp only [planeMode, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    rw [hprod, deriv_aknsPotential, partialT_planeMode, partialT_planeMode, px_px, px_px,
      partialX_iter_planeMode, partialX_iter_planeMode]
    constructor <;> (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
  refine ⟨hη, hc, potderWavePsi_eq_mode ▸ cd_cmul_mode (-I) 1 (-1), fun p ↦ potderWavePsi_apply p ▸
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _),
    (isParityConjugatePair_iff 0 0 q qb).mpr fun p ↦ by
      rw [hq_eq, hqb_eq, planeMode_shiftedParity]; norm_num,
    (isMnlsReduction_iff 1 q qb).mpr fun p ↦ by
      rw [hq_eq, hqb_eq, star_planeMode, one_mul]; norm_num,
    hmakns, isMnlsSolution_aknsPotential_repaired (by exact_mod_cast hη)
      (Complex.ofReal_ne_zero.mpr hc) hmakns, fun hbad ↦ ?_⟩
  have h0 := (isMnlsSolution_iff _ potderWavePsi).mp hbad (0, 0)
  have hpt0 : partialT potderWavePsi (0, 0) = 1 := by
    rw [potderWavePsi_eq_mode, partialT_const_mul, partialT_planeMode, planeMode]; simp
  have hpxx0 : partialX (partialX potderWavePsi) (0, 0) = I := by
    rw [px_px, potderWavePsi_eq_mode, partialX_iter_const_mul, partialX_iter_planeMode]
    simp [planeMode]
  have hpsi0 : potderWavePsi (0, 0) = -I := by simp [potderWavePsi_apply]
  rw [hpt0, hpxx0, show Complex.normSq (potderWavePsi (0, 0)) = 1 by rw [hpsi0]; simp, hpsi0] at h0
  have him := congrArg Complex.im h0; norm_num [η] at him

/-! ### Shared Two-Wave Smooth Global Modified AKNS Witness -/

/-- Two-mode smooth complex field `q(x, t) = exp(i(x - 2t)) + 2 exp(i(2x - 5t))` solving the
modified AKNS system for the linear deformed potential `V(ρ) = ρ` (`V'(ρ) = 1`). -/
noncomputable def twoWaveQ (p : ℝ × ℝ) : ℂ :=
  Complex.exp (I * (p.1 - 2 * p.2)) + 2 * Complex.exp (I * (2 * p.1 - 5 * p.2))
/-- Function-level unfolding of `twoWaveQ`. -/
theorem twoWaveQ_def : twoWaveQ = fun p : ℝ × ℝ ↦
    Complex.exp (I * (p.1 - 2 * p.2)) + 2 * Complex.exp (I * (2 * p.1 - 5 * p.2)) := (rfl)
/-- Pointwise evaluation of `twoWaveQ`. -/
@[simp] theorem twoWaveQ_apply (p : ℝ × ℝ) : twoWaveQ p =
    Complex.exp (I * (p.1 - 2 * p.2)) + 2 * Complex.exp (I * (2 * p.1 - 5 * p.2)) := (rfl)

/-- Conjugate two-mode smooth complex field `q̄(x, t) = exp(-i(x - 2t)) + 2 exp(-i(2x - 5t))`
paired with `twoWaveQ` for `V'(ρ) = 1`. -/
noncomputable def twoWaveQb (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-I * (p.1 - 2 * p.2)) + 2 * Complex.exp (-I * (2 * p.1 - 5 * p.2))
/-- Function-level unfolding of `twoWaveQb`. -/
theorem twoWaveQb_def : twoWaveQb = fun p : ℝ × ℝ ↦
    Complex.exp (-I * (p.1 - 2 * p.2)) + 2 * Complex.exp (-I * (2 * p.1 - 5 * p.2)) := (rfl)
/-- Pointwise evaluation of `twoWaveQb`. -/
@[simp] theorem twoWaveQb_apply (p : ℝ × ℝ) : twoWaveQb p =
    Complex.exp (-I * (p.1 - 2 * p.2)) + 2 * Complex.exp (-I * (2 * p.1 - 5 * p.2)) := (rfl)

private lemma twoWaveQ_eq : twoWaveQ = modeSum 1 1 2 0 := by
  ext p; rw [twoWaveQ_apply, modeSum, planeMode, planeMode]; push_cast; ring_nf
private lemma twoWaveQb_eq : twoWaveQb = modeSum (-1) 1 2 0 := by
  ext p; rw [twoWaveQb_apply, modeSum, planeMode, planeMode]; push_cast; ring_nf

/-- Global `C^∞` smoothness of `twoWaveQ`. -/
theorem contDiff_twoWaveQ : ContDiff ℝ (⊤ : ℕ∞) twoWaveQ := twoWaveQ_eq ▸ contDiff_modeSum 1 1 2 0
/-- Global `C^∞` smoothness of `twoWaveQb`. -/
theorem contDiff_twoWaveQb : ContDiff ℝ (⊤ : ℕ∞) twoWaveQb :=
  twoWaveQb_eq ▸ contDiff_modeSum (-1) 1 2 0
/-- Complex conjugation relation `twoWaveQb p = star (twoWaveQ p)`. -/
theorem twoWaveQb_eq_star (p : ℝ × ℝ) : twoWaveQb p = star (twoWaveQ p) := by
  rw [twoWaveQ_eq, twoWaveQb_eq]; exact modeSum_neg_eq_star 1 2 0 p
/-- Standard MNLS reduction (`σ = 1`) holds globally for `(twoWaveQ, twoWaveQb)`. -/
theorem isMnlsReduction_twoWave : IsMnlsReduction 1 twoWaveQ twoWaveQb :=
  (isMnlsReduction_iff 1 twoWaveQ twoWaveQb).mpr fun p ↦ by rw [twoWaveQb_eq_star, one_mul]

/-- Both `twoWaveQ` and `twoWaveQb` are nowhere-vanishing on all of `ℝ × ℝ`. -/
theorem twoWave_ne_zero (p : ℝ × ℝ) : twoWaveQ p ≠ 0 ∧ twoWaveQb p ≠ 0 := by
  have hq : twoWaveQ p ≠ 0 := fun h0 ↦ by
    have h1 := norm_planeMode 1 2 p
    have h2 : ‖(2 : ℂ) * planeMode 2 5 p‖ = 2 := by rw [norm_mul, norm_planeMode]; norm_num
    have htri := norm_add_le (twoWaveQ p) (-planeMode 1 2 p)
    have hsum : twoWaveQ p + -planeMode 1 2 p = 2 * planeMode 2 5 p := by
      rw [twoWaveQ_eq, modeSum]; norm_num
    rw [hsum, h0, norm_zero, norm_neg, h1, h2] at htri; linarith
  exact ⟨hq, twoWaveQb_eq_star p ▸ star_ne_zero.mpr hq⟩

/-- Shifted-parity conjugacy around `(0, 0)` holds for `(twoWaveQ, twoWaveQb)`. -/
theorem isParityConjugatePair_twoWave : IsParityConjugatePair 0 0 twoWaveQ twoWaveQb := by
  rw [twoWaveQ_eq, twoWaveQb_eq]; exact isParityConjugatePair_modeSum 1 2 0
/-- `(twoWaveQ, twoWaveQb)` is a global classical solution of the modified AKNS system with
constant potential derivative `V'(ρ) = 1` (`V(ρ) = ρ`). -/
theorem isMaknsSolution_twoWave : IsMaknsSolution (fun _ ↦ 1) twoWaveQ twoWaveQb := by
  rw [twoWaveQ_eq, twoWaveQb_eq]; exact isMaknsSolution_modeSum 1 2 0

/-! ### Private Gaussian-Integer Jet Evaluations of `twoWave` at `(π / 2, 0)` -/

private noncomputable abbrev pZero : ℝ × ℝ := (Real.pi / 2, 0)
private lemma planeMode_pZero_vals :
    planeMode 1 2 pZero = I ∧ planeMode 2 5 pZero = -1 ∧
      planeMode (-1) (-2) pZero = -I ∧ planeMode (-2) (-5) pZero = -1 := by
  have h1 : planeMode 1 2 pZero = I := by
    rw [planeMode, show I * (((1 : ℝ) : ℂ) * (pZero.1 : ℂ) - ((2 : ℝ) : ℂ) * (pZero.2 : ℂ)) =
      ↑Real.pi / 2 * I by dsimp [pZero]; push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have h2 : planeMode 2 5 pZero = -1 := by
    rw [planeMode, show I * (((2 : ℝ) : ℂ) * (pZero.1 : ℂ) - ((5 : ℝ) : ℂ) * (pZero.2 : ℂ)) =
      ↑Real.pi * I by dsimp [pZero]; push_cast; ring, Complex.exp_pi_mul_I]
  exact ⟨h1, h2, by rw [← star_planeMode 1 2 pZero, h1]; simp,
    by rw [← star_planeMode 2 5 pZero, h2]; simp⟩
private lemma twoWave_jet_pZero :
    twoWaveQ pZero = -2 + I ∧ partialX twoWaveQ pZero = -1 - 4 * I ∧
      partialX^[2] twoWaveQ pZero = 8 - I ∧ partialX^[3] twoWaveQ pZero = 1 + 16 * I ∧
      partialX^[4] twoWaveQ pZero = -32 + I ∧ twoWaveQb pZero = -2 - I ∧
      partialX twoWaveQb pZero = -1 + 4 * I ∧ partialX^[2] twoWaveQb pZero = 8 + I ∧
      partialX^[3] twoWaveQb pZero = 1 - 16 * I ∧ partialX^[4] twoWaveQb pZero = -32 - I := by
  rcases planeMode_pZero_vals with ⟨h1, h2, h1b, h2b⟩
  have hq : ∀ m : ℕ, partialX^[m] twoWaveQ pZero = I ^ (m + 1) - 2 * (2 * I) ^ m := fun m ↦ by
    rw [twoWaveQ_eq, partialX_iter_modeSum]; norm_num [h1, h2]; rw [pow_succ]; ring
  have hqb : ∀ m : ℕ, partialX^[m] twoWaveQb pZero = (-I) ^ (m + 1) - 2 * (-2 * I) ^ m := fun m ↦ by
    rw [twoWaveQb_eq, partialX_iter_modeSum]; norm_num [h1b, h2b]; rw [pow_succ]; ring
  have hq0 := hq 0; have hq1 := hq 1; have hqb0 := hqb 0; have hqb1 := hqb 1
  simp only [Function.iterate_zero, id_eq, Function.iterate_one] at hq0 hq1 hqb0 hqb1
  exact ⟨by rw [hq0]; ring,
    by rw [hq1]; ring_nf; simp only [Complex.I_sq]; ring,
    by rw [hq 2]; ring_nf; simp only [i3, Complex.I_sq]; ring,
    by rw [hq 3]; ring_nf; simp only [i4, i3]; ring,
    by rw [hq 4]; ring_nf; simp only [i5, i4]; ring,
    by rw [hqb0]; ring,
    by rw [hqb1]; ring_nf; simp only [Complex.I_sq]; ring,
    by rw [hqb 2]; ring_nf; simp only [i3, Complex.I_sq]; ring,
    by rw [hqb 3]; ring_nf; simp only [i4, i3]; ring,
    by rw [hqb 4]; ring_nf; simp only [i5, i4]; ring⟩
private lemma partialT_twoWave_pZero :
    partialT twoWaveQ pZero = 2 + 10 * I ∧ partialT twoWaveQb pZero = 2 - 10 * I := by
  rcases planeMode_pZero_vals with ⟨h1, h2, h1b, h2b⟩
  exact ⟨by
      rw [twoWaveQ_eq, partialT_modeSum, modeSum]; norm_num [h1, h2]
      ring_nf; simp only [Complex.I_sq]; ring,
    by
      rw [twoWaveQb_eq, partialT_modeSum, modeSum]; norm_num [h1b, h2b]
      ring_nf; simp only [Complex.I_sq]; ring⟩
private lemma rho_and_anomaly_pZero :
    twoWaveQb pZero * twoWaveQ pZero = 5 ∧
      partialX (fun z ↦ twoWaveQb z * twoWaveQ z) pZero = -4 ∧
      partialX^[2] (fun z ↦ twoWaveQb z * twoWaveQ z) pZero = 0 ∧
      deformationAnomalyX (fun _ ↦ 1) twoWaveQ twoWaveQb pZero = 4 ∧
      partialX (deformationAnomalyX (fun _ ↦ 1) twoWaveQ twoWaveQb) pZero = 0 := by
  rcases twoWave_jet_pZero with ⟨hq0, hq1, hq2, _, _, hqb0, hqb1, hqb2, _, _⟩
  have hanom : deformationAnomalyX (fun _ ↦ 1) twoWaveQ twoWaveQb =
      fun z ↦ -partialX (fun w ↦ twoWaveQb w * twoWaveQ w) z := funext fun z ↦ by
    rw [deformationAnomalyX_apply, partialX_add (differentiableAt_const _)
      ((differentiableAt_x_of_contDiff contDiff_twoWaveQb z).fun_mul
        (differentiableAt_x_of_contDiff contDiff_twoWaveQ z)), partialX_const, zero_add]
  have hrho1 : partialX (fun z ↦ twoWaveQb z * twoWaveQ z) pZero = -4 := by
    rw [partialX_mul (differentiableAt_x_of_contDiff contDiff_twoWaveQb pZero)
      (differentiableAt_x_of_contDiff contDiff_twoWaveQ pZero), hqb0, hqb1, hq0, hq1]
    ring_nf; simp only [Complex.I_sq]; ring
  have hrho2 : partialX^[2] (fun z ↦ twoWaveQb z * twoWaveQ z) pZero = 0 := by
    rw [partialX2_mul_cd contDiff_twoWaveQb contDiff_twoWaveQ pZero, hqb0, hqb1, hqb2, hq0, hq1,
      hq2]
    ring_nf; simp only [Complex.I_sq]; ring
  exact ⟨by rw [hqb0, hq0]; ring_nf; simp only [Complex.I_sq]; ring,
    hrho1, hrho2, by rw [congrFun hanom pZero, hrho1]; ring,
    by rw [hanom, partialX_neg, px_px, hrho2, neg_zero]⟩

/-! ### Discrepancy 2: Third-Order `χ_2` Decomposition (`chixt`) -/

/-- Counterexample on `(twoWaveQ, twoWaveQb)` for linear potential `V(ρ) = ρ` (`V'(ρ) = 1`) at
`p₀ = (π / 2, 0)` disproving the un-repaired `χ_2` divergence formula (`93 / 2 ≠ 0`). -/
theorem erratum_chixt_counterexample :
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0);
    chiSeq (fun _ ↦ 1) twoWaveQ twoWaveQb 2 p₀ ≠
      -(1 / 8 : ℂ) * partialT (fun z ↦ twoWaveQb z * twoWaveQ z) p₀ -
        (1 / 8 : ℂ) * partialT (fun z ↦ (twoWaveQb z * twoWaveQ z) ^ 2) p₀ - (1 / 4 : ℂ) * I *
        partialX (fun z ↦ deformationAnomalyX (fun _ ↦ 1) twoWaveQ twoWaveQb z * twoWaveQb z *
          twoWaveQ z - deformationAnomalyX (fun _ ↦ 1) twoWaveQ twoWaveQb z *
          (twoWaveQ z * partialX twoWaveQb z - twoWaveQb z * partialX twoWaveQ z)) p₀ := by
  intro p₀; have hp0 : p₀ = pZero := rfl; rw [hp0]
  rcases twoWave_jet_pZero with ⟨hq0, hq1, hq2, _, _, hqb0, hqb1, hqb2, _, _⟩
  rcases partialT_twoWave_pZero with ⟨hqt0, hqbt0⟩
  rcases rho_and_anomaly_pZero with ⟨_, _, _, hX0, hX1⟩
  have hq := contDiff_twoWaveQ; have hqb := contDiff_twoWaveQb
  have hXcd := contDiff_deformationAnomalyX hq hqb (V' := fun _ ↦ 1) contDiff_const
  have dqt := differentiableAt_t_of_contDiff hq pZero
  have dqbt := differentiableAt_t_of_contDiff hqb pZero
  intro heq; rw [chiSeq_two_eq hq hqb contDiff_const pZero, partialT_pow (dqbt.fun_mul dqt) 2,
    partialT_mul dqbt dqt] at heq
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply cdXS | apply cdX | apply cdT)) only
    [partialX_sub, partialX_mul, px_px] at heq
  rw [hq0, hq1, hq2, hqb0, hqb1, hqb2, hqt0, hqbt0, hX0, hX1] at heq
  push_cast at heq; ring_nf at heq; simp only [i4, i3, Complex.I_sq] at heq
  have hre := congrArg Complex.re heq; norm_num at hre

/-! ### Discrepancy 3: Fourth-Order Spatial Potential `χ₃ˣ` (`chi3x`) -/

/-- Un-repaired spatial potential `χ₃ˣ` with `(3 / 32) i q̄ ∂ₜ(q²)` and omitting
`+(1 / 16) ∂ₓ² q ∂ₓ² q̄`. -/
noncomputable def chi3xPaper (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z + (3 / 8 : ℂ) * H₁ (qb z * q z)
    + (1 / 8 : ℂ) * qb z * q z * partialX (deformationAnomalyX V' q qb) z -
    (1 / 8 : ℂ) * deformationAnomalyX V' q qb z * partialX (fun w ↦ qb w * q w) z -
    (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 + (3 / 8 : ℂ) * qb z * q z * partialX qb z *
      partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
    (3 / 32 : ℂ) * I * qb z * partialT (fun w ↦ q w ^ 2) z - (1 / 16 : ℂ) * V' (qb z * q z) *
      (q z * partialX^[2] qb z + qb z * partialX^[2] q z) + (1 / 16 : ℂ) * V' (qb z * q z) *
      partialX q z * partialX qb z + (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
        partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z)
/-- Function-level unfolding of `chi3xPaper`. -/
theorem chi3xPaper_def (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : chi3xPaper V' H₁ H₂ q qb = fun z ↦
    (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z +
      (3 / 8 : ℂ) * H₁ (qb z * q z) + (1 / 8 : ℂ) * qb z * q z *
      partialX (deformationAnomalyX V' q qb) z - (1 / 8 : ℂ) * deformationAnomalyX V' q qb z *
      partialX (fun w ↦ qb w * q w) z - (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 +
      (3 / 8 : ℂ) * qb z * q z * partialX qb z * partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
      (3 / 32 : ℂ) * I * qb z * partialT (fun w ↦ q w ^ 2) z - (1 / 16 : ℂ) * V' (qb z * q z) *
      (q z * partialX^[2] qb z + qb z * partialX^[2] q z) + (1 / 16 : ℂ) * V' (qb z * q z) *
      partialX q z * partialX qb z + (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
        partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z) := (rfl)
/-- Pointwise evaluation of `chi3xPaper`. -/
@[simp] theorem chi3xPaper_apply (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    chi3xPaper V' H₁ H₂ q qb z = (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z +
      (3 / 8 : ℂ) * H₁ (qb z * q z) + (1 / 8 : ℂ) * qb z * q z *
      partialX (deformationAnomalyX V' q qb) z - (1 / 8 : ℂ) * deformationAnomalyX V' q qb z *
      partialX (fun w ↦ qb w * q w) z - (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 +
      (3 / 8 : ℂ) * qb z * q z * partialX qb z * partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
      (3 / 32 : ℂ) * I * qb z * partialT (fun w ↦ q w ^ 2) z - (1 / 16 : ℂ) * V' (qb z * q z) *
      (q z * partialX^[2] qb z + qb z * partialX^[2] q z) + (1 / 16 : ℂ) * V' (qb z * q z) *
      partialX q z * partialX qb z + (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
        partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z) := (rfl)

/-- Counterexample on `(twoWaveQ, twoWaveQb)` for `V(ρ) = ρ` (`V' = 1`, `V'' = 0`),
`H₁(ρ) = -(1 / 3) ρ³`, and `H₂(ρ) = (1 / 2) ρ²` at `p₀ = (π / 2, 0)` disproving
`χ_3 = ∂ₓ chi3xPaper + ∂ₜ χ₃ᵗ` (the discrepancy at `p₀` is `-145 / 4 + (63 / 4) i ≠ 0`). -/
theorem erratum_chi3xt_counterexample :
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0);
    let H₁ : ℂ → ℂ := fun ρ ↦ -(1 / 3 : ℂ) * ρ ^ 3; let H₂ : ℂ → ℂ := fun ρ ↦ (1 / 2 : ℂ) * ρ ^ 2;
    (∀ ρ : ℂ, HasDerivAt H₁ (-((0 : ℂ) / 2 + 1) * ρ ^ 2) ρ) ∧ (∀ ρ : ℂ, HasDerivAt H₂ (ρ * 1) ρ) ∧
      chiSeq (fun _ ↦ 1) twoWaveQ twoWaveQb 3 p₀ ≠
        partialX (chi3xPaper (fun _ ↦ 1) H₁ H₂ twoWaveQ twoWaveQb) p₀ +
          partialT (chi3t twoWaveQ twoWaveQb) p₀ := by
  intro p₀ H₁ H₂
  have hH₁ : ∀ ρ : ℂ, HasDerivAt H₁ (-((0 : ℂ) / 2 + 1) * ρ ^ 2) ρ := fun ρ ↦ by
    convert (hasDerivAt_pow 3 ρ).const_mul (-(1 / 3 : ℂ)) using 1; push_cast; ring
  have hH₂ : ∀ ρ : ℂ, HasDerivAt H₂ (ρ * 1) ρ := fun ρ ↦ by
    convert (hasDerivAt_pow 2 ρ).const_mul (1 / 2 : ℂ) using 1; push_cast; ring
  refine ⟨hH₁, hH₂, ?_⟩; have hp0 : p₀ = pZero := rfl; rw [hp0]
  have hq := contDiff_twoWaveQ; have hqb := contDiff_twoWaveQb
  have hXcd := contDiff_deformationAnomalyX hq hqb (V' := fun _ ↦ 1) contDiff_const
  have hrep := chiSeq_three_eq_xt (V' := fun _ ↦ 1) (V'' := fun _ ↦ 0) hq hqb contDiff_const
    (hasDerivAt_const _ _) (hH₁ (twoWaveQb pZero * twoWaveQ pZero))
    (hH₂ (twoWaveQb pZero * twoWaveQ pZero)) isMaknsSolution_twoWave
  let diff3 : ℝ × ℝ → ℂ := fun z ↦
    (3 / 16 : ℂ) * I * ((twoWaveQb z ^ 2 - twoWaveQb z) * twoWaveQ z * partialT twoWaveQ z) +
      (1 / 16 : ℂ) * (partialX^[2] twoWaveQ z * partialX^[2] twoWaveQb z)
  have hsplit : chi3x (fun _ ↦ 1) H₁ H₂ twoWaveQ twoWaveQb =
      fun z ↦ chi3xPaper (fun _ ↦ 1) H₁ H₂ twoWaveQ twoWaveQb z + diff3 z := by
    ext z; rw [chi3x_apply, chi3xPaper_apply,
      partialT_pow (differentiableAt_t_of_contDiff hq z) 2]; dsimp only [diff3]; push_cast; ring
  have hpaper_cd : ContDiff ℝ (⊤ : ℕ∞) (chi3xPaper (fun _ ↦ 1) H₁ H₂ twoWaveQ twoWaveQb) := by
    rw [chi3xPaper_def]; dsimp only [H₁, H₂]
    repeat (first
      | assumption | apply cdC | apply cdA | apply cdS | apply cdM
      | apply cdXS | apply cdX | apply cdT)
  have hdiff_cd : ContDiff ℝ (⊤ : ℕ∞) diff3 :=
    cdA (cdM cdC (cdM (cdM (cdS (hqb.pow 2) hqb) hq) (cdT hq))) (cdM cdC (cdM (cdXS hq) (cdXS hqb)))
  rw [hrep, hsplit, partialX_add (differentiableAt_x_of_contDiff hpaper_cd pZero)
    (differentiableAt_x_of_contDiff hdiff_cd pZero)]
  intro heq; have hdx_zero : partialX diff3 pZero = 0 := by linear_combination heq
  rcases twoWave_jet_pZero with ⟨hq0, hq1, hq2v, hq3, _, hqb0, hqb1, hqb2v, hqb3, _⟩
  rcases partialT_twoWave_pZero with ⟨hqt0, _⟩; rcases planeMode_pZero_vals with ⟨hp1, hp2, _, _⟩
  have hqt_x : partialX (partialT twoWaveQ) pZero = -20 + 2 * I := by
    rw [twoWaveQ_eq, partialT_modeSum, show partialX _ pZero = partialX^[1] _ pZero from rfl,
      partialX_iter_modeSum]; norm_num [hp1, hp2]
    ring_nf; simp only [i3, Complex.I_sq]; ring
  dsimp only [diff3] at hdx_zero
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply cdXS | apply cdX | apply cdT)) only
    [partialX_add, partialX_const_mul, partialX_mul, partialX_sub, px_sq, px_iter] at hdx_zero
  rw [hq0, hq1, hq2v, hq3, hqb0, hqb1, hqb2v, hqb3, hqt0, hqt_x] at hdx_zero
  ring_nf at hdx_zero; simp only [i5, i4, i3, Complex.I_sq] at hdx_zero
  have hre := congrArg Complex.re hdx_zero; norm_num at hre

/-! ### Discrepancy 4: Fourth-Order Anomalous Charge Prefactor (`charge4a`) -/

/-- Three-mode `2π`-periodic smooth field
`q(x, t) = exp(i(x - 2t)) + exp(i(2x - 5t)) + 3 exp(i(3x - 10t))` for `V'(ρ) = 1`. -/
noncomputable def threeWaveQ (p : ℝ × ℝ) : ℂ :=
  Complex.exp (I * (p.1 - 2 * p.2)) + Complex.exp (I * (2 * p.1 - 5 * p.2)) +
    3 * Complex.exp (I * (3 * p.1 - 10 * p.2))
/-- Function-level unfolding of `threeWaveQ`. -/
theorem threeWaveQ_def : threeWaveQ = fun p : ℝ × ℝ ↦
    Complex.exp (I * (p.1 - 2 * p.2)) + Complex.exp (I * (2 * p.1 - 5 * p.2)) +
      3 * Complex.exp (I * (3 * p.1 - 10 * p.2)) := (rfl)
/-- Pointwise evaluation of `threeWaveQ`. -/
@[simp] theorem threeWaveQ_apply (p : ℝ × ℝ) : threeWaveQ p =
    Complex.exp (I * (p.1 - 2 * p.2)) + Complex.exp (I * (2 * p.1 - 5 * p.2)) +
      3 * Complex.exp (I * (3 * p.1 - 10 * p.2)) := (rfl)

/-- Conjugate three-mode `2π`-periodic smooth field `q̄(x, t) = star (threeWaveQ (x, t))`. -/
noncomputable def threeWaveQb (p : ℝ × ℝ) : ℂ := star (threeWaveQ p)
/-- Function-level unfolding of `threeWaveQb`. -/
theorem threeWaveQb_def : threeWaveQb = fun p : ℝ × ℝ ↦ star (threeWaveQ p) := (rfl)
/-- Pointwise evaluation of `threeWaveQb`. -/
@[simp] theorem threeWaveQb_apply (p : ℝ × ℝ) : threeWaveQb p = star (threeWaveQ p) := (rfl)

private lemma threeWaveQ_eq : threeWaveQ = modeSum 1 1 1 3 := by
  ext p; rw [threeWaveQ_apply, modeSum, planeMode, planeMode, planeMode]; push_cast; ring_nf
private lemma threeWaveQb_eq : threeWaveQb = modeSum (-1) 1 1 3 := by
  ext p; rw [threeWaveQb_apply, congrFun threeWaveQ_eq p]; exact (modeSum_neg_eq_star 1 1 3 p).symm

/-- Global `C^∞` smoothness of `threeWaveQ`. -/
theorem contDiff_threeWaveQ : ContDiff ℝ (⊤ : ℕ∞) threeWaveQ :=
  threeWaveQ_eq ▸ contDiff_modeSum 1 1 1 3
/-- Global `C^∞` smoothness of `threeWaveQb`. -/
theorem contDiff_threeWaveQb : ContDiff ℝ (⊤ : ℕ∞) threeWaveQb :=
  threeWaveQb_eq ▸ contDiff_modeSum (-1) 1 1 3
/-- Standard MNLS reduction (`σ = 1`) holds globally for `(threeWaveQ, threeWaveQb)`. -/
theorem isMnlsReduction_threeWave : IsMnlsReduction 1 threeWaveQ threeWaveQb :=
  (isMnlsReduction_iff 1 threeWaveQ threeWaveQb).mpr fun p ↦ by simp

/-- Both `threeWaveQ` and `threeWaveQb` are nowhere-vanishing on all of `ℝ × ℝ`. -/
theorem threeWave_ne_zero (p : ℝ × ℝ) : threeWaveQ p ≠ 0 ∧ threeWaveQb p ≠ 0 := by
  have hq : threeWaveQ p ≠ 0 := fun h0 ↦ by
    have h1 := norm_planeMode 1 2 p; have h2 := norm_planeMode 2 5 p
    have h3 : ‖(3 : ℂ) * planeMode 3 10 p‖ = 3 := by rw [norm_mul, norm_planeMode]; norm_num
    have htri1 := norm_add_le (threeWaveQ p) (-(planeMode 1 2 p + planeMode 2 5 p))
    have htri2 := norm_add_le (planeMode 1 2 p) (planeMode 2 5 p)
    have hsum : threeWaveQ p + -(planeMode 1 2 p + planeMode 2 5 p) = 3 * planeMode 3 10 p := by
      rw [threeWaveQ_eq, modeSum]; norm_num; ring
    rw [hsum, h0, norm_zero, norm_neg, h3] at htri1; rw [h1, h2] at htri2; linarith
  exact ⟨hq, threeWaveQb_apply p ▸ star_ne_zero.mpr hq⟩

/-- Shifted-parity conjugacy around `(0, 0)` holds for `(threeWaveQ, threeWaveQb)`. -/
theorem isParityConjugatePair_threeWave : IsParityConjugatePair 0 0 threeWaveQ threeWaveQb := by
  rw [threeWaveQ_eq, threeWaveQb_eq]; exact isParityConjugatePair_modeSum 1 1 3
/-- `(threeWaveQ, threeWaveQb)` is a global classical solution of the modified AKNS system with
constant potential derivative `V'(ρ) = 1`. -/
theorem isMaknsSolution_threeWave : IsMaknsSolution (fun _ ↦ 1) threeWaveQ threeWaveQb := by
  rw [threeWaveQ_eq, threeWaveQb_eq]; exact isMaknsSolution_modeSum 1 1 3

private lemma planeMode_int_periodic (n : ℤ) (ω x t : ℝ) :
    planeMode (n : ℝ) ω (x + 2 * Real.pi, t) = planeMode (n : ℝ) ω (x, t) := by
  rw [planeMode, planeMode, show I * (((n : ℝ) : ℂ) * ↑(x + 2 * Real.pi) - (ω : ℂ) * ↑t) =
    I * (((n : ℝ) : ℂ) * ↑x - (ω : ℂ) * ↑t) + (n : ℂ) * (2 * ↑Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Spatial `2π`-periodicity of `threeWaveQ`. -/
theorem threeWaveQ_periodic_two_pi (x t : ℝ) :
    threeWaveQ (x + 2 * Real.pi, t) = threeWaveQ (x, t) := by
  have h1 := planeMode_int_periodic 1 2 x t; have h2 := planeMode_int_periodic 2 5 x t
  have h3 := planeMode_int_periodic 3 10 x t; norm_num at h1 h2 h3
  rw [threeWaveQ_eq, modeSum, modeSum]; norm_num [h1, h2, h3]
/-- Spatial `2π`-periodicity of `threeWaveQb`. -/
theorem threeWaveQb_periodic_two_pi (x t : ℝ) :
    threeWaveQb (x + 2 * Real.pi, t) = threeWaveQb (x, t) := by
  rw [threeWaveQb_apply, threeWaveQb_apply, threeWaveQ_periodic_two_pi]

private lemma partialX_periodic_of_contDiff {f : ℝ × ℝ → ℂ} {P : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hper : ∀ x t : ℝ, f (x + P, t) = f (x, t)) (x t : ℝ) :
    partialX f (x + P, t) = partialX f (x, t) := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (y, t)) (partialX f (x + P, t)) (x + P) := by
    rw [partialX_apply]; exact (differentiableAt_x_of_contDiff hf (x + P, t)).hasDerivAt
  have hc := (hd.scomp x (show HasDerivAt (fun y : ℝ ↦ y + P) 1 x by
    simpa using (hasDerivAt_id x).add_const P)).deriv
  rw [show ((fun y : ℝ ↦ f (y, t)) ∘ fun y : ℝ ↦ y + P) = fun y : ℝ ↦ f (y, t) from
    funext fun y ↦ hper y t, one_smul, ← partialX_apply f (x, t)] at hc; exact hc.symm
private lemma partialX_iter_periodic {f : ℝ × ℝ → ℂ} {P : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hper : ∀ x t : ℝ, f (x + P, t) = f (x, t))
    (m : ℕ) (x t : ℝ) : partialX^[m] f (x + P, t) = partialX^[m] f (x, t) := by
  induction m generalizing x t with
  | zero => exact hper x t
  | succ m ih =>
    rw [← px_iter f m, ← px_iter f m]; exact partialX_periodic_of_contDiff (cdX_iter hf m) ih x t
private lemma threeWave_anomaly_periodic (x t : ℝ) :
    deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x + 2 * Real.pi, t) =
      deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x, t) := by
  rw [deformationAnomalyX_apply, deformationAnomalyX_apply]; congr 1
  exact partialX_periodic_of_contDiff
    (contDiff_const.add (contDiff_threeWaveQb.mul contDiff_threeWaveQ))
    (fun y s ↦ by rw [threeWaveQb_periodic_two_pi, threeWaveQ_periodic_two_pi]) x t

/-- Spatial `2π`-periodicity makes `q4aFlux` vanish across `[0, 2π]` on `threeWave`. -/
theorem q4aFlux_threeWave_periodic (t : ℝ) :
    q4aFlux (fun _ ↦ 1) threeWaveQ threeWaveQb (2 * Real.pi, t) =
      q4aFlux (fun _ ↦ 1) threeWaveQ threeWaveQb (0, t) := by
  have h0 : 0 + 2 * Real.pi = 2 * Real.pi := zero_add _
  have hq := fun m ↦
    h0 ▸ partialX_iter_periodic contDiff_threeWaveQ threeWaveQ_periodic_two_pi m 0 t
  have hqb := fun m ↦
    h0 ▸ partialX_iter_periodic contDiff_threeWaveQb threeWaveQb_periodic_two_pi m 0 t
  have hX : deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (2 * Real.pi, t) =
      deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (0, t) :=
    h0 ▸ threeWave_anomaly_periodic 0 t
  have hq0 := hq 0; have hq1 := hq 1; have hqb0 := hqb 0; have hqb1 := hqb 1
  simp only [Function.iterate_zero, id_eq, Function.iterate_one] at hq0 hq1 hqb0 hqb1
  rw [q4aFlux_apply, q4aFlux_apply, hq0, hq1, hq 2, hq 3, hq 4, hqb0, hqb1, hqb 2, hqb 3, hqb 4, hX]

private noncomputable def fMode (n : ℤ) (x : ℝ) : ℂ := Complex.exp ((n : ℂ) * I * x)
private lemma cont_fMode (n : ℤ) : Continuous (fMode n) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private lemma integral_exp_int_mul_I (n : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), fMode n x) = if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [fMode]
  · simp only [hn, ↓reduceIte]; let c : ℂ := (n : ℂ) * I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    let F : ℝ → ℂ := fun x ↦ Complex.exp (c * x) / c
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (fMode n x) x := fun x _ ↦ by
      have hid : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul c
      have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y)) (c * Complex.exp (c * x)) x := by
        simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp (c * x)).scomp x hid
      simpa [F, fMode, c, mul_div_cancel_left₀ _ hc] using he.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_fMode n).intervalIntegrable _ _)]
    simp [F, show c * (2 * Real.pi : ℂ) = (n : ℂ) * (2 * ↑Real.pi * I) by dsimp [c]; ring,
      Complex.exp_int_mul_two_pi_mul_I]
private lemma integral_add_fMode {g : ℝ → ℂ} (hg : Continuous g) (c : ℂ) {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (g x + c * fMode n x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  have hcf : Continuous fun x ↦ c * fMode n x := continuous_const.mul (cont_fMode n)
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hcf.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_exp_int_mul_I n]; simp [hn]
private noncomputable def chi3Surf (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (-3 : ℂ) * (qb z * partialX q z * deformationAnomalyX (fun _ ↦ 1) q qb z) + (qb z * q z) ^ 3 +
    (qb z * q z) * partialX^[2] (fun w ↦ qb w * q w) z -
    (1 / 2 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2
private lemma chi3_linear_potential_decomp {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (p : ℝ × ℝ) :
    -8 * chiSeq (fun _ ↦ 1) q qb 3 p = partialX (chi3Surf q qb) p +
      3 * (partialX qb p * partialX q p * deformationAnomalyX (fun _ ↦ 1) q qb p) := by
  let ρ : ℝ × ℝ → ℂ := fun w ↦ qb w * q w
  let X : ℝ × ℝ → ℂ := deformationAnomalyX (fun _ ↦ 1) q qb
  have hdec := chiSeq_three_anomaly_decomp (V' := fun _ ↦ 1) hq hqb contDiff_const p
  have hX_eq : ∀ z : ℝ × ℝ, X z = -partialX ρ z := fun z ↦ by
    dsimp only [X, ρ]; rw [deformationAnomalyX_apply, partialX_add (differentiableAt_const _)
      ((differentiableAt_x_of_contDiff hqb z).fun_mul (differentiableAt_x_of_contDiff hq z)),
      partialX_const, zero_add]
  have hfn2 : partialX X = fun z ↦ -partialX^[2] ρ z :=
    funext fun z ↦ by rw [funext hX_eq, partialX_neg, px_px]
  have hrho_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := hqb.mul hq
  have hX_cd : ContDiff ℝ (⊤ : ℕ∞) X :=
    contDiff_deformationAnomalyX hq hqb (V' := fun _ ↦ 1) contDiff_const
  have hs : chi3Surf q qb = fun z ↦ (-3 : ℂ) * (qb z * partialX q z * X z) + ρ z ^ 3 +
      ρ z * partialX^[2] ρ z - (1 / 2 : ℂ) * partialX ρ z ^ 2 := rfl
  have hsurf_dx : partialX (chi3Surf q qb) p =
      -3 * partialX (fun z ↦ qb z * partialX q z * X z) p +
        3 * ρ p ^ 2 * partialX ρ p + ρ p * partialX^[3] ρ p := by
    rw [hs]
    simp (discharger := repeat (first
        | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
        | apply daP | apply daX | apply cdXS | apply cdX | apply cdT)) only
      [partialX_sub, partialX_add, partialX_const_mul, partialX_mul, px_sq, px_cube, px_iter,
        px_px]
    ring
  dsimp only [X] at hdec hsurf_dx hfn2 hX_eq ⊢
  rw [hdec, hsurf_dx, hfn2, partialX_neg, px_iter, hX_eq p]; dsimp only [ρ]; ring

private lemma integral_threeWave_bulk_pi_div_four :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      partialX threeWaveQb (x, Real.pi / 4) * partialX threeWaveQ (x, Real.pi / 4) *
        deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x, Real.pi / 4)) =
      48 * Real.pi := by
  let t₁ : ℝ := Real.pi / 4; have hq := contDiff_threeWaveQ; have hqb := contDiff_threeWaveQb
  let a2 : ℂ := Complex.exp (-I * (((5 : ℝ) : ℂ) * (t₁ : ℂ)))
  have ha2_ne : a2 ≠ 0 := Complex.exp_ne_zero _
  have ha1 : Complex.exp (-I * (((2 : ℝ) : ℂ) * (t₁ : ℂ))) = -I := by
    rw [show -I * (((2 : ℝ) : ℂ) * (t₁ : ℂ)) = -↑Real.pi / 2 * I by dsimp [t₁]; push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have ha3 : Complex.exp (-I * (((10 : ℝ) : ℂ) * (t₁ : ℂ))) = -I := by
    rw [show -I * (((10 : ℝ) : ℂ) * (t₁ : ℂ)) = -↑Real.pi / 2 * I + ((-1 : ℤ) : ℂ) *
      (2 * ↑Real.pi * I) by dsimp [t₁]; push_cast; ring, Complex.exp_add,
      Complex.exp_neg_pi_div_two_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have ha2_sq : a2 ^ 2 = -I := by
    dsimp [a2]; rw [sq, ← Complex.exp_add]; convert ha3 using 2; push_cast; ring
  have ha2_pow4 : a2 ^ 4 = -1 := by
    rw [show a2 ^ 4 = (a2 ^ 2) ^ 2 by ring, ha2_sq]
    ring_nf; simp only [Complex.I_sq]
  let A1 : ℂ := 2 * I * a2 - 18 * I * a2⁻¹; let Am1 : ℂ := -2 * I * a2⁻¹ + 18 * I * a2
  let B1 : ℂ := a2 - 3 * a2⁻¹; let Bm1 : ℂ := a2⁻¹ - 3 * a2
  have hbulk_fourier : ∀ x : ℝ, partialX threeWaveQb (x, t₁) * partialX threeWaveQ (x, t₁) *
      deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x, t₁) =
      24 + (54 * I) * fMode (-4) x + (6 * I * Am1 + 9 * Bm1) * fMode (-3) x +
        (516 * I + Am1 * Bm1) * fMode (-2) x + (86 * Bm1 + 6 * I * A1 + 9 * B1) * fMode (-1) x +
        (86 * B1 - 6 * I * Am1 + 9 * Bm1) * fMode 1 x + (-516 * I + A1 * B1) * fMode 2 x +
        (-6 * I * A1 + 9 * B1) * fMode 3 x + (-54 * I) * fMode 4 x := fun x ↦ by
    let E : ℂ := Complex.exp (I * x); have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
    have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hfM_pos (k : ℕ) : fMode (k : ℤ) x = E ^ k := by
      dsimp [fMode, E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hfM_neg (k : ℕ) : fMode (-(k : ℤ)) x = (E⁻¹) ^ k := by
      dsimp [fMode, E]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp_pos (k : ℕ) (ω : ℝ) : planeMode (k : ℝ) ω (x, t₁) =
        Complex.exp (-I * ((ω : ℂ) * t₁)) * E ^ k := by
      dsimp [E]; rw [planeMode, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm1 : planeMode 1 2 (x, t₁) = -I * E := by
      simpa only [Nat.cast_one, pow_one, ha1] using hp_pos 1 2
    have hm2 : planeMode 2 5 (x, t₁) = a2 * E ^ 2 := by simpa only [Nat.cast_ofNat] using hp_pos 2 5
    have hm3 : planeMode 3 10 (x, t₁) = -I * E ^ 3 := by
      simpa only [Nat.cast_ofNat, ha3] using hp_pos 3 10
    have hqx : partialX threeWaveQ (x, t₁) = E + 2 * I * a2 * E ^ 2 + 9 * E ^ 3 := by
      have h1 := partialX_iter_modeSum 1 1 1 3 1 (x, t₁); simp only [Function.iterate_one] at h1
      rw [threeWaveQ_eq, h1]; norm_num [hm1, hm2, hm3]
      ring_nf; simp only [Complex.I_sq]; ring
    have hqbx : partialX threeWaveQb (x, t₁) = E⁻¹ - 2 * I * a2⁻¹ * (E⁻¹) ^ 2 + 9 * (E⁻¹) ^ 3 := by
      have h1 := partialX_iter_modeSum (-1) 1 1 3 1 (x, t₁); simp only [Function.iterate_one] at h1
      rw [threeWaveQb_eq, h1]; norm_num [← planeMode_neg_inv]
      rw [planeMode_neg_inv 1 2, planeMode_neg_inv 2 5, planeMode_neg_inv 3 10, hm1, hm2, hm3]
      norm_num; field_simp [hE_ne, ha2_ne, hI_ne]
      ring_nf; simp only [Complex.I_sq]; ring
    have hqbx_qx : partialX threeWaveQb (x, t₁) * partialX threeWaveQ (x, t₁) =
        86 + A1 * E + Am1 * E⁻¹ + 9 * E ^ 2 + 9 * (E⁻¹) ^ 2 := by
      rw [hqbx, hqx]; dsimp only [A1, Am1]; field_simp [hE_ne, ha2_ne]
      ring_nf; simp only [Complex.I_sq]; ring
    have hX_simp : deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x, t₁) =
        B1 * E + Bm1 * E⁻¹ - 6 * I * E ^ 2 + 6 * I * (E⁻¹) ^ 2 := by
      rw [deformationAnomalyX_apply, partialX_add (differentiableAt_const _)
          ((differentiableAt_x_of_contDiff hqb (x, t₁)).fun_mul
            (differentiableAt_x_of_contDiff hq (x, t₁))), partialX_const, zero_add,
        partialX_mul (differentiableAt_x_of_contDiff hqb (x, t₁))
          (differentiableAt_x_of_contDiff hq (x, t₁)), hqbx, hqx, congrFun threeWaveQ_eq (x, t₁),
        congrFun threeWaveQb_eq (x, t₁), modeSum, modeSum]; norm_num
      rw [planeMode_neg_inv 1 2, planeMode_neg_inv 2 5, planeMode_neg_inv 3 10, hm1, hm2, hm3]
      dsimp only [B1, Bm1]; field_simp [hE_ne, ha2_ne, hI_ne]
      ring_nf; simp only [i3, Complex.I_sq]; ring
    have hc0 : A1 * Bm1 + Am1 * B1 = 24 := by
      dsimp only [A1, Am1, B1, Bm1]; field_simp [ha2_ne]; ring_nf; rw [ha2_pow4, ha2_sq]
      ring
    rw [hqbx_qx, hX_simp, ← hc0, show (-4 : ℤ) = -(4 : ℕ) by rfl, show (-3 : ℤ) = -(3 : ℕ) by rfl,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, show (-1 : ℤ) = -(1 : ℕ) by rfl,
      show (1 : ℤ) = (1 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl,
      show (4 : ℤ) = (4 : ℕ) by rfl, hfM_neg 4, hfM_neg 3, hfM_neg 2, hfM_neg 1,
      hfM_pos 1, hfM_pos 2, hfM_pos 3, hfM_pos 4]; field_simp [hE_ne]; ring
  change (∫ x in (0 : ℝ)..(2 * Real.pi), partialX threeWaveQb (x, t₁) *
    partialX threeWaveQ (x, t₁) *
    deformationAnomalyX (fun _ ↦ 1) threeWaveQ threeWaveQb (x, t₁)) = _
  simp only [hbulk_fourier]
  repeat rw [integral_add_fMode (by
    repeat (first
      | apply Continuous.add | apply Continuous.mul | apply continuous_const | apply cont_fMode))
    _ (by decide)]
  simp; ring

private lemma ii_slice {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ f (x, t)) MeasureTheory.volume 0 (2 * Real.pi) :=
  (hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

/-- Counterexample on the `2π`-periodic smooth solution `(threeWaveQ, threeWaveQb)` for `V' = 1`
at `t₁ = π / 4`: the spatial flux `q4aFlux` is `2π`-periodic, `∫₀^{2π} χ_3 dx = -18 π ≠ 0`, and
the `i / 2` density prefactor (`2 * q4aDensity`) fails to match `-8 ∫₀^{2π} χ_3 dx`. -/
theorem erratum_charge4a_prefactor_counterexample :
    let t₁ : ℝ := Real.pi / 4;
    q4aFlux (fun _ ↦ 1) threeWaveQ threeWaveQb (2 * Real.pi, t₁) =
        q4aFlux (fun _ ↦ 1) threeWaveQ threeWaveQb (0, t₁) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), chiSeq (fun _ ↦ 1) threeWaveQ threeWaveQb 3 (x, t₁)) ≠ 0 ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
          partialT (fun z ↦ 2 * q4aDensity threeWaveQ threeWaveQb z) (x, t₁)) ≠ -8 *
        ∫ x in (0 : ℝ)..(2 * Real.pi), chiSeq (fun _ ↦ 1) threeWaveQ threeWaveQb 3 (x, t₁) := by
  intro t₁; have hflux := q4aFlux_threeWave_periodic t₁
  have hq := contDiff_threeWaveQ; have hqb := contDiff_threeWaveQb
  have hrho_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ threeWaveQb z * threeWaveQ z) := hqb.mul hq
  have hX_cd := contDiff_deformationAnomalyX hq hqb (V' := fun _ ↦ 1) contDiff_const
  have hsurf_cd : ContDiff ℝ (⊤ : ℕ∞) (chi3Surf threeWaveQ threeWaveQb) := by
    unfold chi3Surf
    repeat (first
      | assumption | apply cdC | apply cdA | apply cdS | apply cdM
      | apply cdXS | apply cdX)
  have hrho_per : ∀ x s : ℝ, threeWaveQb (x + 2 * Real.pi, s) * threeWaveQ (x + 2 * Real.pi, s) =
      threeWaveQb (x, s) * threeWaveQ (x, s) := fun x s ↦ by
    rw [threeWaveQb_periodic_two_pi, threeWaveQ_periodic_two_pi]
  have hsurf_eq : chi3Surf threeWaveQ threeWaveQb (2 * Real.pi, t₁) =
      chi3Surf threeWaveQ threeWaveQb (0, t₁) := by
    have hqx := partialX_periodic_of_contDiff hq threeWaveQ_periodic_two_pi 0 t₁
    have hr1 := partialX_periodic_of_contDiff hrho_cd hrho_per 0 t₁
    have hr2 := partialX_iter_periodic hrho_cd hrho_per 2 0 t₁
    have hqb0 := threeWaveQb_periodic_two_pi 0 t₁; have hq0 := threeWaveQ_periodic_two_pi 0 t₁
    have hx0 := threeWave_anomaly_periodic 0 t₁; simp only [zero_add] at hqx hr1 hr2 hqb0 hq0 hx0
    unfold chi3Surf; rw [hqb0, hq0, hqx, hx0, hr2, hr1]
  have hint_surf :
      (∫ x in (0 : ℝ)..(2 * Real.pi), partialX (chi3Surf threeWaveQ threeWaveQb) (x, t₁)) = 0 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
        (fun y ↦ chi3Surf threeWaveQ threeWaveQb (y, t₁))
        (partialX (chi3Surf threeWaveQ threeWaveQb) (x, t₁)) x := fun x _ ↦ by
      rw [partialX_apply]; exact (differentiableAt_x_of_contDiff hsurf_cd (x, t₁)).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii_slice (cdX hsurf_cd) t₁),
      hsurf_eq, sub_self]
  have hint_chi : -8 * (∫ x in (0 : ℝ)..(2 * Real.pi),
      chiSeq (fun _ ↦ 1) threeWaveQ threeWaveQb 3 (x, t₁)) = 144 * Real.pi := by
    rw [← intervalIntegral.integral_const_mul,
      funext fun x ↦ chi3_linear_potential_decomp hq hqb (x, t₁),
      intervalIntegral.integral_add (ii_slice (cdX hsurf_cd) t₁)
        (ii_slice (contDiff_const.mul (((cdX hqb).mul (cdX hq)).mul hX_cd)) t₁),
      hint_surf, zero_add, intervalIntegral.integral_const_mul,
      integral_threeWave_bulk_pi_div_four]; ring
  have hchi_ne : (∫ x in (0 : ℝ)..(2 * Real.pi),
      chiSeq (fun _ ↦ 1) threeWaveQ threeWaveQb 3 (x, t₁)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hint_chi; exact absurd hint_chi.symm
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  refine ⟨hflux, hchi_ne, ?_⟩
  have hbal := makns_charge4a_flux_balance (V' := fun _ ↦ 1)
    hq hqb contDiff_const isMaknsSolution_threeWave 0 (2 * Real.pi) t₁
  rw [hflux, sub_self, add_zero] at hbal
  simp only [partialT_const_mul, intervalIntegral.integral_const_mul, hbal]
  exact fun heq ↦ hchi_ne ((mul_eq_zero.mp (show (-8 : ℂ) * _ = 0 by
    linear_combination heq)).resolve_left (by norm_num))

/-! ### Discrepancy 5: Fifth-Order Spatial Potential `χ₄ˣ` (`chi4x`) -/

/-- Un-repaired spatial potential `χ₄ˣ` omitting `-5 (q̄ q)² (1 + (1 / 2) V'') ∂ₓ(q̄ q)` inside
`(i / 16) { … }`. -/
noncomputable def chi4xPaper (V' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (I / 16 : ℂ) * (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
    6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z + 4 * qb z * partialX q z *
    partialX (deformationAnomalyX V' q qb) z - 4 * partialX (fun w ↦ qb w * partialX q w) z *
    deformationAnomalyX V' q qb z - partialX (fun w ↦ qb w * q w) z *
    partialX (deformationAnomalyX V' q qb) z + partialX^[2] (fun w ↦ qb w * q w) z *
    deformationAnomalyX V' q qb z + qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
    ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) * (-6 * partialX (fun w ↦ qb w * partialX^[2] q w)
      z + 4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
      partialX^[3] (fun w ↦ qb w * q w) z))
/-- Function-level unfolding of `chi4xPaper`. -/
theorem chi4xPaper_def (V' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : chi4xPaper V' Z₁ q qb = fun z ↦
    (I / 16 : ℂ) * (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
      6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z + 4 * qb z * partialX q z *
      partialX (deformationAnomalyX V' q qb) z - 4 * partialX (fun w ↦ qb w * partialX q w) z *
      deformationAnomalyX V' q qb z - partialX (fun w ↦ qb w * q w) z *
      partialX (deformationAnomalyX V' q qb) z + partialX^[2] (fun w ↦ qb w * q w) z *
      deformationAnomalyX V' q qb z + qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
      ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) * (-6 *
        partialX (fun w ↦ qb w * partialX^[2] q w) z + 4 *
        partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
        partialX^[3] (fun w ↦ qb w * q w) z)) := (rfl)
/-- Pointwise evaluation of `chi4xPaper`. -/
@[simp] theorem chi4xPaper_apply (V' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    chi4xPaper V' Z₁ q qb z = (I / 16 : ℂ) * (Z₁ (qb z * q z) * (q z * partialX qb z - qb z *
      partialX q z) + 6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z + 4 * qb z *
      partialX q z * partialX (deformationAnomalyX V' q qb) z - 4 *
      partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
      partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
      partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z + qb z * q z *
      partialX^[2] (deformationAnomalyX V' q qb) z - ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
      (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z + 4 *
        partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
        partialX^[3] (fun w ↦ qb w * q w) z)) := (rfl)

/-- Counterexample on `(twoWaveQ, twoWaveQb)` for `V(ρ) = ρ` (`V' = 1`, `V'' = 0`),
`Z(ρ) = ρ³`, and `Z₁(ρ) = 3 ρ²` at `p₀ = (π / 2, 0)` disproving
`χ_4 = ∂ₓ chi4xPaper + (1 / 16) ∂ₜ Z(q̄ q) + β₁` (the omitted term evaluates to `-50 i ≠ 0`). -/
theorem erratum_chi4xt_counterexample :
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0);
    let Z : ℂ → ℂ := fun ρ ↦ ρ ^ 3; let Z₁ : ℂ → ℂ := fun ρ ↦ 3 * ρ ^ 2;
    (∀ ρ : ℂ, HasDerivAt Z (Z₁ ρ) ρ) ∧ (∀ ρ : ℂ, HasDerivAt Z₁ (6 * ρ * ((0 : ℂ) / 2 + 1)) ρ) ∧
      chiSeq (fun _ ↦ 1) twoWaveQ twoWaveQb 4 p₀ ≠
        partialX (chi4xPaper (fun _ ↦ 1) Z₁ twoWaveQ twoWaveQb) p₀ +
          (1 / 16 : ℂ) * partialT (fun z ↦ Z (twoWaveQb z * twoWaveQ z)) p₀ +
          beta1 (fun _ ↦ 1) twoWaveQ twoWaveQb p₀ := by
  intro p₀ Z Z₁
  have hZ : ∀ ρ : ℂ, HasDerivAt Z (Z₁ ρ) ρ := fun ρ ↦ by
    dsimp only [Z, Z₁]; convert hasDerivAt_pow 3 ρ using 1
  have hZ₁ : ∀ ρ : ℂ, HasDerivAt Z₁ (6 * ρ * ((0 : ℂ) / 2 + 1)) ρ := fun ρ ↦ by
    dsimp only [Z₁]; convert (hasDerivAt_pow 2 ρ).const_mul 3 using 1; push_cast; ring
  refine ⟨hZ, hZ₁, ?_⟩; have hp0 : p₀ = pZero := rfl; rw [hp0]
  have hq := contDiff_twoWaveQ; have hqb := contDiff_twoWaveQb
  have hXcd := contDiff_deformationAnomalyX hq hqb (V' := fun _ ↦ 1) contDiff_const
  have hrep := chiSeq_four_eq_xt (V' := fun _ ↦ 1) (V'' := fun _ ↦ 0) hq hqb contDiff_const
    (fun _ ↦ hasDerivAt_const _ _) (hZ (twoWaveQb pZero * twoWaveQ pZero))
    (hZ₁ (twoWaveQb pZero * twoWaveQ pZero)) isMaknsSolution_twoWave
  let diff4 : ℝ × ℝ → ℂ := fun z ↦ -(5 * I / 16 : ℂ) * ((twoWaveQb z * twoWaveQ z) ^ 2 *
    partialX (fun w ↦ twoWaveQb w * twoWaveQ w) z)
  have hsplit : chi4x (fun _ ↦ 1) (fun _ ↦ 0) Z₁ twoWaveQ twoWaveQb =
      fun z ↦ chi4xPaper (fun _ ↦ 1) Z₁ twoWaveQ twoWaveQb z + diff4 z := by
    ext z; rw [chi4x_apply, chi4xPaper_apply]; dsimp only [diff4]; ring
  have hpaper_cd : ContDiff ℝ (⊤ : ℕ∞) (chi4xPaper (fun _ ↦ 1) Z₁ twoWaveQ twoWaveQb) := by
    rw [chi4xPaper_def]; dsimp only [Z₁]
    repeat (first
      | assumption | apply cdC | apply cdA | apply cdS | apply cdM
      | apply cdXS | apply cdX)
  have hdiff_cd : ContDiff ℝ (⊤ : ℕ∞) diff4 :=
    cdM cdC (cdM ((hqb.mul hq).pow 2) (cdX (hqb.mul hq)))
  rw [hrep, hsplit, partialX_add (differentiableAt_x_of_contDiff hpaper_cd pZero)
    (differentiableAt_x_of_contDiff hdiff_cd pZero)]
  intro heq; have hdx_zero : partialX diff4 pZero = 0 := by linear_combination heq
  rcases rho_and_anomaly_pZero with ⟨hrho0, hrho1, hrho2, _, _⟩
  have drho := differentiableAt_x_of_contDiff (hqb.mul hq) pZero
  dsimp only [diff4] at hdx_zero; rw [partialX_const_mul,
    partialX_mul (drho.pow 2) (differentiableAt_x_of_contDiff (cdX (hqb.mul hq)) pZero),
    px_sq drho, px_px, hrho0, hrho1, hrho2] at hdx_zero
  have him := congrArg Complex.im hdx_zero; norm_num at him

/-! ### Discrepancy 6: Fifth-Order Anomaly `β₁` Prefactor (`anomaly11`) -/

/-- Counterexample on `(twoWaveQ, twoWaveQb)` for `V'(ρ) = 1 ≠ 0` at `p₀ = (π / 2, 0)` disproving
the `1 / 32` prefactor (missing `i`) in the `ℳ`-representation of `β₁`. -/
theorem erratum_anomaly11_prefactor_counterexample :
    let p₀ : ℝ × ℝ := (Real.pi / 2, 0);
    beta1 (fun _ ↦ 1) twoWaveQ twoWaveQb p₀ ≠
      (1 / 32 : ℂ) * (2 * twoWaveQb p₀ * twoWaveQ p₀ / 1 + 1) *
        (partialX (anomalyM twoWaveQ twoWaveQb) p₀ -
          I * partialT (fun z ↦ twoWaveQb z * partialX^[4] twoWaveQ z) p₀) := by
  intro p₀; have hp0 : p₀ = pZero := rfl; rw [hp0]
  have hrep := beta1_eq_anomalyM (V' := fun _ ↦ 1) (p := pZero)
    contDiff_twoWaveQ contDiff_twoWaveQb isMaknsSolution_twoWave one_ne_zero
  rcases twoWave_jet_pZero with ⟨hq0, _, _, _, hq4, hqb0, _, _, _, hqb4⟩
  have hb_val : beta1 (fun _ ↦ 1) twoWaveQ twoWaveQb pZero = -(165 / 8 : ℂ) := by
    rw [beta1_apply, hq0, hq4, hqb0, hqb4]
    ring_nf; simp only [i4, Complex.I_sq]; ring
  intro heq; let R : ℂ := (1 / 32 : ℂ) * (2 * twoWaveQb pZero * twoWaveQ pZero / 1 + 1) *
    (partialX (anomalyM twoWaveQ twoWaveQb) pZero -
      I * partialT (fun z ↦ twoWaveQb z * partialX^[4] twoWaveQ z) pZero)
  have hIR : beta1 (fun _ ↦ 1) twoWaveQ twoWaveQb pZero = I * R := by rw [hrep]; dsimp [R]; ring
  rw [hb_val, show R = -(165 / 8 : ℂ) by rw [← hb_val, heq]] at hIR
  have him := congrArg Complex.im hIR; norm_num at him

end Papers.arxiv_2203_14745
