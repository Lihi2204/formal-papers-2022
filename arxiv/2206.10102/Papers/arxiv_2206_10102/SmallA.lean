module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Polynomial.PolynomialLike.Straightening
public import Papers.arxiv_2206_10102.CPlane

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Extending Results to Small $a$, Overlapping Baby Mandelbrot Sets, and Main Theorem 2

Formalizes Section 5 (`arXiv:2206.10102v3`, `Boyd_Mitchell_arxiv_June_2023.tex`, $n \ge 11$,
$\frac{1}{10} \le a \le 1$ and the combined range $\frac{1}{10} \le a \le 4$) and Main Theorem 2
of Boyd and Mitchell for $R_{n,a,c}(z) = z^n + a / z^n + c$. All results in this module are
proved strictly under standard Lean axioms; Theorem 5.7,
Corollary 5.8, and Main Theorem 2 take the cited Douady–Hubbard Mandelbrot-like homeomorphism
theorem (`DouadyHubbardMandelbrotLikeHomeomorph`, Theorem 2.3) as an explicit hypothesis.
(In Equation (12) of Lemma 5.4, $c \pm \sqrt{a}$ appears once for the foci while the proof uses
$v_\pm = c \pm 2\sqrt{a}$.)
-/

public section
namespace Papers.arxiv_2206_10102
open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

/-- Tighter-radius open polar sector $\mathcal{U}'$ for Section 5. -/
noncomputable def setUp' (n : ℕ) (a : ℝ) : Set ℂ :=
  polarSector (4 / 5 * |a| ^ ((1 : ℝ) / n)) (5 / 4) (-Real.pi / (2 * n)) (Real.pi / (2 * n))
theorem setUp'_def (n : ℕ) (a : ℝ) : setUp' n a = polarSector
    (4 / 5 * |a| ^ ((1 : ℝ) / n)) (5 / 4) (-Real.pi / (2 * n)) (Real.pi / (2 * n)) := by rfl
/-- Closed polar sector $\overline{\mathcal{U}'}$ corresponding to `setUp' n a`. -/
noncomputable def closedSetUp' (n : ℕ) (a : ℝ) : Set ℂ :=
  closedPolarSector (4 / 5 * |a| ^ ((1 : ℝ) / n)) (5 / 4) (-Real.pi / (2 * n)) (Real.pi / (2 * n))
theorem closedSetUp'_def (n : ℕ) (a : ℝ) : closedSetUp' n a = closedPolarSector
    (4 / 5 * |a| ^ ((1 : ℝ) / n)) (5 / 4) (-Real.pi / (2 * n)) (Real.pi / (2 * n)) := by rfl
private lemma smallA_sector_params (n : ℕ) {a : ℝ} (ha : 0 < a) :
    4 / 5 * |a| ^ ((1 : ℝ) / n) = ‖(a : ℂ)‖ ^ ((1 : ℝ) / n) / (5 / 4) ∧
      -Real.pi / (2 * n) = sectorAngleLo n (a : ℂ) 0 ∧
      Real.pi / (2 * n) = sectorAngleHi n (a : ℂ) 0 :=
  ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; ring,
    by rw [sectorAngleLo_zero_right, Complex.arg_ofReal_of_nonneg ha.le, zero_sub],
    by rw [sectorAngleHi_zero_right, Complex.arg_ofReal_of_nonneg ha.le, zero_add]⟩
theorem setUp'_eq_genSectorU' (n : ℕ) {a : ℝ} (ha : 0 < a) :
    setUp' n a = genSectorU' n (5 / 4) (a : ℂ) 0 := by
  obtain ⟨hr, hlo, hhi⟩ := smallA_sector_params n ha; rw [setUp'_def, genSectorU'_def, hr, hlo, hhi]
theorem closedSetUp'_eq_genClosedSectorU' (n : ℕ) {a : ℝ} (ha : 0 < a) :
    closedSetUp' n a = genClosedSectorU' n (5 / 4) (a : ℂ) 0 := by
  obtain ⟨hr, hlo, hhi⟩ := smallA_sector_params n ha
  rw [closedSetUp'_def, genClosedSectorU'_def, hr, hlo, hhi]
/-- Image codomain $\mathcal{U} = R_{n,a,c}(\mathcal{U}')$ for the small-$a$ regime. -/
noncomputable def setUp (n : ℕ) (a : ℝ) (c : ℂ) : Set ℂ := genMcMullen n (a : ℂ) c '' setUp' n a
theorem setUp_def (n : ℕ) (a : ℝ) (c : ℂ) :
    setUp n a c = genMcMullen n (a : ℂ) c '' setUp' n a := by rfl
/-- Ellipse boundary curve $\mathcal{L}$ with foci $v_\pm = c \pm 2\sqrt{a}$. -/
noncomputable def ellipseSmallA (n : ℕ) (a : ℝ) (c : ℂ) : Set ℂ := genEllipseCurve n (5 / 4) a c
theorem ellipseSmallA_def (n : ℕ) (a : ℝ) (c : ℂ) :
    ellipseSmallA n a c = genEllipseCurve n (5 / 4) (a : ℂ) c := by rfl
/-- Open ellipse interior bounded by `ellipseSmallA n a c`. -/
noncomputable def ellipseInteriorSmallA (n : ℕ) (a : ℝ) (c : ℂ) : Set ℂ :=
  genEllipseInterior n (5 / 4) (a : ℂ) c
theorem ellipseInteriorSmallA_def (n : ℕ) (a : ℝ) (c : ℂ) :
    ellipseInteriorSmallA n a c = genEllipseInterior n (5 / 4) (a : ℂ) c := by rfl
/-- Parameter wedge $\mathcal{W}_{n,a} = \{u - 2\sqrt{a} \mid u \in \overline{\mathcal{U}'}\}$. -/
noncomputable def paramWedgeSmallA (n : ℕ) (a : ℝ) : Set ℂ :=
  (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' closedSetUp' n a
theorem paramWedgeSmallA_def (n : ℕ) (a : ℝ) :
    paramWedgeSmallA n a = (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' closedSetUp' n a := by rfl
theorem mem_paramWedgeSmallA_iff_critValPlus {n : ℕ} {a : ℝ} {c : ℂ} :
    c ∈ paramWedgeSmallA n a ↔ critValPlus (a : ℂ) c ∈ closedSetUp' n a := by
  rw [paramWedgeSmallA_def, mem_image]; exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by
    rwa [critValPlus_def, sub_add_cancel], fun hv ↦ ⟨_, hv, by rw [critValPlus_def]; ring⟩⟩
/-- Equation (13) characterization of `paramWedgeSmallA n a` for $n \ge 1$ and $a > 0$. -/
theorem mem_paramWedgeSmallA_iff_norm_arg {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {c : ℂ} :
    c ∈ paramWedgeSmallA n a ↔ 4 / 5 * a ^ ((1 : ℝ) / n) ≤ ‖critValPlus a c‖ ∧
      ‖critValPlus a c‖ ≤ 5 / 4 ∧ -Real.pi / (2 * n) ≤ (critValPlus a c).arg ∧
      (critValPlus a c).arg ≤ Real.pi / (2 * n) := by
  have hr₁ : 0 < 4 / 5 * |a| ^ ((1 : ℝ) / n) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne') _)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [mem_paramWedgeSmallA_iff_critValPlus, closedSetUp'_def, mem_closedPolarSector_iff_norm_arg hr₁
    (by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]; nlinarith [Real.pi_pos])
    (by rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)]; nlinarith [Real.pi_pos]), abs_of_pos ha]

/-! ### Lemmas 5.4 & 5.5 and Proposition 5.6: Polynomial-like structure for small $a$ -/

private lemma norm_ofReal_lt_five_fourths_pow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    ‖(a : ℂ)‖ < (5 / 4 : ℝ) ^ (2 * n) := by
  rw [Complex.norm_real, Real.norm_of_nonneg ha.1.le]
  exact ha.2.trans_lt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 5 / 4) (by omega))
theorem setUp_eq_genHalfEllipseU {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioc 0 1) (c : ℂ) :
    setUp n a c = genHalfEllipseU n (5 / 4) (a : ℂ) c := by
  rw [setUp_def, setUp'_eq_genSectorU' n ha.1]; exact image_genMcMullen_genSectorU' (by omega)
    (by norm_num) (Complex.ofReal_ne_zero.mpr ha.1.ne') (norm_ofReal_lt_five_fourths_pow hn ha) c 0
theorem closure_setUp'_eq_closedSetUp' {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    closure (setUp' n a) = closedSetUp' n a := by
  rw [setUp'_eq_genSectorU' n ha.1, closedSetUp'_eq_genClosedSectorU' n ha.1]
  exact closure_genSectorU'_eq_genClosedSectorU' (by omega) (by norm_num)
    (norm_ofReal_lt_five_fourths_pow hn ha) 0
private lemma sixteen_div_twentyFive_lt_innerRadius {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10) 1) : 16 / 25 < 4 / 5 * a ^ ((1 : ℝ) / n) := by
  have hpow : (4 / 5 : ℝ) ^ 11 < ((1 / 10 : ℝ) ^ ((1 : ℝ) / 11)) ^ 11 := by
    rw [← Real.rpow_natCast ((1 / 10 : ℝ) ^ ((1 : ℝ) / 11)) 11,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
  have h11 := lt_of_pow_lt_pow_left₀ 11 (by positivity) hpow
  have hmn := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn : (11 : ℝ) ≤ n))
  linarith [Real.rpow_le_rpow (by norm_num) ha.1 (by positivity : (0 : ℝ) ≤ 1 / n)]
private lemma re_gt_of_mem_closedSetUp' {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1)
    {z : ℂ} (hz : z ∈ closedSetUp' n a) : 791 / 1250 < z.re := by
  obtain ⟨r, ⟨hr₁, _⟩, θ, ⟨hθ₁, hθ₂⟩, rfl⟩ :=
    mem_closedPolarSector_iff.mp (closedSetUp'_def n a ▸ hz)
  rw [abs_of_pos (by linarith [ha.1] : 0 < a)] at hr₁; rw [neg_div] at hθ₁
  have hr_gt : 16 / 25 < r := (sixteen_div_twentyFive_lt_innerRadius hn ha).trans_le hr₁
  have hpi : Real.pi / (2 * n) < 3 / 20 := by
    linarith [Real.pi_lt_d2, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by exact_mod_cast (by omega : 22 ≤ 2 * n) : (22 : ℝ) ≤ 2 * n)]
  have hsq := pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith, by linarith⟩ : |θ| < 3 / 20)
    (abs_nonneg θ) (by norm_num : 2 ≠ 0)
  rw [sq_abs] at hsq; rw [re_polarMap]; nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
/-- **Lemma 5.4** (disc form): $\overline{\mathbb{D}}(0, 5/4) \subseteq
\mathrm{ellipseInteriorSmallA}(n, a, c)$. -/
theorem closedBall_subset_ellipseInteriorSmallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10) 1) {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) :
    closedBall (0 : ℂ) (5 / 4) ⊆ ellipseInteriorSmallA n a c := by
  intro z hz; rw [mem_closedBall_zero_iff] at hz
  rw [ellipseInteriorSmallA_def, mem_genEllipseInterior_iff]
  have hsqrt : ‖sqrtC (a : ℂ)‖ ≤ 1 := by
    rw [norm_sqrtC, Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.1])]
    exact Real.sqrt_le_one.mpr ha.2
  have hsub := norm_sub_le (critValPlus a c) ((4 : ℂ) * sqrtC a)
  rw [show critValPlus a c - (4 : ℂ) * sqrtC a = critValMinus a c by
    rw [critValMinus_def, critValPlus_def]; ring, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hsub
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) hn,
    show (0 : ℝ) ≤ ‖(a : ℂ)‖ / (5 / 4 : ℝ) ^ n by positivity,
    show (9 : ℝ) < 2 * (5 / 4 : ℝ) ^ 11 by norm_num,
    norm_sub_le z (critValMinus a c), norm_sub_le z (critValPlus a c)]
/-- **Lemma 5.4**: $\overline{\mathcal{U}'} \subseteq \mathrm{ellipseInteriorSmallA}(n, a, c)$. -/
theorem closure_setUp'_subset_ellipseInteriorSmallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10) 1) {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) :
    closure (setUp' n a) ⊆ ellipseInteriorSmallA n a c := by
  rw [closure_setUp'_eq_closedSetUp' (n := n) (by omega) ⟨by linarith [ha.1], ha.2⟩]
  exact Subset.trans (fun _ hz ↦ mem_closedBall_zero_iff.mpr
    (norm_mem_Icc_of_mem_closedPolarSector (by positivity) hz).2)
    (closedBall_subset_ellipseInteriorSmallA hn ha hv)
theorem setUp'_subset_ellipseInteriorSmallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) : setUp' n a ⊆ ellipseInteriorSmallA n a c :=
  subset_closure.trans (closure_setUp'_subset_ellipseInteriorSmallA hn ha hv)
private lemma two_mul_sqrt_one_tenth_bounds :
    (63 / 100 : ℝ) < 2 * Real.sqrt (1 / 10) ∧ 2 * Real.sqrt (1 / 10) < 791 / 1250 := by
  have hsq : (2 * Real.sqrt (1 / 10)) ^ 2 = 2 / 5 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨by nlinarith [show 0 ≤ 2 * Real.sqrt (1 / 10) by positivity],
    by nlinarith [show 0 ≤ 2 * Real.sqrt (1 / 10) by positivity]⟩
/-- **Lemma 5.5**: $\overline{\mathcal{U}'} \subseteq \mathcal{U}$. -/
theorem closure_setUp'_subset_setUp {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) : closure (setUp' n a) ⊆ setUp n a c := by
  have ha0 : 0 < a := by linarith [ha.1]
  rw [setUp_eq_genHalfEllipseU (n := n) (by omega) ⟨ha0, ha.2⟩ c]
  intro z hz; rw [mem_genHalfEllipseU_ofReal_iff (by norm_num) ha0]
  refine ⟨closure_setUp'_subset_ellipseInteriorSmallA hn ha hv hz, ?_⟩
  have hz_re := re_gt_of_mem_closedSetUp' hn ha
    (closure_setUp'_eq_closedSetUp' (n := n) (by omega) ⟨ha0, ha.2⟩ ▸ hz)
  have hc_re : c.re = (critValPlus a c).re - 2 * Real.sqrt a := by
    rw [critValPlus_def, sqrtC_ofReal_nonneg ha0.le]; simp
  linarith [(Complex.re_le_norm (critValPlus a c)).trans hv, Real.sqrt_le_sqrt ha.1,
    two_mul_sqrt_one_tenth_bounds.1]
theorem setUp'_subset_setUp {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1) {c : ℂ}
    (hv : ‖critValPlus a c‖ ≤ 5 / 4) : setUp' n a ⊆ setUp n a c :=
  subset_closure.trans (closure_setUp'_subset_setUp hn ha hv)
/-- **Proposition 5.6**: $R_{n,a,c} : \mathcal{U}' \to \mathcal{U}$ is degree-$2$
polynomial-like. -/
theorem isPolynomialLikeDegTwo_smallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) :
    Dynamics.IsPolynomialLikeDegTwo (genMcMullen n a c) (setUp' n a) (setUp n a c) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hcl := closure_setUp'_subset_setUp hn ha hv
  rw [setUp'_eq_genSectorU' n ha0, setUp_eq_genHalfEllipseU (n := n) (by omega) ⟨ha0, ha.2⟩ c]
    at hcl ⊢
  exact isPolynomialLikeDegTwo_genSectorU' (by omega) (by norm_num)
    (Complex.ofReal_ne_zero.mpr ha0.ne')
    (norm_ofReal_lt_five_fourths_pow (n := n) (by omega) ⟨ha0, ha.2⟩) c 0 hcl

/-! ### Section 5.2: Mandelbrot-like family, Theorem 5.7, and Corollary 5.8 on $[1/10, 1]$ -/

/-- Douady–Hubbard Mandelbrot-like family structure of `genMcMullen n a c` on `paramWedgeSmallA`. -/
theorem isMandelbrotLikeFamily_smallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Icc (1 / 10) 1) :
    Dynamics.IsMandelbrotLikeFamily (fun c z ↦ genMcMullen n a c z) (fun _ ↦ setUp' n a)
      (fun c ↦ setUp n a c) {c : ℂ | closure (setUp' n a) ⊆ setUp n a c} (paramWedgeSmallA n a)
      (fun _ ↦ critPt n a 0)
      (fun t ↦ polarRectBoundary (‖(a : ℂ)‖ ^ ((1 : ℝ) / n) / (5 / 4)) (5 / 4)
        (sectorAngleLo n (a : ℂ) 0) (sectorAngleHi n (a : ℂ) 0) t - 2 * sqrtC (a : ℂ)) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hW : ∀ c ∈ (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' genClosedSectorU' n (5 / 4) (a : ℂ) 0,
      closure (genSectorU' n (5 / 4) (a : ℂ) 0) ⊆ genHalfEllipseU n (5 / 4) (a : ℂ) c := by
    intro c hc; rw [← closedSetUp'_eq_genClosedSectorU' n ha0, ← paramWedgeSmallA_def] at hc
    rw [← setUp'_eq_genSectorU' n ha0, ← setUp_eq_genHalfEllipseU (n := n) (by omega) ⟨ha0, ha.2⟩ c]
    exact closure_setUp'_subset_setUp hn ha
      ((mem_paramWedgeSmallA_iff_norm_arg (by omega) ha0).mp hc).2.1
  have hfam := isMandelbrotLikeFamily_cplane_sector (by omega) (by norm_num : (0 : ℝ) < 5 / 4)
    (Complex.ofReal_ne_zero.mpr ha0.ne')
    (norm_ofReal_lt_five_fourths_pow (n := n) (by omega) ⟨ha0, ha.2⟩) 0 hW
  simp only [← setUp'_eq_genSectorU' n ha0, ← setUp_eq_genHalfEllipseU (n := n) (by omega)
    ⟨ha0, ha.2⟩, ← closedSetUp'_eq_genClosedSectorU' n ha0, ← paramWedgeSmallA_def, Nat.mul_zero]
    at hfam; exact hfam
/-- The $v_+$ baby Mandelbrot set in `paramWedgeSmallA n a` for Section 5. -/
noncomputable def babyMandelSmallAPlus (n : ℕ) (a : ℝ) : Set ℂ :=
  {c : ℂ | c ∈ paramWedgeSmallA n a ∧
    ∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ setUp' n a}
theorem babyMandelSmallAPlus_def (n : ℕ) (a : ℝ) : babyMandelSmallAPlus n a =
    {c : ℂ | c ∈ paramWedgeSmallA n a ∧
      ∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ setUp' n a} := by rfl
@[simp, grind =] theorem mem_babyMandelSmallAPlus_iff {n : ℕ} {a : ℝ} {c : ℂ} :
    c ∈ babyMandelSmallAPlus n a ↔ c ∈ paramWedgeSmallA n a ∧
      ∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ setUp' n a := by rfl
theorem babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus (n : ℕ) (a : ℝ) :
    babyMandelSmallAPlus n a ⊆ {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c} := fun _ hc ↦
  mem_filledJuliaSet_of_forall_mem_bounded (setUp'_def n a ▸ isBounded_polarSector)
    (fun hz ↦ ne_zero_of_mem_polarSector (by positivity) (setUp'_def n a ▸ hz) rfl) hc.2
theorem babyMandelSmallAPlus_subset_boundednessLocusC (n : ℕ) (a : ℝ) :
    babyMandelSmallAPlus n a ⊆ boundednessLocusC n a := fun _ hc ↦ mem_boundednessLocusC_iff.mpr
  (Or.inl (babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n a hc))
/-- **Theorem 5.7**: for $\frac{1}{10} \le a \le 1$ and $n \ge 11$, assuming Douady–Hubbard
Theorem 2.3 (`DouadyHubbardMandelbrotLikeHomeomorph`), `babyMandelSmallAPlus n a` is homeomorphic
to `Complex.mandelbrotSet`. -/
theorem nonempty_homeomorph_babyMandelSmallAPlus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10) 1) : Nonempty (babyMandelSmallAPlus n a ≃ₜ Complex.mandelbrotSet) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hcrit : ∀ c ∈ paramWedgeSmallA n a, critPt n (a : ℂ) 0 ∈ setUp' n a := fun _ _ ↦ by
    rw [setUp'_eq_genSectorU' n ha0]
    simpa using critPt_even_mem_genSectorU' (by omega) (by norm_num : (0 : ℝ) < 5 / 4)
      (Complex.ofReal_ne_zero.mpr ha0.ne')
      (norm_ofReal_lt_five_fourths_pow (n := n) (by omega) ⟨ha0, ha.2⟩) 0
  have heq : {c ∈ paramWedgeSmallA n a |
      ∀ m : ℕ, (genMcMullen n a c)^[m] (genMcMullen n a c (critPt n a 0)) ∈ setUp' n a} =
      babyMandelSmallAPlus n a := by
    ext c; simp only [mem_sep_iff, mem_babyMandelSmallAPlus_iff, show genMcMullen n (a : ℂ) c
      (critPt n (a : ℂ) 0) = critValPlus a c by
        simpa using genMcMullen_critPt_even (by omega : n ≠ 0) (a : ℂ) c 0]
  rw [← heq]
  exact DouadyHubbardMandelbrotLikeHomeomorph.nonempty_homeomorph_critVal hDH
    (isMandelbrotLikeFamily_smallA hn ha) hcrit
/-- Imaginary-axis reflected baby Mandelbrot set $(c \mapsto -\overline{c})(\mathcal{M}^+_{n,a})$
associated with $v_- = c - 2\sqrt{a}$ on $[\frac{1}{10}, 1]$. -/
noncomputable def babyMandelSmallAMinus (n : ℕ) (a : ℝ) : Set ℂ :=
  (fun c ↦ -starRingEnd ℂ c) '' babyMandelSmallAPlus n a
theorem babyMandelSmallAMinus_def (n : ℕ) (a : ℝ) :
    babyMandelSmallAMinus n a = (fun c ↦ -starRingEnd ℂ c) '' babyMandelSmallAPlus n a := by rfl
@[simp, grind =] theorem mem_babyMandelSmallAMinus_iff {n : ℕ} {a : ℝ} {c : ℂ} :
    c ∈ babyMandelSmallAMinus n a ↔ -starRingEnd ℂ c ∈ babyMandelSmallAPlus n a := by
  rw [babyMandelSmallAMinus_def, mem_image]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by simpa using hw, fun hc ↦ ⟨-starRingEnd ℂ c, hc, by simp⟩⟩
theorem babyMandelSmallAMinus_subset_filledJuliaSet_critValMinus {n : ℕ} (hodd : Odd n) {a : ℝ}
    (ha : 0 ≤ a) :
    babyMandelSmallAMinus n a ⊆ {c : ℂ | critValMinus a c ∈ filledJuliaSet n a c} := fun c hc ↦ by
  simpa using (critValMinus_mem_filledJuliaSet_neg_conj_iff hodd ha (c := -starRingEnd ℂ c)).mpr
    (babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n a
      (mem_babyMandelSmallAMinus_iff.mp hc))
theorem babyMandelSmallAMinus_subset_boundednessLocusC {n : ℕ} (hodd : Odd n) {a : ℝ}
    (ha : 0 ≤ a) : babyMandelSmallAMinus n a ⊆ boundednessLocusC n a := fun _ hc ↦
  mem_boundednessLocusC_iff.mpr
    (Or.inr (babyMandelSmallAMinus_subset_filledJuliaSet_critValMinus hodd ha hc))
/-- **Corollary 5.8**: reflected $v_-$ baby Mandelbrot homeomorphism on $[\frac{1}{10}, 1]$,
assuming Douady–Hubbard Theorem 2.3 (`DouadyHubbardMandelbrotLikeHomeomorph`). -/
theorem nonempty_homeomorph_babyMandelSmallAMinus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10) 1) : Nonempty (babyMandelSmallAMinus n a ≃ₜ Complex.mandelbrotSet) := by
  obtain ⟨hplus⟩ := nonempty_homeomorph_babyMandelSmallAPlus hDH hn ha
  let reflHomeo : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)
  exact ⟨(Homeomorph.setCongr (rfl : babyMandelSmallAMinus n a =
    reflHomeo '' babyMandelSmallAPlus n a)).trans ((reflHomeo.image _).symm.trans hplus)⟩

/-! ### Section 5.3: Centers, Proposition 5.9 overlap, and distinctness at the overlap parameter -/

/-- Center $c_+ = a^{1/(2n)} - 2\sqrt{a}$ of the $v_+$ baby Mandelbrot set. -/
noncomputable def babyMandelCenterPlus (n : ℕ) (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / (2 * n)) - 2 * Real.sqrt a
theorem babyMandelCenterPlus_def (n : ℕ) (a : ℝ) :
    babyMandelCenterPlus n a = a ^ ((1 : ℝ) / (2 * n)) - 2 * Real.sqrt a := by rfl
/-- Center $c_- = 2\sqrt{a} - a^{1/(2n)}$ of the reflected $v_-$ baby Mandelbrot set. -/
noncomputable def babyMandelCenterMinus (n : ℕ) (a : ℝ) : ℝ :=
  2 * Real.sqrt a - a ^ ((1 : ℝ) / (2 * n))
theorem babyMandelCenterMinus_def (n : ℕ) (a : ℝ) :
    babyMandelCenterMinus n a = 2 * Real.sqrt a - a ^ ((1 : ℝ) / (2 * n)) := by rfl
@[simp, grind =] theorem babyMandelCenterMinus_eq_neg (n : ℕ) (a : ℝ) :
    babyMandelCenterMinus n a = -babyMandelCenterPlus n a := by
  rw [babyMandelCenterMinus_def, babyMandelCenterPlus_def]; ring
private lemma critValPlus_babyMandelCenterPlus (n : ℕ) {a : ℝ} (ha : 0 < a) :
    critValPlus (a : ℂ) (babyMandelCenterPlus n a : ℂ) = critPt n (a : ℂ) 0 := by
  have hcp : critPt n (a : ℂ) 0 = ((a ^ ((1 : ℝ) / (2 * n)) : ℝ) : ℂ) := by
    rw [critPt_def, ite_eq_right (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.ofReal_log ha.le,
      show ((Real.log a : ℂ) + 2 * Real.pi * Complex.I * (0 : ℕ)) / (2 * n) =
        ((Real.log a * ((1 : ℝ) / (2 * n)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.rpow_def_of_pos ha]
  rw [critValPlus_def, babyMandelCenterPlus_def, sqrtC_ofReal_nonneg ha.le, hcp]; push_cast; ring
theorem genMcMullen_babyMandelCenterPlus_critPt_zero {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a) :
    genMcMullen n (a : ℂ) (babyMandelCenterPlus n a : ℂ) (critPt n (a : ℂ) 0) =
      critPt n (a : ℂ) 0 := by
  simpa only [mul_zero, critValPlus_babyMandelCenterPlus n ha] using
    genMcMullen_critPt_even hn (a : ℂ) (babyMandelCenterPlus n a : ℂ) 0
theorem babyMandelCenterPlus_mem_babyMandelSmallAPlus {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a ∈ Ioc 0 1) : (babyMandelCenterPlus n a : ℂ) ∈ babyMandelSmallAPlus n a := by
  have hn0 : n ≠ 0 := by omega
  have hcrit : critPt n (a : ℂ) 0 ∈ setUp' n a := by
    rw [setUp'_eq_genSectorU' n ha.1]; simpa using critPt_even_mem_genSectorU' hn0 (by norm_num)
      (Complex.ofReal_ne_zero.mpr ha.1.ne') (norm_ofReal_lt_five_fourths_pow hn ha) 0
  have hcv := critValPlus_babyMandelCenterPlus n ha.1
  have hfix : IsFixedPt (genMcMullen n (a : ℂ) (babyMandelCenterPlus n a : ℂ))
      (critPt n (a : ℂ) 0) := genMcMullen_babyMandelCenterPlus_critPt_zero hn0 ha.1
  have hcl := polarSector_subset_closedPolarSector (setUp'_def n a ▸ hcrit)
  exact ⟨mem_paramWedgeSmallA_iff_critValPlus.mpr (hcv ▸ closedSetUp'_def n a ▸ hcl),
    fun m ↦ by rw [hcv, hfix.iterate m]; exact hcrit⟩
theorem babyMandelCenterMinus_mem_babyMandelSmallAMinus {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a ∈ Ioc 0 1) : (babyMandelCenterMinus n a : ℂ) ∈ babyMandelSmallAMinus n a := by
  rw [mem_babyMandelSmallAMinus_iff, babyMandelCenterMinus_eq_neg, Complex.ofReal_neg, map_neg,
    Complex.conj_ofReal, neg_neg]
  exact babyMandelCenterPlus_mem_babyMandelSmallAPlus hn ha
/-- Exact overlap parameter $a = (1/4)^{n/(n-1)}$ of Proposition 5.9 where $c_+ = c_- = 0$. -/
noncomputable def overlapParamA (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ ((n : ℝ) / (n - 1))
theorem overlapParamA_def (n : ℕ) : overlapParamA n = (1 / 4 : ℝ) ^ ((n : ℝ) / (n - 1)) := by rfl
theorem overlapParamA_mem_Ioo {n : ℕ} (hn : 11 ≤ n) : overlapParamA n ∈ Ioo (1 / 10 : ℝ) 1 := by
  rw [overlapParamA_def]; have hn11 : (11 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpow : (1 / 10 : ℝ) ^ 10 < ((1 / 4 : ℝ) ^ ((11 : ℝ) / 10)) ^ 10 := by
    rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ ((11 : ℝ) / 10)) 10,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have hle_a := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (by rw [div_le_div_iff₀ hn1_pos (by norm_num)]; linarith : (n : ℝ) / (n - 1) ≤ 11 / 10)
  exact ⟨(lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow).trans_le hle_a, by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (div_pos (by linarith) hn1_pos)⟩
theorem overlapParamA_mem_Icc {n : ℕ} (hn : 11 ≤ n) : overlapParamA n ∈ Icc (1 / 10 : ℝ) 1 :=
  Ioo_subset_Icc_self (overlapParamA_mem_Ioo hn)
private lemma overlapParamA_identities {n : ℕ} (hn : 2 ≤ n) :
    let a := overlapParamA n; let p := a ^ ((1 : ℝ) / (2 * n))
    0 < a ∧ a < 1 ∧ 2 * Real.sqrt a = p ∧ p ^ n = p / 2 ∧ a / p ^ n = p / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn]
  have ha_pos : 0 < overlapParamA n := overlapParamA_def n ▸ Real.rpow_pos_of_pos (by norm_num) _
  have ha_lt : overlapParamA n < 1 := by
    rw [overlapParamA_def]; simpa using Real.rpow_lt_rpow_of_exponent_gt
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) (div_pos hn_pos hn1_pos)
  have hquot : (overlapParamA n) ^ ((1 : ℝ) / (2 * n) - 1 / 2) = 2 := by
    rw [overlapParamA_def, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (n : ℝ) / (n - 1) * ((1 : ℝ) / (2 * n) - 1 / 2) = -1 / 2 by
        field_simp [hn_pos.ne', hn1_pos.ne']; ring,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  set a := overlapParamA n; set p := a ^ ((1 : ℝ) / (2 * n))
  have h2s : 2 * Real.sqrt a = p := by
    rw [Real.rpow_sub ha_pos, ← Real.sqrt_eq_rpow,
      div_eq_iff (Real.sqrt_pos.mpr ha_pos).ne'] at hquot; exact hquot.symm
  have hpn : p ^ n = Real.sqrt a := by
    dsimp [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, Real.sqrt_eq_rpow]
    congr 1; field_simp [hn_pos.ne']
  exact ⟨ha_pos, ha_lt, h2s, by linarith, by
    rw [hpn, show p / 2 = Real.sqrt a by linarith, div_eq_iff (Real.sqrt_pos.mpr ha_pos).ne']
    exact (Real.mul_self_sqrt ha_pos.le).symm⟩
theorem babyMandelCenterPlus_overlapParamA {n : ℕ} (hn : 2 ≤ n) :
    babyMandelCenterPlus n (overlapParamA n) = 0 := by
  rw [babyMandelCenterPlus_def, (overlapParamA_identities hn).2.2.1, sub_self]
theorem babyMandelCenterMinus_overlapParamA {n : ℕ} (hn : 2 ≤ n) :
    babyMandelCenterMinus n (overlapParamA n) = 0 := by
  rw [babyMandelCenterMinus_eq_neg, babyMandelCenterPlus_overlapParamA hn, neg_zero]
/-- For $n \ge 2$ and $a > 0$, $c_+ = c_-$ holds if and only if $a = (1/4)^{n/(n-1)}$. -/
theorem babyMandelCenterPlus_eq_babyMandelCenterMinus_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 < a) : babyMandelCenterPlus n a = babyMandelCenterMinus n a ↔ a = overlapParamA n := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ (babyMandelCenterPlus_overlapParamA hn).trans
    (babyMandelCenterMinus_overlapParamA hn).symm⟩
  rw [babyMandelCenterPlus_def, babyMandelCenterMinus_def] at heq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn]
  have hrpow : a ^ (-(((n : ℝ) - 1) / (2 * n))) = 2 := by
    rw [show -(((n : ℝ) - 1) / (2 * n)) = (1 : ℝ) / (2 * n) - 1 / 2 by
      field_simp [hn_pos.ne']; ring, Real.rpow_sub ha, ← Real.sqrt_eq_rpow,
      div_eq_iff (Real.sqrt_pos.mpr ha).ne']; linarith
  have hexp := congr_arg (fun x : ℝ ↦ x ^ (-((2 * (n : ℝ)) / ((n : ℝ) - 1)))) hrpow
  rwa [← Real.rpow_mul ha.le, show -(((n : ℝ) - 1) / (2 * n)) * -((2 * (n : ℝ)) / ((n : ℝ) - 1)) = 1
      by field_simp [hn_pos.ne', hn1_pos.ne'], Real.rpow_one,
    show -((2 * (n : ℝ)) / ((n : ℝ) - 1)) = (-2 : ℝ) * ((n : ℝ) / (n - 1)) by ring,
    Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num, ← overlapParamA_def]
    at hexp
/-- **Proposition 5.9** (center overlap): $0 \in \mathcal{M}^+_{n,a_*} \cap \mathcal{M}^-_{n,a_*}$
at $a_* = \mathrm{overlapParamA}(n)$. -/
theorem zero_mem_babyMandelSmallAPlus_inter_minus_overlapParamA {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℂ) ∈ babyMandelSmallAPlus n (overlapParamA n) ∩
      babyMandelSmallAMinus n (overlapParamA n) := by
  obtain ⟨ha_pos, ha_lt, _, _, _⟩ := overlapParamA_identities hn
  have hp := babyMandelCenterPlus_mem_babyMandelSmallAPlus (n := n) (by omega) ⟨ha_pos, ha_lt.le⟩
  have hm := babyMandelCenterMinus_mem_babyMandelSmallAMinus (n := n) (by omega) ⟨ha_pos, ha_lt.le⟩
  rw [babyMandelCenterPlus_overlapParamA hn, Complex.ofReal_zero] at hp
  rw [babyMandelCenterMinus_overlapParamA hn, Complex.ofReal_zero] at hm; exact ⟨hp, hm⟩
/-- **Proposition 5.9**: at $a = (1/4)^{n/(n-1)}$, the $v_+$ and $v_-$ baby Mandelbrot sets
overlap and share the origin as their common center. -/
theorem same_center_overlap_proposition {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) :
    overlapParamA n ∈ Icc (1 / 10 : ℝ) 1 ∧ babyMandelCenterPlus n (overlapParamA n) = 0 ∧
      babyMandelCenterMinus n (overlapParamA n) = 0 ∧
      (0 : ℂ) ∈ babyMandelSmallAPlus n (overlapParamA n) ∩
        babyMandelSmallAMinus n (overlapParamA n) ∧
      critValPlus (overlapParamA n) 0 ∈ filledJuliaSet n (overlapParamA n) 0 ∧
      critValMinus (overlapParamA n) 0 ∈ filledJuliaSet n (overlapParamA n) 0 := by
  have ha_icc := overlapParamA_mem_Icc hn
  have h0 := zero_mem_babyMandelSmallAPlus_inter_minus_overlapParamA (by omega : 2 ≤ n)
  exact ⟨ha_icc, babyMandelCenterPlus_overlapParamA (by omega),
    babyMandelCenterMinus_overlapParamA (by omega), h0,
    babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n _ h0.1,
    babyMandelSmallAMinus_subset_filledJuliaSet_critValMinus hodd (by linarith [ha_icc.1]) h0.2⟩
private lemma quadratic_binomial_le_pow {t : ℝ} (ht : 0 ≤ t) :
    ∀ n : ℕ, 1 + (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2 ≤ (1 + t) ^ n
  | 0 | 1 => by simp
  | m + 2 => by
    have h0 : 0 ≤ ((m : ℝ) + 1) * (m : ℝ) / 2 * t ^ 3 := by positivity
    have ih := mul_le_mul_of_nonneg_right (quadratic_binomial_le_pow ht (m + 1)) (by linarith :
      0 ≤ 1 + t)
    rw [← pow_succ] at ih; push_cast at ih ⊢
    linarith [show (1 + ((m : ℝ) + 1) * t + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 * t ^ 2) *
      (1 + t) = 1 + ((m : ℝ) + 1 + 1) * t + ((m : ℝ) + 1 + 1) *
      (((m : ℝ) + 1 + 1) - 1) / 2 * t ^ 2 + ((m : ℝ) + 1) * (m : ℝ) / 2 * t ^ 3 by ring]
private lemma laurent_sub_two_mul_ge {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    -(2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ u ^ n + 1 / u ^ n - 2 * u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hprod : 0 < (n : ℝ) * ((n : ℝ) - 1) :=
    mul_pos hn_pos (by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn])
  rcases le_or_gt u 1 with hu1 | hu1
  · have hun : 0 < u ^ n := pow_pos hu n
    linarith [neg_nonpos.mpr (div_nonneg zero_le_two hprod.le), show 0 ≤ u ^ n + 1 / u ^ n - 2 by
      rw [show u ^ n + 1 / u ^ n - 2 = (u ^ n - 1) ^ 2 / u ^ n by field_simp [hun.ne']; ring]
      positivity]
  · set t := u - 1; have ht : 0 ≤ t := by linarith
    rw [show u = 1 + t by ring]; have h1 := quadratic_binomial_le_pow ht n
    have ht_le : t / (1 + t) ≤ t := div_le_of_le_mul₀ (by linarith) ht (by nlinarith)
    have hb := one_add_mul_le_pow (a := -(t / (1 + t)))
      (by have : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith) n
    rw [show 1 + -(t / (1 + t)) = 1 / (1 + t) by field_simp [show (1 + t) ≠ 0 by linarith]; ring,
      one_div_pow] at hb
    have h2 : 1 - (n : ℝ) * t ≤ 1 / (1 + t) ^ n := by
      linarith [mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg (α := ℝ) n)]
    set A := (n : ℝ) * ((n : ℝ) - 1) / 2; have hA : 0 < A := half_pos hprod
    linarith [show 0 ≤ A * (t - 1 / A) ^ 2 by positivity,
      show A * (t - 1 / A) ^ 2 = A * t ^ 2 - 2 * t + 1 / A by field_simp [hA.ne']; ring,
      show -(1 / A) = -(2 / ((n : ℝ) * ((n : ℝ) - 1))) by dsimp [A]; field_simp [hprod.ne']]
private lemma iterate_genMcMullen_ofReal (n : ℕ) (a c x : ℝ) (m : ℕ) :
    (genMcMullen n (a : ℂ) (c : ℂ))^[m] (x : ℂ) =
      (((fun y : ℝ ↦ y ^ n + a / y ^ n + c)^[m] x : ℝ) : ℂ) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ← ih]; congr 1; rw [genMcMullen_def]; push_cast; rfl
/-- Even at the origin-overlap parameter `overlapParamA n`, the two baby Mandelbrot sets
`babyMandelSmallAPlus` and `babyMandelSmallAMinus` are distinct sets. -/
theorem babyMandelSmallAPlus_ne_babyMandelSmallAMinus_overlapParamA {n : ℕ} (hn : 11 ≤ n) :
    babyMandelSmallAPlus n (overlapParamA n) ≠ babyMandelSmallAMinus n (overlapParamA n) := by
  intro heq
  obtain ⟨ha_pos, ha_lt, h2s, hp_pow, ha_div_pn⟩ := overlapParamA_identities (n := n) (by omega)
  set a := overlapParamA n; set p := a ^ ((1 : ℝ) / (2 * n))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos ha_pos _
  have hp_lt1 : p < 1 := Real.rpow_lt_one ha_pos.le ha_lt (by positivity)
  have hn11 : (11 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcv_real : ∀ c : ℝ, critValPlus (a : ℂ) (c : ℂ) = ((c + p : ℝ) : ℂ) := fun c ↦ by
    rw [critValPlus_def, sqrtC_ofReal_nonneg ha_pos.le]; exact_mod_cast (by linarith [h2s])
  have hfeval : ∀ c u : ℝ, (p * u) ^ n + a / (p * u) ^ n + c =
      (p / 2) * (u ^ n + 1 / u ^ n) + c := fun c u ↦ by
    rw [mul_pow, ← div_div, ha_div_pn, hp_pow]; ring
  set s := 3 / (2 * (n : ℝ) * ((n : ℝ) - 1)); set c₁ : ℝ := -(p * s)
  have hs_lt : s < 1 / 5 := by
    dsimp [s]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hr₁_lt : 4 / 5 * a ^ ((1 : ℝ) / n) < p + c₁ := by
    rw [show 4 / 5 * a ^ ((1 : ℝ) / n) = 4 / 5 * p ^ 2 by
      dsimp [p]; rw [sq, ← Real.rpow_add ha_pos]; congr 2; ring]; dsimp [c₁]; nlinarith
  let f : ℝ → ℝ := fun x ↦ x ^ n + a / x ^ n + c₁
  have hmaps : ∀ x ∈ Icc (p + c₁) p, f x ∈ Icc (p + c₁) p := fun x ⟨hx1, hx2⟩ ↦ by
    set u := x / p; have hx_eq : x = p * u := (mul_div_cancel₀ x hp_pos.ne').symm
    have hu_ge : 1 - s ≤ u := by rw [le_div_iff₀ hp_pos]; dsimp [c₁] at hx1; linarith
    have hu_le1 : u ≤ 1 := (div_le_one hp_pos).mpr hx2
    have hu_pos : 0 < u := by linarith
    set y := u ^ n; have hy_pos : 0 < y := pow_pos hu_pos n
    have hy_ge : 1 - 3 / (2 * ((n : ℝ) - 1)) ≤ y := by
      have hbern := one_add_mul_le_pow (a := -s) (by linarith) n
      have hmul : (n : ℝ) * -s = -(3 / (2 * ((n : ℝ) - 1))) := by
        dsimp [s]; field_simp [hn_ne, hn1_pos.ne']
      linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s) hu_ge n,
        show (1 + -s) ^ n = (1 - s) ^ n by ring]
    have hy_20 : 17 / 20 ≤ y := by
      have h3 : 3 / (2 * ((n : ℝ) - 1)) ≤ 3 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h1y_sq : (1 - y) ^ 2 ≤ (3 / (2 * ((n : ℝ) - 1))) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hu_pos.le hu_le1)) (by linarith) 2
    have hlaur_eq : u ^ n + 1 / u ^ n - 2 = (1 - y) ^ 2 / y := by
      dsimp [y]; field_simp [hy_pos.ne']; ring
    have hlaur : u ^ n + 1 / u ^ n - 2 ≤ 2 * s := by
      rw [hlaur_eq, div_le_iff₀ hy_pos]
      have ht : (3 / (2 * ((n : ℝ) - 1))) ^ 2 ≤ 2 * s * (17 / 20) := by
        dsimp [s]; field_simp [hn_ne, hn1_pos.ne']; nlinarith
      exact h1y_sq.trans (ht.trans (mul_le_mul_of_nonneg_left hy_20 (by dsimp [s]; positivity)))
    have hfx : f x = p + c₁ + (p / 2) * (u ^ n + 1 / u ^ n - 2) := by
      dsimp [f]; rw [hx_eq, hfeval]; ring
    have hlaur_nn : 0 ≤ u ^ n + 1 / u ^ n - 2 := by rw [hlaur_eq]; positivity
    exact ⟨by linarith [mul_nonneg (half_pos hp_pos).le hlaur_nn],
      by linarith [mul_le_mul_of_nonneg_left hlaur (half_pos hp_pos).le,
        show p + c₁ + (p / 2) * (2 * s) = p by dsimp [c₁]; ring]⟩
  have hiter_icc : ∀ m : ℕ, f^[m] (c₁ + p) ∈ Icc (p + c₁) p := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp [add_comm], by
        dsimp [c₁]; linarith [show 0 < p * s by dsimp [s]; positivity]⟩
    | succ m ih => rw [iterate_succ_apply']; exact hmaps _ ih
  have hc₁_plus : (c₁ : ℂ) ∈ babyMandelSmallAPlus n a := by
    have hmem_u : ∀ y ∈ Icc (p + c₁) p, (y : ℂ) ∈ setUp' n a := fun y hy ↦ by
      rw [setUp'_def, mem_polarSector_iff, abs_of_pos ha_pos]
      exact ⟨y, ⟨hr₁_lt.trans_le hy.1, hy.2.trans_lt (hp_lt1.trans (by norm_num))⟩, 0,
        ⟨by rw [neg_div, Left.neg_neg_iff]; positivity, by positivity⟩, polarMap_zero_snd y⟩
    have hcl := polarSector_subset_closedPolarSector (setUp'_def n a ▸ hmem_u _ (hiter_icc 0))
    refine ⟨mem_paramWedgeSmallA_iff_critValPlus.mpr
      ((hcv_real c₁) ▸ closedSetUp'_def n a ▸ hcl), fun m ↦ ?_⟩
    rw [hcv_real c₁, iterate_genMcMullen_ofReal]; exact hmem_u _ (hiter_icc m)
  have hneg_plus : ((-c₁ : ℝ) : ℂ) ∈ babyMandelSmallAPlus n a := by
    have hm := mem_babyMandelSmallAMinus_iff.mp (heq ▸ hc₁_plus)
    rwa [Complex.conj_ofReal, ← Complex.ofReal_neg] at hm
  set δ := -c₁ - p / ((n : ℝ) * ((n : ℝ) - 1))
  have hδ : 0 < δ := by
    dsimp [δ, c₁, s]; rw [neg_neg, sub_pos]; field_simp [hn_ne, hn1_pos.ne']; linarith
  let g : ℝ → ℝ := fun x ↦ x ^ n + a / x ^ n + -c₁
  have hstep : ∀ x : ℝ, 0 < x → x + δ ≤ g x := fun x hx ↦ by
    set u := x / p; have hx_eq : x = p * u := (mul_div_cancel₀ x hp_pos.ne').symm
    have hgn : g x - x = (p / 2) * (u ^ n + 1 / u ^ n - 2 * u) + -c₁ := by
      dsimp [g]; rw [hx_eq, hfeval]; ring
    linarith [mul_le_mul_of_nonneg_left
      (laurent_sub_two_mul_ge (n := n) (by omega) (div_pos hx hp_pos)) (half_pos hp_pos).le,
      show (p / 2) * -(2 / ((n : ℝ) * ((n : ℝ) - 1))) + -c₁ = δ by dsimp [δ]; ring]
  have hx0_pos : 0 < -c₁ + p := by dsimp [c₁]; linarith [show 0 < p * s by dsimp [s]; positivity]
  have hiter_ge : ∀ m : ℕ, -c₁ + p + (m : ℝ) * δ ≤ g^[m] (-c₁ + p) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply']
      have hs := hstep _ (by linarith [mul_nonneg (Nat.cast_nonneg m) hδ.le]); push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((5 / 4 - (-c₁ + p)) / δ)
  have hm_gt : 5 / 4 < g^[m] (-c₁ + p) := by linarith [(div_lt_iff₀ hδ).mp hm, hiter_ge m]
  have hmem_m := hneg_plus.2 m; rw [hcv_real (-c₁), iterate_genMcMullen_ofReal] at hmem_m
  have hnorm := (norm_mem_Ioo_of_mem_polarSector (by positivity) (setUp'_def n a ▸ hmem_m)).2
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ g^[m] (-c₁ + p))] at hnorm; linarith

/-! ### Lemma 5.10 (on $[1/10, 1]$) & Proposition 5.11: Symmetry and passing through -/

theorem im_babyMandelCenters_eq_zero (n : ℕ) (a : ℝ) :
    (babyMandelCenterPlus n a : ℂ).im = 0 ∧ (babyMandelCenterMinus n a : ℂ).im = 0 :=
  ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
private lemma conj_polarMap (r θ : ℝ) : starRingEnd ℂ (polarMap (r, θ)) = polarMap (r, -θ) := by
  rw [polarMap_def, polarMap_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]; congr 2; push_cast; ring
/-- **Lemma 5.10** (real-axis symmetry of $\mathcal{M}^+_{n,a}$) for $a \ge 0$. -/
theorem conj_mem_babyMandelSmallAPlus_iff {n : ℕ} {a : ℝ} (ha : 0 ≤ a) {c : ℂ} :
    starRingEnd ℂ c ∈ babyMandelSmallAPlus n a ↔ c ∈ babyMandelSmallAPlus n a := by
  suffices ∀ w : ℂ, w ∈ babyMandelSmallAPlus n a → starRingEnd ℂ w ∈ babyMandelSmallAPlus n a from
    ⟨fun h ↦ by simpa using this _ h, this c⟩
  intro w ⟨hw_wedge, hw_orb⟩; refine ⟨?_, fun m ↦ ?_⟩
  · rw [mem_paramWedgeSmallA_iff_critValPlus, critValPlus_conj_of_nonneg ha, closedSetUp'_def,
      mem_closedPolarSector_iff]
    obtain ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, heq⟩ := mem_closedPolarSector_iff.mp
      (closedSetUp'_def n a ▸ mem_paramWedgeSmallA_iff_critValPlus.mp hw_wedge)
    rw [neg_div] at hθ₁; rw [← heq, conj_polarMap]
    exact ⟨r, hr, -θ, ⟨by rw [neg_div]; linarith, by linarith⟩, rfl⟩
  · have hconj := congr_arg (starRingEnd ℂ) (conj_iterate_critValPlus_of_nonneg n ha w m)
    obtain ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, heq⟩ := mem_polarSector_iff.mp (setUp'_def n a ▸ hw_orb m)
    rw [Complex.conj_conj] at hconj; rw [neg_div] at hθ₁
    rw [hconj, ← heq, conj_polarMap, setUp'_def, mem_polarSector_iff]
    exact ⟨r, hr, -θ, ⟨by rw [neg_div]; linarith, by linarith⟩, rfl⟩
theorem conj_image_babyMandelSmallAPlus (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    starRingEnd ℂ '' babyMandelSmallAPlus n a = babyMandelSmallAPlus n a := by
  ext c; rw [mem_image]; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (conj_mem_babyMandelSmallAPlus_iff ha).mpr hw,
    fun hc ↦ ⟨starRingEnd ℂ c, (conj_mem_babyMandelSmallAPlus_iff ha).mpr hc, Complex.conj_conj c⟩⟩
/-- **Lemma 5.10** (real-axis symmetry of $\mathcal{M}^-_{n,a}$) for $a \ge 0$. -/
theorem conj_mem_babyMandelSmallAMinus_iff {n : ℕ} {a : ℝ} (ha : 0 ≤ a) {c : ℂ} :
    starRingEnd ℂ c ∈ babyMandelSmallAMinus n a ↔ c ∈ babyMandelSmallAMinus n a := by
  rw [mem_babyMandelSmallAMinus_iff, mem_babyMandelSmallAMinus_iff, Complex.conj_conj,
    ← map_neg (starRingEnd ℂ) c, conj_mem_babyMandelSmallAPlus_iff ha]
theorem conj_image_babyMandelSmallAMinus (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    starRingEnd ℂ '' babyMandelSmallAMinus n a = babyMandelSmallAMinus n a := by
  ext c; rw [mem_image]; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (conj_mem_babyMandelSmallAMinus_iff ha).mpr hw,
    fun hc ↦ ⟨starRingEnd ℂ c, (conj_mem_babyMandelSmallAMinus_iff ha).mpr hc, Complex.conj_conj c⟩⟩
/-- Left endpoint $\omega_1(n, a) = \frac{4}{5}a^{1/n} - 2\sqrt{a}$ of $\mathbf{I}_1$. -/
noncomputable def omega1 (n : ℕ) (a : ℝ) : ℝ := 4 / 5 * a ^ ((1 : ℝ) / n) - 2 * Real.sqrt a
theorem omega1_def (n : ℕ) (a : ℝ) :
    omega1 n a = 4 / 5 * a ^ ((1 : ℝ) / n) - 2 * Real.sqrt a := by rfl
/-- Right endpoint $\omega_2(a) = \frac{5}{4} - 2\sqrt{a}$ of $\mathbf{I}_1$. -/
noncomputable def omega2 (a : ℝ) : ℝ := 5 / 4 - 2 * Real.sqrt a
theorem omega2_def (a : ℝ) : omega2 a = 5 / 4 - 2 * Real.sqrt a := by rfl
/-- Real enclosure interval $\mathbf{I}_1 = [\omega_1, \omega_2]$. -/
noncomputable def intervalI1 (n : ℕ) (a : ℝ) : Set ℝ := Icc (omega1 n a) (omega2 a)
theorem intervalI1_def (n : ℕ) (a : ℝ) : intervalI1 n a = Icc (omega1 n a) (omega2 a) := by rfl
/-- Reflected real enclosure interval $\mathbf{I}_2 = [-\omega_2, -\omega_1]$. -/
noncomputable def intervalI2 (n : ℕ) (a : ℝ) : Set ℝ := Icc (-omega2 a) (-omega1 n a)
theorem intervalI2_def (n : ℕ) (a : ℝ) : intervalI2 n a = Icc (-omega2 a) (-omega1 n a) := by rfl
theorem nonempty_intervalI1_and_I2 (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (intervalI1 n a).Nonempty ∧ (intervalI2 n a).Nonempty := by
  have hle : omega1 n a ≤ omega2 a := by
    rw [omega1_def, omega2_def]
    linarith [Real.rpow_le_one ha.1 ha.2 (by positivity : (0 : ℝ) ≤ 1 / n)]
  exact ⟨nonempty_Icc.mpr hle, nonempty_Icc.mpr (neg_le_neg hle)⟩
/-- Real-slice characterization $(c : \mathbb{C}) \in \mathcal{W}_{n,a} \iff c \in \mathbf{I}_1$. -/
theorem ofReal_mem_paramWedgeSmallA_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {c : ℝ} :
    (c : ℂ) ∈ paramWedgeSmallA n a ↔ c ∈ intervalI1 n a := by
  rw [mem_paramWedgeSmallA_iff_norm_arg hn ha, intervalI1_def, mem_Icc, omega1_def, omega2_def,
    show critValPlus (a : ℂ) (c : ℂ) = ((c + 2 * Real.sqrt a : ℝ) : ℂ) by
      rw [critValPlus_def, sqrtC_ofReal_nonneg ha.le]; push_cast; rfl]
  have hr₁_pos : 0 < 4 / 5 * a ^ ((1 : ℝ) / n) := mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _)
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hpos : 0 < c + 2 * Real.sqrt a := by
      by_contra hle; rcases (not_lt.mp hle).eq_or_lt with heq | hneg
      · rw [heq, Complex.ofReal_zero, norm_zero] at h1; linarith
      · rw [Complex.arg_ofReal_of_neg hneg, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at h4
        nlinarith [Nat.one_le_cast (α := ℝ).mpr hn, Real.pi_pos]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1 h2; exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < c + 2 * Real.sqrt a := by linarith
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.arg_ofReal_of_nonneg hpos.le]
    exact ⟨by linarith, by linarith,
      by rw [neg_div, Left.neg_nonpos_iff]; positivity, by positivity⟩
theorem ofReal_mem_babyMandelSmallAPlus_imp_mem_intervalI1 {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 0 < a) {c : ℝ} (hc : (c : ℂ) ∈ babyMandelSmallAPlus n a) : c ∈ intervalI1 n a :=
  (ofReal_mem_paramWedgeSmallA_iff hn ha).mp hc.1
theorem ofReal_mem_babyMandelSmallAMinus_imp_mem_intervalI2 {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 0 < a) {c : ℝ} (hc : (c : ℂ) ∈ babyMandelSmallAMinus n a) : c ∈ intervalI2 n a := by
  have hm := mem_babyMandelSmallAMinus_iff.mp hc
  rw [Complex.conj_ofReal, ← Complex.ofReal_neg] at hm
  obtain ⟨h1, h2⟩ := ofReal_mem_babyMandelSmallAPlus_imp_mem_intervalI1 hn ha hm
  exact ⟨by linarith, by linarith⟩
private lemma strictAntiOn_const_mul_rpow_sub_two_sqrt {κ p : ℝ} (hκ1 : κ ≤ 1)
    (hp0 : 0 < p) (hp : p ≤ 1 / 11) :
    StrictAntiOn (fun a : ℝ ↦ κ * a ^ p - 2 * Real.sqrt a) (Icc (1 / 10) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 10) 1)
    (((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).const_mul κ).sub
      (Real.continuous_sqrt.const_mul 2)).continuousOn fun x hx ↦ ?_
  have hxi : x ∈ Icc (1 / 10 : ℝ) 1 := interior_subset hx; have hx0 : 0 < x := by linarith [hxi.1]
  have hd : HasDerivAt (fun a : ℝ ↦ κ * a ^ p - 2 * Real.sqrt a)
      (κ * (p * x ^ (p - 1)) - 2 * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))) x := by
    rw [show (fun a : ℝ ↦ κ * a ^ p - 2 * Real.sqrt a) =
        fun a : ℝ ↦ κ * a ^ p - 2 * a ^ (1 / 2 : ℝ) by ext a; rw [Real.sqrt_eq_rpow]]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul κ).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul 2)
  have hx_pow : x ^ (p - 1) ≤ 10 :=
    (Real.rpow_le_rpow_of_exponent_ge hx0 hxi.2 (by linarith : (-1 : ℝ) ≤ p - 1)).trans
      (by rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hx0]; linarith [hxi.1])
  have hxp0 : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx0.le _
  have hlhs : κ * (p * x ^ (p - 1)) ≤ 10 / 11 := (mul_le_mul hκ1
    (mul_le_mul hp hx_pow hxp0 (by norm_num)) (mul_nonneg hp0.le hxp0) zero_le_one).trans_eq
    (by norm_num)
  have h1 : (1 : ℝ) ≤ x ^ ((1 / 2 : ℝ) - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hxi.2 (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0)
  rw [hd.deriv]; linarith
theorem strictAntiOn_omega1 {n : ℕ} (hn : 11 ≤ n) : StrictAntiOn (omega1 n) (Icc (1 / 10) 1) :=
  strictAntiOn_const_mul_rpow_sub_two_sqrt (by norm_num) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn))
theorem strictAntiOn_omega2 : StrictAntiOn omega2 (Icc (1 / 10) 1) := fun _ hx _ _ hxy ↦ by
  rw [omega2_def, omega2_def]; linarith [Real.sqrt_lt_sqrt (by linarith [hx.1]) hxy]
theorem strictAntiOn_babyMandelCenterPlus {n : ℕ} (hn : 11 ≤ n) :
    StrictAntiOn (babyMandelCenterPlus n) (Icc (1 / 10) 1) := by
  have h := strictAntiOn_const_mul_rpow_sub_two_sqrt (κ := 1) (p := (1 : ℝ) / (2 * n)) le_rfl
    (by positivity) (one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (11 : ℝ) ≤ n from Nat.cast_le.mpr hn]))
  simpa only [one_mul, ← babyMandelCenterPlus_def] using h
theorem strictMonoOn_babyMandelCenterMinus {n : ℕ} (hn : 11 ≤ n) :
    StrictMonoOn (babyMandelCenterMinus n) (Icc (1 / 10) 1) := fun _ hx _ hy hxy ↦ by
  rw [babyMandelCenterMinus_eq_neg, babyMandelCenterMinus_eq_neg]
  exact neg_lt_neg (strictAntiOn_babyMandelCenterPlus hn hx hy hxy)
theorem intervalI2_lt_intervalI1_one_tenth {n : ℕ} (hn : 11 ≤ n) :
    ∀ x ∈ intervalI2 n (1 / 10), ∀ y ∈ intervalI1 n (1 / 10), x < 0 ∧ 0 < y ∧ x < y := by
  have hpos : 0 < omega1 n (1 / 10) := by
    rw [omega1_def]; linarith [sixteen_div_twentyFive_lt_innerRadius hn
      (left_mem_Icc.mpr (by norm_num)), two_mul_sqrt_one_tenth_bounds.2]
  exact fun _ hx _ hy ↦ ⟨by linarith [hx.2], by linarith [hy.1], by linarith [hx.2, hy.1]⟩
theorem re_bounds_at_one_tenth {n : ℕ} (hn : 11 ≤ n) :
    (∀ c ∈ paramWedgeSmallA n (1 / 10), 0 < c.re) ∧
      (∀ c ∈ babyMandelSmallAMinus n (1 / 10), c.re < 0) := by
  have hplus : ∀ c ∈ paramWedgeSmallA n (1 / 10), 0 < c.re := fun c hc ↦ by
    obtain ⟨u, hu, rfl⟩ := hc
    have hu_re := re_gt_of_mem_closedSetUp' hn (left_mem_Icc.mpr (by norm_num)) hu
    rw [sqrtC_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.re_ofNat, Complex.im_ofNat]; linarith [two_mul_sqrt_one_tenth_bounds.2]
  exact ⟨hplus, fun c hc ↦ by simpa using hplus _ (mem_babyMandelSmallAMinus_iff.mp hc).1⟩
theorem intervalI1_lt_intervalI2_one (n : ℕ) :
    ∀ x ∈ intervalI1 n 1, ∀ y ∈ intervalI2 n 1, x < 0 ∧ 0 < y ∧ x < y := by
  have h2 : omega2 1 = -3 / 4 := by rw [omega2_def, Real.sqrt_one]; norm_num
  exact fun _ hx _ hy ↦
    ⟨by linarith [h2 ▸ hx.2], by linarith [h2 ▸ hy.1], by linarith [h2 ▸ hx.2, h2 ▸ hy.1]⟩
theorem re_bounds_at_one (n : ℕ) : (∀ c ∈ paramWedgeSmallA n 1, c.re ≤ -3 / 4) ∧
    (∀ c ∈ babyMandelSmallAMinus n 1, 3 / 4 ≤ c.re) := by
  have hplus : ∀ c ∈ paramWedgeSmallA n 1, c.re ≤ -3 / 4 := fun c hc ↦ by
    have hre : (critValPlus (1 : ℝ) c).re ≤ 5 / 4 := (Complex.re_le_norm _).trans
      (norm_mem_Icc_of_mem_closedPolarSector (by positivity)
        (mem_paramWedgeSmallA_iff_critValPlus.mp hc)).2
    rw [critValPlus_def, sqrtC_ofReal_nonneg zero_le_one, Real.sqrt_one] at hre
    simp only [Complex.ofReal_one, mul_one, Complex.add_re, Complex.re_ofNat] at hre; linarith
  exact ⟨hplus, fun c hc ↦ by
    have hle := hplus _ (mem_babyMandelSmallAMinus_iff.mp hc).1
    simp only [Complex.neg_re, Complex.conj_re] at hle; linarith⟩
/-- **Proposition 5.11** (Passing through each other across $a \in [\frac{1}{10}, 1]$). -/
theorem babyMandelSmallA_passing_through {n : ℕ} (hn : 11 ≤ n) :
    (∀ c ∈ babyMandelSmallAMinus n (1 / 10), c.re < 0) ∧
      (∀ c ∈ babyMandelSmallAPlus n (1 / 10), 0 < c.re) ∧
      Disjoint (babyMandelSmallAPlus n (1 / 10)) (babyMandelSmallAMinus n (1 / 10)) ∧
      (0 : ℂ) ∈ babyMandelSmallAPlus n (overlapParamA n) ∩
        babyMandelSmallAMinus n (overlapParamA n) ∧
      (∀ c ∈ babyMandelSmallAPlus n 1, c.re < 0) ∧ (∀ c ∈ babyMandelSmallAMinus n 1, 0 < c.re) ∧
      Disjoint (babyMandelSmallAPlus n 1) (babyMandelSmallAMinus n 1) := by
  obtain ⟨h10p, h10m⟩ := re_bounds_at_one_tenth hn; obtain ⟨h1p, h1m⟩ := re_bounds_at_one n
  exact ⟨h10m, fun c hc ↦ h10p c hc.1,
    disjoint_left.mpr fun c hp hm ↦ by linarith [h10p c hp.1, h10m c hm],
    zero_mem_babyMandelSmallAPlus_inter_minus_overlapParamA (by omega),
    fun c hc ↦ (h1p c hc.1).trans_lt (by norm_num),
    fun c hc ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans_le (h1m c hc),
    disjoint_left.mpr fun c hp hm ↦ by linarith [h1p c hp.1, h1m c hm]⟩

/-! ### Combined range $[\frac{1}{10}, 4]$, Lemma 5.10, and Main Theorem 2 -/

/-- Unified $v_+$ baby Mandelbrot set across $a \in [\frac{1}{10}, 4]$ (`babyMandelSmallAPlus` on
$[\frac{1}{10}, 1]$ and `babyMandelCPlus n a 0` on $(1, 4]$). -/
noncomputable def babyMandelAllAPlus (n : ℕ) (a : ℝ) : Set ℂ :=
  if a ≤ 1 then babyMandelSmallAPlus n a else babyMandelCPlus n a 0

theorem babyMandelAllAPlus_def (n : ℕ) (a : ℝ) :
    babyMandelAllAPlus n a =
      if a ≤ 1 then babyMandelSmallAPlus n a else babyMandelCPlus n a 0 := by rfl

/-- Unified $v_-$ baby Mandelbrot set across $a \in [\frac{1}{10}, 4]$. -/
noncomputable def babyMandelAllAMinus (n : ℕ) (a : ℝ) : Set ℂ :=
  if a ≤ 1 then babyMandelSmallAMinus n a else babyMandelCMinus n a 0

theorem babyMandelAllAMinus_def (n : ℕ) (a : ℝ) :
    babyMandelAllAMinus n a =
      if a ≤ 1 then babyMandelSmallAMinus n a else babyMandelCMinus n a 0 := by rfl

/-- Combined $v_+$ baby Mandelbrot existence across $\frac{1}{10} \le a \le 4$ (joining Theorem 5.7
and Theorem 4.7 at $k = 0$), assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`): for $n \ge 11$ and $\frac{1}{10} \le a \le 4$,
`babyMandelAllAPlus n a` is homeomorphic to `Complex.mandelbrotSet` and lies in
`{c | critValPlus a c ∈ filledJuliaSet n a c}` (`⊆ boundednessLocusC n a`). -/
theorem exists_babyMandelbrot_cplane_vPlus_all_a (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) 4) :
    Nonempty (babyMandelAllAPlus n a ≃ₜ Complex.mandelbrotSet) ∧
      babyMandelAllAPlus n a ⊆ {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c} ∧
      babyMandelAllAPlus n a ⊆ boundednessLocusC n a := by
  by_cases ha1 : a ≤ 1
  · have heq : babyMandelAllAPlus n a = babyMandelSmallAPlus n a := ite_eq_left ha1
    rw [heq]
    exact ⟨nonempty_homeomorph_babyMandelSmallAPlus hDH hn ⟨ha.1, ha1⟩,
      babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n a,
      babyMandelSmallAPlus_subset_boundednessLocusC n a⟩
  · have heq : babyMandelAllAPlus n a = babyMandelCPlus n a 0 := ite_eq_right ha1
    rw [heq]
    have hc := nonempty_homeomorph_babyMandelCPlus hDH (by omega : 5 ≤ n) ⟨by linarith, ha.2⟩ 0
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩

/-- Combined $v_-$ baby Mandelbrot existence across $\frac{1}{10} \le a \le 4$ (extending
Corollary 5.8 via Theorem 4.11 at $k = 0$), assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`): for odd $n \ge 11$ and $\frac{1}{10} \le a \le 4$,
`babyMandelAllAMinus n a` is the imaginary-axis reflection of `babyMandelAllAPlus n a`, is
homeomorphic to `Complex.mandelbrotSet`, and lies in
`{c | critValMinus a c ∈ filledJuliaSet n a c}` (`⊆ boundednessLocusC n a`). -/
theorem exists_babyMandelbrot_cplane_vMinus_all_a (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) 4) :
    babyMandelAllAMinus n a = (fun c ↦ -starRingEnd ℂ c) '' babyMandelAllAPlus n a ∧
      Nonempty (babyMandelAllAMinus n a ≃ₜ Complex.mandelbrotSet) ∧
      babyMandelAllAMinus n a ⊆ {c : ℂ | critValMinus a c ∈ filledJuliaSet n a c} ∧
      babyMandelAllAMinus n a ⊆ boundednessLocusC n a := by
  by_cases ha1 : a ≤ 1
  · have hm : babyMandelAllAMinus n a = babyMandelSmallAMinus n a := ite_eq_left ha1
    have hp : babyMandelAllAPlus n a = babyMandelSmallAPlus n a := ite_eq_left ha1
    rw [hm, hp]
    exact ⟨babyMandelSmallAMinus_def n a,
      nonempty_homeomorph_babyMandelSmallAMinus hDH hn ⟨ha.1, ha1⟩,
      babyMandelSmallAMinus_subset_filledJuliaSet_critValMinus hodd (by linarith [ha.1]),
      babyMandelSmallAMinus_subset_boundednessLocusC hodd (by linarith [ha.1])⟩
  · have hm : babyMandelAllAMinus n a = babyMandelCMinus n a 0 := ite_eq_right ha1
    have hp : babyMandelAllAPlus n a = babyMandelCPlus n a 0 := ite_eq_right ha1
    rw [hm, hp]
    have hc := babyMandelCMinus_cplane hDH (by omega : 5 ≤ n) hodd ⟨by linarith, ha.2⟩ 0
    exact ⟨babyMandelCMinus_def n a 0, hc.1, hc.2.1, hc.2.2.1⟩

private lemma babyMandelCenterPlus_mem_babyMandelCPlus {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 : ℝ) 4) : (babyMandelCenterPlus n a : ℂ) ∈ babyMandelCPlus n a 0 := by
  have hn0 : n ≠ 0 := by omega
  have ha_pos : 0 < a := by linarith [ha.1]
  have ha_lt : ‖(a : ℂ)‖ < (2 : ℝ) ^ (2 * n) := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    have h4 : (4 : ℝ) < (2 : ℝ) ^ (2 * n) := by
      calc (4 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [ha.2]
  have hcrit : critPt n (a : ℂ) 0 ∈ setU'C n a 0 := by
    rw [setU'C_eq_genSectorU' n ha_pos 0]
    simpa using critPt_even_mem_genSectorU' hn0 zero_lt_two
      (Complex.ofReal_ne_zero.mpr ha_pos.ne') ha_lt 0
  have hcv := critValPlus_babyMandelCenterPlus n ha_pos
  have hfix : IsFixedPt (genMcMullen n (a : ℂ) (babyMandelCenterPlus n a : ℂ))
      (critPt n (a : ℂ) 0) := genMcMullen_babyMandelCenterPlus_critPt_zero hn0 ha_pos
  have hcl := polarSector_subset_closedPolarSector (setU'C_def n a 0 ▸ hcrit)
  exact mem_babyMandelCPlus_iff.mpr
    ⟨mem_paramWedgeC_iff.mpr (hcv ▸ closedSetU'C_def n a 0 ▸ hcl),
      fun m ↦ by rw [hcv, hfix.iterate m]; exact hcrit⟩

/-- Strict monotone motion of $c_+$ and $c_-$ across the full interval $[\frac{1}{10}, 4]$. -/
theorem strictAntiOn_babyMandelCenterPlus_all_a {n : ℕ} (hn : 11 ≤ n) :
    StrictAntiOn (babyMandelCenterPlus n) (Icc (1 / 10) 4) := by
  set p : ℝ := (1 : ℝ) / (2 * n)
  have hp0 : 0 < p := by positivity
  have hp_hi : p ≤ 1 / 22 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (11 : ℝ) ≤ n from Nat.cast_le.mpr hn])
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 10) 4)
    (((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).sub
      (Real.continuous_sqrt.const_mul 2)).continuousOn fun x hx ↦ ?_
  have hxi : x ∈ Icc (1 / 10 : ℝ) 4 := interior_subset hx
  have hx0 : 0 < x := by linarith [hxi.1]
  have hd : HasDerivAt (babyMandelCenterPlus n)
      (p * x ^ (p - 1) - 2 * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))) x := by
    rw [show babyMandelCenterPlus n = fun a : ℝ ↦ a ^ p - 2 * a ^ (1 / 2 : ℝ) by
      ext a; rw [babyMandelCenterPlus_def, Real.sqrt_eq_rpow]]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul 2)
  have hsub : x ^ (p - 1) = x ^ (p - 1 / 2) * x ^ ((1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hpow_le : x ^ (p - 1 / 2) ≤ 4 := by
    rcases le_or_gt x 1 with hx1 | hx1
    · calc x ^ (p - 1 / 2) ≤ x ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
        _ = (x ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx0.le (1 / 2)
        _ ≤ 4 := by
          rw [← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.mpr hx0) (by norm_num)]
          exact Real.le_sqrt_of_sq_le (by linarith [hxi.1])
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)).trans (by norm_num)
  have hxp_pos : 0 < x ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hx0 _
  have hmul_lt : p * x ^ (p - 1 / 2) < 1 :=
    (mul_le_mul hp_hi hpow_le (Real.rpow_nonneg hx0.le _) (by norm_num)).trans_lt (by norm_num)
  rw [hd.deriv, hsub]
  nlinarith [mul_lt_mul_of_pos_right hmul_lt hxp_pos]

/-- **Lemma 5.10** across the full range $\frac{1}{10} \le a \le 4$: the centers $c_+, c_-$ lie in
`babyMandelAllAPlus n a` and `babyMandelAllAMinus n a` on the real axis, move strictly monotonically
along $\mathbb{R}$ as $a$ varies, and both baby Mandelbrot sets are symmetric under complex
conjugation. -/
theorem babyMandelAllA_centers_and_real_symmetry {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (1 / 10 : ℝ) 4) :
    (babyMandelCenterPlus n a : ℂ) ∈ babyMandelAllAPlus n a ∧
      (babyMandelCenterMinus n a : ℂ) ∈ babyMandelAllAMinus n a ∧
      (babyMandelCenterPlus n a : ℂ).im = 0 ∧ (babyMandelCenterMinus n a : ℂ).im = 0 ∧
      StrictAntiOn (babyMandelCenterPlus n) (Icc (1 / 10) 4) ∧
      starRingEnd ℂ '' babyMandelAllAPlus n a = babyMandelAllAPlus n a ∧
      starRingEnd ℂ '' babyMandelAllAMinus n a = babyMandelAllAMinus n a := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  refine ⟨?_, ?_, (im_babyMandelCenters_eq_zero n a).1, (im_babyMandelCenters_eq_zero n a).2,
    strictAntiOn_babyMandelCenterPlus_all_a hn, ?_, ?_⟩
  · rw [babyMandelAllAPlus_def]; split_ifs with ha1
    · exact babyMandelCenterPlus_mem_babyMandelSmallAPlus (by omega) ⟨by linarith [ha.1], ha1⟩
    · exact babyMandelCenterPlus_mem_babyMandelCPlus (by omega) ⟨by linarith, ha.2⟩
  · rw [babyMandelAllAMinus_def]; split_ifs with ha1
    · exact babyMandelCenterMinus_mem_babyMandelSmallAMinus (by omega) ⟨by linarith [ha.1], ha1⟩
    · rw [mem_babyMandelCMinus_iff, babyMandelCenterMinus_eq_neg, Complex.ofReal_neg, map_neg,
        Complex.conj_ofReal, neg_neg]
      exact babyMandelCenterPlus_mem_babyMandelCPlus (by omega) ⟨by linarith, ha.2⟩
  · rw [babyMandelAllAPlus_def]; split_ifs with ha1
    · exact conj_image_babyMandelSmallAPlus n ha0
    · ext c; rw [mem_image]
      exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (conj_mem_babyMandelCPlus_iff n ha0).mpr hw,
        fun hc ↦ ⟨starRingEnd ℂ c, (conj_mem_babyMandelCPlus_iff n ha0).mpr hc,
          Complex.conj_conj c⟩⟩
  · rw [babyMandelAllAMinus_def]; split_ifs with ha1
    · exact conj_image_babyMandelSmallAMinus n ha0
    · ext c; rw [mem_image]
      exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (conj_mem_babyMandelCMinus_iff n ha0).mpr hw,
        fun hc ↦ ⟨starRingEnd ℂ c, (conj_mem_babyMandelCMinus_iff n ha0).mpr hc,
          Complex.conj_conj c⟩⟩

/-- **Main Theorem 2**: assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), existence of homeomorphic copies of
`Complex.mandelbrotSet` inside the $c$-plane boundedness locus `boundednessLocusC n (a : ℂ)`:
- **(i)** for $n \ge 5$ and $1 \le a \le 4$, there are $n$ pairwise disjoint $v_+$ copies, one in
  each `paramWedgeC n a k` ($0 \le k < n$), and if $n$ is odd there are $2n$ pairwise disjoint
  copies, one in each `paramWedgeC n a k` and one in its imaginary-axis reflection;
- **(ii)** for $n \ge 11$ and $\frac{1}{10} \le a \le 1$, `babyMandelSmallAPlus n a` is a copy in
  `paramWedgeSmallA n a` associated with $v_+$, and if $n$ is odd its imaginary-axis reflection
  `babyMandelSmallAMinus n a` is a copy in the reflected wedge associated with $v_-$. -/
theorem main_theorem_cplane (hDH : DouadyHubbardMandelbrotLikeHomeomorph) (n : ℕ) (a : ℝ) :
    ((5 ≤ n ∧ a ∈ Icc (1 : ℝ) 4) →
      (∃ M : Fin n → Set ℂ, Pairwise (Disjoint on M) ∧
        ∀ i : Fin n, M i ⊆ paramWedgeC n a i.1 ∧
          M i ⊆ {c : ℂ | critValPlus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
          M i ⊆ boundednessLocusC n (a : ℂ) ∧ Nonempty (M i ≃ₜ Complex.mandelbrotSet)) ∧
      (Odd n → ∃ M : Fin (2 * n) → Set ℂ, Pairwise (Disjoint on M) ∧
        (∀ i : Fin (2 * n), M i ⊆ boundednessLocusC n (a : ℂ) ∧
          Nonempty (M i ≃ₜ Complex.mandelbrotSet)) ∧
        (∀ i : Fin (2 * n), i.1 < n → M i ⊆ paramWedgeC n a i.1) ∧
        (∀ i : Fin (2 * n), n ≤ i.1 →
          M i ⊆ (fun c ↦ -starRingEnd ℂ c) '' paramWedgeC n a (i.1 - n)))) ∧
    ((11 ≤ n ∧ a ∈ Icc (1 / 10 : ℝ) 1) →
      (∃ M₁ ⊆ paramWedgeSmallA n a,
        M₁ ⊆ {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c} ∧
        M₁ ⊆ boundednessLocusC n a ∧ Nonempty (M₁ ≃ₜ Complex.mandelbrotSet)) ∧
      (Odd n → ∃ M₁ M₂ : Set ℂ,
        M₁ = babyMandelSmallAPlus n a ∧ M₂ = (fun c ↦ -starRingEnd ℂ c) '' M₁ ∧
        M₁ ⊆ paramWedgeSmallA n a ∧
        M₂ ⊆ (fun c ↦ -starRingEnd ℂ c) '' paramWedgeSmallA n a ∧
        M₁ ⊆ {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c} ∧
        M₂ ⊆ {c : ℂ | critValMinus a c ∈ filledJuliaSet n a c} ∧
        M₁ ⊆ boundednessLocusC n a ∧ M₂ ⊆ boundednessLocusC n a ∧
        Nonempty (M₁ ≃ₜ Complex.mandelbrotSet) ∧ Nonempty (M₂ ≃ₜ Complex.mandelbrotSet))) := by
  refine ⟨fun ⟨hn, ha⟩ ↦ ⟨?_, fun hodd ↦ ?_⟩, fun ⟨hn, ha⟩ ↦ ⟨?_, fun hodd ↦ ?_⟩⟩
  · refine ⟨fun i ↦ babyMandelCPlus n a i.1,
      fun i j hij ↦ pairwiseDisjoint_babyMandelCPlus (by linarith [ha.1]) i.2 j.2
        (Fin.val_ne_of_ne hij), fun i ↦ ?_⟩
    have h := nonempty_homeomorph_babyMandelCPlus hDH hn ha i.1
    exact ⟨babyMandelCPlus_subset_paramWedgeC n a i.1, h.2.1, h.2.2.1, h.1⟩
  · obtain ⟨M, hMeq, hdisj, hM, _, _⟩ :=
      exists_two_mul_n_disjoint_babyMandelbrot_cplane hDH hn hodd ha
    refine ⟨M, hdisj, fun i ↦ ⟨(hM i).2, (hM i).1⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hMeq, babyMandelCPlaneFamily_def, ite_eq_left hi]
      exact babyMandelCPlus_subset_paramWedgeC n a i.1
    · rw [hMeq, babyMandelCPlaneFamily_def, ite_eq_right (not_lt.mpr hi), babyMandelCMinus_def]
      exact image_mono (babyMandelCPlus_subset_paramWedgeC n a (i.1 - n))
  · exact ⟨babyMandelSmallAPlus n a, fun _ hc ↦ hc.1,
      babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n a,
      babyMandelSmallAPlus_subset_boundednessLocusC n a,
      nonempty_homeomorph_babyMandelSmallAPlus hDH hn ha⟩
  · exact ⟨babyMandelSmallAPlus n a, babyMandelSmallAMinus n a, rfl, babyMandelSmallAMinus_def n a,
      fun _ hc ↦ hc.1, image_mono fun _ hc ↦ hc.1,
      babyMandelSmallAPlus_subset_filledJuliaSet_critValPlus n a,
      babyMandelSmallAMinus_subset_filledJuliaSet_critValMinus hodd (by linarith [ha.1]),
      babyMandelSmallAPlus_subset_boundednessLocusC n a,
      babyMandelSmallAMinus_subset_boundednessLocusC hodd (by linarith [ha.1]),
      nonempty_homeomorph_babyMandelSmallAPlus hDH hn ha,
      nonempty_homeomorph_babyMandelSmallAMinus hDH hn ha⟩

end Papers.arxiv_2206_10102
end
