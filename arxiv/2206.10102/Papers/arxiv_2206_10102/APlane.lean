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
public import Papers.arxiv_2206_10102.EscapeAndSymmetry
public import Papers.arxiv_2206_10102.PolynomialLikeBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Translate
/-! # Dynamical Half-Ellipses and Baby Mandelbrot Sets in the $a$-Parameter Plane

Formalizes Section 3 and Main Theorem 1 of Boyd and Mitchell (`arXiv:2206.10102v3`,
`Boyd_Mitchell_arxiv_June_2023.tex`) for $R_{n,a,c}(z) = z^n + a / z^n + c$ (Equations (1)–(6),
Lemmas 3.4–3.7, Propositions 3.8 & 3.10, Corollaries 3.9 & 3.14, Theorem 3.11, Main Theorem 1,
and four parameter/boundary refinements documented in `README.md`). All results in this module are
proved strictly under standard Lean axioms; the baby Julia and Mandelbrot homeomorphism theorems
take the cited Douady–Hubbard Theorems 2.2 and 2.3 (`DouadyHubbardStraighteningDegTwo` and
`DouadyHubbardMandelbrotLikeHomeomorph`) as explicit hypotheses. -/
public section
namespace Papers.arxiv_2206_10102
open Complex Dynamics Filter Function Metric Set Topology TauCeti.Contour
open scoped Interval Real
/-! ### Domains, ellipses, minor axis, and parameter wedges -/
/-- The open polar sector $\mathbf{U}'_{n,a}$ in the $z$-plane with outer radius $2$. -/
noncomputable def setU'A (n : ℕ) (a : ℂ) : Set ℂ := genSectorU' n 2 a 0
theorem setU'A_def (n : ℕ) (a : ℂ) : setU'A n a = genSectorU' n 2 a 0 := by rfl
@[simp, grind =] theorem mem_setU'A_iff {n : ℕ} {a z : ℂ} : z ∈ setU'A n a ↔
    ∃ r ∈ Ioo (‖a‖ ^ ((1 : ℝ) / n) / 2) 2, ∃ θ ∈ Ioo ((a.arg - π) / (2 * n))
      ((a.arg + π) / (2 * n)), polarMap (r, θ) = z := by simp [setU'A_def]
/-- The image domain $\mathbf{U}_{n,c,a} = R_{n,a,c}(\mathbf{U}'_{n,a})$. -/
noncomputable def setUA (n : ℕ) (a c : ℂ) : Set ℂ := genMcMullen n a c '' setU'A n a
theorem setUA_def (n : ℕ) (a c : ℂ) : setUA n a c = genMcMullen n a c '' setU'A n a := by rfl
@[simp, grind =] theorem mem_setUA_image_iff {n : ℕ} {a c w : ℂ} :
    w ∈ setUA n a c ↔ ∃ z ∈ setU'A n a, genMcMullen n a c z = w := by rfl
/-- The ellipse curve $\mathcal{E}$ with foci $v_\pm = c \pm 2\sqrt{a}$ and outer parameter $2$. -/
noncomputable def ellipseA (n : ℕ) (a c : ℂ) : Set ℂ := genEllipseCurve n 2 a c
theorem ellipseA_def (n : ℕ) (a c : ℂ) : ellipseA n a c = genEllipseCurve n 2 a c := by rfl
@[simp, grind =] theorem mem_ellipseA_iff {n : ℕ} {a c w : ℂ} : w ∈ ellipseA n a c ↔
    ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ = 2 * (2 ^ n + ‖a‖ / 2 ^ n) := by
  rw [ellipseA_def, mem_genEllipseCurve_iff]
/-- The open interior bounded by `ellipseA n a c`. -/
noncomputable def ellipseInteriorA (n : ℕ) (a c : ℂ) : Set ℂ := genEllipseInterior n 2 a c
theorem ellipseInteriorA_def (n : ℕ) (a c : ℂ) :
    ellipseInteriorA n a c = genEllipseInterior n 2 a c := by rfl
@[simp, grind =] theorem mem_ellipseInteriorA_iff {n : ℕ} {a c w : ℂ} : w ∈ ellipseInteriorA n a c ↔
    ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ < 2 * (2 ^ n + ‖a‖ / 2 ^ n) := by
  rw [ellipseInteriorA_def, mem_genEllipseInterior_iff]
/-- The minor-axis line of $\mathcal{E}$ through $c$, rotated by $\mathrm{arg}(a)/2$. -/
noncomputable def minorAxisA (a c : ℂ) : Set ℂ := {w | ((w - c) * cexp (-I * (a.arg / 2))).re = 0}
theorem minorAxisA_def (a c : ℂ) :
    minorAxisA a c = {w | ((w - c) * cexp (-I * (a.arg / 2))).re = 0} := by rfl
@[simp, grind =] theorem mem_minorAxisA_iff {a c w : ℂ} :
    w ∈ minorAxisA a c ↔ ((w - c) * cexp (-I * (a.arg / 2))).re = 0 := by rfl
/-- The compact $a$-plane parameter wedge $\mathbf{W}_{n,c}$. -/
noncomputable def paramWedgeA (n : ℕ) (c : ℝ) : Set ℂ :=
  closedPolarSector (c ^ 2 / 4) ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))
theorem paramWedgeA_def (n : ℕ) (c : ℝ) : paramWedgeA n c =
    closedPolarSector (c ^ 2 / 4) ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1)) := by rfl
@[simp, grind =] theorem mem_paramWedgeA_iff {n : ℕ} {c : ℝ} {a : ℂ} : a ∈ paramWedgeA n c ↔
    ∃ r ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2), ∃ θ ∈ Icc (-π / (n - 1)) (π / (n - 1)),
      polarMap (r, θ) = a := by rw [paramWedgeA_def, mem_closedPolarSector_iff]
/-- Positively oriented piecewise-$C^1$ boundary loop of `paramWedgeA n c` on $[0, 1]$. -/
noncomputable def paramBoundaryA (n : ℕ) (c : ℝ) : ℝ → ℂ :=
  polarRectBoundary (c ^ 2 / 4) ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))
theorem paramBoundaryA_def (n : ℕ) (c : ℝ) : paramBoundaryA n c =
    polarRectBoundary (c ^ 2 / 4) ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1)) := by rfl
/-! ### Half-ellipse characterization and focal geometry -/
/-- Right half-ellipse identity $\mathbf{U}_{n,c,a} = \mathrm{genHalfEllipseU}(n, 2, a, c)$. -/
theorem setUA_eq_genHalfEllipseU {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < 2 ^ (2 * n)) (c : ℂ) : setUA n a c = genHalfEllipseU n 2 a c := by
  rw [setUA_def, setU'A_def]; exact image_genMcMullen_genSectorU' (by omega) two_pos ha haR c 0
/-- Membership characterization of `setUA n a c` as the open right half of `ellipseInteriorA`. -/
theorem mem_setUA_iff {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < 2 ^ (2 * n))
    {c w : ℂ} : w ∈ setUA n a c ↔
      w ∈ ellipseInteriorA n a c ∧ 0 < ((w - c) * cexp (-I * (a.arg / 2))).re := by
  rw [setUA_eq_genHalfEllipseU hn ha haR, ellipseInteriorA_def,
    mem_genHalfEllipseU_iff_rot two_pos ha]
/-- Parametric formula for $R_{n,a,c}(2 e^{i\theta})$ as a rotated ellipse centered at $c$. -/
theorem genMcMullen_polarMap_two_eq (n : ℕ) (a c : ℂ) (θ : ℝ) :
    genMcMullen n a c (polarMap (2, θ)) = c + cexp (I * (a.arg / 2)) *
      ((((2 ^ n + ‖a‖ / 2 ^ n) * Real.cos (n * θ - a.arg / 2) : ℝ) : ℂ) +
        (((2 ^ n - ‖a‖ / 2 ^ n) * Real.sin (n * θ - a.arg / 2) : ℝ) : ℂ) * I) := by
  let α : ℝ := n * θ - a.arg / 2
  have hpow : polarMap (2, θ) ^ n = polarMap (1, a.arg / 2) * polarMap (2 ^ n, α) := by
    rw [polarMap_pow, polarMap_mul, one_mul]; congr 1; ext <;> [rfl; (dsimp [α]; ring)]
  have hdiv : a / polarMap (2, θ) ^ n = polarMap (1, a.arg / 2) * polarMap (‖a‖ / 2 ^ n, -α) := by
    conv_lhs => rw [← polarMap_norm_arg a, polarMap_pow, div_eq_mul_inv, polarMap_inv, polarMap_mul]
    rw [polarMap_mul, one_mul]; congr 1; ext <;> [ring; (dsimp [α]; ring)]
  have hrot : polarMap (1, a.arg / 2) = cexp (I * (a.arg / 2)) := by simp [polarMap_apply]
  rw [genMcMullen_def, hdiv, hpow, ← re_add_im (polarMap (2 ^ n, α)),
    ← re_add_im (polarMap (‖a‖ / 2 ^ n, -α)), re_polarMap, im_polarMap, re_polarMap, im_polarMap,
    Real.cos_neg, Real.sin_neg, hrot]; dsimp [α]; push_cast; ring
/-- Outer-circle image $\{R_{n,a,c}(2 e^{i\theta}) \mid \theta \in [0, 2\pi]\} = \mathcal{E}$. -/
theorem outerCircle_image_eq_ellipseA {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < 2 ^ (2 * n)) (c : ℂ) :
    {w : ℂ | ∃ θ ∈ Icc 0 (2 * π), genMcMullen n a c (polarMap (2, θ)) = w} = ellipseA n a c := by
  refine Subset.antisymm (fun _ ⟨θ, _, h⟩ ↦ h ▸ ellipseA_def n a c ▸
    genMcMullen_mem_genEllipseCurve_of_norm_eq n two_pos ha c
      (norm_polarMap_of_nonneg two_pos.le θ)) fun w hw ↦ ?_
  rw [ellipseA_def, mem_genEllipseCurve_iff_quad two_pos ha haR] at hw
  let A : ℝ := 2 ^ n + ‖a‖ / 2 ^ n; let B : ℝ := 2 ^ n - ‖a‖ / 2 ^ n
  let zrot : ℂ := (w - c) * cexp (-I * (a.arg / 2))
  let u : ℂ := ((zrot.re / A : ℝ) : ℂ) + ((zrot.im / B : ℝ) : ℂ) * I
  have hA : 0 < A := (by dsimp [A]; positivity); have hB : 0 < B := by
    dsimp [B]; rw [sub_pos, div_lt_iff₀ (by positivity), ← pow_add, ← two_mul]; exact haR
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]; simp only [u, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]; linear_combination hw
  have hpol := (show ‖u‖ = 1 by nlinarith [norm_nonneg u]) ▸ polarMap_norm_arg u
  have hc0 : Real.cos u.arg = zrot.re / A := by simpa [u] using congrArg Complex.re hpol
  have hs0 : Real.sin u.arg = zrot.im / B := by simpa [u] using congrArg Complex.im hpol
  let q : ℝ := (u.arg + a.arg / 2) / (2 * π); let ψ₀ : ℝ := u.arg + a.arg / 2 - ⌊q⌋ * (2 * π)
  have h2pi : 0 < 2 * π := (by positivity); have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hψ : ψ₀ ∈ Icc 0 (2 * π) :=
    ⟨by dsimp [ψ₀, q]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le q)],
     by dsimp [ψ₀, q]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one q)]⟩
  refine ⟨ψ₀ / n, ⟨div_nonneg hψ.1 (by positivity),
    (div_le_self hψ.1 (Nat.one_le_cast.mpr hn)).trans hψ.2⟩, ?_⟩
  rw [genMcMullen_polarMap_two_eq n a c (ψ₀ / n), show n * (ψ₀ / n) - a.arg / 2 =
    u.arg - ⌊q⌋ * (2 * π) by dsimp [ψ₀]; field_simp [hn0]; ring,
    Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  change c + cexp (I * (a.arg / 2)) * (((A * Real.cos u.arg : ℝ) : ℂ) +
    ((B * Real.sin u.arg : ℝ) : ℂ) * I) = w
  rw [hc0, hs0, mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne', re_add_im zrot]; dsimp [zrot]
  rw [mul_comm (w - c), ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
    one_mul, add_sub_cancel]
/-- Focal-distance identity for the complex and real semi-axes of `ellipseA`. -/
theorem ellipseA_foci_sq_sub_sq (n : ℕ) (a c : ℂ) :
    ((2 : ℂ) ^ n + a / (2 : ℂ) ^ n) ^ 2 - ((2 : ℂ) ^ n - a / (2 : ℂ) ^ n) ^ 2 = (2 * sqrtC a) ^ 2 ∧
      (2 ^ n + ‖a‖ / 2 ^ n) ^ 2 - (2 ^ n - ‖a‖ / 2 ^ n) ^ 2 = ‖critValPlus a c - c‖ ^ 2 := by
  simpa using genEllipse_foci_sq_sub_sq (by norm_num : (2 : ℝ) ≠ 0) n a c
/-- Focal-sum characterization of `ellipseA n a c` for $n \ge 1$. -/
theorem mem_ellipseA_iff_focal_sum {n : ℕ} (hn : 1 ≤ n) {a c w : ℂ} : w ∈ ellipseA n a c ↔
    ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ = 2 ^ (n + 1) + ‖a‖ / 2 ^ (n - 1) := by
  rw [mem_ellipseA_iff, show 2 * ((2 : ℝ) ^ n + ‖a‖ / (2 : ℝ) ^ n) =
    (2 : ℝ) ^ (n + 1) + ‖a‖ / (2 : ℝ) ^ (n - 1) by
    rw [pow_succ' 2 n, show (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn] ]; field_simp]
/-! ### Inclusion in the ellipse interior and minor-axis disjointness -/
/-- Closed disc $\overline{\mathbb{D}(0, 2)}$ lies inside `ellipseInteriorA n a c`. -/
theorem closedBall_two_subset_ellipseInteriorA {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1) {a : ℂ}
    (ha : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    closedBall (0 : ℂ) 2 ⊆ ellipseInteriorA n a c := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz; rw [mem_ellipseInteriorA_iff]
  have hc_lu := abs_le.mp hc; have hc_norm : ‖(c : ℂ)‖ ≤ 1 := by simpa [norm_real] using hc
  have hsqrt : ‖sqrtC a‖ ≤ 3 / 2 := norm_sqrtC a ▸
    (Real.sqrt_le_sqrt ha.2).trans ((Real.sqrt_sq (by linarith)).trans_le (by linarith))
  have hm : ‖z - critValMinus a c‖ ≤ ‖z - c‖ + ‖2 * sqrtC a‖ := by
    rw [show z - critValMinus a c = (z - c) + 2 * sqrtC a by rw [critValMinus_def]; ring]
    exact norm_add_le _ _
  have hp : ‖z - critValPlus a c‖ ≤ ‖z - c‖ + ‖2 * sqrtC a‖ := by
    rw [show z - critValPlus a c = (z - c) - 2 * sqrtC a by rw [critValPlus_def]; ring]
    exact norm_sub_le _ _
  rw [norm_mul, Complex.norm_two] at hm hp
  linarith [norm_sub_le z (c : ℂ), show (0 : ℝ) ≤ ‖a‖ / (2 : ℝ) ^ n by positivity,
    (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn)]
private lemma closure_setU'A_subset_genClosedSectorU' (n : ℕ) (a : ℂ) :
    closure (setU'A n a) ⊆ genClosedSectorU' n 2 a 0 := by
  rw [setU'A_def, genSectorU'_def, genClosedSectorU'_def]
  exact closure_minimal polarSector_subset_closedPolarSector isClosed_closedPolarSector
/-- `closure (setU'A n a)` lies inside `ellipseInteriorA n a c`. -/
theorem closure_setU'A_subset_ellipseInteriorA {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1) {a : ℂ}
    (ha : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    closure (setU'A n a) ⊆ ellipseInteriorA n a c :=
  ((closure_setU'A_subset_genClosedSectorU' n a).trans fun _ hz ↦ mem_closedBall_zero_iff.mpr
    (norm_mem_Icc_of_mem_closedPolarSector (by positivity) (genClosedSectorU'_def n 2 a 0 ▸ hz)).2)
    |>.trans (closedBall_two_subset_ellipseInteriorA hn hc ha)
/-- `setU'A n a` lies inside `ellipseInteriorA n a c`. -/
theorem setU'A_subset_ellipseInteriorA {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1) {a : ℂ}
    (ha : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) : setU'A n a ⊆ ellipseInteriorA n a c :=
  subset_closure.trans (closure_setU'A_subset_ellipseInteriorA hn hc ha)
private lemma re_polarMap_sub_mul_exp_neg (r θ c ψ : ℝ) :
    ((polarMap (r, θ) - (c : ℂ)) * cexp (-I * (ψ / 2))).re =
      r * Real.cos (θ - ψ / 2) - c * Real.cos (ψ / 2) := by
  rw [sub_mul, show cexp (-I * (ψ / 2 : ℂ)) = polarMap (1, -(ψ / 2)) by
    rw [polarMap_apply, ofReal_one, one_mul]; congr 1; push_cast; ring, polarMap_mul, mul_one,
    ← sub_eq_add_neg, sub_re, re_polarMap, ← polarMap_zero_snd c, polarMap_mul, mul_one, zero_add,
    re_polarMap, Real.cos_neg]
private lemma cos_sector_ge_cos_half_div_sqrt_two {n : ℕ} (hn : 3 ≤ n) {ψ θ : ℝ} (hψ : |ψ| ≤ π / 2)
    (hθ : θ ∈ Icc ((ψ - π) / (2 * n)) ((ψ + π) / (2 * n))) :
    Real.cos (ψ / 2) / √2 ≤ Real.cos (θ - ψ / 2) ∧ 0 ≤ Real.cos (θ - ψ / 2) := by
  let u : ℝ := |ψ| / 2; have h2n : (0 : ℝ) < 2 * n := by positivity
  have hn3 : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hn_pos : (0 : ℝ) < n := by positivity
  have habs_diff : |θ - ψ / 2| ≤ π / 6 + 2 / 3 * u := abs_le.mpr
    ⟨(mul_le_mul_iff_left₀ hn_pos).mp (by
       dsimp [u]; nlinarith [(div_le_iff₀ h2n).mp hθ.1, hψ, Real.pi_pos, le_abs_self ψ]),
     (mul_le_mul_iff_left₀ hn_pos).mp (by
       dsimp [u]; nlinarith [(le_div_iff₀ h2n).mp hθ.2, hψ, Real.pi_pos, neg_le_abs ψ])⟩
  have hcos_mono : Real.cos (π / 6 + 2 / 3 * u) ≤ Real.cos (θ - ψ / 2) :=
    Real.cos_abs (θ - ψ / 2) ▸ Real.antitoneOn_cos
      ⟨abs_nonneg _, by dsimp [u] at habs_diff; linarith [Real.pi_pos, hψ]⟩
      ⟨by dsimp [u]; positivity, by dsimp [u]; linarith [Real.pi_pos]⟩ habs_diff
  let v : ℝ := π / 4 - u
  have hv : v ∈ Icc 0 (π / 4) :=
    ⟨by dsimp [v, u]; linarith, by dsimp [v, u]; linarith [abs_nonneg ψ]⟩
  have hcv : Real.cos v ≤ Real.cos (2 / 3 * v) := Real.antitoneOn_cos
    ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩ ⟨hv.1, by linarith [hv.1, hv.2]⟩
    (by linarith [hv.1])
  have hsv : Real.sin v ≤ √3 * Real.sin (2 / 3 * v) := by
    rcases hv.1.eq_or_lt with hv0 | hv_pos; · simp [← hv0]
    have hv3 : v ^ 3 < v := by nlinarith [show v ^ 2 < 1 by nlinarith [hv.2, Real.pi_lt_d4] ]
    have hsin23 : 50 / 81 * v < Real.sin (2 / 3 * v) := by
      linarith [Real.sin_gt_sub_cube (by positivity : 0 < 2 / 3 * v),
        show (2 / 3 * v) ^ 3 / 6 = 4 / 81 * v ^ 3 by ring]
    have hs3 : (17 / 10 : ℝ) < √3 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    nlinarith [Real.sin_lt hv_pos, Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 / 3 * v)
      (by linarith [hv.2, Real.pi_pos])]
  have h2c : 2 * Real.cos (π / 6 + 2 / 3 * u) =
      Real.cos (2 / 3 * v) + √3 * Real.sin (2 / 3 * v) := by
    rw [show π / 6 + 2 / 3 * u = π / 3 - 2 / 3 * v by dsimp [v]; ring, Real.cos_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hcos_u : Real.cos (ψ / 2) / √2 = (Real.cos v + Real.sin v) / 2 := by
    rw [← Real.cos_abs (ψ / 2), show |ψ / 2| = π / 4 - v by
      dsimp [v, u]; rw [abs_div, Nat.abs_ofNat]; ring,
      Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hmain : Real.cos (ψ / 2) / √2 ≤ Real.cos (θ - ψ / 2) := by linarith
  exact ⟨hmain, (div_nonneg (Real.cos_nonneg_of_mem_Icc (x := ψ / 2)
    ⟨by linarith [(abs_le.mp hψ).1, Real.pi_pos], by linarith [(abs_le.mp hψ).2, Real.pi_pos]⟩)
    (Real.sqrt_nonneg 2)).trans hmain⟩
/-- Positive rotated real part on `closure (setU'A n a)` when $|\mathrm{arg}(a)| \le \pi/2$. -/
theorem re_rot_pos_on_closure_setU'A {n : ℕ} (hn : 3 ≤ n) {a : ℂ} (harg : |a.arg| ≤ π / 2) {c : ℝ}
    (hc : c < ‖a‖ ^ ((1 : ℝ) / n) / (2 * √2)) {z : ℂ} (hz : z ∈ closure (setU'A n a)) :
    0 < ((z - c) * cexp (-I * (a.arg / 2))).re := by
  obtain ⟨r, hr, θ, hθ, rfl⟩ :=
    mem_genClosedSectorU'_iff.mp (closure_setU'A_subset_genClosedSectorU' n a hz)
  rw [sectorAngleLo_zero_right, sectorAngleHi_zero_right] at hθ; rw [re_polarMap_sub_mul_exp_neg]
  obtain ⟨hcos_ge, hcos_nn⟩ := cos_sector_ge_cos_half_div_sqrt_two hn harg hθ
  have hcos_pos : 0 < Real.cos (a.arg / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp harg).1, Real.pi_pos], by linarith [(abs_le.mp harg).2, Real.pi_pos]⟩
  linarith [(mul_lt_mul_of_pos_right hc hcos_pos).trans_eq (by ring :
      ‖a‖ ^ ((1 : ℝ) / n) / (2 * √2) * Real.cos (a.arg / 2) =
        (‖a‖ ^ ((1 : ℝ) / n) / 2) * (Real.cos (a.arg / 2) / √2)),
    (mul_le_mul_of_nonneg_left hcos_ge (by positivity)).trans
      (mul_le_mul_of_nonneg_right hr.1 hcos_nn)]
/-- `closure (setU'A n a)` is disjoint from `minorAxisA a c` when $|\mathrm{arg}(a)| \le \pi/2$. -/
theorem disjoint_closure_setU'A_minorAxisA {n : ℕ} (hn : 3 ≤ n) {a : ℂ} (harg : |a.arg| ≤ π / 2)
    {c : ℝ} (hc : c < ‖a‖ ^ ((1 : ℝ) / n) / (2 * √2)) :
    Disjoint (closure (setU'A n a)) (minorAxisA a c) := disjoint_left.mpr fun _ hz hax ↦
  (re_rot_pos_on_closure_setU'A hn harg hc hz).ne' (mem_minorAxisA_iff.mp hax)
/-- Disjointness of `setU'A n a` from `minorAxisA a c` under $|\mathrm{arg}(a)| \le \pi/2$. -/
theorem disjoint_setU'A_minorAxisA {n : ℕ} (hn : 3 ≤ n) {a : ℂ} (harg : |a.arg| ≤ π / 2) {c : ℝ}
    (hc : c < ‖a‖ ^ ((1 : ℝ) / n) / (2 * √2)) : Disjoint (setU'A n a) (minorAxisA a c) :=
  (disjoint_closure_setU'A_minorAxisA hn harg hc).mono_left subset_closure
/-- Counterexample ($n = 3, c = 7/40$) where `setU'A` meets `minorAxisA` at $\arg a = 5\pi/6$. -/
theorem counterexample_noaxisintercept_large_arg :
    let a : ℂ := polarMap (1 / 8, 5 * π / 6); let c : ℝ := 7 / 40
    a ≠ 0 ∧ |c| ≤ 1 ∧ ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2) ∧
      c < ‖a‖ ^ ((1 : ℝ) / 3) / (2 * √2) ∧ (setU'A 3 a ∩ minorAxisA a c).Nonempty := by
  dsimp only; let a : ℂ := polarMap (1 / 8, 5 * π / 6)
  have ha_norm : ‖a‖ = 1 / 8 := norm_polarMap_of_nonneg (by norm_num) _
  have ha_arg : a.arg = 5 * π / 6 :=
    arg_polarMap (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrpow : (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hc_bound : (7 / 40 : ℝ) < ‖a‖ ^ ((1 : ℝ) / 3) / (2 * √2) :=
    ha_norm.symm ▸ hrpow.symm ▸ (lt_div_iff₀ (by positivity)).mpr (lt_of_pow_lt_pow_left₀ 2
      (by positivity) (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num))
  refine ⟨polarMap_ne_zero (by norm_num) _, by norm_num,
    by rw [ha_norm]; constructor <;> norm_num, hc_bound, ?_⟩
  let α : ℝ := 41 * π / 720; let θ : ℝ := -19 * π / 720; have hα_pos : 0 < α := by positivity
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by dsimp [α]; linarith [Real.pi_pos])
  let r : ℝ := 7 / 40 * Real.cos (5 * π / 12) / Real.sin α; have hp12 : 0 < π / 12 := by positivity
  have hcos5 : Real.cos (5 * π / 12) = Real.sin (π / 12) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have hp3 : (π / 12) ^ 3 < 7 / 100 * (π / 12) := by
    nlinarith [Real.pi_pos, show (π / 12) ^ 2 < 7 / 100 by nlinarith [Real.pi_lt_d4, Real.pi_pos] ]
  have hα3 : α ^ 3 < 1 / 25 * α := by
    nlinarith [hα_pos, show α ^ 2 < 1 / 25 by dsimp [α]; nlinarith [Real.pi_lt_d4, Real.pi_pos] ]
  have hlt := Real.sin_lt hα_pos; have hgt := Real.sin_gt_sub_cube hα_pos
  have hr_gt : 1 / 4 < r := (lt_div_iff₀ hsin_pos).mpr (by
    rw [hcos5]; dsimp [α] at hlt; linarith [Real.sin_gt_sub_cube hp12, Real.pi_pos])
  have hr_lt : r < 2 := (div_lt_iff₀ hsin_pos).mpr (by
    rw [hcos5]; dsimp [α] at hgt hα3; linarith [Real.sin_lt hp12, Real.pi_pos])
  refine ⟨polarMap (r, θ), mem_setU'A_iff.mpr ⟨r,
    ⟨by rw [ha_norm, show ((3 : ℕ) : ℝ) = 3 by norm_num, hrpow]; linarith, hr_lt⟩, θ,
    by rw [ha_arg]; dsimp [θ]; constructor <;> linarith [Real.pi_pos], rfl⟩, ?_⟩
  rw [mem_minorAxisA_iff, re_polarMap_sub_mul_exp_neg, ha_arg, show (5 * π / 6) / 2 = 5 * π / 12 by
    ring, show θ - 5 * π / 12 = -(π / 2 - α) by dsimp [θ, α]; ring, Real.cos_neg,
    Real.cos_pi_div_two_sub]; dsimp [r]; rw [div_mul_cancel₀ _ hsin_pos.ne', sub_self]
/-! ### Degree-2 polynomial-like structure and baby quadratic Julia sets -/
private lemma r₂_lt_two_pow {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Icc (-1) 0) :
    (1 - c / 2) ^ 2 < 2 ^ n ∧ (1 - c / 2) ^ 2 < 2 ^ (2 * n) := by
  have h8 : (8 : ℝ) ≤ 2 ^ n :=
    (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_right₀ one_le_two hn)
  have h8' : (8 : ℝ) ≤ 2 ^ (2 * n) := h8.trans (pow_le_pow_right₀ one_le_two (by omega))
  exact ⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1, hc.2]⟩
private lemma wedge_angle_bounds {n : ℕ} (hn : 3 ≤ n) :
    -π < -π / (n - 1) ∧ -π / (n - 1) < π / (n - 1) ∧ π / (n - 1) ≤ π / 2 ∧
      π / (n - 1) < π ∧ π / (n - 1) - (-π / (n - 1)) < 2 * π := by
  have hn3 : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hpos : 0 < π / ((n : ℝ) - 1) :=
    div_pos Real.pi_pos (by linarith)
  have hle : π / ((n : ℝ) - 1) ≤ π / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  rw [neg_div]; exact ⟨by linarith, by linarith, hle, by linarith, by linarith⟩
private lemma closedPolarSector_subset_slitPlane {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    closedPolarSector r₁ r₂ (-π / (n - 1)) (π / (n - 1)) ⊆ slitPlane := fun _ ha ↦ by
  obtain ⟨hθ₁_gt, _, _, hθ₂_lt, _⟩ := wedge_angle_bounds hn
  obtain ⟨hn_lo, _, _, ha_hi⟩ := (mem_closedPolarSector_iff_norm_arg hr₁ hθ₁_gt hθ₂_lt.le).mp ha
  exact mem_slitPlane_iff_arg.mpr
    ⟨(ha_hi.trans_lt hθ₂_lt).ne, norm_ne_zero_iff.mp (hr₁.trans_le hn_lo).ne'⟩
/-- Compact inclusion $\overline{\mathbf{U}'_{n,a}} \subseteq \mathbf{U}_{n,c,a}$ on `slitPlane`. -/
theorem closure_setU'A_subset_setUA_of_slitPlane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Icc (-1) 0)
    {a : ℂ} (ha : a ∈ slitPlane) (ha_norm : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    closure (setU'A n a) ⊆ setUA n a c := fun z hz ↦ by
  have ha0 := slitPlane_ne_zero ha; have haR := ha_norm.2.trans_lt (r₂_lt_two_pow hn hc).2
  rw [mem_setUA_iff (by omega) ha0 haR]; refine ⟨closure_setU'A_subset_ellipseInteriorA hn
    (abs_le.mpr ⟨hc.1, hc.2.trans zero_le_one⟩) ha_norm hz, ?_⟩
  obtain ⟨r, hr, θ, hθ, rfl⟩ :=
    mem_genClosedSectorU'_iff.mp (closure_setU'A_subset_genClosedSectorU' n a hz)
  rw [sectorAngleLo_zero_right, sectorAngleHi_zero_right] at hθ; rw [re_polarMap_sub_mul_exp_neg]
  have hr_pos : 0 < r :=
    (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _) two_pos).trans_le hr.1
  obtain ⟨h3, h4⟩ := abs_lt.mp (abs_lt.mpr
    ⟨neg_pi_lt_arg a, lt_of_le_of_ne (arg_le_pi a) (mem_slitPlane_iff_arg.mp ha).1⟩)
  have h2n : (0 : ℝ) < 2 * n := (by positivity); have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := (div_le_iff₀ h2n).mp hθ.1; have h2 := (le_div_iff₀ h2n).mp hθ.2
  nlinarith [hc.2, Real.cos_pos_of_mem_Ioo (x := θ - a.arg / 2) ⟨by nlinarith, by nlinarith⟩,
    Real.cos_pos_of_mem_Ioo (x := a.arg / 2) ⟨by linarith, by linarith⟩]
/-- `genMcMullen n a c` is polynomial-like of degree $2$ from `setU'A n a` onto `setUA n a c`. -/
theorem isPolynomialLikeDegTwo_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Icc (-1) 0)
    {a : ℂ} (ha : a ∈ slitPlane) (ha_norm : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    IsPolynomialLikeDegTwo (genMcMullen n a c) (setU'A n a) (setUA n a c) := by
  have ha0 := slitPlane_ne_zero ha; have haR := ha_norm.2.trans_lt (r₂_lt_two_pow hn hc).2
  have hcl := closure_setU'A_subset_setUA_of_slitPlane hn hc ha ha_norm
  rw [setUA_eq_genHalfEllipseU (by omega) ha0 haR, setU'A_def] at hcl ⊢
  exact isPolynomialLikeDegTwo_genSectorU' (by omega) two_pos ha0 haR c 0 hcl
/-- Degree-$2$ polynomial-like map on `setU'A` for nonzero $a \in \mathbf{W}_{n,c}$. -/
theorem isPolynomialLikeDegTwo_aplane_of_mem_paramWedgeA {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-1) 0) {a : ℂ} (ha0 : a ≠ 0) (ha : a ∈ paramWedgeA n c) :
    IsPolynomialLikeDegTwo (genMcMullen n a c) (setU'A n a) (setUA n a c) := by
  obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_paramWedgeA_iff.mp ha
  have hr_pos : 0 < r := lt_of_le_of_ne ((by positivity : (0 : ℝ) ≤ c ^ 2 / 4).trans hr.1)
    fun h ↦ ha0 (h ▸ polarMap_zero_fst θ)
  exact isPolynomialLikeDegTwo_aplane hn hc (closedPolarSector_subset_slitPlane hn hr_pos
    (polarMap_mem_closedPolarSector ⟨le_rfl, hr.2⟩ hθ)) (by rwa [norm_polarMap_of_nonneg hr_pos.le])
/-- Counterexample ($n = 3, a = c = -1/2$) refuting polynomial-likeness when $a < 0$. -/
theorem counterexample_aplane_neg_real_a :
    let a : ℂ := -1 / 2; let c : ℝ := -1 / 2
    a ≠ 0 ∧ c ∈ Icc (-1) 0 ∧ ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2) ∧
      (1 : ℂ) ∈ closure (setU'A 3 a) \ setUA 3 a c ∧
      ¬ IsPolynomialLikeDegTwo (genMcMullen 3 a c) (setU'A 3 a) (setUA 3 a c) := by
  dsimp only; have ha0 : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have ha_norm : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have ha_arg : (-1 / 2 : ℂ).arg = π :=
    (show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring) ▸ arg_ofReal_of_neg (by norm_num)
  have h1_cl : (1 : ℂ) ∈ closure (setU'A 3 (-1 / 2)) := by
    rw [setU'A_def, closure_genSectorU'_eq_genClosedSectorU' (by decide) two_pos (by norm_num) 0]
    refine mem_genClosedSectorU'_iff.mpr ⟨1, ⟨?_, by norm_num⟩, 0,
      ⟨by rw [sectorAngleLo_zero_right, ha_arg]; linarith,
       by rw [sectorAngleHi_zero_right, ha_arg]; positivity⟩, polarMap_zero_snd 1⟩
    rw [ha_norm]; linarith [Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by positivity : (0 : ℝ) ≤ 1 / (3 : ℕ))]
  have h1_not : (1 : ℂ) ∉ setUA 3 (-1 / 2) ((-1 / 2 : ℝ) : ℂ) := fun hmem ↦ by
    have hre := ((mem_setUA_iff (by decide) ha0 (by norm_num)).mp hmem).2
    rw [ha_arg, show -I * (π / 2 : ℂ) = -(π / 2 * I) by ring, Complex.exp_neg,
      exp_pi_div_two_mul_I, inv_I] at hre; norm_num at hre
  exact ⟨ha0, ⟨by norm_num, by norm_num⟩, by rw [ha_norm]; constructor <;> norm_num,
    ⟨h1_cl, h1_not⟩, fun hf ↦ h1_not (hf.isPolynomialLike.closure_subset h1_cl)⟩
/-- Existence of a quadratic-like baby filled Julia set inside `filledJuliaSet n a c`, assuming
Douady–Hubbard Theorem 2.2 (`DouadyHubbardStraighteningDegTwo`). -/
theorem exists_babyJulia_aplane (hDH : DouadyHubbardStraighteningDegTwo)
    {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Icc (-1) 0)
    {a : ℂ} (ha : a ∈ slitPlane) (ha_norm : ‖a‖ ∈ Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    filledJuliaSetOn (genMcMullen n a c) (setU'A n a) ⊆ filledJuliaSet n a c ∧
      ∃ c₀ : ℂ, ∃ φ : filledJuliaSetOn (genMcMullen n a c) (setU'A n a) ≃ₜ
          (Complex.quadraticPoly c₀).filledJuliaSet,
        ∀ z : filledJuliaSetOn (genMcMullen n a c) (setU'A n a), (φ ⟨genMcMullen n a c z.1,
          mapsTo_filledJuliaSetOn (genMcMullen n a c) (setU'A n a) z.2⟩ : ℂ) =
          Complex.quadraticMap c₀ (φ z : ℂ) :=
  ⟨setU'A_def n a ▸ filledJuliaSetOn_genSectorU'_subset_filledJuliaSet n 2 a c 0,
    hDH (isPolynomialLikeDegTwo_aplane hn hc ha ha_norm)⟩
/-! ### Boundary critical-value escape, winding number 1, and $c = 0$ wedge reduction -/
private lemma abs_le_pi_div_two_of_wedge {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (-π / (n - 1)) (π / (n - 1))) : |θ| ≤ π / 2 :=
  abs_le.mpr ⟨by have h := hθ.1; rw [neg_div] at h; linarith [(wedge_angle_bounds hn).2.2.1],
    hθ.2.trans (wedge_angle_bounds hn).2.2.1⟩
private lemma arg_polarMap_of_wedge {n : ℕ} (hn : 3 ≤ n) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (-π / (n - 1)) (π / (n - 1))) : (polarMap (r, θ)).arg = θ := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_le_pi_div_two_of_wedge hn hθ)
  exact arg_polarMap hr (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
private lemma critValPlus_notMem_setU'A_of_frontier_wedge {n : ℕ} (hn : 3 ≤ n) {c r₁ : ℝ}
    (hc : c ∈ Icc (-1) 0) (hr₁ : 0 < r₁) (hr : r₁ < (1 - c / 2) ^ 2)
    (hinner : ∀ θ ∈ Icc (-π / (n - 1)) (π / (n - 1)),
      critValPlus (polarMap (r₁, θ)) c ∉ setU'A n (polarMap (r₁, θ))) {a : ℂ}
    (ha : a ∈ frontier (closedPolarSector r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1)))) :
    critValPlus a c ∉ setU'A n a := by
  obtain ⟨_, hθ, _, _, hθ_2pi⟩ := wedge_angle_bounds hn
  rw [frontier_closedPolarSector_eq_frontier_polarSector hr₁ hr hθ hθ_2pi,
    frontier_polarSector_eq hr₁ hr hθ hθ_2pi] at ha
  rcases ha with ha3 | ⟨θ, hθ_mem, rfl⟩; swap; · exact hinner θ hθ_mem
  obtain ⟨r, hr_mem, θ, hθ_mem, rfl, hside⟩ : ∃ r ∈ Icc r₁ ((1 - c / 2) ^ 2),
      ∃ θ ∈ Icc (-π / (n - 1)) (π / (n - 1)), polarMap (r, θ) = a ∧
        (θ = -π / (n - 1) ∨ r = (1 - c / 2) ^ 2 ∨ θ = π / (n - 1)) := by
    rcases ha3 with ((⟨r, hr', rfl⟩ | ⟨θ, hθ', rfl⟩) | ⟨r, hr', rfl⟩)
    exacts [⟨r, hr', _, ⟨le_rfl, hθ.le⟩, rfl, Or.inl rfl⟩,
      ⟨_, ⟨hr.le, le_rfl⟩, θ, hθ', rfl, Or.inr (Or.inl rfl)⟩,
      ⟨r, hr', _, ⟨hθ.le, le_rfl⟩, rfl, Or.inr (Or.inr rfl)⟩]
  have hr_pos : 0 < r := hr₁.trans_le hr_mem.1
  have ha0 : polarMap (r, θ) ≠ 0 := polarMap_ne_zero hr_pos.ne' θ
  have hn3 : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := (by positivity); have hθ_pi := abs_le_pi_div_two_of_wedge hn hθ_mem
  have ha_arg := arg_polarMap_of_wedge hn hr_pos hθ_mem
  have h2sqrt : 2 * sqrtC (polarMap (r, θ)) = polarMap (2 * √r, θ / 2) := by
    rw [sqrtC_eq_polar ha0, norm_polarMap_of_nonneg hr_pos.le, ha_arg, polarMap_apply]
    push_cast; ring
  intro hz; obtain ⟨s, hs, α, hα, hpol⟩ := mem_setU'A_iff.mp hz
  rw [norm_polarMap_of_nonneg hr_pos.le] at hs; rw [ha_arg] at hα
  have hs_pos : 0 < s := (div_pos (Real.rpow_pos_of_pos hr_pos _) two_pos).trans hs.1
  have him_eq : s * Real.sin (α - θ / 2) = -c * Real.sin (θ / 2) := by
    have him := congrArg (fun z : ℂ ↦ (z * polarMap (1, -(θ / 2))).im) hpol
    rw [polarMap_mul, mul_one, im_polarMap, ← sub_eq_add_neg, critValPlus_def, h2sqrt, add_mul,
      polarMap_mul, mul_one, add_neg_cancel, polarMap_zero_snd, add_im, ofReal_im, add_zero,
      ← polarMap_zero_snd c, polarMap_mul, mul_one, zero_add, im_polarMap, Real.sin_neg] at him
    linarith
  have hray : ∀ φ β : ℝ, φ = π / (n - 1) → φ ≤ π / 2 →
      β ∈ Ioo ((φ - π) / (2 * n)) ((φ + π) / (2 * n)) →
      s * Real.sin (β - φ / 2) = -c * Real.sin (φ / 2) → False := fun φ β hφ hφ_le hβ heq ↦ by
    have h2 : (φ + π) / (2 * n) = φ / 2 := by rw [hφ]; field_simp [hn1_pos.ne', hn_pos.ne']; ring
    have h1 : (φ - π) / (2 * n) = φ / 2 - π / n := by rw [← h2]; field_simp [hn_pos.ne']; ring
    have hπ_lt : π / n < π := div_lt_self Real.pi_pos (by linarith)
    nlinarith [mul_neg_of_pos_of_neg hs_pos (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hβ.2])
        (by linarith [hβ.1] : -π < β - φ / 2)), Real.sin_pos_of_pos_of_lt_pi (x := φ / 2)
        (by rw [hφ]; positivity) (by linarith [Real.pi_pos]), hc.2]
  rcases hside with hlo | rfl | hhi
  · exact hray (-θ) (-α) (by rw [hlo, neg_div, neg_neg]) (by linarith [(abs_le.mp hθ_pi).1])
      ⟨by rw [show (-θ - π) / (2 * n) = -((θ + π) / (2 * n)) by ring]; linarith [hα.2],
       by rw [show (-θ + π) / (2 * n) = -((θ - π) / (2 * n)) by ring]; linarith [hα.1]⟩ (by
        rw [show -α - -θ / 2 = -(α - θ / 2) by ring, show -θ / 2 = -(θ / 2) by ring,
          Real.sin_neg, Real.sin_neg]; linarith)
  · have hsr : 2 * √((1 - c / 2) ^ 2) = 2 - c := by rw [Real.sqrt_sq (by linarith [hc.2])]; ring
    have hnorm_sq : 4 ≤ ‖critValPlus (polarMap ((1 - c / 2) ^ 2, θ)) c‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, critValPlus_def, h2sqrt, hsr, add_re, ofReal_re,
        re_polarMap, add_im, ofReal_im, zero_add, im_polarMap, ← sq, ← sq,
        show (c + (2 - c) * Real.cos (θ / 2)) ^ 2 + ((2 - c) * Real.sin (θ / 2)) ^ 2 =
          4 + (-2 * c * (2 - c)) * (1 - Real.cos (θ / 2)) by
          linear_combination (2 - c) ^ 2 * Real.cos_sq_add_sin_sq (θ / 2)]
      nlinarith [Real.cos_le_one (θ / 2), show 0 ≤ -2 * c * (2 - c) by nlinarith [hc.2] ]
    rw [← hpol, norm_polarMap_of_nonneg hs_pos.le] at hnorm_sq; nlinarith [hs.2]
  · exact hray θ α hhi (abs_le.mp hθ_pi).2 hα him_eq
/-- Boundary escape $v_+ \in \mathbf{U}_{n,c,a} \setminus \mathbf{U}'_{n,a}$ for $c \in [-1, 0)$. -/
theorem critValPlus_mem_diff_on_frontier_paramWedgeA {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ico (-1) 0) {a : ℂ} (ha : a ∈ frontier (paramWedgeA n c)) :
    critValPlus a c ∈ setUA n a c \ setU'A n a := by
  let r₁ : ℝ := c ^ 2 / 4; have hr₁ : 0 < r₁ := div_pos (sq_pos_of_neg hc.2) (by norm_num)
  have hr : r₁ < (1 - c / 2) ^ 2 := (by dsimp [r₁]; nlinarith [hc.2])
  have hn3 : (3 : ℝ) ≤ n := (by exact_mod_cast hn); rw [paramWedgeA_def] at ha
  have ha_cl := isClosed_closedPolarSector.closure_eq ▸ ha.1
  have ha0 := slitPlane_ne_zero (closedPolarSector_subset_slitPlane hn hr₁ ha_cl)
  have haR := (norm_mem_Icc_of_mem_closedPolarSector hr₁.le ha_cl).2.trans_lt
    (r₂_lt_two_pow hn ⟨hc.1, hc.2.le⟩).2
  refine ⟨(setUA_eq_genHalfEllipseU (by omega) ha0 haR c).symm ▸
    critValPlus_mem_genHalfEllipseU two_pos ha0 haR c,
    critValPlus_notMem_setU'A_of_frontier_wedge hn ⟨hc.1, hc.2.le⟩ hr₁ hr (fun θ hθ_mem hz ↦ ?_) ha⟩
  obtain ⟨s, hs, α, hα, hpol⟩ := mem_setU'A_iff.mp hz
  have ha0' : polarMap (r₁, θ) ≠ 0 := polarMap_ne_zero hr₁.ne' θ
  have hs_pos : 0 < s :=
    (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0') _) two_pos).trans hs.1
  have hθ_pi := abs_le_pi_div_two_of_wedge hn hθ_mem
  rw [arg_polarMap_of_wedge hn hr₁ hθ_mem] at hα; have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have h1 := (div_lt_iff₀ h2n_pos).mp hα.1; have h2 := (lt_div_iff₀ h2n_pos).mp hα.2
  have hre_pos : 0 < (polarMap (s, α)).re := (re_polarMap s α).symm ▸ mul_pos hs_pos
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_le.mp hθ_pi).1, Real.pi_pos],
      by nlinarith [(abs_le.mp hθ_pi).2, Real.pi_pos]⟩)
  have hre_le : (critValPlus (polarMap (r₁, θ)) c).re ≤ 0 := by
    rw [critValPlus_def, sqrtC_eq_polar ha0', norm_polarMap_of_nonneg hr₁.le,
      show √r₁ = -c / 2 by
        rw [show r₁ = (-c / 2) ^ 2 by dsimp [r₁]; ring, Real.sqrt_sq (by linarith [hc.2])],
      arg_polarMap_of_wedge hn hr₁ hθ_mem,
      show (2 : ℂ) * (((-c / 2 : ℝ) : ℂ) * cexp (I * (θ / 2))) = polarMap (-c, θ / 2) by
        rw [polarMap_apply]; push_cast; ring, add_re, ofReal_re, re_polarMap]
    nlinarith [hc.2, Real.cos_le_one (θ / 2)]
  rw [hpol] at hre_pos; linarith
private lemma mul_mem_Ioo {a b x s : ℝ} (hx : x ∈ Ioo a b) (h0 : 0 ∈ Ioo a b) (hs : s ∈ Icc 0 1) :
    s * x ∈ Ioo a b := by
  rcases hs.2.eq_or_lt with rfl | _ <;>
    [simpa using hx; exact ⟨by nlinarith [hx.1, h0.1, hs.1], by nlinarith [hx.2, h0.2, hs.1]⟩]
private noncomputable def wedgeHomotopyG (n : ℕ) (c : ℝ) (s : ℝ) (a : ℂ) : ℂ :=
  ((((1 - s) / 2 : ℝ) : ℂ) * (cexp (log a / 2) + (((1 - c) / 2 : ℝ) : ℂ)) + (s : ℂ)) *
    ((c : ℂ) + 2 * cexp (log a / 2) - cexp ((s : ℂ) * (log a / (2 * n))))
private lemma windingNumber_eq_of_wedge_homotopy {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (G : ℝ → ℂ → ℂ) (f₀ f₁ : ℂ → ℂ)
    (hG_cont : ContinuousOn (uncurry G) (univ ×ˢ slitPlane))
    (hG_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (G s) slitPlane)
    (hG_ne : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ frontier (closedPolarSector r₁ r₂ (-π / (n - 1)) (π / (n - 1))), G s a ≠ 0)
    (hf₀ : ∀ a : ℂ, a ≠ 0 → G 0 a = f₀ a) (hf₁ : ∀ a : ℂ, a ≠ 0 → f₁ a = G 1 a) :
    let γ := polarRectBoundary r₁ r₂ (-π / (n - 1)) (π / (n - 1))
    windingNumber (f₁ ∘ γ) 0 1 0 = windingNumber (f₀ ∘ γ) 0 1 0 := by
  intro γ; obtain ⟨_, hθ, _, _, hθ_2pi⟩ := wedge_angle_bounds hn
  have hγ_slit : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ slitPlane := fun t ht ↦
    closedPolarSector_subset_slitPlane hn hr₁
      (polarRectBoundary_mem_closedPolarSector hr.le hθ.le ht)
  have hγ_ne : ∀ t ∈ uIoo (0 : ℝ) 1, γ t ≠ 0 := fun t ht ↦
    slitPlane_ne_zero (hγ_slit t (Ioo_subset_Icc_self (uIoo_of_le (zero_le_one' ℝ) ▸ ht)))
  have hpc1 := isPiecewiseC1On_polarRectBoundary r₁ r₂ (-π / (n - 1)) (π / (n - 1))
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, γ p.2)) (Icc 0 1 ×ˢ uIcc 0 1) :=
    continuous_fst.continuousOn.prodMk
      (hpc1.continuousOn.comp continuous_snd.continuousOn fun _ ↦ And.right)
  have hhom := windingNumber_eq_of_continuousOn_uncurry (S := Icc (0 : ℝ) 1) (H := fun s ↦ G s ∘ γ)
    (a := 0) (b := 1) (w := 0) isPreconnected_Icc
    (hG_cont.comp hmap fun p hp ↦ ⟨trivial, hγ_slit p.2 (uIcc_of_le (zero_le_one' ℝ) ▸ hp.2)⟩)
    (fun s hs ↦ ((hG_diff s hs).contDiffOn isOpen_slitPlane).restrict_scalars ℝ
      |>.comp_isPiecewiseC1On hpc1 fun t ht ↦ hγ_slit t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    (fun _ _ ↦ by dsimp [comp_def, γ]; rw [polarRectBoundary_zero_eq_one])
    (fun s hs t ht ↦ hG_ne s hs (γ t) (by
      rw [frontier_closedPolarSector_eq_frontier_polarSector hr₁ hr hθ hθ_2pi,
        ← image_polarRectBoundary_eq_frontier_polarSector hr₁ hr hθ hθ_2pi]
      exact ⟨t, uIcc_of_le (zero_le_one' ℝ) ▸ ht, rfl⟩)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  exact (windingNumber_congr_curve fun t ht ↦ hf₁ (γ t) (hγ_ne t ht)).trans
    (hhom.symm.trans (windingNumber_congr_curve fun t ht ↦ hf₀ (γ t) (hγ_ne t ht)))
private lemma windingNumber_sector_critValPlus_sub_critPt {n : ℕ} (hn : 3 ≤ n) {c r₁ : ℝ}
    (hc : c ∈ Icc (-1) 0) (hr₁ : 0 < r₁) (hr₁_lt : r₁ < ((1 - c) / 2) ^ 2)
    (hfr : ∀ a ∈ frontier (closedPolarSector r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))),
      critValPlus a c ∉ setU'A n a) :
    let γ := polarRectBoundary r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))
    windingNumber (fun t ↦ critValPlus (γ t) c - critPt n (γ t) 0) 0 1 0 = 1 := by
  intro γ; let r₂ : ℝ := (1 - c / 2) ^ 2; let s₀ : ℝ := (1 - c) / 2; let a₀ : ℂ := ↑(s₀ ^ 2)
  have hr_mid : s₀ ^ 2 < r₂ := (by dsimp [s₀, r₂]; nlinarith [hc.2]); have hr := hr₁_lt.trans hr_mid
  obtain ⟨_, hθ, _, _, hθ_2pi⟩ := wedge_angle_bounds hn
  have ha₀_sec : a₀ ∈ polarSector r₁ r₂ (-π / (n - 1)) (π / (n - 1)) := mem_polarSector_iff.mpr
    ⟨s₀ ^ 2, ⟨hr₁_lt, hr_mid⟩, 0,
      ⟨by rw [neg_div] at hθ ⊢; linarith, by rw [neg_div] at hθ; linarith⟩, polarMap_zero_snd _⟩
  have hG_cont : ContinuousOn (uncurry (wedgeHomotopyG n c)) (univ ×ˢ slitPlane) := fun p hp ↦ by
    have hlog : ContinuousAt (fun x : ℝ × ℂ ↦ log x.2) p :=
      (differentiableAt_log hp.2).continuousAt.comp continuous_snd.continuousAt
    have hrt := continuous_exp.continuousAt.comp (hlog.div_const 2)
    have h1s : ContinuousAt (fun x : ℝ × ℂ ↦ (((1 - x.1) / 2 : ℝ) : ℂ)) p := (by fun_prop)
    have hsC : ContinuousAt (fun x : ℝ × ℂ ↦ (x.1 : ℂ)) p := by fun_prop
    exact (((h1s.mul (hrt.add continuousAt_const)).add hsC).mul
      ((continuousAt_const.add (continuousAt_const.mul hrt)).sub
        (continuous_exp.continuousAt.comp (hsC.mul (hlog.div_const _))))).continuousWithinAt
  have hG_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (wedgeHomotopyG n c s) slitPlane :=
    fun _ _ _ ha ↦ by
      have hl := differentiableAt_log ha; have hrt := (hl.div_const 2).cexp
      exact ((((hrt.add_const _).const_mul _).add_const _).mul (((differentiableAt_const _).add
        (hrt.const_mul 2)).sub (((hl.div_const (2 * n)).const_mul _).cexp))).differentiableWithinAt
  have hG_ne : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ frontier (closedPolarSector r₁ r₂ (-π / (n - 1)) (π / (n - 1))),
      wedgeHomotopyG n c s a ≠ 0 := fun s hs a ha_fr h0 ↦ by
    have ha_cl := isClosed_closedPolarSector.closure_eq ▸ ha_fr.1
    have ha_slit := closedPolarSector_subset_slitPlane hn hr₁ ha_cl
    have ha0 := slitPlane_ne_zero ha_slit; have ha_pos := norm_pos_iff.mpr ha0
    rw [wedgeHomotopyG, show cexp (log a / 2) = sqrtC a by rw [sqrtC_def, ite_eq_right ha0] ] at h0
    rcases mul_eq_zero.mp h0 with hfac1 | hfac2
    · have hre := congrArg Complex.re hfac1
      have hsq_nn : 0 ≤ (sqrtC a).re := by
        rw [sqrtC_eq_polar ha0, show (Complex.arg a : ℂ) / 2 = ((a.arg / 2 : ℝ) : ℂ) by
          push_cast; rfl, ← polarMap_apply, re_polarMap]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc (x := a.arg / 2)
          ⟨by linarith [neg_pi_lt_arg a], by linarith [arg_le_pi a]⟩)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at hre
      rcases hs.2.eq_or_lt with rfl | _ <;> [linarith; nlinarith [hs.1, hc.2] ]
    · have ha_lt_2n := (norm_mem_Icc_of_mem_closedPolarSector hr₁.le ha_cl).2.trans_lt
        (r₂_lt_two_pow hn hc).1
      let L := Real.log ‖a‖ / (2 * n); let r_s := Real.exp (s * L); let θ_s := s * (a.arg / (2 * n))
      have hv_eq : critValPlus a c = polarMap (r_s, θ_s) := by
        rw [critValPlus_def, sub_eq_zero.mp hfac2, polarMap_eq_exp (Real.exp_pos _), Real.log_exp]
        congr 1; rw [log]; dsimp [r_s, θ_s, L]; push_cast; ring
      have hn_pos : (0 : ℝ) < n := (by positivity); have h2n_pos : (0 : ℝ) < 2 * n := by positivity
      have hL_lt : 2 * L < Real.log 2 := by
        dsimp [L]; rw [show 2 * (Real.log ‖a‖ / (2 * n)) = Real.log ‖a‖ / n by ring,
          div_lt_iff₀ hn_pos, mul_comm, ← Real.log_pow]
        exact Real.log_lt_log ha_pos ha_lt_2n
      have hlog2 := Real.log_pos one_lt_two; have hr_in_pos : 0 < ‖a‖ ^ ((1 : ℝ) / n) / 2 :=
        div_pos (Real.rpow_pos_of_pos ha_pos _) two_pos
      have hlog_in : Real.log (‖a‖ ^ ((1 : ℝ) / n) / 2) = 2 * L - Real.log 2 := by
        rw [Real.log_div (Real.rpow_pos_of_pos ha_pos _).ne' two_pos.ne', Real.log_rpow ha_pos]
        dsimp [L]; ring
      have hlog_mem := mul_mem_Ioo (a := Real.log (‖a‖ ^ ((1 : ℝ) / n) / 2)) (b := Real.log 2)
        (x := L) ⟨by linarith, by linarith⟩ ⟨by linarith, hlog2⟩ hs
      obtain ⟨harg_lo, harg_hi⟩ := abs_lt.mp (abs_lt.mpr
        ⟨neg_pi_lt_arg a, lt_of_le_of_ne (arg_le_pi a) (mem_slitPlane_iff_arg.mp ha_slit).1⟩)
      exact hfr a ha_fr (hv_eq ▸ mem_setU'A_iff.mpr ⟨r_s,
        ⟨(Real.log_lt_iff_lt_exp hr_in_pos).mp hlog_mem.1,
         (Real.lt_log_iff_exp_lt two_pos).mp hlog_mem.2⟩,
        θ_s, mul_mem_Ioo ⟨div_lt_div_of_pos_right (by linarith [Real.pi_pos]) h2n_pos,
          div_lt_div_of_pos_right (by linarith [Real.pi_pos]) h2n_pos⟩
          ⟨div_neg_of_neg_of_pos (by linarith) h2n_pos, div_pos (by linarith) h2n_pos⟩ hs, rfl⟩)
  have hf₀ : ∀ a : ℂ, a ≠ 0 → wedgeHomotopyG n c 0 a = a + -a₀ := fun a ha0 ↦ by
    rw [wedgeHomotopyG, show cexp (log a / 2) = sqrtC a by rw [sqrtC_def, ite_eq_right ha0] ]
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, add_zero]
    dsimp [a₀, s₀]; push_cast; linear_combination sqrtC_sq a
  have hf₁ : ∀ a : ℂ, a ≠ 0 → critValPlus a c - critPt n a 0 = wedgeHomotopyG n c 1 a :=
    fun a ha0 ↦ by
      rw [wedgeHomotopyG, critValPlus_def, sqrtC_def, critPt_def, ite_eq_right ha0,
        ite_eq_right ha0]; simp
  have htr := windingNumber_translate (γ := γ) (a := 0) (b := 1) (z₀ := a₀) (-a₀)
  rw [add_neg_cancel] at htr
  exact (windingNumber_eq_of_wedge_homotopy hn hr₁ hr (wedgeHomotopyG n c) (· + -a₀)
    (fun a ↦ critValPlus a c - critPt n a 0) hG_cont hG_diff hG_ne hf₀ hf₁).trans
    (htr.trans (windingNumber_polarRectBoundary_eq_one hr₁ hr hθ hθ_2pi ha₀_sec))
private lemma isMandelbrotLikeFamily_aplane_of_innerRadius {n : ℕ} (hn : 3 ≤ n) {c r₁ : ℝ}
    (hc : c ∈ Icc (-1) 0) (hr₁ : 0 < r₁) (hc_le : c ^ 2 / 4 ≤ r₁) (hr₁_lt : r₁ < ((1 - c) / 2) ^ 2)
    (hfr : ∀ a ∈ frontier (closedPolarSector r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))),
      critValPlus a c ∉ setU'A n a) :
    IsMandelbrotLikeFamily (fun a z ↦ genMcMullen n a c z) (fun a ↦ setU'A n a)
      (fun a ↦ genHalfEllipseU n 2 a c)
      {a : ℂ | a ∈ slitPlane ∧ ‖a‖ < 2 ^ (2 * n) ∧ closure (setU'A n a) ⊆ genHalfEllipseU n 2 a c}
      (closedPolarSector r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))) (fun a ↦ critPt n a 0)
      (polarRectBoundary r₁ ((1 - c / 2) ^ 2) (-π / (n - 1)) (π / (n - 1))) := by
  obtain ⟨hθ₁_gt, hθ, _, hθ₂_lt, _⟩ := wedge_angle_bounds hn
  have hr : r₁ < (1 - c / 2) ^ 2 := hr₁_lt.trans (by nlinarith [hc.2])
  have hr₂ : (1 - c / 2) ^ 2 < 2 ^ (2 * n) := (r₂_lt_two_pow hn hc).2
  have hfam := isMandelbrotLikeFamily_aplane_sector (by omega : 1 ≤ n) two_pos (c : ℂ)
    hr₁ hr hr₂ hθ₁_gt hθ hθ₂_lt (fun a ha ↦ ?_) (fun a ha ↦ setU'A_def n a ▸ hfr a ha)
    (windingNumber_sector_critValPlus_sub_critPt hn hc hr₁ hr₁_lt hfr)
  · simpa only [setU'A_def] using hfam
  · have hslit := closedPolarSector_subset_slitPlane hn hr₁ ha
    have hn_mem := norm_mem_Icc_of_mem_closedPolarSector hr₁.le ha
    rw [← setU'A_def,
      ← setUA_eq_genHalfEllipseU (by omega) (slitPlane_ne_zero hslit) (hn_mem.2.trans_lt hr₂)]
    exact closure_setU'A_subset_setUA_of_slitPlane hn hc hslit ⟨hc_le.trans hn_mem.1, hn_mem.2⟩
/-- Winding number $1$ for $v_+(a) - \mathrm{critPt}(n, a, 0)$ along `paramBoundaryA n c`. -/
theorem windingNumber_aplane_critVal_sub_critPt {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Ico (-1) 0) :
    windingNumber (fun t ↦ critValPlus (paramBoundaryA n c t) c - critPt n (paramBoundaryA n c t) 0)
      0 1 0 = 1 := by
  rw [paramBoundaryA_def]; exact windingNumber_sector_critValPlus_sub_critPt hn ⟨hc.1, hc.2.le⟩
    (div_pos (sq_pos_of_neg hc.2) (by norm_num)) (by nlinarith [hc.2])
    fun a ha ↦ (critValPlus_mem_diff_on_frontier_paramWedgeA hn hc (by rwa [paramWedgeA_def])).2
/-- Mandelbrot-like family structure of `genMcMullen n · c` over `paramWedgeA n c` for $c < 0$. -/
theorem isMandelbrotLikeFamily_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Ico (-1) 0) :
    IsMandelbrotLikeFamily (fun a z ↦ genMcMullen n a c z) (fun a ↦ setU'A n a)
      (fun a ↦ genHalfEllipseU n 2 a c)
      {a : ℂ | a ∈ slitPlane ∧ ‖a‖ < 2 ^ (2 * n) ∧ closure (setU'A n a) ⊆ genHalfEllipseU n 2 a c}
      (paramWedgeA n c) (fun a ↦ critPt n a 0) (paramBoundaryA n c) := by
  rw [paramWedgeA_def, paramBoundaryA_def]; exact isMandelbrotLikeFamily_aplane_of_innerRadius hn
    ⟨hc.1, hc.2.le⟩ (div_pos (sq_pos_of_neg hc.2) (by norm_num)) le_rfl (by nlinarith [hc.2])
    fun a ha ↦ (critValPlus_mem_diff_on_frontier_paramWedgeA hn hc (by rwa [paramWedgeA_def])).2
/-- Counterexample at $c = 0$: $0 \in \partial \mathbf{W}_{n,0}$ yet $v_+(0, 0) \notin setUA$. -/
theorem counterexample_allnvplusloopW_c_zero {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℂ) ∈ frontier (paramWedgeA n 0) ∧ critValPlus 0 0 ∉ setUA n 0 0 := by
  obtain ⟨_, hθ, _, _, _⟩ := wedge_angle_bounds hn
  have h0_mem : (0 : ℂ) ∈ paramWedgeA n 0 := mem_paramWedgeA_iff.mpr ⟨0, ⟨by norm_num, by norm_num⟩,
    0, ⟨by rw [neg_div] at hθ ⊢; linarith, by rw [neg_div] at hθ; linarith⟩, polarMap_zero_fst 0⟩
  have h0_not_int : (0 : ℂ) ∉ interior (paramWedgeA n 0) := fun hint ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (half_pos hε) one_pos
    obtain ⟨r, hr, θ, hθ', hpol⟩ := mem_paramWedgeA_iff.mp (hball (a := ((-δ : ℝ) : ℂ)) (by
      rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) 1]))
    have hre := congrArg Complex.re hpol; rw [re_polarMap, ofReal_re] at hre
    nlinarith [show 0 ≤ r by norm_num at hr; exact hr.1,
      Real.cos_nonneg_of_mem_Icc (abs_le.mp (abs_le_pi_div_two_of_wedge hn hθ'))]
  refine ⟨⟨subset_closure h0_mem, h0_not_int⟩, ?_⟩; rw [critValPlus_zero_left]; rintro ⟨z, hz, hfz⟩
  rw [genMcMullen_zero_a, add_zero] at hfz; rw [setU'A_def] at hz
  exact pow_ne_zero n (fun h0 ↦ zero_notMem_genSectorU' n 2 0 0 (by rwa [h0] at hz)) hfz
/-- Positive inner radius $r_{\mathrm{in}}(n) = (1/4)^{2n/(n-2)}$ for the $c = 0$ wedge. -/
noncomputable def innerRadiusZeroA (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2))
theorem innerRadiusZeroA_def (n : ℕ) :
    innerRadiusZeroA n = (1 / 4 : ℝ) ^ ((2 * (n : ℝ)) / ((n : ℝ) - 2)) := by rfl
/-- Compact positive-inner-radius parameter wedge at $c = 0$ avoiding $a = 0$. -/
noncomputable def paramWedgeAZero (n : ℕ) : Set ℂ :=
  closedPolarSector (innerRadiusZeroA n) 1 (-π / (n - 1)) (π / (n - 1))
theorem paramWedgeAZero_def (n : ℕ) : paramWedgeAZero n =
    closedPolarSector (innerRadiusZeroA n) 1 (-π / (n - 1)) (π / (n - 1)) := by rfl
private lemma innerRadiusZeroA_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < innerRadiusZeroA n ∧ innerRadiusZeroA n < 1 / 4 ∧
      ∀ {r θ : ℝ}, 0 < r → r ≤ innerRadiusZeroA n →
        critValPlus (polarMap (r, θ)) 0 ∉ setU'A n (polarMap (r, θ)) := by
  have hn2 : 0 < (n : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ⟨innerRadiusZeroA_def n ▸ Real.rpow_pos_of_pos (by norm_num) _,
    innerRadiusZeroA_def n ▸ (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
      ((one_lt_div hn2).mpr (by linarith))).trans_eq (Real.rpow_one _),
    fun {r θ} hr_pos hr_le hz ↦ ?_⟩
  let p : ℝ := ((n : ℝ) - 2) / (2 * n); have hp_pos : 0 < p := div_pos hn2 (by positivity)
  have hpow_le : r ^ p ≤ 1 / 4 := (Real.rpow_le_rpow hr_pos.le hr_le hp_pos.le).trans_eq (by
    rw [innerRadiusZeroA_def, ← Real.rpow_mul (by norm_num),
      show (2 * (n : ℝ)) / ((n : ℝ) - 2) * p = 1 by dsimp [p]; field_simp [hn2.ne', hn_pos.ne'],
      Real.rpow_one])
  have hrad : 2 * √r ≤ r ^ ((1 : ℝ) / n) / 2 := by
    rw [show √r = r ^ p * r ^ ((1 : ℝ) / n) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr_pos]; congr 1; dsimp [p]; field_simp; ring]
    nlinarith [Real.rpow_pos_of_pos hr_pos ((1 : ℝ) / n)]
  have hnorm := (norm_mem_Ioo_of_mem_polarSector (by positivity)
    (genSectorU'_def n 2 _ 0 ▸ setU'A_def n _ ▸ hz)).1
  rw [critValPlus_def, zero_add, norm_mul, Complex.norm_two, norm_sqrtC,
    norm_polarMap_of_nonneg hr_pos.le] at hnorm; linarith
/-- Equality of non-escaping $v_+$ parameter loci on `paramWedgeA n 0` and `paramWedgeAZero n`. -/
theorem nonEscaping_paramWedgeA_zero_eq {n : ℕ} (hn : 3 ≤ n) :
    {a : ℂ | a ∈ paramWedgeA n 0 ∧ ∀ m : ℕ, (genMcMullen n a 0)^[m] (critValPlus a 0) ∈ setU'A n a}
      = {a : ℂ | a ∈ paramWedgeAZero n ∧
          ∀ m : ℕ, (genMcMullen n a 0)^[m] (critValPlus a 0) ∈ setU'A n a} := by
  obtain ⟨_, _, hr_not⟩ := innerRadiusZeroA_bounds hn; ext a; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨haW, horb⟩ ↦ ⟨?_, horb⟩, fun ⟨haZ, horb⟩ ↦ ⟨?_, horb⟩⟩
  · obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_paramWedgeA_iff.mp haW
    have h0 := iterate_zero_apply _ _ ▸ horb 0
    have hr_pos : 0 < r := lt_of_le_of_ne (by norm_num at hr; exact hr.1) fun hreq ↦
      zero_notMem_genSectorU' n 2 0 0 (by simpa [setU'A_def, ← hreq, polarMap_zero_fst] using h0)
    exact paramWedgeAZero_def n ▸ polarMap_mem_closedPolarSector
      ⟨le_of_not_gt fun hlt ↦ hr_not hr_pos hlt.le h0, by norm_num at hr; exact hr.2⟩ hθ
  · obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_closedPolarSector_iff.mp (paramWedgeAZero_def n ▸ haZ)
    exact mem_paramWedgeA_iff.mpr ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, θ, hθ, rfl⟩
/-! ### Baby Mandelbrot sets in the $a$-parameter plane -/
/-- Non-escaping $v_+$ parameters in $\mathbf{W}_{n,c}$ belong to `boundednessLocusA n c`. -/
theorem babyMandelbrotA_vPlus_subset_boundednessLocusA (n : ℕ) (c : ℝ) :
    {a : ℂ | a ∈ paramWedgeA n c ∧
      ∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ setU'A n a} ⊆
      boundednessLocusA n c := fun a ⟨haW, horb⟩ ↦ by
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hm0 := horb 0; rw [h0, iterate_zero_apply, critValPlus_zero_left, setU'A_def] at hm0
    by_cases hc0 : c = 0
    · exact zero_notMem_genSectorU' n 2 0 0 (by simpa [hc0] using hm0)
    · have hc_pos : 0 < c ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hc0) (by norm_num)
      have hnorm := (norm_mem_Icc_of_mem_closedPolarSector hc_pos.le
        (h0 ▸ paramWedgeA_def n c ▸ haW)).1
      rw [norm_zero] at hnorm; linarith
  exact mem_boundednessLocusA_iff.mpr ⟨ha0, Or.inl
    ((setU'A_def n a ▸ filledJuliaSetOn_genSectorU'_subset_filledJuliaSet n 2 a c 0)
      (mem_filledJuliaSetOn_iff.mpr horb))⟩
/-- Non-escaping $v_+$ locus in $\mathbf{W}_{n,c}$ ($c \in [-1, 0]$) is homeomorphic to $M$,
assuming Douady–Hubbard Theorem 2.3 (`DouadyHubbardMandelbrotLikeHomeomorph`). -/
theorem nonempty_homeomorph_mandelbrot_aplane_vPlus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Icc (-1) 0) : Nonempty ({a : ℂ | a ∈ paramWedgeA n c ∧
      ∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ setU'A n a} ≃ₜ
      Complex.mandelbrotSet) := by
  have hn0 : n ≠ 0 := by omega
  rcases hc.2.lt_or_eq with hc_neg | rfl
  · have hr₁ : 0 < c ^ 2 / 4 := div_pos (sq_pos_of_neg hc_neg) (by norm_num)
    have hcrit : ∀ a ∈ paramWedgeA n c, critPt n a 0 ∈ setU'A n a := fun a ha ↦ by
      have ha_cl : a ∈ closedPolarSector (c ^ 2 / 4) ((1 - c / 2) ^ 2) (-π / (n - 1))
          (π / (n - 1)) := paramWedgeA_def n c ▸ ha
      have ha0 : a ≠ 0 := ne_zero_of_mem_closedPolarSector hr₁ ha_cl
      have haR : ‖a‖ < 2 ^ (2 * n) :=
        (norm_mem_Icc_of_mem_closedPolarSector hr₁.le ha_cl).2.trans_lt (r₂_lt_two_pow hn hc).2
      simpa [setU'A_def] using critPt_even_mem_genSectorU' hn0 two_pos ha0 haR 0
    obtain ⟨e⟩ := DouadyHubbardMandelbrotLikeHomeomorph.nonempty_homeomorph_critVal hDH
      (isMandelbrotLikeFamily_aplane hn ⟨hc.1, hc_neg⟩) hcrit
    have hcv : ∀ a : ℂ, genMcMullen n a (c : ℂ) (critPt n a 0) = critValPlus a (c : ℂ) :=
      fun a ↦ by simpa using genMcMullen_critPt_even hn0 a (c : ℂ) 0
    exact ⟨(Homeomorph.setCongr (by ext a; simp [hcv])).trans e⟩
  · obtain ⟨hr₁, hr₁_lt, hr_not⟩ := innerRadiusZeroA_bounds hn
    have h1_eq : (1 - (0 : ℝ) / 2) ^ 2 = 1 := by norm_num
    have hfam := isMandelbrotLikeFamily_aplane_of_innerRadius (c := 0) hn ⟨by norm_num, le_rfl⟩ hr₁
      (by linarith) (hr₁_lt.trans_eq (by norm_num)) fun a ha ↦
        critValPlus_notMem_setU'A_of_frontier_wedge (c := 0) hn ⟨by norm_num, le_rfl⟩ hr₁
          (h1_eq.symm ▸ hr₁_lt.trans (by norm_num))
          (fun _ _ ↦ by simpa using hr_not hr₁ le_rfl) ha
    have hcrit : ∀ a ∈ closedPolarSector (innerRadiusZeroA n) ((1 - (0 : ℝ) / 2) ^ 2)
        (-π / (n - 1)) (π / (n - 1)), critPt n a 0 ∈ setU'A n a := fun a ha ↦ by
      have ha0 : a ≠ 0 := ne_zero_of_mem_closedPolarSector hr₁ ha
      have haR : ‖a‖ < 2 ^ (2 * n) :=
        (norm_mem_Icc_of_mem_closedPolarSector hr₁.le ha).2.trans_lt
          (r₂_lt_two_pow hn ⟨by norm_num, le_rfl⟩).2
      simpa [setU'A_def] using critPt_even_mem_genSectorU' hn0 two_pos ha0 haR 0
    obtain ⟨e⟩ := DouadyHubbardMandelbrotLikeHomeomorph.nonempty_homeomorph_critVal hDH hfam hcrit
    refine ⟨(Homeomorph.setCongr ?_).trans e⟩
    rw [ofReal_zero, nonEscaping_paramWedgeA_zero_eq hn, paramWedgeAZero_def, h1_eq]
    have hcv : ∀ a : ℂ, genMcMullen n a 0 (critPt n a 0) = critValPlus a 0 :=
      fun a ↦ by simpa using genMcMullen_critPt_even hn0 a 0 0
    ext a; simp [hcv]
/-- Antipodal symmetry gives a $v_-$ baby Mandelbrot set in $\mathbf{W}_{n,-c}$ for odd $n$,
assuming Douady–Hubbard Theorem 2.3 (`DouadyHubbardMandelbrotLikeHomeomorph`). -/
theorem exists_babyMandelbrot_aplane_vMinus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {c : ℝ}
    (hc : c ∈ Icc 0 1) :
    let Mminus : Set ℂ := {a : ℂ | a ∈ paramWedgeA n (-c) ∧
      ∀ m : ℕ, -(genMcMullen n a c)^[m] (critValMinus a c) ∈ setU'A n a}
    Mminus ⊆ {a : ℂ | a ≠ 0 ∧ critValMinus a c ∈ filledJuliaSet n a c} ∧
      Mminus ⊆ boundednessLocusA n c ∧ Nonempty (Mminus ≃ₜ Complex.mandelbrotSet) := by
  intro Mminus; have hM_eq : Mminus = {a : ℂ | a ∈ paramWedgeA n (-c) ∧
      ∀ m : ℕ, (genMcMullen n a ((-c : ℝ) : ℂ))^[m] (critValPlus a ((-c : ℝ) : ℂ)) ∈
        setU'A n a} := by
    ext a; simp only [Mminus, mem_ofPred_eq, ofReal_neg, iterate_genMcMullen_neg_critValPlus hodd]
  have hsub1 : Mminus ⊆ {a : ℂ | a ≠ 0 ∧ critValMinus a c ∈ filledJuliaSet n a c} := fun a ha ↦ by
    rw [hM_eq] at ha
    have hv_neg : critValPlus a ((-c : ℝ) : ℂ) ∈ filledJuliaSet n a ((-c : ℝ) : ℂ) :=
      (setU'A_def n a ▸ filledJuliaSetOn_genSectorU'_subset_filledJuliaSet n 2 a ((-c : ℝ) : ℂ) 0)
        (mem_filledJuliaSetOn_iff.mpr ha.2)
    exact ⟨(mem_boundednessLocusA_iff.mp
        (babyMandelbrotA_vPlus_subset_boundednessLocusA n (-c) ha)).1,
      (critValPlus_mem_filledJuliaSet_neg_c_iff hodd).mp (by simpa [ofReal_neg] using hv_neg)⟩
  obtain ⟨e⟩ := nonempty_homeomorph_mandelbrot_aplane_vPlus hDH (c := -c) hn
    ⟨by linarith [hc.2], by linarith [hc.1]⟩
  exact ⟨hsub1, fun a ha ↦ mem_boundednessLocusA_iff.mpr ⟨(hsub1 ha).1, Or.inr (hsub1 ha).2⟩,
    ⟨(Homeomorph.setCongr hM_eq).trans e⟩⟩
/-- Counterexample at $c = 1$: for every $n \ge 3$ and every $a \in \mathbf{W}_{n,1}$,
$v_-(a, 1) \notin \mathbf{U}'_{n,a}$; hence the literal non-escaping locus of $v_-$ in
$\mathbf{W}_{n,1}$ with respect to $\mathbf{U}'_{n,a}$ is empty. -/
theorem counterexample_aplane_vMinus_c_one {n : ℕ} (hn : 3 ≤ n) :
    (∀ a ∈ paramWedgeA n 1, critValMinus a 1 ∉ setU'A n a) ∧
      {a : ℂ | a ∈ paramWedgeA n 1 ∧
        ∀ m : ℕ, (genMcMullen n a 1)^[m] (critValMinus a 1) ∈ setU'A n a} = ∅ := by
  suffices h : ∀ a ∈ paramWedgeA n 1, critValMinus a 1 ∉ setU'A n a by
    refine ⟨h, eq_empty_iff_forall_notMem.mpr fun a ha ↦ h a ha.1 ?_⟩
    simpa using ha.2 0
  intro a ha hv
  obtain ⟨r, hr, ψ, hψ, rfl⟩ := mem_paramWedgeA_iff.mp ha
  have hr_eq : r = 1 / 4 := by
    have h1 := hr.1
    have h2 := hr.2
    norm_num at h1 h2
    linarith
  rw [hr_eq] at hv
  have hψ_abs : |ψ| ≤ π / 2 := abs_le_pi_div_two_of_wedge hn hψ
  have ha0 : polarMap (1 / 4, ψ) ≠ 0 := polarMap_ne_zero (by norm_num) ψ
  have ha_arg : (polarMap (1 / 4, ψ)).arg = ψ := arg_polarMap_of_wedge hn (by norm_num) hψ
  have ha_norm : ‖polarMap (1 / 4, ψ)‖ = 1 / 4 := norm_polarMap_of_nonneg (by norm_num) ψ
  have h2sqrt : 2 * sqrtC (polarMap (1 / 4, ψ)) = polarMap (1, ψ / 2) := by
    rw [sqrtC_eq_polar ha0, ha_norm, ha_arg, polarMap_apply]
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    push_cast; ring
  have hv_re : (critValMinus (polarMap (1 / 4, ψ)) 1).re = 1 - Real.cos (ψ / 2) := by
    rw [critValMinus_def, h2sqrt, sub_re, one_re, re_polarMap, one_mul]
  have hv_im : (critValMinus (polarMap (1 / 4, ψ)) 1).im = -Real.sin (ψ / 2) := by
    rw [critValMinus_def, h2sqrt, sub_im, one_im, im_polarMap, one_mul, zero_sub]
  have hcos_nn : 0 ≤ Real.cos (ψ / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.mp hψ_abs).1, Real.pi_pos],
       by linarith [(abs_le.mp hψ_abs).2, Real.pi_pos]⟩
  have hv_sq : (critValMinus (polarMap (1 / 4, ψ)) 1).re ^ 2 ≤
      (critValMinus (polarMap (1 / 4, ψ)) 1).im ^ 2 := by
    rw [hv_re, hv_im, neg_sq]
    nlinarith [Real.cos_le_one (ψ / 2), hcos_nn, Real.cos_sq_add_sin_sq (ψ / 2)]
  obtain ⟨s, hs, θ, hθ, hpol⟩ := mem_setU'A_iff.mp hv
  rw [ha_arg] at hθ
  have hs_pos : 0 < s :=
    (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _) two_pos).trans hs.1
  have h2n : (6 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 6 ≤ 2 * n)
  have hθ_lo : -(π / 4) < θ := by
    have h1 : (3 * π / 2) / (2 * n) ≤ (3 * π / 2) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2n
    have h2 : -(3 * π / 2) / (2 * n) ≤ (ψ - π) / (2 * n) :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hψ_abs).1]) (by linarith)
    rw [neg_div] at h2
    linarith [hθ.1]
  have hθ_hi : θ < π / 4 := by
    have h1 : (3 * π / 2) / (2 * n) ≤ (3 * π / 2) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2n
    have h2 : (ψ + π) / (2 * n) ≤ (3 * π / 2) / (2 * n) :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hψ_abs).2]) (by linarith)
    linarith [hθ.2]
  have hcos2 : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hdiff : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq θ]
  have hpol_sq : (polarMap (s, θ)).im ^ 2 < (polarMap (s, θ)).re ^ 2 := by
    rw [re_polarMap, im_polarMap, mul_pow, mul_pow]
    nlinarith [sq_pos_of_pos hs_pos, hdiff, hcos2]
  rw [hpol] at hpol_sq
  linarith
/-- Main $a$-plane theorem (Main Theorem 1): assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), `boundednessLocusA n c` contains a homeomorphic copy
of `Complex.mandelbrotSet` inside `paramWedgeA n c` for $c \in [-1, 0]$ and inside
`paramWedgeA n (-c)` for odd $n \ge 3$ and $c \in [0, 1]$. -/
theorem main_theorem_aplane (hDH : DouadyHubbardMandelbrotLikeHomeomorph) {n : ℕ} {c : ℝ}
    (h : (3 ≤ n ∧ c ∈ Icc (-1 : ℝ) 0) ∨ (3 ≤ n ∧ Odd n ∧ c ∈ Icc (0 : ℝ) 1)) :
    ∃ M : Set ℂ, M ⊆ boundednessLocusA n c ∧
      (c ≤ 0 → M ⊆ paramWedgeA n c) ∧ (0 ≤ c → M ⊆ paramWedgeA n (-c)) ∧
      Nonempty (M ≃ₜ Complex.mandelbrotSet) := by
  rcases h with ⟨hn, hc⟩ | ⟨hn, hodd, hc⟩
  · refine ⟨_, babyMandelbrotA_vPlus_subset_boundednessLocusA n c, fun _ _ ha ↦ ha.1,
      fun hc0 _ ha ↦ ?_, nonempty_homeomorph_mandelbrot_aplane_vPlus hDH hn hc⟩
    have hc_eq : c = 0 := le_antisymm hc.2 hc0
    simpa [hc_eq] using ha.1
  · obtain ⟨_, hsub, hh⟩ := exists_babyMandelbrot_aplane_vMinus hDH hn hodd hc
    refine ⟨_, hsub, fun hc0 _ ha ↦ ?_, fun _ _ ha ↦ ha.1, hh⟩
    have hc_eq : c = 0 := le_antisymm hc0 hc.1
    simpa [hc_eq] using ha.1
end Papers.arxiv_2206_10102
end
