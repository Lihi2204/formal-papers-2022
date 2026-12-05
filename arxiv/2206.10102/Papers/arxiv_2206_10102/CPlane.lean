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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fixed-$a$, Varying-$c$ Parameter Plane and $2n$ Baby Mandelbrot Sets

This module establishes polynomial-like renormalization, Mandelbrot-like parameter wedges, and the
existence of $2n$ pairwise disjoint homeomorphic copies of the Mandelbrot set in the $c$-parameter
plane for $R_{n,a,c}(z) = z^n + a / z^n + c$ with fixed $a \in \mathbb{R}$ and varying
$c \in \mathbb{C}$, studied by Boyd and Mitchell (`arXiv:2206.10102v3`). All results in this
module are proved strictly under standard Lean axioms; topological
homeomorphisms onto quadratic filled Julia sets and `Complex.mandelbrotSet` take the cited
Douady–Hubbard Theorems 2.2 and 2.3 (`DouadyHubbardStraighteningDegTwo` and
`DouadyHubbardMandelbrotLikeHomeomorph`) as explicit hypotheses.

## Main declarations
- `Papers.arxiv_2206_10102.setU'C`, `Papers.arxiv_2206_10102.closedSetU'C`,
  `Papers.arxiv_2206_10102.setUC`, `Papers.arxiv_2206_10102.paramWedgeC`,
  `Papers.arxiv_2206_10102.wedgeS`, `Papers.arxiv_2206_10102.wedgeSWidth`,
  `Papers.arxiv_2206_10102.image_genMcMullen_setU'C_eq`,
  `Papers.arxiv_2206_10102.closure_setU'C_subset_ellipseInterior_cplane`,
  `Papers.arxiv_2206_10102.re_mem_Icc_of_mem_wedgeS`,
  `Papers.arxiv_2206_10102.wedgeSWidth_le_two`,
  `Papers.arxiv_2206_10102.closure_setU'C_subset_setUC`,
  `Papers.arxiv_2206_10102.isPolynomialLikeDegTwo_cplane_sector`.
- `Papers.arxiv_2206_10102.babyMandelCPlus`,
  `Papers.arxiv_2206_10102.nonempty_homeomorph_babyMandelCPlus`,
  `Papers.arxiv_2206_10102.pairwiseDisjoint_paramWedgeC`,
  `Papers.arxiv_2206_10102.babyMandelCMinus`, `Papers.arxiv_2206_10102.babyMandelCMinus_cplane`,
  `Papers.arxiv_2206_10102.conj_mem_babyMandelCPlus_iff`,
  `Papers.arxiv_2206_10102.conj_mem_babyMandelCMinus_iff`,
  `Papers.arxiv_2206_10102.exists_two_mul_n_disjoint_babyMandelbrot_cplane`.

## Source correspondence
Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`), Section 4 (Lemmas
4.3–4.5, Proposition 4.6, Theorems 4.7 and 4.11) and Main Theorem 2(i).
-/

public section
namespace Papers.arxiv_2206_10102
open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

/-! ### Rotational polar sectors, parameter wedges, and auxiliary wedge $\mathbf{S}_t$ -/

/-- The $k$-th open rotational polar sector $\mathbf{U}'_{n,k,a}$ with radii
$|a|^{1/n} / 2 < r < 2$ and angles $(4\pi k - \pi) / (2n) < \theta < (4\pi k + \pi) / (2n)$. -/
noncomputable def setU'C (n : ℕ) (a : ℝ) (k : ℕ) : Set ℂ :=
  polarSector (|a| ^ ((1 : ℝ) / n) / 2) 2
    ((4 * Real.pi * k - Real.pi) / (2 * n)) ((4 * Real.pi * k + Real.pi) / (2 * n))
theorem setU'C_def (n : ℕ) (a : ℝ) (k : ℕ) :
    setU'C n a k = polarSector (|a| ^ ((1 : ℝ) / n) / 2) 2
      ((4 * Real.pi * k - Real.pi) / (2 * n)) ((4 * Real.pi * k + Real.pi) / (2 * n)) := by rfl
@[simp, grind =] theorem mem_setU'C_iff {n : ℕ} {a : ℝ} {k : ℕ} {z : ℂ} :
    z ∈ setU'C n a k ↔ ∃ r ∈ Ioo (|a| ^ ((1 : ℝ) / n) / 2) 2,
      ∃ θ ∈ Ioo ((4 * Real.pi * k - Real.pi) / (2 * n))
        ((4 * Real.pi * k + Real.pi) / (2 * n)), polarMap (r, θ) = z := by
  rw [setU'C_def, mem_polarSector_iff]
/-- For $a > 0$, `setU'C n a k` coincides with `genSectorU' n 2 (a : ℂ) k`. -/
theorem setU'C_eq_genSectorU' (n : ℕ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    setU'C n a k = genSectorU' n 2 (a : ℂ) k := by
  rw [setU'C_def, genSectorU'_def, sectorAngleLo_def, sectorAngleHi_def,
    Complex.norm_real, Real.norm_eq_abs, Complex.arg_ofReal_of_nonneg ha.le, zero_add]
/-- The $k$-th closed rotational polar sector $\overline{\mathbf{U}'_{n,k,a}}$. -/
noncomputable def closedSetU'C (n : ℕ) (a : ℝ) (k : ℕ) : Set ℂ :=
  closedPolarSector (|a| ^ ((1 : ℝ) / n) / 2) 2
    ((4 * Real.pi * k - Real.pi) / (2 * n)) ((4 * Real.pi * k + Real.pi) / (2 * n))
theorem closedSetU'C_def (n : ℕ) (a : ℝ) (k : ℕ) :
    closedSetU'C n a k = closedPolarSector (|a| ^ ((1 : ℝ) / n) / 2) 2
      ((4 * Real.pi * k - Real.pi) / (2 * n)) ((4 * Real.pi * k + Real.pi) / (2 * n)) := by rfl
@[simp, grind =] theorem mem_closedSetU'C_iff {n : ℕ} {a : ℝ} {k : ℕ} {z : ℂ} :
    z ∈ closedSetU'C n a k ↔ ∃ r ∈ Icc (|a| ^ ((1 : ℝ) / n) / 2) 2,
      ∃ θ ∈ Icc ((4 * Real.pi * k - Real.pi) / (2 * n))
        ((4 * Real.pi * k + Real.pi) / (2 * n)), polarMap (r, θ) = z := by
  rw [closedSetU'C_def, mem_closedPolarSector_iff]
/-- For $a > 0$, `closedSetU'C n a k` coincides with `genClosedSectorU' n 2 (a : ℂ) k`. -/
theorem closedSetU'C_eq_genClosedSectorU' (n : ℕ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    closedSetU'C n a k = genClosedSectorU' n 2 (a : ℂ) k := by
  rw [closedSetU'C_def, genClosedSectorU'_def, sectorAngleLo_def, sectorAngleHi_def,
    Complex.norm_real, Real.norm_eq_abs, Complex.arg_ofReal_of_nonneg ha.le, zero_add]
/-- The codomain $\mathbf{U}_{n,a,c} = R_{n,a,c}(\mathbf{U}'_{n,0,a})$ in the $c$-plane regime. -/
noncomputable def setUC (n : ℕ) (a : ℝ) (c : ℂ) : Set ℂ :=
  genMcMullen n (a : ℂ) c '' setU'C n a 0
theorem setUC_def (n : ℕ) (a : ℝ) (c : ℂ) :
    setUC n a c = genMcMullen n (a : ℂ) c '' setU'C n a 0 := by rfl
/-- The $k$-th parameter wedge $\mathbf{W}_{n,a,k} = \{c \in \mathbb{C} \mid v_+ \in
\overline{\mathbf{U}'_{n,k,a}}\}$ in the $c$-parameter plane. -/
noncomputable def paramWedgeC (n : ℕ) (a : ℝ) (k : ℕ) : Set ℂ :=
  (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' closedSetU'C n a k
theorem paramWedgeC_def (n : ℕ) (a : ℝ) (k : ℕ) :
    paramWedgeC n a k = (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' closedSetU'C n a k := by rfl
@[simp, grind =] theorem mem_paramWedgeC_iff {n : ℕ} {a : ℝ} {k : ℕ} {c : ℂ} :
    c ∈ paramWedgeC n a k ↔ critValPlus (a : ℂ) c ∈ closedSetU'C n a k := by
  rw [paramWedgeC_def, mem_image]
  refine ⟨fun ⟨u, hu, huc⟩ ↦ ?_,
    fun hv ↦ ⟨critValPlus (a : ℂ) c, hv, by rw [critValPlus_def]; ring⟩⟩
  rwa [show critValPlus (a : ℂ) c = u by rw [critValPlus_def, ← huc]; ring]
/-- Principal-argument characterization of `paramWedgeC n a 0` for $n \ge 1$ and $a > 0$. -/
theorem mem_paramWedgeC_zero_iff_norm_arg {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {c : ℂ} :
    c ∈ paramWedgeC n a 0 ↔
      a ^ ((1 : ℝ) / n) / 2 ≤ ‖critValPlus (a : ℂ) c‖ ∧ ‖critValPlus (a : ℂ) c‖ ≤ 2 ∧
        -Real.pi / (2 * n) ≤ (critValPlus (a : ℂ) c).arg ∧
        (critValPlus (a : ℂ) c).arg ≤ Real.pi / (2 * n) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hr₁ : 0 < |a| ^ ((1 : ℝ) / n) / 2 :=
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne') _) two_pos
  have hlo : -Real.pi < (4 * Real.pi * (0 : ℕ) - Real.pi) / (2 * n) := by
    rw [Nat.cast_zero, mul_zero, zero_sub, lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hhi : (4 * Real.pi * (0 : ℕ) + Real.pi) / (2 * n) ≤ Real.pi := by
    rw [Nat.cast_zero, mul_zero, zero_add, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  rw [mem_paramWedgeC_iff, closedSetU'C_def, mem_closedPolarSector_iff_norm_arg hr₁ hlo hhi,
    abs_of_pos ha]; simp [zero_sub]
/-- The auxiliary closed polar wedge $\mathbf{S}_t = \{z \in \mathbb{C} \mid 0 \le \lVert z \rVert
\le 2,\; \frac{\pi}{6} + t\frac{\pi}{3} \le \theta \le \frac{\pi}{2} + t\frac{\pi}{3}\}$. -/
noncomputable def wedgeS (t : ℝ) : Set ℂ :=
  closedPolarSector 0 2 (Real.pi / 6 + t * (Real.pi / 3)) (Real.pi / 2 + t * (Real.pi / 3))
theorem wedgeS_def (t : ℝ) :
    wedgeS t = closedPolarSector 0 2
      (Real.pi / 6 + t * (Real.pi / 3)) (Real.pi / 2 + t * (Real.pi / 3)) := by rfl
@[simp, grind =] theorem mem_wedgeS_iff {t : ℝ} {z : ℂ} :
    z ∈ wedgeS t ↔ ∃ r ∈ Icc (0 : ℝ) 2,
      ∃ θ ∈ Icc (Real.pi / 6 + t * (Real.pi / 3)) (Real.pi / 2 + t * (Real.pi / 3)),
        polarMap (r, θ) = z := by
  rw [wedgeS_def, mem_closedPolarSector_iff]
/-- The horizontal width $2\cos(\frac{\pi}{6} + t\frac{\pi}{3}) - 2\cos(\frac{\pi}{2} +
t\frac{\pi}{3})$ of `wedgeS t` for $t \in [0, 1]$. -/
noncomputable def wedgeSWidth (t : ℝ) : ℝ :=
  2 * Real.cos (Real.pi / 6 + t * (Real.pi / 3)) -
    2 * Real.cos (Real.pi / 2 + t * (Real.pi / 3))
theorem wedgeSWidth_def (t : ℝ) :
    wedgeSWidth t = 2 * Real.cos (Real.pi / 6 + t * (Real.pi / 3)) -
      2 * Real.cos (Real.pi / 2 + t * (Real.pi / 3)) := by rfl

/-! ### Rotational sector image invariance and pairwise disjointness -/

private lemma polarMap_pow_shift_two_pi_div (n k : ℕ) (hn : n ≠ 0) (r θ : ℝ) :
    polarMap (r, θ + 2 * Real.pi * k / n) ^ n = polarMap (r, θ) ^ n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [polarMap_pow, polarMap_pow, polarMap_apply, polarMap_apply,
    show (n : ℝ) * (θ + 2 * Real.pi * k / n) = (n : ℝ) * θ + 2 * Real.pi * k by field_simp [hnR],
    show Complex.I * (((n : ℝ) * θ + 2 * Real.pi * k : ℝ) : ℂ) =
      Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
/-- Every rotational sector `setU'C n a k` has the same image under `genMcMullen n (a : ℂ) c` as
`setU'C n a 0`. -/
theorem image_genMcMullen_setU'C_eq (n : ℕ) (a : ℝ) (c : ℂ) (k : ℕ) :
    genMcMullen n (a : ℂ) c '' setU'C n a k = genMcMullen n (a : ℂ) c '' setU'C n a 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [setU'C_def, polarSector_def]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    ext w; simp only [mem_image, mem_setU'C_iff]
    constructor
    · rintro ⟨_, ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, rfl⟩, rfl⟩
      refine ⟨polarMap (r, θ - 2 * Real.pi * k / n),
        ⟨r, hr, θ - 2 * Real.pi * k / n, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · linarith [show (4 * Real.pi * (0 : ℕ) - Real.pi) / (2 * n) =
          (4 * Real.pi * k - Real.pi) / (2 * n) - 2 * Real.pi * k / n by field_simp [hnR]; ring]
      · linarith [show (4 * Real.pi * (0 : ℕ) + Real.pi) / (2 * n) =
          (4 * Real.pi * k + Real.pi) / (2 * n) - 2 * Real.pi * k / n by field_simp [hnR]; ring]
      · have hpow := polarMap_pow_shift_two_pi_div n k hn r (θ - 2 * Real.pi * k / n)
        rw [sub_add_cancel] at hpow; simp only [genMcMullen_def, hpow]
    · rintro ⟨_, ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, rfl⟩, rfl⟩
      refine ⟨polarMap (r, θ + 2 * Real.pi * k / n),
        ⟨r, hr, θ + 2 * Real.pi * k / n, ⟨?_, ?_⟩, rfl⟩,
        by simp only [genMcMullen_def, polarMap_pow_shift_two_pi_div n k hn]⟩
      · linarith [show (4 * Real.pi * k - Real.pi) / (2 * n) =
          (4 * Real.pi * (0 : ℕ) - Real.pi) / (2 * n) + 2 * Real.pi * k / n by
            field_simp [hnR]; ring]
      · linarith [show (4 * Real.pi * k + Real.pi) / (2 * n) =
          (4 * Real.pi * (0 : ℕ) + Real.pi) / (2 * n) + 2 * Real.pi * k / n by
            field_simp [hnR]; ring]
/-- The image of `setU'C n a k` under `genMcMullen n (a : ℂ) c` equals `setUC n a c`. -/
theorem image_genMcMullen_setU'C_eq_setUC (n : ℕ) (a : ℝ) (c : ℂ) (k : ℕ) :
    genMcMullen n (a : ℂ) c '' setU'C n a k = setUC n a c :=
  image_genMcMullen_setU'C_eq n a c k
/-- For $a \ne 0$, the closed sectors `closedSetU'C n a k` ($0 \le k < n$) are pairwise disjoint. -/
theorem pairwiseDisjoint_closedSetU'C {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.PairwiseDisjoint (Set.Iio n) (closedSetU'C n a) := by
  intro k₁ hk₁ k₂ hk₂ hne; rw [onFun, Set.disjoint_left]; intro z hz₁ hz₂
  have hn : 0 < n := Nat.zero_lt_of_lt hk₁
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have hr₀ : 0 < |a| ^ ((1 : ℝ) / n) / 2 :=
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha) _) two_pos
  obtain ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩ := mem_closedSetU'C_iff.mp hz₁
  obtain ⟨r₂, hr₂, θ₂, hθ₂, heq⟩ := mem_closedSetU'C_iff.mp hz₂
  have hstrip : ∀ {k : ℕ} {θ : ℝ}, k < n →
      θ ∈ Icc ((4 * Real.pi * k - Real.pi) / (2 * n)) ((4 * Real.pi * k + Real.pi) / (2 * n)) →
      θ ∈ Ico (-Real.pi / (2 * n)) (-Real.pi / (2 * n) + 2 * Real.pi) := by
    intro k θ hk ⟨hlo, hhi⟩
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have h0 : -Real.pi ≤ 4 * Real.pi * k - Real.pi := by
      linarith [show (0 : ℝ) ≤ 4 * Real.pi * k by positivity]
    refine ⟨(div_le_div_of_nonneg_right h0 h2n.le).trans hlo, hhi.trans_lt ?_⟩
    rw [div_add' _ _ _ h2n.ne', div_lt_div_iff_of_pos_right h2n]; nlinarith [Real.pi_pos]
  have hinj := injOn_polarMap (-Real.pi / (2 * n))
    ⟨hr₀.trans_le hr₁.1, hstrip hk₁ hθ₁⟩ ⟨hr₀.trans_le hr₂.1, hstrip hk₂ hθ₂⟩ heq.symm
  have hθ_eq : θ₁ = θ₂ := congrArg Prod.snd hinj
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hk_le : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hθ₁.2, hθ₂.1, (div_lt_div_iff_of_pos_right h2n).mpr
      (by nlinarith [Real.pi_pos] : 4 * Real.pi * k₁ + Real.pi < 4 * Real.pi * k₂ - Real.pi)]
  · exact hne rfl
  · have hk_le : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hθ₂.2, hθ₁.1, (div_lt_div_iff_of_pos_right h2n).mpr
      (by nlinarith [Real.pi_pos] : 4 * Real.pi * k₂ + Real.pi < 4 * Real.pi * k₁ - Real.pi)]
/-- For $a \ne 0$, the open sectors `setU'C n a k` ($0 \le k < n$) are pairwise disjoint. -/
theorem pairwiseDisjoint_setU'C {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.PairwiseDisjoint (Set.Iio n) (setU'C n a) :=
  fun _ hk₁ _ hk₂ hne ↦ (pairwiseDisjoint_closedSetU'C ha hk₁ hk₂ hne).mono
    polarSector_subset_closedPolarSector polarSector_subset_closedPolarSector
/-- For $a \ne 0$, the parameter wedges `paramWedgeC n a k` ($0 \le k < n$) are pairwise
disjoint. -/
theorem pairwiseDisjoint_paramWedgeC {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.PairwiseDisjoint (Set.Iio n) (paramWedgeC n a) := by
  intro k₁ hk₁ k₂ hk₂ hne; rw [onFun, Set.disjoint_left]
  exact fun _ hc₁ hc₂ ↦ Set.disjoint_left.mp (pairwiseDisjoint_closedSetU'C ha hk₁ hk₂ hne)
    (mem_paramWedgeC_iff.mp hc₁) (mem_paramWedgeC_iff.mp hc₂)

/-! ### Focal ellipse containment in the $c$-plane regime -/

private lemma two_pow_six_le {n : ℕ} (hn : 5 ≤ n) : (64 : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
  (show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
/-- For $n \ge 5$, $[1, 4] \subseteq [1, (2^{n+1} - 8)^2 / 16]$. -/
theorem icc_one_four_subset_cplaneRange {n : ℕ} (hn : 5 ≤ n) :
    Set.Icc (1 : ℝ) 4 ⊆ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16) := by
  intro a ⟨ha₁, ha₂⟩
  have h56 : (56 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (n + 1) - 8) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [two_pow_six_le hn]) 2
  exact ⟨ha₁, by linarith⟩
private lemma norm_ofReal_lt_two_pow_two_mul {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) :
    ‖(a : ℂ)‖ < (2 : ℝ) ^ (2 * n) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.1])]
  have hlt : (2 : ℝ) ^ (n + 1) - 8 < 4 * (2 : ℝ) ^ n := by
    rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hsq := pow_lt_pow_left₀ hlt (by linarith [two_pow_six_le hn]) two_ne_zero
  have h2n : (4 * (2 : ℝ) ^ n) ^ 2 / 16 = (2 : ℝ) ^ (2 * n) := by rw [mul_comm 2 n, pow_mul]; ring
  linarith [ha.2]
/-- Closure identity `closure (setU'C n a k) = closedSetU'C n a k` across the $c$-plane range. -/
theorem closure_setU'C_eq_closedSetU'C {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (k : ℕ) :
    closure (setU'C n a k) = closedSetU'C n a k := by
  have ha_pos : 0 < a := by linarith [ha.1]
  rw [setU'C_eq_genSectorU' n ha_pos k, closedSetU'C_eq_genClosedSectorU' n ha_pos k]
  exact closure_genSectorU'_eq_genClosedSectorU' (by omega) two_pos
    (norm_ofReal_lt_two_pow_two_mul hn ha) k
/-- Across the $c$-plane range, `setUC n a c` equals `genHalfEllipseU n 2 (a : ℂ) c`. -/
theorem setUC_eq_genHalfEllipseU {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (c : ℂ) :
    setUC n a c = genHalfEllipseU n 2 (a : ℂ) c := by
  have ha_pos : 0 < a := by linarith [ha.1]
  rw [setUC_def, setU'C_eq_genSectorU' n ha_pos 0]
  exact image_genMcMullen_genSectorU' (by omega) two_pos (Complex.ofReal_ne_zero.mpr ha_pos.ne')
    (norm_ofReal_lt_two_pow_two_mul hn ha) c 0
/-- For $a \ge 0$ and $\lVert v_+ \rVert \le 2$, $\lVert v_- \rVert \le 2 + 4\sqrt{a}$. -/
theorem norm_critValMinus_le_of_norm_critValPlus_le {a : ℝ} (ha : 0 ≤ a) {c : ℂ}
    (hv : ‖critValPlus (a : ℂ) c‖ ≤ 2) :
    ‖critValMinus (a : ℂ) c‖ ≤ 2 + 4 * Real.sqrt a := by
  have hdiff : critValMinus (a : ℂ) c = critValPlus (a : ℂ) c - 4 * sqrtC (a : ℂ) := by
    rw [critValMinus_def, critValPlus_def]; ring
  have h4 : ‖4 * sqrtC (a : ℂ)‖ = 4 * Real.sqrt a := by
    rw [norm_mul, Complex.norm_ofNat, norm_sqrtC, Complex.norm_real, Real.norm_of_nonneg ha]
  linarith [congrArg Norm.norm hdiff, norm_sub_le (critValPlus (a : ℂ) c) (4 * sqrtC (a : ℂ))]
/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and $\lVert v_+ \rVert \le 2$, the closed
disc $\overline{\mathbb{D}(0, 2)}$ lies inside `genEllipseInterior n 2 (a : ℂ) c`. -/
theorem closedBall_two_subset_genEllipseInterior_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) {c : ℂ}
    (hv : ‖critValPlus (a : ℂ) c‖ ≤ 2) :
    Metric.closedBall (0 : ℂ) 2 ⊆ genEllipseInterior n 2 (a : ℂ) c := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hvm := norm_critValMinus_le_of_norm_critValPlus_le ha_pos.le hv
  have hsqrt : Real.sqrt a ≤ ((2 : ℝ) ^ (n + 1) - 8) / 4 :=
    (Real.sqrt_le_left (by linarith [two_pow_six_le hn])).mpr (by linarith [ha.2])
  have ha_div : 0 < ‖(a : ℂ)‖ / (2 : ℝ) ^ n := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]; positivity
  intro z hz; rw [mem_genEllipseInterior_iff]
  linarith [mem_closedBall_zero_iff.mp hz, norm_sub_le z (critValMinus (a : ℂ) c),
    norm_sub_le z (critValPlus (a : ℂ) c), pow_succ' (2 : ℝ) n]
/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and $\lVert v_+ \rVert \le 2$, the closure of
`setU'C n a k` lies inside `genEllipseInterior n 2 (a : ℂ) c`. -/
theorem closure_setU'C_subset_genEllipseInterior_general {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) {c : ℂ}
    (hv : ‖critValPlus (a : ℂ) c‖ ≤ 2) (k : ℕ) :
    closure (setU'C n a k) ⊆ genEllipseInterior n 2 (a : ℂ) c :=
  (closure_minimal (setU'C_def n a k ▸ polarSector_subset_closedPolarSector.trans fun _ hz ↦
      mem_closedBall_zero_iff.mpr (norm_mem_Icc_of_mem_closedPolarSector (by positivity) hz).2)
    isClosed_closedBall).trans (closedBall_two_subset_genEllipseInterior_cplane hn ha hv)
/-- For $n \ge 5$, $1 \le a \le 4$, and $c \in \mathbf{W}_{n,a,k}$, `closure (setU'C n a k)` lies in
`genEllipseInterior n 2 (a : ℂ) c`. -/
theorem closure_setU'C_subset_ellipseInterior_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 4) {k : ℕ} {c : ℂ} (hc : c ∈ paramWedgeC n a k) :
    closure (setU'C n a k) ⊆ genEllipseInterior n 2 (a : ℂ) c :=
  closure_setU'C_subset_genEllipseInterior_general hn (icc_one_four_subset_cplaneRange hn ha)
    ((norm_mem_Icc_of_mem_closedPolarSector (by positivity)
      (closedSetU'C_def n a k ▸ mem_paramWedgeC_iff.mp hc)).2) k

/-! ### Real-width bounds for $\mathbf{S}_t$ and half-ellipse containment -/

/-- For $t \in [0, 1]$, every point of `wedgeS t` has real part in
$[2\cos(\frac{\pi}{2} + t\frac{\pi}{3}),\; 2\cos(\frac{\pi}{6} + t\frac{\pi}{3})]$. -/
theorem re_mem_Icc_of_mem_wedgeS {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ wedgeS t) :
    z.re ∈ Set.Icc (2 * Real.cos (Real.pi / 2 + t * (Real.pi / 3)))
      (2 * Real.cos (Real.pi / 6 + t * (Real.pi / 3))) := by
  obtain ⟨r, ⟨hr₀, hr₂⟩, θ, ⟨hθ₁, hθ₂⟩, rfl⟩ := mem_wedgeS_iff.mp hz
  rw [re_polarMap]; have hpi := Real.pi_pos
  have hlo : 0 ≤ Real.pi / 6 + t * (Real.pi / 3) := by nlinarith [ht.1]
  have hhi : Real.pi / 2 + t * (Real.pi / 3) ≤ Real.pi := by nlinarith [ht.2]
  have hc_hi := Real.cos_le_cos_of_nonneg_of_le_pi hlo (hθ₂.trans hhi) hθ₁
  have hc_lo := Real.cos_le_cos_of_nonneg_of_le_pi (hlo.trans hθ₁) hhi hθ₂
  have hc_pos : 0 ≤ Real.cos (Real.pi / 6 + t * (Real.pi / 3)) := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hlo (by linarith) (by nlinarith [ht.2])
  have hc_neg : Real.cos (Real.pi / 2 + t * (Real.pi / 3)) ≤ 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhi (by nlinarith [ht.1])
  exact ⟨by nlinarith, by nlinarith⟩
/-- Any two points in `wedgeS t` ($t \in [0, 1]$) have real-part difference at most
`wedgeSWidth t`. -/
theorem re_sub_re_le_wedgeSWidth {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ wedgeS t) (hz₂ : z₂ ∈ wedgeS t) :
    z₁.re - z₂.re ≤ wedgeSWidth t := by
  rw [wedgeSWidth_def]
  linarith [(re_mem_Icc_of_mem_wedgeS ht hz₁).2, (re_mem_Icc_of_mem_wedgeS ht hz₂).1]
/-- Trigonometric identity `wedgeSWidth t = 2 * sin (π / 3 + t * (π / 3))`. -/
theorem wedgeSWidth_eq_two_mul_sin (t : ℝ) :
    wedgeSWidth t = 2 * Real.sin (Real.pi / 3 + t * (Real.pi / 3)) := by
  rw [wedgeSWidth_def, Real.cos_add, Real.cos_add, Real.sin_add, Real.cos_pi_div_six,
    Real.sin_pi_div_six, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_three,
    Real.cos_pi_div_three]; ring
/-- The horizontal width `wedgeSWidth t` is bounded above by $2$. -/
theorem wedgeSWidth_le_two (t : ℝ) : wedgeSWidth t ≤ 2 := by
  rw [wedgeSWidth_eq_two_mul_sin]; linarith [Real.sin_le_one (Real.pi / 3 + t * (Real.pi / 3))]
/-- The horizontal width `wedgeSWidth t` attains its maximum $2$ at $t = 1 / 2$. -/
theorem wedgeSWidth_half : wedgeSWidth (1 / 2) = 2 := by
  rw [wedgeSWidth_eq_two_mul_sin, show Real.pi / 3 + 1 / 2 * (Real.pi / 3) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]
/-- Every closed sector `closedSetU'C n a k` ($n \ge 3$, $|a| \le 4^n$) whose angular interval
contains $\pi / 2$ is contained in `wedgeS t` for some $t \in [0, 1]$. -/
theorem exists_wedgeS_superset_closedSetU'C {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : |a| ≤ 4 ^ n)
    {k : ℕ} (hpi2 : Real.pi / 2 ∈ Set.Icc ((4 * Real.pi * k - Real.pi) / (2 * n))
      ((4 * Real.pi * k + Real.pi) / (2 * n))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, closedSetU'C n a k ⊆ wedgeS t := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let θ₁ := (4 * Real.pi * k - Real.pi) / (2 * n)
  let θ₂ := (4 * Real.pi * k + Real.pi) / (2 * n)
  have hspan : θ₂ - θ₁ ≤ Real.pi / 3 := by
    rw [show θ₂ - θ₁ = Real.pi / n by
      dsimp [θ₁, θ₂]; field_simp [show (n : ℝ) ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hnR
  let t := (θ₁ - Real.pi / 6) / (Real.pi / 3)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [t]; rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith [hpi2.2, hspan], by linarith [hpi2.1]⟩
  have h4 := Real.rpow_le_rpow (abs_nonneg a) ha (by positivity : (0 : ℝ) ≤ 1 / n)
  rw [← Real.rpow_natCast 4 n, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel (by positivity), Real.rpow_one] at h4
  refine ⟨t, ht, ?_⟩
  rw [closedSetU'C_def, wedgeS_def, closedPolarSector_def, closedPolarSector_def]
  refine image_mono (Set.prod_mono (Icc_subset_Icc (by positivity) le_rfl) (Icc_subset_Icc ?_ ?_))
  · dsimp [t, θ₁]; field_simp [Real.pi_ne_zero]; ring_nf; rfl
  · linarith [show Real.pi / 6 + t * (Real.pi / 3) = θ₁ by
      dsimp [t]; field_simp [Real.pi_ne_zero]; ring]
/-- For $n \ge 5$ and $a \ge 1$, any two points in `closedSetU'C n a k` have real-part difference
strictly less than $2$. -/
theorem re_sub_re_lt_two_of_mem_closedSetU'C {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 1 ≤ a) (k : ℕ)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ closedSetU'C n a k) (hw₂ : w₂ ∈ closedSetU'C n a k) :
    w₁.re - w₂.re < 2 := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hr₀ : 0 < |a| ^ ((1 : ℝ) / n) / 2 :=
    div_pos (Real.rpow_pos_of_pos (by linarith [le_abs_self a]) _) two_pos
  obtain ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩ := mem_closedSetU'C_iff.mp hw₁
  obtain ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩ := mem_closedSetU'C_iff.mp hw₂
  have hr₁_pos := hr₀.trans_le hr₁.1; have hr₂_pos := hr₀.trans_le hr₂.1
  rw [re_polarMap, re_polarMap]
  by_cases hc1 : Real.cos θ₁ < 0
  · linarith [mul_neg_of_pos_of_neg hr₁_pos hc1,
      show -2 ≤ r₂ * Real.cos θ₂ by nlinarith [Real.neg_one_le_cos θ₂, hr₂.2, hr₂_pos]]
  · by_cases hc2 : 0 < Real.cos θ₂
    · linarith [mul_pos hr₂_pos hc2,
        show r₁ * Real.cos θ₁ ≤ 2 by nlinarith [Real.cos_le_one θ₁, hr₁.2, hr₁_pos]]
    · push Not at hc1 hc2
      have hwidth : (4 * Real.pi * k + Real.pi) / (2 * n) -
          (4 * Real.pi * k - Real.pi) / (2 * n) = Real.pi / n := by
        field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
      have hspan : |θ₁ - θ₂| ≤ Real.pi / n :=
        abs_le.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
      have hcd : Real.cos θ₁ - Real.cos θ₂ ≤ Real.pi / 5 :=
        ((le_abs_self _).trans (Real.abs_cos_sub_cos_le θ₁ θ₂)).trans
          (hspan.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hnR))
      have hm₁ : r₁ * Real.cos θ₁ ≤ 2 * Real.cos θ₁ := mul_le_mul_of_nonneg_right hr₁.2 hc1
      have hm₂ : -2 * Real.cos θ₂ ≥ -r₂ * Real.cos θ₂ := by nlinarith [hr₂.2]
      linarith [Real.pi_lt_four]
/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and $c \in \mathbf{W}_{n,a,k}$, the closure
of `setU'C n a k` is contained in `setUC n a c`. -/
theorem closure_setU'C_subset_setUC {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) {k : ℕ} {c : ℂ}
    (hc : c ∈ paramWedgeC n a k) :
    closure (setU'C n a k) ⊆ setUC n a c := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hv_mem := mem_paramWedgeC_iff.mp hc
  have hv_norm : ‖critValPlus (a : ℂ) c‖ ≤ 2 :=
    (norm_mem_Icc_of_mem_closedPolarSector (by positivity) (closedSetU'C_def n a k ▸ hv_mem)).2
  have hell := closure_setU'C_subset_genEllipseInterior_general hn ha hv_norm k
  rw [setUC_eq_genHalfEllipseU hn ha c]
  intro z hz; rw [mem_genHalfEllipseU_ofReal_iff two_pos ha_pos]
  refine ⟨hell hz, ?_⟩
  have hdiff := re_sub_re_lt_two_of_mem_closedSetU'C hn ha.1 k hv_mem
    (closure_setU'C_eq_closedSetU'C hn ha k ▸ hz)
  have hv_re : (critValPlus (a : ℂ) c).re = c.re + 2 * Real.sqrt a := by
    rw [critValPlus_def, sqrtC_ofReal_nonneg ha_pos.le]; simp
  linarith [Real.one_le_sqrt.mpr ha.1]
/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and $c \in \mathbf{W}_{n,a,k}$,
`setU'C n a k ⊆ setUC n a c`. -/
theorem setU'C_subset_setUC {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) {k : ℕ} {c : ℂ}
    (hc : c ∈ paramWedgeC n a k) :
    setU'C n a k ⊆ setUC n a c :=
  subset_closure.trans (closure_setU'C_subset_setUC hn ha hc)

/-! ### Degree-2 polynomial-like renormalization and Mandelbrot-like family -/

/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and $c \in \mathbf{W}_{n,a,k}$,
`genMcMullen n (a : ℂ) c` is degree-$2$ polynomial-like from `setU'C n a k` onto `setUC n a c`. -/
theorem isPolynomialLikeDegTwo_cplane_sector {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (k : ℕ) {c : ℂ}
    (hc : c ∈ paramWedgeC n a k) :
    Dynamics.IsPolynomialLikeDegTwo (genMcMullen n (a : ℂ) c) (setU'C n a k) (setUC n a c) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hcl := closure_setU'C_subset_setUC hn ha hc
  rw [setU'C_eq_genSectorU' n ha_pos k, setUC_eq_genHalfEllipseU hn ha c] at hcl ⊢
  exact isPolynomialLikeDegTwo_genSectorU' (by omega) two_pos
    (Complex.ofReal_ne_zero.mpr ha_pos.ne') (norm_ofReal_lt_two_pow_two_mul hn ha) c k hcl
/-- By Douady–Hubbard straightening (`DouadyHubbardStraighteningDegTwo`), the non-escaping set of
`genMcMullen n (a : ℂ) c` in `setU'C n a k` embeds into `filledJuliaSet n (a : ℂ) c` and is
homeomorphic to a quadratic filled Julia set. -/
theorem exists_filledJulia_homeomorph_cplane_sector (hDH : DouadyHubbardStraighteningDegTwo)
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (k : ℕ) {c : ℂ}
    (hc : c ∈ paramWedgeC n a k) :
    Dynamics.filledJuliaSetOn (genMcMullen n (a : ℂ) c) (setU'C n a k) ⊆
        filledJuliaSet n (a : ℂ) c ∧
      ∃ q : ℂ, Nonempty (Dynamics.filledJuliaSetOn (genMcMullen n (a : ℂ) c) (setU'C n a k) ≃ₜ
        (Complex.quadraticPoly q).filledJuliaSet) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  obtain ⟨q, φ, _⟩ := hDH (isPolynomialLikeDegTwo_cplane_sector hn ha k hc)
  refine ⟨?_, q, ⟨φ⟩⟩
  rw [setU'C_eq_genSectorU' n ha_pos k]
  exact filledJuliaSetOn_genSectorU'_subset_filledJuliaSet n 2 (a : ℂ) c k
/-- For $n \ge 5$, $1 \le a \le (2^{n+1} - 8)^2 / 16$, and any $k \in \mathbb{N}$, the varying-$c$
family `c ↦ genMcMullen n (a : ℂ) c` on `setU'C n a k` over `paramWedgeC n a k` is a degree-$2$
Mandelbrot-like analytic family. -/
theorem isMandelbrotLikeFamily_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (k : ℕ) :
    Dynamics.IsMandelbrotLikeFamily (fun c z ↦ genMcMullen n (a : ℂ) c z)
      (fun _ ↦ setU'C n a k) (fun c ↦ setUC n a c)
      {c : ℂ | closure (setU'C n a k) ⊆ setUC n a c} (paramWedgeC n a k)
      (fun _ ↦ critPt n (a : ℂ) (2 * k))
      (fun t ↦ polarRectBoundary (‖(a : ℂ)‖ ^ ((1 : ℝ) / n) / 2) 2
        (sectorAngleLo n (a : ℂ) k) (sectorAngleHi n (a : ℂ) k) t - 2 * sqrtC (a : ℂ)) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hU' : (fun _ : ℂ ↦ setU'C n a k) = (fun _ ↦ genSectorU' n 2 (a : ℂ) k) :=
    funext fun _ ↦ setU'C_eq_genSectorU' n ha_pos k
  have hU : (fun c : ℂ ↦ setUC n a c) = (fun c ↦ genHalfEllipseU n 2 (a : ℂ) c) :=
    funext fun c ↦ setUC_eq_genHalfEllipseU hn ha c
  have hΛ : {c : ℂ | closure (setU'C n a k) ⊆ setUC n a c} =
      {c : ℂ | closure (genSectorU' n 2 (a : ℂ) k) ⊆ genHalfEllipseU n 2 (a : ℂ) c} := by
    ext c
    simp only [Set.mem_ofPred_eq, setU'C_eq_genSectorU' n ha_pos k, setUC_eq_genHalfEllipseU hn ha]
  have hW : paramWedgeC n a k =
      (fun u ↦ u - 2 * sqrtC (a : ℂ)) '' genClosedSectorU' n 2 (a : ℂ) k := by
    rw [paramWedgeC_def, closedSetU'C_eq_genClosedSectorU' n ha_pos k]
  rw [hU', hU, hΛ, hW]
  refine isMandelbrotLikeFamily_cplane_sector (by omega) two_pos
    (Complex.ofReal_ne_zero.mpr ha_pos.ne') (norm_ofReal_lt_two_pow_two_mul hn ha) k fun c hc ↦ ?_
  rw [← hW] at hc
  rw [← setU'C_eq_genSectorU' n ha_pos k, ← setUC_eq_genHalfEllipseU hn ha c]
  exact closure_setU'C_subset_setUC hn ha hc

/-! ### $v_+$ baby Mandelbrot sets in the left half-plane -/

/-- The $k$-th $v_+$ baby Mandelbrot set in the $c$-parameter plane, consisting of parameters
$c \in \mathbf{W}_{n,a,k}$ whose critical value $v_+$ never escapes `setU'C n a k`. -/
noncomputable def babyMandelCPlus (n : ℕ) (a : ℝ) (k : ℕ) : Set ℂ :=
  {c : ℂ | c ∈ paramWedgeC n a k ∧
    ∀ m : ℕ, (genMcMullen n (a : ℂ) c)^[m] (critValPlus (a : ℂ) c) ∈ setU'C n a k}
theorem babyMandelCPlus_def (n : ℕ) (a : ℝ) (k : ℕ) :
    babyMandelCPlus n a k = {c : ℂ | c ∈ paramWedgeC n a k ∧
      ∀ m : ℕ, (genMcMullen n (a : ℂ) c)^[m] (critValPlus (a : ℂ) c) ∈ setU'C n a k} := by rfl
@[simp, grind =] theorem mem_babyMandelCPlus_iff {n : ℕ} {a : ℝ} {k : ℕ} {c : ℂ} :
    c ∈ babyMandelCPlus n a k ↔ c ∈ paramWedgeC n a k ∧
      ∀ m : ℕ, (genMcMullen n (a : ℂ) c)^[m] (critValPlus (a : ℂ) c) ∈ setU'C n a k := by rfl
/-- `babyMandelCPlus n a k` is contained in `paramWedgeC n a k`. -/
theorem babyMandelCPlus_subset_paramWedgeC (n : ℕ) (a : ℝ) (k : ℕ) :
    babyMandelCPlus n a k ⊆ paramWedgeC n a k := fun _ hc ↦ hc.1
/-- For every $c \in \mathrm{babyMandelCPlus}(n,a,k)$, $v_+ \in \mathrm{filledJuliaSet}(n,a,c)$. -/
theorem babyMandelCPlus_subset_critValPlus_filledJuliaSet (n : ℕ) (a : ℝ) (k : ℕ) :
    babyMandelCPlus n a k ⊆ {c : ℂ | critValPlus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} :=
  fun _ hc ↦ mem_filledJuliaSet_of_forall_mem_bounded (setU'C_def n a k ▸ isBounded_polarSector)
    (fun h0 ↦ ne_zero_of_mem_polarSector (by positivity) (setU'C_def n a k ▸ h0) rfl) hc.2
/-- Every `babyMandelCPlus n a k` is a subset of `boundednessLocusC n (a : ℂ)`. -/
theorem babyMandelCPlus_subset_boundednessLocusC (n : ℕ) (a : ℝ) (k : ℕ) :
    babyMandelCPlus n a k ⊆ boundednessLocusC n (a : ℂ) :=
  fun _ hc ↦ mem_boundednessLocusC_iff.mpr
    (Or.inl (babyMandelCPlus_subset_critValPlus_filledJuliaSet n a k hc))
/-- For $a \ge 1$, every $c \in \mathrm{babyMandelCPlus}(n,a,k)$ satisfies $\mathrm{Re}(c) < 0$. -/
theorem re_neg_of_mem_babyMandelCPlus {n : ℕ} {a : ℝ} (ha : 1 ≤ a) {k : ℕ} {c : ℂ}
    (hc : c ∈ babyMandelCPlus n a k) : c.re < 0 := by
  have hv0 : critValPlus (a : ℂ) c ∈ setU'C n a k := by simpa using hc.2 0
  have hv_lt : ‖critValPlus (a : ℂ) c‖ < 2 :=
    (norm_mem_Ioo_of_mem_polarSector (by positivity) (setU'C_def n a k ▸ hv0)).2
  have hv_re : (critValPlus (a : ℂ) c).re = c.re + 2 * Real.sqrt a := by
    rw [critValPlus_def, sqrtC_ofReal_nonneg (by linarith)]; simp
  linarith [(Complex.re_le_norm _).trans_lt hv_lt, Real.one_le_sqrt.mpr ha]
/-- For $a \ne 0$, the $n$ sets `babyMandelCPlus n a k` ($0 \le k < n$) are pairwise disjoint. -/
theorem pairwiseDisjoint_babyMandelCPlus {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.PairwiseDisjoint (Set.Iio n) (babyMandelCPlus n a) :=
  fun k₁ hk₁ k₂ hk₂ hne ↦ (pairwiseDisjoint_paramWedgeC ha hk₁ hk₂ hne).mono
    (babyMandelCPlus_subset_paramWedgeC n a k₁) (babyMandelCPlus_subset_paramWedgeC n a k₂)
/-- Across $1 \le a \le (2^{n+1} - 8)^2 / 16$ ($n \ge 5$), assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), each `babyMandelCPlus n a k` is homeomorphic to
`Complex.mandelbrotSet`. -/
theorem nonempty_homeomorph_babyMandelCPlus_general (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) (((2 : ℝ) ^ (n + 1) - 8) ^ 2 / 16)) (k : ℕ) :
    Nonempty (babyMandelCPlus n a k ≃ₜ Complex.mandelbrotSet) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hcrit : ∀ c ∈ paramWedgeC n a k, critPt n (a : ℂ) (2 * k) ∈ setU'C n a k := fun _ _ ↦ by
    rw [setU'C_eq_genSectorU' n ha_pos k]
    exact critPt_even_mem_genSectorU' (by omega) two_pos
      (Complex.ofReal_ne_zero.mpr ha_pos.ne') (norm_ofReal_lt_two_pow_two_mul hn ha) k
  have hhom := DouadyHubbardMandelbrotLikeHomeomorph.nonempty_homeomorph_critVal hDH
    (isMandelbrotLikeFamily_cplane hn ha k) hcrit
  have heq : {c ∈ paramWedgeC n a k | ∀ m : ℕ,
      (genMcMullen n (a : ℂ) c)^[m] (genMcMullen n (a : ℂ) c (critPt n (a : ℂ) (2 * k))) ∈
        setU'C n a k} = babyMandelCPlus n a k := by
    ext c
    simp only [Set.mem_sep_iff, mem_babyMandelCPlus_iff,
      genMcMullen_critPt_even (by omega : n ≠ 0) (a : ℂ) c k]
  rwa [heq] at hhom
/-- For $n \ge 5$, $1 \le a \le 4$, and any $k \in \mathbb{N}$, assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), `babyMandelCPlus n a k` is homeomorphic to
`Complex.mandelbrotSet`, lies in `{c | critValPlus a c ∈ filledJuliaSet n a c}`
(`⊆ boundednessLocusC n a`), and satisfies $\mathrm{Re}(c) < 0$. -/
theorem nonempty_homeomorph_babyMandelCPlus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 4) (k : ℕ) :
    Nonempty (babyMandelCPlus n a k ≃ₜ Complex.mandelbrotSet) ∧
      babyMandelCPlus n a k ⊆ {c : ℂ | critValPlus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
      babyMandelCPlus n a k ⊆ boundednessLocusC n (a : ℂ) ∧
      ∀ c ∈ babyMandelCPlus n a k, c.re < 0 :=
  ⟨nonempty_homeomorph_babyMandelCPlus_general hDH hn (icc_one_four_subset_cplaneRange hn ha) k,
    babyMandelCPlus_subset_critValPlus_filledJuliaSet n a k,
    babyMandelCPlus_subset_boundednessLocusC n a k,
    fun _ hc ↦ re_neg_of_mem_babyMandelCPlus ha.1 hc⟩
/-- For $n \ge 5$ and $1 \le a \le 4$, assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), the $c$-plane boundedness locus contains $n$ pairwise
disjoint copies of `Complex.mandelbrotSet` associated with $v_+$ in $\{c \mid \mathrm{Re}(c) < 0\}$.
-/
theorem exists_n_disjoint_babyMandelbrot_cplane (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 4) :
    ∃ M : Fin n → Set ℂ, Pairwise (Disjoint on M) ∧
      ∀ i : Fin n, Nonempty (M i ≃ₜ Complex.mandelbrotSet) ∧
        M i ⊆ {c : ℂ | critValPlus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
        M i ⊆ boundednessLocusC n (a : ℂ) ∧ ∀ c ∈ M i, c.re < 0 :=
  ⟨fun i ↦ babyMandelCPlus n a i.1,
    fun i j hij ↦ pairwiseDisjoint_babyMandelCPlus (by linarith [ha.1]) i.2 j.2
      (Fin.val_ne_of_ne hij),
    fun i ↦ nonempty_homeomorph_babyMandelCPlus hDH hn ha i.1⟩

/-! ### Imaginary-axis reflection, $v_-$ baby Mandelbrot sets, real symmetry, and $2n$ copies -/

/-- The $k$-th $v_-$ baby Mandelbrot set in the $c$-parameter plane, obtained by reflecting
`babyMandelCPlus n a k` across the imaginary axis via $c \mapsto -\overline{c}$. -/
noncomputable def babyMandelCMinus (n : ℕ) (a : ℝ) (k : ℕ) : Set ℂ :=
  (fun c ↦ -starRingEnd ℂ c) '' babyMandelCPlus n a k
theorem babyMandelCMinus_def (n : ℕ) (a : ℝ) (k : ℕ) :
    babyMandelCMinus n a k = (fun c ↦ -starRingEnd ℂ c) '' babyMandelCPlus n a k := by rfl
@[simp, grind =] theorem mem_babyMandelCMinus_iff {n : ℕ} {a : ℝ} {k : ℕ} {c : ℂ} :
    c ∈ babyMandelCMinus n a k ↔ -starRingEnd ℂ c ∈ babyMandelCPlus n a k := by
  rw [babyMandelCMinus_def, mem_image]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ by simpa [← heq] using hw, fun hc ↦ ⟨-starRingEnd ℂ c, hc, by simp⟩⟩
private lemma conj_polarMap (r θ : ℝ) : starRingEnd ℂ (polarMap (r, θ)) = polarMap (r, -θ) := by
  rw [polarMap_apply, polarMap_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring_nf
private lemma conj_mem_setU'C_zero_iff {n : ℕ} {a : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ setU'C n a 0 ↔ z ∈ setU'C n a 0 := by
  have h0 : (4 * Real.pi * (0 : ℕ) - Real.pi) / (2 * n) =
      -((4 * Real.pi * (0 : ℕ) + Real.pi) / (2 * n)) := by simp [zero_sub, neg_div]
  have hinv : ∀ w : ℂ, w ∈ setU'C n a 0 → starRingEnd ℂ w ∈ setU'C n a 0 := fun w hw ↦ by
    obtain ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, rfl⟩ := mem_setU'C_iff.mp hw
    rw [conj_polarMap]; exact mem_setU'C_iff.mpr ⟨r, hr, -θ, ⟨by linarith, by linarith⟩, rfl⟩
  exact ⟨fun h ↦ by simpa using hinv _ h, hinv z⟩
private lemma conj_mem_closedSetU'C_zero_iff {n : ℕ} {a : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ closedSetU'C n a 0 ↔ z ∈ closedSetU'C n a 0 := by
  have h0 : (4 * Real.pi * (0 : ℕ) - Real.pi) / (2 * n) =
      -((4 * Real.pi * (0 : ℕ) + Real.pi) / (2 * n)) := by simp [zero_sub, neg_div]
  have hinv : ∀ w : ℂ, w ∈ closedSetU'C n a 0 → starRingEnd ℂ w ∈ closedSetU'C n a 0 :=
    fun w hw ↦ by
      obtain ⟨r, hr, θ, ⟨hθ₁, hθ₂⟩, rfl⟩ := mem_closedSetU'C_iff.mp hw
      rw [conj_polarMap]
      exact mem_closedSetU'C_iff.mpr ⟨r, hr, -θ, ⟨by linarith, by linarith⟩, rfl⟩
  exact ⟨fun h ↦ by simpa using hinv _ h, hinv z⟩
/-- For $a \ge 0$, `babyMandelCPlus n a 0` is invariant under complex conjugation across the real
axis. -/
theorem conj_mem_babyMandelCPlus_iff (n : ℕ) {a : ℝ} (ha : 0 ≤ a) {c : ℂ} :
    starRingEnd ℂ c ∈ babyMandelCPlus n a 0 ↔ c ∈ babyMandelCPlus n a 0 := by
  simp only [mem_babyMandelCPlus_iff, mem_paramWedgeC_iff, critValPlus_conj_of_nonneg ha,
    conj_mem_closedSetU'C_zero_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  rw [← conj_mem_setU'C_zero_iff (z := (genMcMullen n (a : ℂ) (starRingEnd ℂ c))^[m] _),
    ← critValPlus_conj_of_nonneg ha, conj_iterate_critValPlus_of_nonneg n ha c m]
/-- For $a \ge 0$, `babyMandelCMinus n a 0` is invariant under complex conjugation across the real
axis. -/
theorem conj_mem_babyMandelCMinus_iff (n : ℕ) {a : ℝ} (ha : 0 ≤ a) {c : ℂ} :
    starRingEnd ℂ c ∈ babyMandelCMinus n a 0 ↔ c ∈ babyMandelCMinus n a 0 := by
  rw [mem_babyMandelCMinus_iff, mem_babyMandelCMinus_iff,
    show -starRingEnd ℂ (starRingEnd ℂ c) = starRingEnd ℂ (-starRingEnd ℂ c) by simp,
    conj_mem_babyMandelCPlus_iff n ha]
private def negConjSetHomeomorph (S : Set ℂ) :
    S ≃ₜ ((fun c : ℂ ↦ -starRingEnd ℂ c) '' S) where
  toFun x := ⟨-starRingEnd ℂ x.1, x.1, x.2, rfl⟩
  invFun y := ⟨-starRingEnd ℂ y.1, by
    obtain ⟨x, hx, heq⟩ := y.2; dsimp only at heq; rw [← heq]; simpa using hx⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).neg.subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).neg.subtype_mk _
/-- Reflection across the imaginary axis gives a homeomorphism between `babyMandelCPlus n a k` and
`babyMandelCMinus n a k`. -/
theorem babyMandelCPlus_homeomorph_babyMandelCMinus (n : ℕ) (a : ℝ) (k : ℕ) :
    Nonempty (babyMandelCPlus n a k ≃ₜ babyMandelCMinus n a k) :=
  ⟨negConjSetHomeomorph (babyMandelCPlus n a k)⟩
/-- Dynamical characterization of `babyMandelCMinus n a k` for odd $n$ and $a \ge 0$ in terms of the
forward orbit of $v_-$. -/
theorem babyMandelCMinus_eq_critValMinus_orbit {n : ℕ} (hodd : Odd n) {a : ℝ} (ha : 0 ≤ a)
    (k : ℕ) :
    babyMandelCMinus n a k = {c : ℂ | -starRingEnd ℂ c ∈ paramWedgeC n a k ∧
      ∀ m : ℕ, -starRingEnd ℂ ((genMcMullen n (a : ℂ) c)^[m] (critValMinus (a : ℂ) c)) ∈
        setU'C n a k} := by
  ext c; rw [mem_babyMandelCMinus_iff, mem_babyMandelCPlus_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  have hiter := iterate_neg_conj_critValMinus_eq hodd ha (-starRingEnd ℂ c) m
  simp only [map_neg, Complex.conj_conj, neg_neg] at hiter
  rw [show -starRingEnd ℂ ((genMcMullen n (a : ℂ) c)^[m] (critValMinus (a : ℂ) c)) =
      (genMcMullen n (a : ℂ) (-starRingEnd ℂ c))^[m] (critValPlus (a : ℂ) (-starRingEnd ℂ c)) by
    rw [hiter]; simp]
/-- For odd $n$ and $a \ge 0$, every parameter in `babyMandelCMinus n a k` has $v_-$ in
`filledJuliaSet n (a : ℂ) c`. -/
theorem babyMandelCMinus_subset_critValMinus_filledJuliaSet {n : ℕ} (hodd : Odd n) {a : ℝ}
    (ha : 0 ≤ a) (k : ℕ) :
    babyMandelCMinus n a k ⊆ {c : ℂ | critValMinus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} := by
  intro c hc
  have hplus := babyMandelCPlus_subset_critValPlus_filledJuliaSet n a k
    (mem_babyMandelCMinus_iff.mp hc)
  simpa using (critValMinus_mem_filledJuliaSet_neg_conj_iff (n := n) hodd ha
    (c := -starRingEnd ℂ c)).mpr hplus
/-- For odd $n$ and $a \ge 0$, `babyMandelCMinus n a k ⊆ boundednessLocusC n (a : ℂ)`. -/
theorem babyMandelCMinus_subset_boundednessLocusC {n : ℕ} (hodd : Odd n) {a : ℝ} (ha : 0 ≤ a)
    (k : ℕ) :
    babyMandelCMinus n a k ⊆ boundednessLocusC n (a : ℂ) :=
  fun _ hc ↦ mem_boundednessLocusC_iff.mpr
    (Or.inr (babyMandelCMinus_subset_critValMinus_filledJuliaSet hodd ha k hc))
/-- For $a \ge 1$, every $c \in \mathrm{babyMandelCMinus}(n,a,k)$ satisfies $0 < \mathrm{Re}(c)$. -/
theorem re_pos_of_mem_babyMandelCMinus {n : ℕ} {a : ℝ} (ha : 1 ≤ a) {k : ℕ} {c : ℂ}
    (hc : c ∈ babyMandelCMinus n a k) : 0 < c.re := by
  simpa using re_neg_of_mem_babyMandelCPlus ha (mem_babyMandelCMinus_iff.mp hc)
/-- For $a \ne 0$, the $n$ sets `babyMandelCMinus n a k` ($0 \le k < n$) are pairwise disjoint. -/
theorem pairwiseDisjoint_babyMandelCMinus {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.PairwiseDisjoint (Set.Iio n) (babyMandelCMinus n a) := by
  intro k₁ hk₁ k₂ hk₂ hne; rw [onFun, Set.disjoint_left]
  exact fun _ hc₁ hc₂ ↦ Set.disjoint_left.mp (pairwiseDisjoint_babyMandelCPlus ha hk₁ hk₂ hne)
    (mem_babyMandelCMinus_iff.mp hc₁) (mem_babyMandelCMinus_iff.mp hc₂)
/-- For $n \ge 5$, $1 \le a \le 4$, and any $k \in \mathbb{N}$, assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), `babyMandelCMinus n a k` is homeomorphic to
`Complex.mandelbrotSet`. -/
theorem nonempty_homeomorph_babyMandelCMinus (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 4) (k : ℕ) :
    Nonempty (babyMandelCMinus n a k ≃ₜ Complex.mandelbrotSet) := by
  obtain ⟨e₁⟩ := (nonempty_homeomorph_babyMandelCPlus hDH hn ha k).1
  obtain ⟨e₂⟩ := babyMandelCPlus_homeomorph_babyMandelCMinus n a k
  exact ⟨e₂.symm.trans e₁⟩
/-- For odd $n \ge 5$, $1 \le a \le 4$, and any $k \in \mathbb{N}$, assuming Douady–Hubbard
Theorem 2.3 (`DouadyHubbardMandelbrotLikeHomeomorph`), `babyMandelCMinus n a k` is homeomorphic to
`Complex.mandelbrotSet`, lies in `{c | critValMinus a c ∈ filledJuliaSet n a c}`
(`⊆ boundednessLocusC n a`), and satisfies $0 < \mathrm{Re}(c)$. -/
theorem babyMandelCMinus_cplane (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 4) (k : ℕ) :
    Nonempty (babyMandelCMinus n a k ≃ₜ Complex.mandelbrotSet) ∧
      babyMandelCMinus n a k ⊆ {c : ℂ | critValMinus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
      babyMandelCMinus n a k ⊆ boundednessLocusC n (a : ℂ) ∧
      ∀ c ∈ babyMandelCMinus n a k, 0 < c.re := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  exact ⟨nonempty_homeomorph_babyMandelCMinus hDH hn ha k,
    babyMandelCMinus_subset_critValMinus_filledJuliaSet hodd ha0 k,
    babyMandelCMinus_subset_boundednessLocusC hodd ha0 k,
    fun _ hc ↦ re_pos_of_mem_babyMandelCMinus ha.1 hc⟩
/-- Explicit indexed family of $2n$ baby Mandelbrot sets in the $c$-parameter plane: indices
$0 \le i < n$ give `babyMandelCPlus n a i`, and indices $n \le i < 2n$ give the imaginary-axis
reflections `babyMandelCMinus n a (i - n)`. -/
noncomputable def babyMandelCPlaneFamily (n : ℕ) (a : ℝ) (i : Fin (2 * n)) : Set ℂ :=
  if i.1 < n then babyMandelCPlus n a i.1 else babyMandelCMinus n a (i.1 - n)
theorem babyMandelCPlaneFamily_def (n : ℕ) (a : ℝ) (i : Fin (2 * n)) :
    babyMandelCPlaneFamily n a i =
      if i.1 < n then babyMandelCPlus n a i.1 else babyMandelCMinus n a (i.1 - n) := by rfl
/-- For odd $n \ge 5$ and $1 \le a \le 4$, assuming Douady–Hubbard Theorem 2.3
(`DouadyHubbardMandelbrotLikeHomeomorph`), `boundednessLocusC n (a : ℂ)` contains $2n$ pairwise
disjoint homeomorphic copies of `Complex.mandelbrotSet` (`babyMandelCPlaneFamily n a`): $n$ copies
in $\{c \mid \mathrm{Re}(c) < 0\}$ associated with $v_+$, and $n$ imaginary-axis reflected copies in
$\{c \mid 0 < \mathrm{Re}(c)\}$ associated with $v_-$. -/
theorem exists_two_mul_n_disjoint_babyMandelbrot_cplane
    (hDH : DouadyHubbardMandelbrotLikeHomeomorph) {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 4) :
    ∃ M : Fin (2 * n) → Set ℂ, M = babyMandelCPlaneFamily n a ∧
      Pairwise (Disjoint on M) ∧
      (∀ i : Fin (2 * n), Nonempty (M i ≃ₜ Complex.mandelbrotSet) ∧
        M i ⊆ boundednessLocusC n (a : ℂ)) ∧
      (∀ i : Fin (2 * n), i.1 < n →
        M i ⊆ {c : ℂ | critValPlus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
        ∀ c ∈ M i, c.re < 0) ∧
      (∀ i : Fin (2 * n), n ≤ i.1 →
        M i = (fun c ↦ -starRingEnd ℂ c) '' babyMandelCPlus n a (i.1 - n) ∧
        M i ⊆ {c : ℂ | critValMinus (a : ℂ) c ∈ filledJuliaSet n (a : ℂ) c} ∧
        ∀ c ∈ M i, 0 < c.re) := by
  have ha0 : a ≠ 0 := by linarith [ha.1]
  refine ⟨babyMandelCPlaneFamily n a, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [onFun, babyMandelCPlaneFamily_def, babyMandelCPlaneFamily_def]
    split_ifs with hi hj hj
    · exact pairwiseDisjoint_babyMandelCPlus ha0 hi hj (Fin.val_ne_of_ne hij)
    · exact Set.disjoint_left.mpr fun _ hc₁ hc₂ ↦ by
        linarith [re_neg_of_mem_babyMandelCPlus ha.1 hc₁, re_pos_of_mem_babyMandelCMinus ha.1 hc₂]
    · exact Set.disjoint_left.mpr fun _ hc₁ hc₂ ↦ by
        linarith [re_pos_of_mem_babyMandelCMinus ha.1 hc₁, re_neg_of_mem_babyMandelCPlus ha.1 hc₂]
    · have hik : i.1 - n ∈ Set.Iio n := by change i.1 - n < n; omega
      have hjk : j.1 - n ∈ Set.Iio n := by change j.1 - n < n; omega
      have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      exact pairwiseDisjoint_babyMandelCMinus ha0 hik hjk (by omega)
  · intro i
    by_cases hi : i.1 < n
    · rw [babyMandelCPlaneFamily_def, ite_eq_left hi]
      have h := nonempty_homeomorph_babyMandelCPlus hDH hn ha i.1
      exact ⟨h.1, h.2.2.1⟩
    · rw [babyMandelCPlaneFamily_def, ite_eq_right hi]
      have h := babyMandelCMinus_cplane hDH hn hodd ha (i.1 - n)
      exact ⟨h.1, h.2.2.1⟩
  · intro i hi
    rw [babyMandelCPlaneFamily_def, ite_eq_left hi]
    exact ⟨babyMandelCPlus_subset_critValPlus_filledJuliaSet n a i.1,
      fun _ hc ↦ re_neg_of_mem_babyMandelCPlus ha.1 hc⟩
  · intro i hi
    rw [babyMandelCPlaneFamily_def, ite_eq_right (not_lt.mpr hi)]
    have h := babyMandelCMinus_cplane hDH hn hodd ha (i.1 - n)
    exact ⟨babyMandelCMinus_def n a (i.1 - n), h.2.1, h.2.2.2⟩

end Papers.arxiv_2206_10102
end
