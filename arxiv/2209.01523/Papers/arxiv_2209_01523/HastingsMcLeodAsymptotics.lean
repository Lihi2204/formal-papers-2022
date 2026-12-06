module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.HastingsMcLeodExistence
public import Papers.arxiv_2209_01523.BoutrouxSeries
public import PaperLib.Analysis.ODE.LiouvilleGreenPower
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbed Second Painlevé Equation: Negative-Axis Boutroux Asymptotics and Existence

Global a priori bound as $x \to -\infty$, real negative-axis Boutroux Lyapunov analysis,
barrier maximum-principle expansion to all orders, existence of odd-exponent
Hastings--McLeod-type solutions (Theorem 4.2, existence part, `main.tex:308-310`), and
leading asymptotic derivative bounds for Holroyd and Joshi (`arXiv:2209.01523v1`), under standard
Lean axioms.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2209_01523

/-! ### 1. Global A Priori Bound as `x → -∞` -/

/-- **A priori bound as `x → -∞`**: any global positive decaying solution for odd `μ` satisfies
`0 < decayingSol μ k (-s) ≤ max ((s + 1) ^ ((μ : ℝ) / 2)) 8` for all `s ≥ 0`. -/
theorem decayingSol_neg_le_of_global {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x)
    {s : ℝ} (hs : 0 ≤ s) :
    0 < decayingSol μ k (-s) ∧ decayingSol μ k (-s) ≤ max ((s + 1) ^ ((μ : ℝ) / 2)) 8 := by
  refine ⟨hpos (-s), ?_⟩
  by_contra! hbig
  have hdom : -s ∈ decayingDomain μ k :=
    (decayingDomain_eq_univ_iff.mpr hbot).symm ▸ Set.mem_univ _
  have hbig' : max ((|-s| + 1) ^ ((μ : ℝ) / 2)) 8 < decayingSol μ k (-s) := by
    rwa [abs_neg, abs_of_nonneg hs]
  obtain ⟨hsing, _⟩ := blowup_in_unit_interval_of_large_of_deriv_neg hdom hbig'
    (strictAnti_decayingSol_of_nonneg_global hμ hk hbot hpos (-s))
  exact absurd hsing (hbot ▸ not_lt_of_ge bot_le)

/-! ### 2. Real Negative-Axis Boutroux Rescaling `w(z)` on `(0, ∞)` -/

/-- Real negative-axis Boutroux rescaling `w(z) = s(z)^{-μ/2} y_k(-s(z))`, where
`s(z) = ODE.lgPowerCoord 1 μ z`. -/
@[nolint defsWithUnderscore]
noncomputable def negBoutrouxSol (μ : ℕ) (k z : ℝ) : ℝ :=
  (ODE.lgPowerCoord 1 (μ : ℝ) z) ^ (-(μ : ℝ) / 2) *
    decayingSol μ k (-ODE.lgPowerCoord 1 (μ : ℝ) z)

/-- Unapplied defining formula for `negBoutrouxSol`. -/
theorem negBoutrouxSol_def (μ : ℕ) (k : ℝ) : negBoutrouxSol μ k = fun z ↦
    (ODE.lgPowerCoord 1 (μ : ℝ) z) ^ (-(μ : ℝ) / 2) *
      decayingSol μ k (-ODE.lgPowerCoord 1 (μ : ℝ) z) := by rfl

/-- Pointwise defining formula for `negBoutrouxSol`. -/
@[simp]
theorem negBoutrouxSol_apply (μ : ℕ) (k z : ℝ) : negBoutrouxSol μ k z =
    (ODE.lgPowerCoord 1 (μ : ℝ) z) ^ (-(μ : ℝ) / 2) *
      decayingSol μ k (-ODE.lgPowerCoord 1 (μ : ℝ) z) := by rfl

private noncomputable def boutrouxGamma (μ : ℕ) : ℝ := 3 * (μ : ℝ) / ((μ : ℝ) + 2)

private noncomputable def boutrouxBeta (μ : ℕ) : ℝ := (μ : ℝ) * ((μ : ℝ) - 2) / ((μ : ℝ) + 2) ^ 2

private lemma one_le_boutrouxGamma {μ : ℕ} (hμ : 1 ≤ μ) : 1 ≤ boutrouxGamma μ := by
  have : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  rw [boutrouxGamma, one_le_div (by linarith)]; linarith

private lemma boutrouxGamma_pos {μ : ℕ} (hμ : 1 ≤ μ) : 0 < boutrouxGamma μ :=
  lt_of_lt_of_le zero_lt_one (one_le_boutrouxGamma hμ)

private lemma lgPowerCoord_one_ge_one (μ : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ ODE.lgPowerCoord 1 (μ : ℝ) z := by
  rw [ODE.lgPowerCoord_apply]
  have h1 : 1 ≤ ((μ : ℝ) + 2) / (2 * 1) := by linarith [Nat.cast_nonneg (α := ℝ) μ]
  exact Real.one_le_rpow (by nlinarith) (by positivity)

private lemma negBoutroux_scaleFactor_eq (μ : ℕ) {z : ℝ} (hz : 0 < z) :
    (ODE.lgPowerCoord 1 (μ : ℝ) z) ^ (-(μ : ℝ) / 2) =
      (((μ : ℝ) + 2) / 2) ^ (-(μ : ℝ) / ((μ : ℝ) + 2)) *
        z ^ (-(μ : ℝ) / ((μ : ℝ) + 2)) := by
  rw [ODE.lgPowerCoord_apply, ← Real.rpow_mul (by positivity),
    show 2 / ((μ : ℝ) + 2) * (-(μ : ℝ) / 2) = -(μ : ℝ) / ((μ : ℝ) + 2) by
      field_simp [(by positivity : (μ : ℝ) + 2 ≠ 0)],
    show ((μ : ℝ) + 2) / (2 * 1) * z = (((μ : ℝ) + 2) / 2) * z by ring]
  exact Real.mul_rpow (by positivity) hz.le

private lemma contDiffAt_negBoutrouxSol {μ : ℕ} {k : ℝ}
    (hbot : decayingSingPoint μ k = ⊥) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (negBoutrouxSol μ k) z := by
  have hα : (-2 : ℝ) < (μ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) μ]
  have hs_cd := ODE.contDiffAt_lgPowerCoord zero_lt_one hα hz 2
  have hs_pos := ODE.lgPowerCoord_pos zero_lt_one hα hz
  have hy_sol := (isRealPainleveIIMu_iff μ _).mp (isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot)
  simpa [negBoutrouxSol_def] using
    ((Real.contDiffAt_rpow_const_of_ne hs_pos.ne').comp z hs_cd).mul
      (hy_sol.1.contDiffAt.comp z hs_cd.neg)

private lemma contDiffOn_negBoutrouxSol {μ : ℕ} {k : ℝ} (hbot : decayingSingPoint μ k = ⊥) :
    ContDiffOn ℝ 2 (negBoutrouxSol μ k) (Set.Ioi 0) :=
  fun _ hz ↦ (contDiffAt_negBoutrouxSol hbot hz).contDiffWithinAt

private lemma contDiffOn_deriv_negBoutrouxSol {μ : ℕ} {k : ℝ} (hbot : decayingSingPoint μ k = ⊥) :
    ContDiffOn ℝ 1 (deriv (negBoutrouxSol μ k)) (Set.Ioi 0) :=
  (contDiffOn_negBoutrouxSol hbot).deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)

private lemma hasDerivAt_negBoutrouxSol {μ : ℕ} {k : ℝ}
    (hbot : decayingSingPoint μ k = ⊥) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (negBoutrouxSol μ k) (deriv (negBoutrouxSol μ k) z) z :=
  ((contDiffAt_negBoutrouxSol hbot hz).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_deriv_negBoutrouxSol {μ : ℕ} {k : ℝ}
    (hbot : decayingSingPoint μ k = ⊥) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (negBoutrouxSol μ k)) (deriv (deriv (negBoutrouxSol μ k)) z) z :=
  (((contDiffOn_deriv_negBoutrouxSol hbot).contDiffAt
    (isOpen_Ioi.mem_nhds hz)).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_negBoutroux_scaleFactor (μ : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t ↦ (ODE.lgPowerCoord 1 (μ : ℝ) t) ^ (-(μ : ℝ) / 2))
      ((-(μ : ℝ) / ((μ : ℝ) + 2) / z) * (ODE.lgPowerCoord 1 (μ : ℝ) z) ^ (-(μ : ℝ) / 2)) z := by
  let C : ℝ := (((μ : ℝ) + 2) / 2) ^ (-(μ : ℝ) / ((μ : ℝ) + 2))
  let p : ℝ := -(μ : ℝ) / ((μ : ℝ) + 2)
  have hev : (fun t ↦ (ODE.lgPowerCoord 1 (μ : ℝ) t) ^ (-(μ : ℝ) / 2)) =ᶠ[𝓝 z]
      fun t ↦ C * t ^ p :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun t ht ↦ negBoutroux_scaleFactor_eq μ ht
  refine (((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul C).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [negBoutroux_scaleFactor_eq μ hz, show z ^ (p - 1) = z ^ p / z by
    rw [Real.rpow_sub hz, Real.rpow_one]]
  dsimp only [C, p]; ring

private lemma negBoutrouxSol_pos {μ : ℕ} {k : ℝ}
    (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) {z : ℝ} (hz : 0 < z) :
    0 < negBoutrouxSol μ k z := by
  rw [negBoutrouxSol_apply]
  exact mul_pos (Real.rpow_pos_of_pos (ODE.lgPowerCoord_pos zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) μ]) hz) _) (hpos _)

private lemma negBoutrouxSol_le_bound {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x)
    {z : ℝ} (hz : 1 ≤ z) :
    negBoutrouxSol μ k z ≤ max (2 ^ ((μ : ℝ) / 2)) 8 := by
  set s := ODE.lgPowerCoord 1 (μ : ℝ) z
  have hs_ge1 : 1 ≤ s := lgPowerCoord_one_ge_one μ hz
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  have hs_neg_pow : s ^ (-(μ : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) μ])
  have hs_prod_le : s ^ (-(μ : ℝ) / 2) * (s + 1) ^ ((μ : ℝ) / 2) ≤ 2 ^ ((μ : ℝ) / 2) := by
    rw [show -(μ : ℝ) / 2 = -((μ : ℝ) / 2) by ring, Real.rpow_neg hs_pos.le, ← div_eq_inv_mul,
      div_eq_mul_inv, ← Real.inv_rpow hs_pos.le, ← Real.mul_rpow (by positivity) (by positivity),
      ← div_eq_mul_inv]
    exact Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hs_pos]; linarith) (by positivity)
  rw [negBoutrouxSol_apply]
  refine (mul_le_mul_of_nonneg_left (decayingSol_neg_le_of_global hμ hk hbot hpos hs_pos.le).2
    (Real.rpow_nonneg hs_pos.le _)).trans ?_
  rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hs_pos.le _)]
  exact max_le (hs_prod_le.trans (le_max_left _ _))
    ((mul_le_of_le_one_left (by norm_num) hs_neg_pow).trans (le_max_right _ _))

private lemma deriv_deriv_negBoutrouxSol {μ : ℕ} (hμ : Odd μ) {k : ℝ}
    (hbot : decayingSingPoint μ k = ⊥) {z : ℝ} (hz : 0 < z) :
    deriv (deriv (negBoutrouxSol μ k)) z =
      2 * negBoutrouxSol μ k z ^ 3 - negBoutrouxSol μ k z -
        boutrouxGamma μ * (deriv (negBoutrouxSol μ k) z / z) -
        boutrouxBeta μ * (negBoutrouxSol μ k z / z ^ 2) := by
  let s := ODE.lgPowerCoord 1 (μ : ℝ)
  let f : ℝ → ℝ := fun t ↦ (s t) ^ (-(μ : ℝ) / 2)
  let y := decayingSol μ k
  let w := negBoutrouxSol μ k
  let p : ℝ := -(μ : ℝ) / ((μ : ℝ) + 2)
  have hα : (-2 : ℝ) < (μ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) μ]
  have hy_sol := (isRealPainleveIIMu_iff μ y).mp (isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot)
  have hcd_dy : ContDiff ℝ 1 (deriv y) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hy_sol.1).deriv_of_isOpen isOpen_univ (m := 1)
      (by norm_num))
  have hs_deriv : ∀ t > (0 : ℝ), HasDerivAt s (f t) t := fun t ht ↦ by
    have hd := ((ODE.contDiffAt_lgPowerCoord zero_lt_one hα ht 1).differentiableAt
      one_ne_zero).hasDerivAt
    exact (by simpa [s, f, neg_div] using ODE.deriv_lgPowerCoord zero_lt_one hα ht :
      deriv s t = f t) ▸ hd
  have hw_deriv : ∀ t > (0 : ℝ), HasDerivAt w ((p / t) * w t - f t ^ 2 * deriv y (-s t)) t :=
    fun t ht ↦ by
      have hu := ((hy_sol.1.differentiable (by decide)) (-s t)).hasDerivAt.comp t
        (hs_deriv t ht).neg
      refine ((hasDerivAt_negBoutroux_scaleFactor μ ht).mul hu).congr_deriv ?_
      change ((-(μ : ℝ) / ((μ : ℝ) + 2) / t) * f t) * y (-s t) +
          f t * (deriv y (-s t) * -f t) =
        (p / t) * (f t * y (-s t)) - f t ^ 2 * deriv y (-s t)
      dsimp only [p]; ring
  have hev_dw : deriv w =ᶠ[𝓝 z] fun t ↦ (p / t) * w t - f t ^ 2 * deriv y (-s t) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun t ht ↦ (hw_deriv t ht).deriv
  have hd_pdiv : HasDerivAt (fun t ↦ (p / t) * w t)
      ((-p / z ^ 2) * w z + (p / z) * deriv w z) z := by
    have hinv : HasDerivAt (fun t ↦ p / t) (-p / z ^ 2) z := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hz.ne').const_mul p).congr_deriv (by ring)
    exact (hinv.mul (hasDerivAt_negBoutrouxSol hbot hz)).congr_deriv (by ring)
  have hd_f2dy : HasDerivAt (fun t ↦ f t ^ 2 * deriv y (-s t))
      ((2 * p / z) * (f z ^ 2 * deriv y (-s z)) - f z ^ 3 * deriv (deriv y) (-s z)) z := by
    refine (((hasDerivAt_negBoutroux_scaleFactor μ hz).pow 2).mul
      (((hcd_dy.differentiable (by decide)) (-s z)).hasDerivAt.comp z
        (hs_deriv z hz).neg)).congr_deriv ?_
    change ((2 : ℕ) : ℝ) * f z ^ (2 - 1) * ((-(μ : ℝ) / ((μ : ℝ) + 2) / z) * f z) *
        deriv y (-s z) + f z ^ 2 * (deriv (deriv y) (-s z) * -f z) = _
    dsimp only [p]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hs_pos : 0 < s z := ODE.lgPowerCoord_pos zero_lt_one hα hz
  have hf2_s : f z ^ 2 * s z ^ μ = 1 := by
    dsimp [f]; rw [← Real.rpow_natCast (s z) μ, ← Real.rpow_natCast (s z ^ (-(μ : ℝ) / 2)) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]; norm_num
  have hode_y : deriv (deriv y) (-s z) = 2 * y (-s z) ^ 3 - s z ^ μ * y (-s z) := by
    rw [hy_sol.2 (-s z), hμ.neg_pow (s z)]; ring
  have hfy : f z ^ 2 * deriv y (-s z) = (p / z) * w z - deriv w z := by
    linarith [(hw_deriv z hz).deriv]
  have hp_den : (μ : ℝ) + 2 ≠ 0 := by positivity
  have hgam : boutrouxGamma μ = -3 * p := by rw [boutrouxGamma]; dsimp [p]; field_simp [hp_den]
  have hbet : boutrouxBeta μ = p * (2 * p + 1) := by
    rw [boutrouxBeta]; dsimp [p]; field_simp [hp_den]; ring
  have hd_rhs : HasDerivAt (fun t ↦ (p / t) * w t - f t ^ 2 * deriv y (-s t))
      ((-p / z ^ 2) * w z + (p / z) * deriv w z -
        ((2 * p / z) * (f z ^ 2 * deriv y (-s z)) - f z ^ 3 * deriv (deriv y) (-s z))) z :=
    hd_pdiv.sub hd_f2dy
  rw [hev_dw.deriv_eq, hd_rhs.deriv, hode_y, hfy,
    show f z ^ 3 * (2 * y (-s z) ^ 3 - s z ^ μ * y (-s z)) =
      2 * (f z * y (-s z)) ^ 3 - (f z ^ 2 * s z ^ μ) * (f z * y (-s z)) by ring,
    show f z * y (-s z) = w z from rfl, hf2_s, one_mul, hgam, hbet]
  field_simp [hz.ne']; ring

/-! ### 3. Lyapunov Energy `H(z)` and Convergence `w(z) → 1 / √2`, `w'(z) → 0` -/

private noncomputable def negBoutrouxH (μ : ℕ) (k z : ℝ) : ℝ :=
  (1 / 2) * deriv (negBoutrouxSol μ k) z ^ 2 - (1 / 2) * (negBoutrouxSol μ k z ^ 2 - 1 / 2) ^ 2

private noncomputable def negBoutrouxE (μ : ℕ) (k M z : ℝ) : ℝ :=
  negBoutrouxH μ k z + (boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)) / z ^ 2

private lemma sign_of_abs_ge_on_Ici {f : ℝ → ℝ} {Z δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Ici Z)) (hge : ∀ z ≥ Z, δ ≤ |f z|) :
    (∀ z ≥ Z, δ ≤ f z) ∨ (∀ z ≥ Z, f z ≤ -δ) := by
  have haux : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici Z) → (∀ z ≥ Z, δ ≤ |g z|) →
      0 < g Z → ∀ z ≥ Z, δ ≤ g z := fun g hg hg_bd hg0 z hz ↦ by
    have hne : ∀ t ∈ Set.Ici Z, g t ≠ 0 := fun t ht h0 ↦ by
      have := hg_bd t ht; rw [h0, abs_zero] at this; linarith
    have hnn : 0 ≤ g z := by
      by_contra! hneg
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hz (hg.mono Set.Icc_subset_Ici_self)
        ⟨hneg.le, hg0.le⟩
      exact hne c hc.1 hc0
    linarith [hg_bd z hz, abs_of_nonneg hnn]
  have hZ0 : f Z ≠ 0 := fun h0 ↦ by have := hge Z le_rfl; rw [h0, abs_zero] at this; linarith
  rcases lt_or_gt_of_ne hZ0 with hlt | hgt
  · right; intro z hz
    have := haux (fun t ↦ -f t) hcont.neg (fun t ht ↦ by simpa using hge t ht)
      (neg_pos.mpr hlt) z hz
    linarith
  · exact Or.inl (haux f hcont hge hgt)

private lemma hasDerivAt_negBoutrouxH {μ : ℕ} (hμ : Odd μ) {k : ℝ}
    (hbot : decayingSingPoint μ k = ⊥) {z : ℝ} (hz : 0 < z) : HasDerivAt (negBoutrouxH μ k)
      (-(boutrouxGamma μ / z) * deriv (negBoutrouxSol μ k) z ^ 2 -
        (boutrouxBeta μ / z ^ 2) * negBoutrouxSol μ k z * deriv (negBoutrouxSol μ k) z) z := by
  have ht1 := ((hasDerivAt_deriv_negBoutrouxSol hbot hz).pow 2).const_mul (1 / 2)
  have ht2 := (((hasDerivAt_negBoutrouxSol hbot hz).pow 2).sub_const (1 / 2)).pow 2
    |>.const_mul (1 / 2)
  refine (ht1.sub ht2).congr_deriv ?_
  rw [deriv_deriv_negBoutrouxSol hμ hbot hz]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

private lemma deriv_negBoutrouxE_le {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x)
    {z : ℝ} (hz : 1 ≤ z) :
    let M := max (2 ^ ((μ : ℝ) / 2)) 8
    HasDerivAt (negBoutrouxE μ k M) (deriv (negBoutrouxE μ k M) z) z ∧
      deriv (negBoutrouxE μ k M) z ≤
        -(boutrouxGamma μ / (2 * z)) * deriv (negBoutrouxSol μ k) z ^ 2 ∧
      deriv (negBoutrouxE μ k M) z ≤ 0 := by
  intro M
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hγ_pos : 0 < boutrouxGamma μ := boutrouxGamma_pos hμ.pos
  let C : ℝ := boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)
  have hdC : HasDerivAt (fun t ↦ C / t ^ 2) (-2 * C / z ^ 3) z := by
    refine (((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0.ne')).const_mul C).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hz0.ne']
  have hdE := (show negBoutrouxE μ k M = negBoutrouxH μ k + fun t ↦ C / t ^ 2 from rfl).symm ▸
    ((hasDerivAt_negBoutrouxH hμ hbot hz0).add hdC)
  have hderiv_eq : deriv (negBoutrouxE μ k M) z =
      -(boutrouxGamma μ / (2 * z)) * deriv (negBoutrouxSol μ k) z ^ 2 -
        (boutrouxGamma μ / (2 * z)) * (deriv (negBoutrouxSol μ k) z +
          boutrouxBeta μ * negBoutrouxSol μ k z / (boutrouxGamma μ * z)) ^ 2 +
        boutrouxBeta μ ^ 2 * (negBoutrouxSol μ k z ^ 2 - M ^ 2) /
          (2 * boutrouxGamma μ * z ^ 3) := by
    rw [hdE.deriv]; dsimp only [C]; field_simp [hγ_pos.ne', hz0.ne']; ring
  have hle1 : deriv (negBoutrouxE μ k M) z ≤
      -(boutrouxGamma μ / (2 * z)) * deriv (negBoutrouxSol μ k) z ^ 2 := by
    have hw_sq := pow_le_pow_left₀ (negBoutrouxSol_pos hpos hz0).le
      (negBoutrouxSol_le_bound hμ hk hbot hpos hz) 2
    have ht2_nn : 0 ≤ (boutrouxGamma μ / (2 * z)) * (deriv (negBoutrouxSol μ k) z +
        boutrouxBeta μ * negBoutrouxSol μ k z / (boutrouxGamma μ * z)) ^ 2 := by positivity
    have ht3_np := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (boutrouxBeta μ)) (sub_nonpos.mpr hw_sq))
      (by positivity : 0 ≤ 2 * boutrouxGamma μ * z ^ 3)
    linarith
  exact ⟨hdE.deriv ▸ hdE, hle1, hle1.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sq_nonneg _))⟩

private lemma deriv_negBoutrouxSol_bdd_and_H_tendsto {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    (∃ M₁ > 0, ∀ z ≥ (1 : ℝ), |deriv (negBoutrouxSol μ k) z| ≤ M₁) ∧
      ∃ H_inf : ℝ, Tendsto (negBoutrouxH μ k) atTop (𝓝 H_inf) := by
  let M : ℝ := max (2 ^ ((μ : ℝ) / 2)) 8
  have hγ_pos : 0 < boutrouxGamma μ := boutrouxGamma_pos hμ.pos
  let E := negBoutrouxE μ k M
  have hE_anti : AntitoneOn E (Set.Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun z hz ↦ (deriv_negBoutrouxE_le hμ hk hbot hpos hz).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ (deriv_negBoutrouxE_le hμ hk hbot hpos (by
      rw [interior_Ici] at hz; exact hz.le)).1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (deriv_negBoutrouxE_le hμ hk hbot hpos (by
      rw [interior_Ici] at hz; exact hz.le)).2.2)
  have hsq_bd : ∀ z ≥ (1 : ℝ), (negBoutrouxSol μ k z ^ 2 - 1 / 2) ^ 2 ≤ (M ^ 2 + 1 / 2) ^ 2 :=
    fun z hz ↦ by
      have h1 := pow_le_pow_left₀ (negBoutrouxSol_pos hpos (zero_lt_one.trans_le hz)).le
        (negBoutrouxSol_le_bound hμ hk hbot hpos hz) 2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by nlinarith, by linarith⟩ : |negBoutrouxSol μ k z ^ 2 - 1 / 2| ≤ M ^ 2 + 1 / 2) 2
  have hE_ge : ∀ z ≥ (1 : ℝ), -(1 / 2 : ℝ) * (M ^ 2 + 1 / 2) ^ 2 ≤ E z := fun z hz ↦ by
    have h1 : 0 ≤ (boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)) / z ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * deriv (negBoutrouxSol μ k) z ^ 2 := by positivity
    dsimp only [E, negBoutrouxE, negBoutrouxH]; linarith [hsq_bd z hz]
  let M₁ : ℝ := Real.sqrt (max (2 * E 1 + (M ^ 2 + 1 / 2) ^ 2) 0 + 1)
  have hderiv_bdd : ∀ z ≥ (1 : ℝ), |deriv (negBoutrouxSol μ k) z| ≤ M₁ := fun z hz ↦ by
    have hE_le : E z ≤ E 1 := hE_anti le_rfl hz hz
    have htail : 0 ≤ (boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)) / z ^ 2 := by positivity
    have hdw_sq :
        deriv (negBoutrouxSol μ k) z ^ 2 ≤ max (2 * E 1 + (M ^ 2 + 1 / 2) ^ 2) 0 + 1 := by
      have hE_def : E z = negBoutrouxH μ k z +
          (boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)) / z ^ 2 := rfl
      rw [negBoutrouxH] at hE_def
      linarith [hsq_bd z hz, le_max_left (2 * E 1 + (M ^ 2 + 1 / 2) ^ 2) 0]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdw_sq
  let H_inf : ℝ := sInf (E '' Set.Ici 1)
  have hbdd : BddBelow (E '' Set.Ici 1) :=
    ⟨-(1 / 2 : ℝ) * (M ^ 2 + 1 / 2) ^ 2, by rintro _ ⟨z, hz, rfl⟩; exact hE_ge z hz⟩
  have hE_tend : Tendsto E atTop (𝓝 H_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hZ_lt⟩ := (csInf_lt_iff hbdd ⟨E 1, 1, le_rfl, rfl⟩).mp
      (lt_add_of_pos_right H_inf hε)
    refine ⟨Z, fun z hz ↦ ?_⟩
    have h1 := csInf_le hbdd ⟨z, hZ.trans hz, rfl⟩
    have h2 := hE_anti hZ (hZ.trans hz) hz
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hH_tend : Tendsto (negBoutrouxH μ k) atTop (𝓝 H_inf) := by
    simpa only [sub_zero] using (hE_tend.sub (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide)) : Tendsto (fun z : ℝ ↦
        (boutrouxBeta μ ^ 2 * M ^ 2 / (4 * boutrouxGamma μ)) / z ^ 2) atTop (𝓝 0))).congr
      fun z ↦ by dsimp only [E, negBoutrouxE]; ring
  exact ⟨⟨M₁, Real.sqrt_pos.mpr (by positivity), hderiv_bdd⟩, ⟨H_inf, hH_tend⟩⟩

private lemma hasDerivAt_rpow_mul_second {g : ℝ → ℝ} {γ z : ℝ} (hz : 0 < z)
    (hg : ContDiffOn ℝ 2 g (Set.Ioi 0)) : HasDerivAt (fun t ↦ t ^ (γ / 2) * g t)
      ((γ / 2) * z ^ (γ / 2 - 1) * g z + z ^ (γ / 2) * deriv g z) z ∧
    HasDerivAt (deriv fun t ↦ t ^ (γ / 2) * g t)
      (z ^ (γ / 2) * (deriv (deriv g) z + γ * (deriv g z / z) +
        (γ / 2) * (γ / 2 - 1) * (g z / z ^ 2))) z := by
  have hg1 : ∀ t > (0 : ℝ), HasDerivAt g (deriv g t) t := fun t ht ↦
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  have hd1 : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ s ^ (γ / 2) * g s)
      ((γ / 2) * t ^ (γ / 2 - 1) * g t + t ^ (γ / 2) * deriv g t) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (p := γ / 2) (Or.inl ht.ne')).mul (hg1 t ht)
  refine ⟨hd1 z hz, ?_⟩
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) z) z :=
    (((hg.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).contDiffAt
      (isOpen_Ioi.mem_nhds hz)).differentiableAt (by decide)).hasDerivAt
  have hev : (deriv fun t ↦ t ^ (γ / 2) * g t) =ᶠ[𝓝 z]
      fun t ↦ (γ / 2) * t ^ (γ / 2 - 1) * g t + t ^ (γ / 2) * deriv g t :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun t ht ↦ (hd1 t ht).deriv
  have hsum := ((Real.hasDerivAt_rpow_const (p := γ / 2 - 1) (Or.inl hz.ne')).const_mul
    (γ / 2)).mul (hg1 z hz) |>.add
    ((Real.hasDerivAt_rpow_const (p := γ / 2) (Or.inl hz.ne')).mul hdg)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show z ^ (γ / 2 - 1) = z ^ (γ / 2) / z by rw [Real.rpow_sub hz, Real.rpow_one],
    show z ^ (γ / 2 - 1 - 1) = z ^ (γ / 2) / z ^ 2 by
      rw [show γ / 2 - 1 - 1 = γ / 2 - 2 by ring, Real.rpow_sub hz, Real.rpow_two]]
  field_simp [hz.ne']; ring

private lemma not_sub_half_ge_everywhere {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x)
    {M₁ : ℝ} (hderiv_bdd : ∀ z ≥ (1 : ℝ), |deriv (negBoutrouxSol μ k) z| ≤ M₁)
    {δ Z : ℝ} (hδ : 0 < δ) :
    ¬ ∀ z ≥ Z, δ ≤ |negBoutrouxSol μ k z ^ 2 - 1 / 2| := by
  intro hall
  let w := negBoutrouxSol μ k
  let M : ℝ := max (2 ^ ((μ : ℝ) / 2)) 8
  let γ : ℝ := boutrouxGamma μ
  let β : ℝ := boutrouxBeta μ
  have hγ_pos : 0 < γ := boutrouxGamma_pos hμ.pos
  set Z₁ : ℝ := max Z 1
  have hZ₁_ge1 : 1 ≤ Z₁ := le_max_right Z 1
  have hcont_g : ContinuousOn (fun z ↦ w z ^ 2 - 1 / 2) (Set.Ici Z₁) :=
    (((contDiffOn_negBoutrouxSol hbot).continuousOn.mono
      (Set.Ici_subset_Ioi.mpr (zero_lt_one.trans_le hZ₁_ge1))).pow 2).sub continuousOn_const
  rcases sign_of_abs_ge_on_Ici hδ hcont_g
      (fun z hz ↦ hall z ((le_max_left Z 1).trans hz)) with hpos_case | hneg_case
  · -- Case (a): `w z ^ 2 ≥ 1/2 + δ` on `[Z₁, ∞)`
    let c₁ : ℝ := δ / Real.sqrt 2
    have hc₁_pos : 0 < c₁ := div_pos hδ (Real.sqrt_pos.mpr zero_lt_two)
    set Z₂ : ℝ := max Z₁ (Real.sqrt (2 * |β| * M / c₁) + 1)
    have hZ₂_ge1 : 1 ≤ Z₂ := hZ₁_ge1.trans (le_max_left _ _)
    have hZ₂_pos : 0 < Z₂ := zero_lt_one.trans_le hZ₂_ge1
    have hlow : ∀ z ≥ Z₂, c₁ ≤ 2 * w z ^ 3 - w z - β * (w z / z ^ 2) := fun z hz ↦ by
      have hz1 : 1 ≤ z := hZ₂_ge1.trans hz
      have hz0 : 0 < z := zero_lt_one.trans_le hz1
      have hw_pos : 0 < w z := negBoutrouxSol_pos hpos hz0
      have hw_le : w z ≤ M := negBoutrouxSol_le_bound hμ hk hbot hpos hz1
      have hw_ge_inv : 1 / Real.sqrt 2 ≤ w z := by
        rw [← Real.sqrt_sq hw_pos.le, show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith [hpos_case z ((le_max_left _ _).trans hz)])
      have hcub : 2 * c₁ ≤ 2 * w z ^ 3 - w z := by
        have h2d : 2 * δ ≤ 2 * w z ^ 2 - 1 := by
          linarith [hpos_case z ((le_max_left _ _).trans hz)]
        have := mul_le_mul hw_ge_inv h2d (by positivity) hw_pos.le
        rw [show (1 / Real.sqrt 2) * (2 * δ) = 2 * c₁ by dsimp [c₁]; ring] at this; linarith
      have hz_sq_ge : 2 * |β| * M / c₁ < z ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * |β| * M / c₁)]
        exact pow_lt_pow_left₀ (by linarith [le_max_right Z₁ (Real.sqrt (2 * |β| * M / c₁) + 1)])
          (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      have hβ_bd : |β * (w z / z ^ 2)| ≤ c₁ := by
        rw [abs_mul, abs_div, abs_of_pos hw_pos, abs_of_pos (sq_pos_of_pos hz0), ← mul_div_assoc,
          div_le_iff₀ (sq_pos_of_pos hz0)]
        have h1 : |β| * w z ≤ |β| * M := mul_le_mul_of_nonneg_left hw_le (abs_nonneg β)
        have h2 : 2 * |β| * M ≤ z ^ 2 * c₁ := ((div_lt_iff₀ hc₁_pos).mp hz_sq_ge).le
        linarith [mul_nonneg (abs_nonneg β) (show 0 ≤ M by dsimp [M]; positivity)]
      linarith [(abs_le.mp hβ_bd).2]
    let g : ℝ → ℝ := fun z ↦ z ^ γ * deriv w z - (c₁ / (γ + 1)) * z ^ (γ + 1)
    have hg_d1 : ∀ z > (0 : ℝ),
        HasDerivAt g (z ^ γ * (2 * w z ^ 3 - w z - β * (w z / z ^ 2) - c₁)) z := fun z hz ↦ by
      refine (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hz.ne')).mul
        (hasDerivAt_deriv_negBoutrouxSol hbot hz)).sub
        ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hz.ne')).const_mul
          (c₁ / (γ + 1)))).congr_deriv ?_
      rw [deriv_deriv_negBoutrouxSol hμ hbot hz, add_sub_cancel_right,
        show z ^ (γ - 1) = z ^ γ / z by rw [Real.rpow_sub hz, Real.rpow_one]]
      have hγ1 : γ + 1 ≠ 0 := by positivity
      field_simp [hz.ne', hγ1]; ring
    have hg_mono : MonotoneOn g (Set.Ici Z₂) := monotoneOn_of_deriv_nonneg (convex_Ici Z₂)
      (fun z hz ↦ (hg_d1 z (hZ₂_pos.trans_le hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hg_d1 z (hZ₂_pos.trans (by
        rw [interior_Ici] at hz; exact hz))).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        have hz' : Z₂ ≤ z := by rw [interior_Ici] at hz; exact hz.le
        rw [(hg_d1 z (hZ₂_pos.trans_le hz')).deriv]
        exact mul_nonneg (Real.rpow_nonneg (hZ₂_pos.trans_le hz').le _) (by linarith [hlow z hz'])
    set Z₃ : ℝ := max Z₂ ((M₁ + |g Z₂| + 1) * (γ + 1) / c₁)
    have hZ₃_ge : Z₂ ≤ Z₃ := le_max_left _ _
    have hZ₃_pos : 0 < Z₃ := zero_lt_one.trans_le (hZ₂_ge1.trans hZ₃_ge)
    have hmono := hg_mono le_rfl hZ₃_ge hZ₃_ge
    have hdw_le := (abs_le.mp (hderiv_bdd Z₃ (hZ₂_ge1.trans hZ₃_ge))).2
    have hmul : ((c₁ / (γ + 1)) * Z₃) * Z₃ ^ γ ≤ (M₁ + |g Z₂|) * Z₃ ^ γ := by
      have h1 := mul_le_mul_of_nonneg_left hdw_le (Real.rpow_pos_of_pos hZ₃_pos γ).le
      have h2 : Z₃ ^ (γ + 1) = Z₃ ^ γ * Z₃ := by rw [Real.rpow_add hZ₃_pos, Real.rpow_one]
      have h3 := neg_abs_le (g Z₂)
      have hgz := le_mul_of_one_le_right (abs_nonneg (g Z₂))
        (Real.one_le_rpow (hZ₂_ge1.trans hZ₃_ge) hγ_pos.le)
      dsimp only [g] at hmono; rw [h2] at hmono; linarith
    have hcontra : M₁ + |g Z₂| + 1 ≤ (c₁ / (γ + 1)) * Z₃ := by
      have hγ1 : γ + 1 ≠ 0 := by positivity
      have := mul_le_mul_of_nonneg_left (le_max_right Z₂ ((M₁ + |g Z₂| + 1) * (γ + 1) / c₁))
        (by positivity : 0 ≤ c₁ / (γ + 1))
      rwa [show (c₁ / (γ + 1)) * ((M₁ + |g Z₂| + 1) * (γ + 1) / c₁) = M₁ + |g Z₂| + 1 by
        field_simp [hc₁_pos.ne', hγ1]] at this
    linarith [le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hZ₃_pos γ)]
  · -- Case (b): `w z ^ 2 ≤ 1/2 - δ` on `[Z₁, ∞)` via Sturm comparison
    let C₀ : ℝ := (γ / 2) * (γ / 2 - 1) - β
    set Z₂ : ℝ := max Z₁ (Real.sqrt (|C₀| / δ) + 1)
    have hZ₂_pos : 0 < Z₂ := zero_lt_one.trans_le (hZ₁_ge1.trans (le_max_left _ _))
    let u : ℝ → ℝ := fun z ↦ z ^ (γ / 2) * w z
    let freq : ℝ := Real.sqrt δ
    have hfreq_pos : 0 < freq := Real.sqrt_pos.mpr hδ
    have hu_pos : ∀ z > (0 : ℝ), 0 < u z := fun z hz ↦
      mul_pos (Real.rpow_pos_of_pos hz _) (negBoutrouxSol_pos hpos hz)
    have hu_deriv : ∀ z > (0 : ℝ), HasDerivAt u
        ((γ / 2) * z ^ (γ / 2 - 1) * w z + z ^ (γ / 2) * deriv w z) z := fun z hz ↦
      (hasDerivAt_rpow_mul_second hz (contDiffOn_negBoutrouxSol hbot)).1
    have hu_deriv2 : ∀ z > (0 : ℝ), HasDerivAt (deriv u)
        (z ^ (γ / 2) * w z * (2 * w z ^ 2 - 1 + C₀ / z ^ 2)) z := fun z hz ↦
      (hasDerivAt_rpow_mul_second hz (contDiffOn_negBoutrouxSol hbot)).2.congr_deriv (by
        rw [deriv_deriv_negBoutrouxSol hμ hbot hz]
        dsimp only [γ, β, C₀, w]; field_simp [hz.ne']; ring)
    have hu_ineq : ∀ z ≥ Z₂, deriv (deriv u) z + freq ^ 2 * u z ≤ 0 := fun z hz ↦ by
      have hz0 : 0 < z := hZ₂_pos.trans_le hz
      rw [(hu_deriv2 z hz0).deriv, Real.sq_sqrt hδ.le]
      have h3 : |C₀| / δ < z ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ |C₀| / δ)]
        exact pow_lt_pow_left₀ (by linarith [le_max_right Z₁ (Real.sqrt (|C₀| / δ) + 1)])
          (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      have h4 : C₀ / z ^ 2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos hz0)).mpr
        (by linarith [(abs_lt.mp ((div_lt_iff₀ hδ).mp h3)).2])
      have hsum : 2 * w z ^ 2 - 1 + C₀ / z ^ 2 + δ ≤ 0 := by
        linarith [hneg_case z ((le_max_left _ _).trans hz)]
      exact (mul_nonpos_of_nonneg_of_nonpos (hu_pos z hz0).le hsum).trans_eq'
        (by dsimp only [u]; ring)
    let b : ℝ := Z₂ + Real.pi / freq
    have hZ₂_lt_b : Z₂ < b := by dsimp [b]; linarith [div_pos Real.pi_pos hfreq_pos]
    let W : ℝ → ℝ := fun z ↦
      deriv u z * Real.sin (freq * (z - Z₂)) - u z * (freq * Real.cos (freq * (z - Z₂)))
    have hW_deriv : ∀ z ∈ Set.Icc Z₂ b, HasDerivAt W
        ((deriv (deriv u) z + freq ^ 2 * u z) * Real.sin (freq * (z - Z₂))) z := fun z hz ↦ by
      have hz0 : 0 < z := hZ₂_pos.trans_le hz.1
      have hlin := ((hasDerivAt_id z).sub_const Z₂).const_mul freq
      exact (((hu_deriv2 z hz0).deriv ▸ hu_deriv2 z hz0).mul hlin.sin |>.sub
        (((hu_deriv z hz0).deriv ▸ hu_deriv z hz0).mul
          (hlin.cos.const_mul freq))).congr_deriv (by simp only [id_eq]; ring)
    have hW_anti : AntitoneOn W (Set.Icc Z₂ b) := antitoneOn_of_deriv_nonpos (convex_Icc Z₂ b)
      (fun z hz ↦ (hW_deriv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hW_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        have hzm := interior_subset hz
        rw [(hW_deriv z hzm).deriv]
        have h_ub : freq * (z - Z₂) ≤ Real.pi := by
          have : freq * (z - Z₂) ≤ freq * (b - Z₂) :=
            mul_le_mul_of_nonneg_left (by linarith [hzm.2]) hfreq_pos.le
          simpa [b, mul_div_cancel₀ _ hfreq_pos.ne'] using this
        exact mul_nonpos_of_nonpos_of_nonneg (hu_ineq z hzm.1)
          (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hfreq_pos.le (sub_nonneg.mpr hzm.1), h_ub⟩)
    have hWb_le : W b ≤ W Z₂ := hW_anti ⟨le_rfl, hZ₂_lt_b.le⟩ ⟨hZ₂_lt_b.le, le_rfl⟩ hZ₂_lt_b.le
    have hWZ₂ : W Z₂ = -(freq * u Z₂) := by dsimp only [W]; simp; ring
    have hWb : W b = freq * u b := by
      dsimp only [W, b]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hfreq_pos.ne', Real.sin_pi, Real.cos_pi]; ring
    linarith [mul_pos hfreq_pos (hu_pos Z₂ hZ₂_pos),
      mul_pos hfreq_pos (hu_pos b (hZ₂_pos.trans hZ₂_lt_b))]

private lemma tendsto_negBoutrouxSol_and_deriv {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    Tendsto (negBoutrouxSol μ k) atTop (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (deriv (negBoutrouxSol μ k)) atTop (𝓝 0) := by
  let w := negBoutrouxSol μ k
  obtain ⟨⟨_, _, hderiv_bdd⟩, ⟨H_inf, hH_tend⟩⟩ :=
    deriv_negBoutrouxSol_bdd_and_H_tendsto hμ hk hbot hpos
  have hH_inf_zero : H_inf = 0 := by
    rcases lt_trichotomy H_inf 0 with hneg | rfl | hpos_H
    · exfalso
      obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp
        (hH_tend.eventually (Iio_mem_nhds (by linarith : H_inf < H_inf / 2)))
      refine not_sub_half_ge_everywhere hμ hk hbot hpos hderiv_bdd (Z := max Z₁ 1)
        (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) fun z hz ↦ ?_
      have hHz := (hZ₁ z ((le_max_left Z₁ 1).trans hz)).le; rw [negBoutrouxH] at hHz
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv w z)])
    · rfl
    · exfalso
      obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp
        (hH_tend.eventually (Ioi_mem_nhds (by linarith : H_inf / 2 < H_inf)))
      set Z₁ : ℝ := max Z₀ 1
      have hZ₁_ge1 : 1 ≤ Z₁ := le_max_right Z₀ 1
      let s := Real.sqrt H_inf
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_H
      have hdw_ge : ∀ z ≥ Z₁, s ≤ |deriv w z| := fun z hz ↦ by
        have hHz := (hZ₀ z ((le_max_left Z₀ 1).trans hz)).le; rw [negBoutrouxH] at hHz
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w z ^ 2 - 1 / 2)])
      have hcont_dw : ContinuousOn (deriv w) (Set.Ici Z₁) :=
        (contDiffOn_deriv_negBoutrouxSol hbot).continuousOn.mono
          (Set.Ici_subset_Ioi.mpr (zero_lt_one.trans_le hZ₁_ge1))
      let M : ℝ := max (2 ^ ((μ : ℝ) / 2)) 8
      have hcontra_sign : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ z ≥ Z₁, s ≤ σ * deriv w z) → False :=
        fun σ hσ hσ_dw ↦ by
          let f : ℝ → ℝ := fun z ↦ σ * w z - s * z
          have hf_d1 : ∀ z > (0 : ℝ), HasDerivAt f (σ * deriv w z - s) z := fun z hz ↦
            (((hasDerivAt_negBoutrouxSol hbot hz).const_mul σ).sub
              ((hasDerivAt_id' z).const_mul s)).congr_deriv (by ring)
          have hZ₁_pos : 0 < Z₁ := zero_lt_one.trans_le hZ₁_ge1
          have hf_mono : MonotoneOn f (Set.Ici Z₁) := monotoneOn_of_deriv_nonneg (convex_Ici Z₁)
            (fun z hz ↦ (hf_d1 z (hZ₁_pos.trans_le hz)).continuousAt.continuousWithinAt)
            (fun z hz ↦ (hf_d1 z (hZ₁_pos.trans (by
              rw [interior_Ici] at hz; exact hz))).differentiableAt.differentiableWithinAt)
            fun z hz ↦ by
              have hz' : Z₁ ≤ z := by rw [interior_Ici] at hz; exact hz.le
              rw [(hf_d1 z (hZ₁_pos.trans_le hz')).deriv]; linarith [hσ_dw z hz']
          set Z₂ : ℝ := max Z₁ ((M + |w Z₁| + s * Z₁ + 1) / s)
          have hZ₂_ge : Z₁ ≤ Z₂ := le_max_left _ _
          have h1 : σ * w Z₁ - s * Z₁ ≤ σ * w Z₂ - s * Z₂ := hf_mono le_rfl hZ₂_ge hZ₂_ge
          have h2 : M + |w Z₁| + s * Z₁ + 1 ≤ s * Z₂ := by
            have := mul_le_mul_of_nonneg_left (le_max_right Z₁ ((M + |w Z₁| + s * Z₁ + 1) / s))
              hs_pos.le
            rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
          have hw2 : σ * w Z₂ ≤ M := by
            have := negBoutrouxSol_pos hpos (hZ₁_pos.trans_le hZ₂_ge)
            have := negBoutrouxSol_le_bound hμ hk hbot hpos (hZ₁_ge1.trans hZ₂_ge)
            rcases hσ with rfl | rfl <;> linarith
          have hw1 : -|w Z₁| ≤ σ * w Z₁ := by
            rcases hσ with rfl | rfl <;> linarith [neg_abs_le (w Z₁), le_abs_self (w Z₁)]
          linarith
      rcases sign_of_abs_ge_on_Ici hs_pos hcont_dw hdw_ge with hpos_dw | hneg_dw
      · exact hcontra_sign 1 (Or.inl rfl) (fun z hz ↦ by simpa using hpos_dw z hz)
      · exact hcontra_sign (-1) (Or.inr rfl) (fun z hz ↦ by linarith [hneg_dw z hz])
  rw [hH_inf_zero] at hH_tend
  have hw_sq_tend : Tendsto (fun z ↦ w z ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp
      (hH_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ ^ 2 / 4)))
    have hex : ∀ Z : ℝ, ∃ z ≥ Z, |w z ^ 2 - 1 / 2| < δ / 2 := fun Z ↦ by
      by_contra! hge
      exact not_sub_half_ge_everywhere hμ hk hbot hpos hderiv_bdd (half_pos hδ) hge
    obtain ⟨z₀, hz₀_ge, hz₀_lt⟩ := hex (max Z₀ 1)
    refine ⟨z₀, fun z hz ↦ ?_⟩
    obtain ⟨z₂, hz₂_ge, hz₂_lt⟩ := hex (z + 1)
    have hz₀_ge1 : 1 ≤ z₀ := (le_max_right Z₀ 1).trans hz₀_ge
    let g : ℝ → ℝ := fun t ↦ w t ^ 2 - 1 / 2
    have hg_cont : ContinuousOn g (Set.Icc z₀ z₂) :=
      (((contDiffOn_negBoutrouxSol hbot).continuousOn.mono fun t (ht : t ∈ Set.Icc z₀ z₂) ↦
        (zero_lt_one.trans_le hz₀_ge1).trans_le ht.1).pow 2).sub continuousOn_const
    have hcrit : ∀ c ∈ Set.Ioo z₀ z₂, deriv g c = 0 → |g c| < δ := fun c hc hdc ↦ by
      have hc0 : 0 < c := (zero_lt_one.trans_le hz₀_ge1).trans hc.1
      have hgc : HasDerivAt g (2 * w c * deriv w c) c :=
        (((hasDerivAt_negBoutrouxSol hbot hc0).pow 2).sub_const (1 / 2)).congr_deriv (by simp [w])
      have hdw0 : deriv w c = 0 := (mul_eq_zero.mp (hgc.deriv ▸ hdc)).resolve_left
        (by linarith [negBoutrouxSol_pos hpos hc0])
      have hHc := hZ₀ c (((le_max_left Z₀ 1).trans hz₀_ge).trans hc.1.le)
      rw [Real.dist_eq, sub_zero] at hHc
      have hsq_lt : g c ^ 2 < δ ^ 2 := by
        have hsq : g c ^ 2 = -2 * negBoutrouxH μ k c := by
          dsimp [g]; rw [negBoutrouxH, hdw0]; ring
        have hle2 : g c ^ 2 ≤ 2 * |negBoutrouxH μ k c| := by
          rw [hsq]; linarith [neg_le_abs (negBoutrouxH μ k c)]
        nlinarith [sq_pos_of_pos hδ]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    obtain ⟨c_max, hcm, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨z₀, le_rfl, by linarith⟩ hg_cont
    obtain ⟨c_min, hcn, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨z₀, le_rfl, by linarith⟩ hg_cont
    have hmax_lt : g c_max < δ := by
      rcases eq_or_lt_of_le hcm.1 with rfl | h1
      · dsimp [g]; linarith [(abs_lt.mp hz₀_lt).2]
      · rcases eq_or_lt_of_le hcm.2 with rfl | h2
        · dsimp [g]; linarith [(abs_lt.mp hz₂_lt).2]
        · exact (abs_lt.mp (hcrit c_max ⟨h1, h2⟩
            (hc_max.isLocalMax (Icc_mem_nhds h1 h2)).deriv_eq_zero)).2
    have hmin_gt : -δ < g c_min := by
      rcases eq_or_lt_of_le hcn.1 with rfl | h1
      · dsimp [g]; linarith [(abs_lt.mp hz₀_lt).1]
      · rcases eq_or_lt_of_le hcn.2 with rfl | h2
        · dsimp [g]; linarith [(abs_lt.mp hz₂_lt).1]
        · exact (abs_lt.mp (hcrit c_min ⟨h1, h2⟩
            (hc_min.isLocalMin (Icc_mem_nhds h1 h2)).deriv_eq_zero)).1
    have hle : g z ≤ g c_max := hc_max ⟨hz, by linarith⟩
    have hge : g c_min ≤ g z := hc_min ⟨hz, by linarith⟩
    dsimp only [g] at hmax_lt hmin_gt hle hge
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hw_tend : Tendsto w atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hsq := (Real.continuous_sqrt.tendsto (1 / 2 : ℝ)).comp hw_sq_tend
    rw [show Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]] at hsq
    exact hsq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦
      Real.sqrt_sq (negBoutrouxSol_pos hpos hz).le)
  have hdw_sq_tend : Tendsto (fun z ↦ deriv w z ^ 2) atTop (𝓝 0) := by
    have h := (hH_tend.const_mul 2).add ((hw_sq_tend.sub_const (1 / 2 : ℝ)).pow 2)
    simpa only [mul_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] using h.congr fun z ↦ by rw [negBoutrouxH]; ring
  refine ⟨hw_tend, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hdw_sq_tend; rw [Real.sqrt_zero] at h
  exact h.congr fun z ↦ by simp [w, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-! ### 4. Barrier Maximum Principle to All Orders and Theorem 4.2 Existence -/

private lemma nonpos_on_Icc_of_second_deriv_pos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hdiff : ∀ c ∈ Set.Ioo a b,
      HasDerivAt f (deriv f c) c ∧ HasDerivAt (deriv f) (deriv (deriv f) c) c)
    (hfa : f a ≤ 0) (hfb : f b ≤ 0)
    (hpos : ∀ c ∈ Set.Ioo a b, 0 < f c → 0 < deriv (deriv f) c) :
    ∀ x ∈ Set.Icc a b, f x ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx_mem, hx⟩ := h
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx_mem⟩ hcont
  have hc_pos : 0 < f c := lt_of_lt_of_le hx (hc_max hx_mem)
  have hca : a < c := lt_of_le_of_ne hc_mem.1 fun heq ↦ by rw [← heq] at hc_pos; linarith
  have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun heq ↦ by rw [heq] at hc_pos; linarith
  have hdc0 : deriv f c = 0 := (hc_max.isLocalMax (Icc_mem_nhds hca hcb)).deriv_eq_zero
  have hslope : Tendsto (slope (deriv f) c) (𝓝[>] c) (𝓝 (deriv (deriv f) c)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hdiff c ⟨hca, hcb⟩).2).mono_left
      (nhdsWithin_mono c fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hev : ∀ᶠ t in 𝓝[>] c, 0 < deriv f t := by
    filter_upwards [self_mem_nhdsWithin,
      hslope.eventually (Ioi_mem_nhds (hpos c ⟨hca, hcb⟩ hc_pos))] with t ht hs
    rw [slope_def_field, hdc0, sub_zero] at hs
    have hpos_sub : 0 < t - c := sub_pos.mpr (Set.mem_Ioi.mp ht)
    exact (mul_pos hs hpos_sub).trans_eq (div_mul_cancel₀ _ hpos_sub.ne')
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set d : ℝ := c + min (r / 2) ((b - c) / 2)
  have hcd : c < d :=
    lt_add_of_pos_right c (lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hcb)))
  have hdb : d < b := by dsimp [d]; linarith [min_le_right (r / 2) ((b - c) / 2)]
  obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_deriv_eq_slope f hcd
    (hcont.mono (Set.Icc_subset_Icc hca.le hdb.le)) fun t ht ↦
      (hdiff t ⟨hca.trans ht.1, ht.2.trans hdb⟩).1.differentiableAt.differentiableWithinAt
  have hξ_der : 0 < deriv f ξ := hr ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_oo.1)]
    dsimp [d] at hξ_oo; linarith [min_le_left (r / 2) ((b - c) / 2), hξ_oo.2], hξ_oo.1⟩
  have hfc_lt : f c < f d := sub_pos.mp <| (mul_pos hξ_der (sub_pos.mpr hcd)).trans_eq
    (by rw [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr hcd).ne'])
  have hfc_ge : f d ≤ f c := hc_max ⟨hca.le.trans hcd.le, hdb.le⟩
  linarith

private lemma contDiffAt_negAxisBoutrouxPartialSum (μ N : ℕ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (negAxisBoutrouxPartialSum μ N) z := by
  rw [negAxisBoutrouxPartialSum_def]; induction N with
  | zero => simpa using contDiffAt_const
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (contDiffAt_const.mul ((contDiffAt_id.pow (2 * N)).inv (pow_ne_zero _ hz.ne')))

private lemma tendsto_negAxisBoutrouxPartialSum (μ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (negAxisBoutrouxPartialSum μ N) atTop (𝓝 (1 / Real.sqrt 2)) := by
  have hsum : negAxisBoutrouxPartialSum μ N = fun z ↦ 1 / Real.sqrt 2 +
      ∑ n ∈ Finset.range (N - 1), negAxisBoutrouxCoeff μ (n + 1) * (z ^ (2 * (n + 1)))⁻¹ := by
    funext z; rw [negAxisBoutrouxPartialSum_apply]
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    rw [mul_zero, pow_zero, inv_one, mul_one, negAxisBoutrouxCoeff_zero, add_comm]
  have htail : ∀ s : Finset ℕ, Tendsto (fun z : ℝ ↦ ∑ n ∈ s,
      negAxisBoutrouxCoeff μ (n + 1) * (z ^ (2 * (n + 1)))⁻¹) atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      simp_rw [Finset.sum_insert hn]
      simpa using (((tendsto_pow_atTop (by omega : 2 * (n + 1) ≠ 0)).inv_tendsto_atTop).const_mul
        (negAxisBoutrouxCoeff μ (n + 1))).add ih
  rw [hsum]; simpa using (tendsto_const_nhds (x := 1 / Real.sqrt 2)).add (htail _)

/-- **All-orders negative-axis Boutroux error bound**: for `Odd μ`, any global positive decaying
solution `y_k` satisfies `|negBoutrouxSol μ k z - negAxisBoutrouxPartialSum μ N z| ≤ M_N / z^(2N)`
eventually as `z → +∞` for every `N ≥ 1`. -/
theorem abs_negBoutrouxSol_sub_partialSum_le {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x)
    {N : ℕ} (hN : 1 ≤ N) : ∃ M_N ≥ (0 : ℝ), ∀ᶠ z in atTop,
      |negBoutrouxSol μ k z - negAxisBoutrouxPartialSum μ N z| ≤ M_N / z ^ (2 * N) := by
  let w := negBoutrouxSol μ k
  let v := negAxisBoutrouxPartialSum μ N
  let γ := boutrouxGamma μ
  let β := boutrouxBeta μ
  let r : ℝ → ℝ := fun z ↦ w z - v z
  let ρ : ℝ → ℝ := fun z ↦ z ^ (γ / 2) * r z
  let R : ℝ → ℝ := fun z ↦ -(deriv (deriv v) z - (2 * v z ^ 3 - v z -
    γ * (deriv v z / z) - β * (v z / z ^ 2)))
  let Q : ℝ → ℝ := fun z ↦
    2 * (w z ^ 2 + w z * v z + v z ^ 2) - 1 + ((γ / 2) * (γ / 2 - 1) - β) / z ^ 2
  have hcd_v : ContDiffOn ℝ 2 v (Set.Ioi 0) := fun _ hz ↦
    (contDiffAt_negAxisBoutrouxPartialSum μ N hz).contDiffWithinAt
  have hcd_r : ContDiffOn ℝ 2 r (Set.Ioi 0) := (contDiffOn_negBoutrouxSol hbot).sub hcd_v
  have hdr_sub : ∀ z > (0 : ℝ), deriv r z = deriv w z - deriv v z := fun z hz ↦
    ((hasDerivAt_negBoutrouxSol hbot hz).sub ((hcd_v.contDiffAt
      (isOpen_Ioi.mem_nhds hz)).differentiableAt (by decide)).hasDerivAt).deriv
  have hd2r_sub : ∀ z > (0 : ℝ), deriv (deriv r) z = deriv (deriv w) z - deriv (deriv v) z :=
    fun z hz ↦ by
      have hev : deriv r =ᶠ[𝓝 z] deriv w - deriv v :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun t ht ↦ hdr_sub t ht
      have hdv := ((hcd_v.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).contDiffAt
        (isOpen_Ioi.mem_nhds hz)).differentiableAt (by decide) |>.hasDerivAt
      rw [hev.deriv_eq, ((hasDerivAt_deriv_negBoutrouxSol hbot hz).sub hdv).deriv]
  have hρ_d1 : ∀ z > (0 : ℝ), HasDerivAt ρ
      ((γ / 2) * z ^ (γ / 2 - 1) * r z + z ^ (γ / 2) * deriv r z) z := fun z hz ↦
    (hasDerivAt_rpow_mul_second hz hcd_r).1
  have hρ_d2 : ∀ z > (0 : ℝ), HasDerivAt (deriv ρ) (Q z * ρ z + z ^ (γ / 2) * R z) z :=
    fun z hz ↦ (hasDerivAt_rpow_mul_second hz hcd_r).2.congr_deriv (by
      rw [hd2r_sub z hz, deriv_deriv_negBoutrouxSol hμ hbot hz, hdr_sub z hz]
      dsimp only [Q, ρ, R, r, γ, β]; field_simp [hz.ne']; ring)
  obtain ⟨hw_tend, _⟩ := tendsto_negBoutrouxSol_and_deriv hμ hk hbot hpos
  have hv_tend := tendsto_negAxisBoutrouxPartialSum μ hN
  have hQ_tend : Tendsto Q atTop (𝓝 2) := by
    have hlim : 2 * ((1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) ^ 2) - 1 + 0 = 2 := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact hlim ▸ ((((hw_tend.pow 2).add (hw_tend.mul hv_tend)).add (hv_tend.pow 2)).const_mul 2
      |>.sub_const 1).add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide)))
  obtain ⟨Z_Q, hZ_Q⟩ := Filter.eventually_atTop.mp
    (hQ_tend.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨C, _, hC_bd⟩ := negAxisBoutrouxPartialSum_ode_bound μ hN
  let p : ℝ := γ / 2 - 2 * (N : ℝ)
  set Z_N : ℝ := max 1 (max Z_Q (Real.sqrt (2 * |p * (p - 1)|) + 1))
  have hZ_N_ge1 : 1 ≤ Z_N := le_max_left _ _
  have hZ_N_pos : 0 < Z_N := lt_of_lt_of_le zero_lt_one hZ_N_ge1
  set M_N : ℝ := max (2 * C) (Z_N ^ (2 * N) * |r Z_N|) + 1
  have hM_N_pos : 0 < M_N := by positivity
  refine ⟨M_N, hM_N_pos.le, eventually_atTop.mpr ⟨Z_N, fun z hz ↦ ?_⟩⟩
  have hz0 : 0 < z := hZ_N_pos.trans_le hz
  have hQ_ge : ∀ t ≥ Z_N, 1 ≤ Q t := fun t ht ↦
    (hZ_Q t ((le_max_left Z_Q _).trans ((le_max_right 1 _).trans ht))).le
  have hp_le : ∀ t ≥ Z_N, p * (p - 1) / t ^ 2 ≤ 1 / 2 := fun t ht ↦ by
    have hrt : Real.sqrt (2 * |p * (p - 1)|) < t := by
      linarith [(le_max_right Z_Q _).trans ((le_max_right 1 _).trans ht)]
    have hsq : 2 * |p * (p - 1)| < t ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * |p * (p - 1)|)]
      exact pow_lt_pow_left₀ hrt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [div_le_iff₀ (sq_pos_of_pos (hZ_N_pos.trans_le ht))]; linarith [le_abs_self (p * (p - 1))]
  have hC_half : C ≤ (1 / 2) * M_N := by linarith [le_max_left (2 * C) (Z_N ^ (2 * N) * |r Z_N|)]
  have hR_le : ∀ t ≥ Z_N, |R t| ≤ C / t ^ (2 * N) := fun t ht ↦ by
    simpa only [R, γ, β, boutrouxGamma, boutrouxBeta, abs_neg] using hC_bd t (hZ_N_ge1.trans ht)
  have hρ_Z_N : |ρ Z_N| ≤ M_N * Z_N ^ p := by
    have hrZ : |r Z_N| ≤ M_N / Z_N ^ (2 * N) := (le_div_iff₀ (pow_pos hZ_N_pos (2 * N))).mpr
      (by linarith [le_max_right (2 * C) (Z_N ^ (2 * N) * |r Z_N|)])
    rw [show ρ Z_N = Z_N ^ (γ / 2) * r Z_N from rfl, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hZ_N_pos _)]
    refine (mul_le_mul_of_nonneg_left hrZ (Real.rpow_nonneg hZ_N_pos.le _)).trans_eq ?_
    rw [← Real.rpow_natCast Z_N (2 * N), mul_div_left_comm, ← Real.rpow_sub hZ_N_pos,
      show γ / 2 - ((2 * N : ℕ) : ℝ) = p by dsimp only [p]; push_cast; ring]
  have hρ_exp_tend : Tendsto (fun t ↦ |ρ t| * (Real.exp (t / 2))⁻¹) atTop (𝓝 0) := by
    have hprod := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (γ / 2) (1 / 2)
      (by norm_num)).mul (hw_tend.sub hv_tend).abs
    simp only [sub_self, abs_zero, mul_zero] at hprod
    exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [ρ, r, w, v]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
        show -(1 / 2 : ℝ) * t = -(t / 2) by ring, Real.exp_neg]; ring)
  have hε_bound : ∀ ε > 0, |ρ z| ≤ M_N * z ^ p + ε * Real.exp (z / 2) := fun ε hε ↦ by
    let φ : ℝ → ℝ := fun t ↦ M_N * t ^ p + ε * Real.exp (t / 2)
    have hφ_d1 : ∀ t > (0 : ℝ), HasDerivAt φ
        (M_N * p * t ^ (p - 1) + (ε / 2) * Real.exp (t / 2)) t := fun t ht ↦
      (((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')).const_mul M_N).add
        (((hasDerivAt_id t).div_const 2).exp.const_mul ε) |>.congr_deriv (by simp; ring)
    have hφ_d2 : ∀ t > (0 : ℝ), HasDerivAt (deriv φ)
        (M_N * (p * (p - 1)) * t ^ (p - 2) + (ε / 4) * Real.exp (t / 2)) t := fun t ht ↦ by
      have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ M_N * p * s ^ (p - 1) + (ε / 2) * Real.exp (s / 2) :=
        eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hφ_d1 s hs).deriv
      refine ((((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul (M_N * p)
        |>.add (((hasDerivAt_id t).div_const 2).exp.const_mul (ε / 2))).congr_of_eventuallyEq
        hev).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; simp; ring
    obtain ⟨Z_tail, hZ_tail⟩ :=
      Filter.eventually_atTop.mp (hρ_exp_tend.eventually (Iio_mem_nhds hε))
    set Z_inf : ℝ := max (z + 1) Z_tail
    have hz_in : z ∈ Set.Icc Z_N Z_inf := ⟨hz, by linarith [le_max_left (z + 1) Z_tail]⟩
    have hρ_inf : |ρ Z_inf| ≤ φ Z_inf := by
      have h1 := mul_lt_mul_of_pos_right (hZ_tail Z_inf (le_max_right _ _))
        (Real.exp_pos (Z_inf / 2))
      rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h1
      have h3 : 0 ≤ M_N * Z_inf ^ p :=
        mul_nonneg hM_N_pos.le (Real.rpow_nonneg (hZ_N_pos.trans_le (hz_in.1.trans hz_in.2)).le _)
      dsimp only [φ]; linarith
    have hcore : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ c ∈ Set.Ioo Z_N Z_inf,
        0 < s * ρ c - φ c → 0 < s * deriv (deriv ρ) c - deriv (deriv φ) c := by
      intro s hs c hc hpos_diff
      have hc_pos : 0 < c := hZ_N_pos.trans hc.1
      rw [(hρ_d2 c hc_pos).deriv, (hφ_d2 c hc_pos).deriv]
      have hR_bd : |c ^ (γ / 2) * R c| ≤ (1 / 2) * M_N * c ^ p := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
        refine (mul_le_mul_of_nonneg_left ((hR_le c hc.1.le).trans
          (div_le_div_of_nonneg_right hC_half (by positivity)))
          (Real.rpow_nonneg hc_pos.le _)).trans_eq ?_
        rw [← Real.rpow_natCast c (2 * N), mul_div_left_comm, ← Real.rpow_sub hc_pos,
          show γ / 2 - ((2 * N : ℕ) : ℝ) = p by dsimp only [p]; push_cast; ring]
      have ht1 := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hQ_ge c hc.1.le)) hpos_diff.le
      have ht2 : (1 / 2) * M_N * c ^ p ≤ M_N * (Q c - p * (p - 1) / c ^ 2) * c ^ p := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ Q c - p * (p - 1) / c ^ 2 by
          linarith [hQ_ge c hc.1.le, hp_le c hc.1.le])
          (mul_nonneg hM_N_pos.le (Real.rpow_nonneg hc_pos.le p))
        linarith
      have ht3 : 0 < (Q c - 1 / 4) * (ε * Real.exp (c / 2)) :=
        mul_pos (by linarith [hQ_ge c hc.1.le]) (mul_pos hε (Real.exp_pos _))
      have hrew : s * (Q c * ρ c + c ^ (γ / 2) * R c) -
            (M_N * (p * (p - 1)) * c ^ (p - 2) + (ε / 4) * Real.exp (c / 2)) =
          Q c * (s * ρ c - φ c) + M_N * (Q c - p * (p - 1) / c ^ 2) * c ^ p +
            (Q c - 1 / 4) * (ε * Real.exp (c / 2)) + s * (c ^ (γ / 2) * R c) := by
        dsimp only [φ]; rw [Real.rpow_sub hc_pos, Real.rpow_two]; ring
      rw [hrew]; rcases hs with rfl | rfl <;> linarith [(abs_le.mp hR_bd).1, (abs_le.mp hR_bd).2]
    have hsign : ∀ s : ℝ, s = 1 ∨ s = -1 → s * ρ z - φ z ≤ 0 := fun s hs ↦ by
      let ψ : ℝ → ℝ := fun t ↦ s * ρ t - φ t
      have hψ_d1 : ∀ t > (0 : ℝ), HasDerivAt ψ (s * deriv ρ t - deriv φ t) t := fun t ht ↦
        (((hρ_d1 t ht).deriv ▸ hρ_d1 t ht).const_mul s).sub ((hφ_d1 t ht).deriv ▸ hφ_d1 t ht)
      have hψ_d2 : ∀ c ∈ Set.Ioo Z_N Z_inf,
          HasDerivAt (deriv ψ) (s * deriv (deriv ρ) c - deriv (deriv φ) c) c := fun c hc ↦ by
        have hc0 : 0 < c := hZ_N_pos.trans hc.1
        have hev : deriv ψ =ᶠ[𝓝 c] fun t ↦ s * deriv ρ t - deriv φ t :=
          eventually_of_mem (isOpen_Ioi.mem_nhds hc0) fun t ht ↦ (hψ_d1 t ht).deriv
        exact ((((hρ_d2 c hc0).deriv ▸ hρ_d2 c hc0).const_mul s).sub
          ((hφ_d2 c hc0).deriv ▸ hφ_d2 c hc0)).congr_of_eventuallyEq hev
      exact nonpos_on_Icc_of_second_deriv_pos
        (fun t ht ↦ (hψ_d1 t (hZ_N_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun c hc ↦ ⟨(hψ_d1 c (hZ_N_pos.trans hc.1)).deriv ▸ hψ_d1 c (hZ_N_pos.trans hc.1),
          (hψ_d2 c hc).deriv ▸ hψ_d2 c hc⟩)
        (by dsimp [ψ, φ]; rcases hs with rfl | rfl <;> linarith [(abs_le.mp hρ_Z_N).1,
          (abs_le.mp hρ_Z_N).2, mul_pos hε (Real.exp_pos (Z_N / 2))])
        (by dsimp [ψ, φ]; rcases hs with rfl | rfl <;> linarith [(abs_le.mp hρ_inf).1,
          (abs_le.mp hρ_inf).2])
        (fun c hc hp ↦ by rw [(hψ_d2 c hc).deriv]; exact hcore s hs c hc hp) z hz_in
    have hplus := hsign 1 (Or.inl rfl); have hminus := hsign (-1) (Or.inr rfl)
    dsimp only [φ] at hplus hminus; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ_le : |ρ z| ≤ M_N * z ^ p := le_of_forall_pos_le_add fun η hη ↦ by
    have h := hε_bound (η / Real.exp (z / 2)) (div_pos hη (Real.exp_pos _))
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h
  have hz_gam_pos : 0 < z ^ (γ / 2) := Real.rpow_pos_of_pos hz0 _
  rw [show ρ z = z ^ (γ / 2) * (w z - v z) from rfl, abs_mul, abs_of_pos hz_gam_pos] at hρ_le
  refine ((div_le_div_of_nonneg_right hρ_le hz_gam_pos.le).trans_eq'
    (mul_div_cancel_left₀ |w z - v z| hz_gam_pos.ne')).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub hz0, show p - γ / 2 = -((2 * N : ℕ) : ℝ) by
    dsimp only [p]; push_cast; ring, Real.rpow_neg hz0.le, Real.rpow_natCast, div_eq_mul_inv]

/-- **All-orders Poincaré expansion at `atBot`**: for odd `μ`, any global positive decaying
solution `y_k` admits the formal negative-axis Poincaré expansion Eq. (3.2) (`main.tex:202-204`)
to all orders. -/
theorem hasAllOrdersPoincareExpansion_atBot_of_global_pos_odd {μ : ℕ} (hμ : Odd μ) {k : ℝ}
    (hk : 0 < k) (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atBot (negAxisScale μ)
      (fun x ↦ (decayingSol μ k x : ℂ)) (painleveFormalCoeff μ) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
  have hpos_ord : ∀ N : ℕ, 1 ≤ N →
      Asymptotics.HasPoincareExpansion Filter.atBot (negAxisScale μ)
        (fun x ↦ (decayingSol μ k x : ℂ)) (painleveFormalCoeff μ) N := fun N hN ↦ by
    obtain ⟨M_N, _, hbd⟩ := abs_negBoutrouxSol_sub_partialSum_le hμ hk hbot hpos hN
    have hα : (-2 : ℝ) < (μ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) μ]
    have hz_tend : Tendsto (fun x : ℝ ↦ ODE.lgPowerPhase 1 (μ : ℝ) (-x)) atBot atTop :=
      (ODE.tendsto_lgPowerPhase_atTop zero_lt_one hα).comp tendsto_neg_atBot_atTop
    rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
    refine ⟨M_N * (((μ : ℝ) + 2) / 2) ^ (2 * N), ?_⟩
    filter_upwards [eventually_lt_atBot (0 : ℝ), hz_tend.eventually hbd] with x hx hzx
    set z : ℝ := ODE.lgPowerPhase 1 (μ : ℝ) (-x)
    have hnx : 0 < -x := neg_pos.mpr hx
    have hz_pow : ∀ n : ℕ,
        z ^ (2 * n) = (2 / ((μ : ℝ) + 2)) ^ (2 * n) * (-x) ^ ((μ + 2) * n) := fun n ↦ by
      rw [show z = (2 / ((μ : ℝ) + 2)) * (-x) ^ (((μ : ℝ) + 2) / 2) by
        simp [z, ODE.lgPowerPhase_apply], mul_pow,
        ← Real.rpow_natCast ((-x) ^ (((μ : ℝ) + 2) / 2)) (2 * n), ← Real.rpow_mul hnx.le,
        ← Real.rpow_natCast (-x) ((μ + 2) * n)]; congr 2; push_cast; ring
    have hw_eq : decayingSol μ k x = (-x) ^ ((μ : ℝ) / 2) * negBoutrouxSol μ k z := by
      rw [negBoutrouxSol_apply, ODE.lgPowerCoord_lgPowerPhase zero_lt_one hα hnx, neg_neg,
        ← mul_assoc, ← Real.rpow_add hnx, show (μ : ℝ) / 2 + -(μ : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    have hsum_eq : ∑ n ∈ Finset.range N, negAxisScale μ n x • painleveFormalCoeff μ n =
        (((-x) ^ ((μ : ℝ) / 2) * negAxisBoutrouxPartialSum μ N z : ℝ) : ℂ) := by
      rw [negAxisBoutrouxPartialSum_apply, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_eq_mul, mul_comm, painleveFormalCoeff_mul_negAxisScale_of_odd hμ n hx,
        realNegAxisTerm_eq_mul_negAxisBoutrouxCoeff, hz_pow n, mul_inv, ← inv_pow, inv_div,
        ← Real.rpow_natCast (-x) ((μ + 2) * n), ← Real.rpow_neg hnx.le]; congr 1
      rw [show (μ : ℝ) / 2 - ((μ : ℝ) + 2) * (n : ℝ) =
        (μ : ℝ) / 2 + -(((μ + 2) * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hnx]; ring
    have hnorm_scale : ‖negAxisScale μ N x‖ = (-x) ^ ((μ : ℝ) / 2) / (-x) ^ ((μ + 2) * N) := by
      rw [negAxisScale_apply, norm_div, negAxisSqrtXMu_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hμ h), norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
    rw [hsum_eq, hw_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnx _), hnorm_scale]
    refine (mul_le_mul_of_nonneg_left hzx (Real.rpow_nonneg hnx.le _)).trans_eq ?_
    rw [hz_pow N, div_mul_eq_div_div, show (2 / ((μ : ℝ) + 2)) ^ (2 * N) =
      ((((μ : ℝ) + 2) / 2) ^ (2 * N))⁻¹ by rw [← inv_pow, inv_div], div_inv_eq_mul]; ring
  exact fun N ↦ (hpos_ord (max N 1) (le_max_right _ _)).mono
    (isAsymptoticScale_negAxisScale μ) (le_max_left _ _)

/-- For odd `μ`, any global positive decaying solution `decayingSol μ k` is a real
Hastings--McLeod-type solution. -/
theorem isRealHastingsMcLeodType_decayingSol_of_global_pos {μ : ℕ} (hμ : Odd μ) {k : ℝ}
    (hk : 0 < k) (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    IsRealHastingsMcLeodType μ (decayingSol μ k) := by
  rw [isRealHastingsMcLeodType_iff, isHastingsMcLeodType_iff]
  refine ⟨(isComplexLinePainleveIIMu_ofReal_iff μ (decayingSol μ k)).mpr
      (isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot),
    hasAllOrdersPoincareExpansion_atBot_of_global_pos_odd hμ hk hbot hpos, k, hk,
    ((Complex.continuous_ofReal.tendsto k).comp (tendsto_decayingSol_div_genAiryF μ k)).congr
      fun x ↦ by simp [Complex.ofReal_div]⟩

/-- Complex-line version of `isRealHastingsMcLeodType_decayingSol_of_global_pos`. -/
theorem isHastingsMcLeodType_decayingSol_of_global_pos {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    IsHastingsMcLeodType μ (fun x ↦ (decayingSol μ k x : ℂ)) :=
  (isRealHastingsMcLeodType_iff μ _).mp
    (isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hk hbot hpos)

/-- **Theorem 4.2 (existence, real form)**: for every odd `μ ∈ ℕ`, there exists a real
Hastings--McLeod-type solution `y : ℝ → ℝ` of `P_II(μ)`. -/
theorem exists_isRealHastingsMcLeodType_of_odd {μ : ℕ} (hμ : Odd μ) :
    ∃ y : ℝ → ℝ, IsRealHastingsMcLeodType μ y := by
  obtain ⟨k, hk, _, _, hbot, _, hpos⟩ := exists_global_pos_decayingSol_of_odd hμ
  exact ⟨decayingSol μ k, isRealHastingsMcLeodType_decayingSol_of_global_pos hμ hk hbot hpos⟩

/-- **Theorem 4.2 (existence, complex-line form)**: for every odd `μ ∈ ℕ`, there exists a
Hastings--McLeod-type solution `y : ℝ → ℂ` of `P_II(μ)`. -/
theorem exists_isHastingsMcLeodType_of_odd {μ : ℕ} (hμ : Odd μ) :
    ∃ y : ℝ → ℂ, IsHastingsMcLeodType μ y := by
  obtain ⟨y, hy⟩ := exists_isRealHastingsMcLeodType_of_odd hμ
  exact ⟨fun x ↦ (y x : ℂ), (isRealHastingsMcLeodType_iff μ y).mp hy⟩

/-! ### 5. Leading Asymptotics for `y` and `y'` of Any `IsRealHastingsMcLeodType` Solution -/

private lemma rpow_le_const_mul_rpow_of_half_le {a b : ℝ} (ha : 0 < a) (h1 : a / 2 ≤ b)
    (h2 : b ≤ a) (α : ℝ) : b ^ α ≤ max 1 (2 ^ (-α)) * a ^ α := by
  have hb : 0 < b := lt_of_lt_of_le (half_pos ha) h1
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow hb.le h2 hα).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) (le_max_left 1 _))
  · refine (Real.rpow_le_rpow_of_nonpos (half_pos ha) h1 hα.le).trans ?_
    rw [div_eq_mul_inv, Real.mul_rpow ha.le (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha.le _)

/-- Leading algebraic asymptotic error bound for any `IsRealHastingsMcLeodType` solution:
`|y(x) - (1 / √2)(-x)^{μ/2}| ≤ C (-x)^{-μ/2 - 2}` as `x → -∞`. -/
theorem isBigO_sub_leading_of_isRealHastingsMcLeodType {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy : IsRealHastingsMcLeodType μ y) : ∃ C ≥ (0 : ℝ), ∀ᶠ x in atBot,
      |y x - (1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2)| ≤ C * (-x) ^ (-(μ : ℝ) / 2 - 2) := by
  rw [isRealHastingsMcLeodType_iff, isHastingsMcLeodType_iff] at hy
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (Asymptotics.hasPoincareExpansion_iff.mp
    ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hy.2.1) 1))
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [eventually_lt_atBot (0 : ℝ), hC] with x hx hCx
  have hnx : 0 < -x := neg_pos.mpr hx
  have hterm : ∑ k ∈ Finset.range 1, negAxisScale μ k x • painleveFormalCoeff μ k =
      (((1 / Real.sqrt 2) * (-x) ^ ((μ : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Finset.sum_range_one, smul_eq_mul, mul_comm,
      painleveFormalCoeff_mul_negAxisScale_of_odd hμ 0 hx, realNegAxisTerm_zero]; congr 1; simp
  have hnorm_rhs : ‖negAxisScale μ 1 x‖ = (-x) ^ (-(μ : ℝ) / 2 - 2) := by
    rw [negAxisScale_apply, mul_one, norm_div, negAxisSqrtXMu_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hμ h), norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx, ← Real.rpow_natCast (-x) (μ + 2),
      ← Real.rpow_sub hnx]; congr 1; push_cast; ring
  rw [hterm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hnorm_rhs] at hCx
  exact hCx.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnx.le _))

/-- Derivative asymptotic error bound for any `IsRealHastingsMcLeodType` solution:
`|y'(x) + (μ / (2√2))(-x)^{μ/2 - 1}| ≤ C (-x)^{-2}` as `x → -∞`. -/
theorem isBigO_deriv_sub_leading_of_isRealHastingsMcLeodType {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy : IsRealHastingsMcLeodType μ y) : ∃ C ≥ (0 : ℝ), ∀ᶠ x in atBot,
      |deriv y x + ((μ : ℝ) / (2 * Real.sqrt 2)) * (-x) ^ ((μ : ℝ) / 2 - 1)| ≤
        C * (-x) ^ (-2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := isBigO_sub_leading_of_isRealHastingsMcLeodType hμ hy
  rw [isRealHastingsMcLeodType_iff, isHastingsMcLeodType_iff] at hy
  obtain ⟨hy_cd, hy_ode⟩ := (isRealPainleveIIMu_iff μ y).mp
    ((isComplexLinePainleveIIMu_ofReal_iff μ y).mp hy.1)
  have hcd_dy : ContDiff ℝ 1 (deriv y) := contDiffOn_univ.mp
    ((contDiffOn_univ.mpr hy_cd).deriv_of_isOpen isOpen_univ (m := 1) (by norm_num))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atBot.mp (hC₁.and (eventually_le_atBot (-2 : ℝ)))
  have hX₀_ge2 : 2 ≤ -X₀ := by linarith [(hX₀ X₀ le_rfl).2]
  let g : ℝ → ℝ := fun t ↦ (1 / Real.sqrt 2) * (-t) ^ ((μ : ℝ) / 2)
  let g' : ℝ → ℝ := fun t ↦ -((μ : ℝ) / (2 * Real.sqrt 2)) * (-t) ^ ((μ : ℝ) / 2 - 1)
  let g'' : ℝ → ℝ := fun t ↦
    ((μ : ℝ) / (2 * Real.sqrt 2)) * ((μ : ℝ) / 2 - 1) * (-t) ^ ((μ : ℝ) / 2 - 2)
  let K₁ : ℝ := max 1 (2 ^ ((μ : ℝ) / 2 + 2))
  let K₂ : ℝ := max 1 (2 ^ (2 - (μ : ℝ) / 2))
  let C_y : ℝ := (1 / Real.sqrt 2 + C₁) * ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2)
  let C_g : ℝ := |(μ : ℝ) / (2 * Real.sqrt 2) * ((μ : ℝ) / 2 - 1)|
  let C_out : ℝ := 2 * C₁ * K₁ + (C_y + C_g) * K₂
  refine ⟨C_out, by dsimp [C_out, C_y, C_g, K₁, K₂]; positivity,
    eventually_atBot.mpr ⟨2 * X₀, fun x hx ↦ ?_⟩⟩
  have hnx : 0 < -x := by linarith
  let h : ℝ := (-x) ^ (-(μ : ℝ) / 2)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hnx _
  have hh_le1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) μ])
  have hx_lt_xh : x < x + h := by linarith
  have hxh_le : x + h ≤ X₀ := by linarith
  have hg_d1 : ∀ t < (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    (((hasDerivAt_neg t).rpow_const (p := (μ : ℝ) / 2)
      (Or.inl (neg_pos.mpr ht).ne')).const_mul (1 / Real.sqrt 2)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_d2 : ∀ t < (0 : ℝ), HasDerivAt (deriv g) (g'' t) t := fun t ht ↦ by
    have hev : deriv g =ᶠ[𝓝 t] g' :=
      eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ (hg_d1 s hs).deriv
    refine (((hasDerivAt_neg t).rpow_const (p := (μ : ℝ) / 2 - 1)
      (Or.inl (neg_pos.mpr ht).ne')).const_mul (-((μ : ℝ) / (2 * Real.sqrt 2)))
      |>.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [g'']; rw [show (μ : ℝ) / 2 - 1 - 1 = (μ : ℝ) / 2 - 2 by ring]; ring
  let f : ℝ → ℝ := fun t ↦ y t - g t
  have hf_d1 : ∀ t < (0 : ℝ), HasDerivAt f (deriv y t - g' t) t := fun t ht ↦
    ((hy_cd.differentiable (by decide) t).hasDerivAt).sub (hg_d1 t ht)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hx_lt_xh
    (fun t ht ↦ (hf_d1 t (by linarith [ht.2])).continuousAt.continuousWithinAt)
    fun t ht ↦ (hf_d1 t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
  have hdf_d2 : ∀ t ∈ Set.Icc x (x + h),
      HasDerivAt (deriv f) (deriv (deriv y) t - g'' t) t := fun t ht ↦ by
    have ht0 : t < 0 := by linarith [ht.2]
    have hev : deriv f =ᶠ[𝓝 t] fun s ↦ deriv y s - deriv g s := by
      filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
      rw [(hf_d1 s hs).deriv, (hg_d1 s hs).deriv]
    exact ((hcd_dy.differentiable (by decide) t).hasDerivAt.sub
      (hg_d2 t ht0)).congr_of_eventuallyEq hev
  obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope (deriv f) hξ.1
    (fun t ht ↦ (hdf_d2 t ⟨ht.1, ht.2.trans hξ.2.le⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ (hdf_d2 t ⟨ht.1.le, ht.2.le.trans hξ.2.le⟩).differentiableAt.differentiableWithinAt
  have hη_in : η ∈ Set.Icc x (x + h) := ⟨hη.1.le, (hη.2.trans hξ.2).le⟩
  have hf_end_le : ∀ t ∈ Set.Icc x (x + h), |f t| ≤ C₁ * K₁ * (-x) ^ (-(μ : ℝ) / 2 - 2) :=
    fun t ht ↦ by
      have h2 := rpow_le_const_mul_rpow_of_half_le (b := -t) hnx (by linarith [ht.2])
        (by linarith [ht.1]) (-(μ : ℝ) / 2 - 2)
      rw [show max 1 (2 ^ (-(-(μ : ℝ) / 2 - 2))) = K₁ by dsimp [K₁]; congr 2; ring] at h2
      exact ((hX₀ t (ht.2.trans hxh_le)).1.trans (mul_le_mul_of_nonneg_left h2 hC₁0)).trans_eq
        (by ring)
  have hη_ge1 : 1 ≤ -η := by linarith [hη_in.2]
  have hnη_pos : 0 < -η := by linarith
  have hfη : |f η| ≤ C₁ * (-η) ^ (-(μ : ℝ) / 2 - 2) := (hX₀ η (hη_in.2.trans hxh_le)).1
  have hgη_abs : |g η| = (1 / Real.sqrt 2) * (-η) ^ ((μ : ℝ) / 2) := by
    rw [show g η = (1 / Real.sqrt 2) * (-η) ^ ((μ : ℝ) / 2) from rfl, abs_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hnη_pos.le _)]
  have hy_η_le : |y η| ≤ (1 / Real.sqrt 2 + C₁) * (-η) ^ ((μ : ℝ) / 2) := by
    rw [show y η = g η + f η by dsimp [f]; ring]
    have h2 := Real.rpow_le_rpow_of_exponent_le hη_ge1
      (by linarith [Nat.cast_nonneg (α := ℝ) μ] : -(μ : ℝ) / 2 - 2 ≤ (μ : ℝ) / 2)
    refine (abs_add_le _ _).trans ?_
    rw [hgη_abs, add_mul]; gcongr; exact hfη.trans (mul_le_mul_of_nonneg_left h2 hC₁0)
  have hquad_le : |2 * y η ^ 2 - (-η) ^ μ| ≤
      ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2) * (-η) ^ (-2 : ℝ) := by
    have hgsq : 2 * g η ^ 2 = (-η) ^ μ := by
      dsimp only [g]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two,
        ← Real.rpow_natCast ((-η) ^ ((μ : ℝ) / 2)) 2, ← Real.rpow_mul hnη_pos.le,
        show ((μ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (μ : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
    have hy_eq : 2 * y η ^ 2 - (-η) ^ μ = 4 * g η * f η + 2 * f η ^ 2 := by
      have h1 : y η = g η + f η := by dsimp [f]; ring
      rw [h1]; linear_combination hgsq
    have hf2_exp : ((-η) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 ≤ (-η) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast ((-η) ^ (-(μ : ℝ) / 2 - 2)) 2, ← Real.rpow_mul hnη_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hη_ge1
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) μ])
    have h_a1 : |4 * g η * f η| = 4 * |g η| * |f η| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have h_a2 : |2 * f η ^ 2| = 2 * |f η| ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]
    have h_tri : |2 * y η ^ 2 - (-η) ^ μ| ≤ 4 * |g η| * |f η| + 2 * |f η| ^ 2 := by
      rw [hy_eq]; exact (abs_add_le _ _).trans_eq (by rw [h_a1, h_a2])
    calc |2 * y η ^ 2 - (-η) ^ μ|
        ≤ 4 * ((1 / Real.sqrt 2) * (-η) ^ ((μ : ℝ) / 2)) * (C₁ * (-η) ^ (-(μ : ℝ) / 2 - 2)) +
            2 * (C₁ * (-η) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 := by
          refine h_tri.trans ?_; rw [hgη_abs]; gcongr
      _ = (4 / Real.sqrt 2) * C₁ * ((-η) ^ ((μ : ℝ) / 2) * (-η) ^ (-(μ : ℝ) / 2 - 2)) +
            2 * C₁ ^ 2 * ((-η) ^ (-(μ : ℝ) / 2 - 2)) ^ 2 := by ring
      _ ≤ ((4 / Real.sqrt 2) * C₁ + 2 * C₁ ^ 2) * (-η) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hnη_pos, show (μ : ℝ) / 2 + (-(μ : ℝ) / 2 - 2) = -2 by ring]
          have := mul_le_mul_of_nonneg_left hf2_exp (by positivity : 0 ≤ 2 * C₁ ^ 2); linarith
  have hd2f_η : |deriv (deriv f) η| ≤ (C_y + C_g) * K₂ * (-x) ^ ((μ : ℝ) / 2 - 2) := by
    have hη_ode : deriv (deriv y) η = y η * (2 * y η ^ 2 - (-η) ^ μ) := by
      rw [hy_ode η, show η ^ μ = -((-η) ^ μ) by rw [hμ.neg_pow η, neg_neg]]; ring
    have hy2_le : |deriv (deriv y) η| ≤ C_y * (-η) ^ ((μ : ℝ) / 2 - 2) := by
      rw [hη_ode, abs_mul]
      exact (mul_le_mul hy_η_le hquad_le (abs_nonneg _) (by positivity)).trans_eq (by
        dsimp [C_y]; rw [mul_mul_mul_comm, ← Real.rpow_add hnη_pos, ← sub_eq_add_neg])
    have hg2_le : |g'' η| ≤ C_g * (-η) ^ ((μ : ℝ) / 2 - 2) := by
      dsimp only [g'', C_g]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnη_pos _)]
    have hrpow := rpow_le_const_mul_rpow_of_half_le (b := -η) hnx (by linarith [hη_in.2])
      (by linarith [hη_in.1]) ((μ : ℝ) / 2 - 2)
    rw [show max 1 (2 ^ (-((μ : ℝ) / 2 - 2))) = K₂ by dsimp [K₂]; congr 2; ring] at hrpow
    rw [(hdf_d2 η hη_in).deriv]; exact (abs_sub _ _).trans (by
      have := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ C_y + C_g); linarith)
  have h1 : deriv f ξ = (f (x + h) - f x) / h := by rw [hξ_eq]; ring_nf
  have h2 : deriv f x = deriv f ξ - (ξ - x) * deriv (deriv f) η := by
    linarith [(div_eq_iff (sub_pos.mpr hξ.1).ne').mp hη_eq.symm]
  have hderiv_f_x : deriv f x = deriv y x + ((μ : ℝ) / (2 * Real.sqrt 2)) *
      (-x) ^ ((μ : ℝ) / 2 - 1) := by rw [(hf_d1 x (by linarith)).deriv]; dsimp only [g']; ring
  have hnum : |f (x + h) - f x| ≤ 2 * C₁ * K₁ * (-x) ^ (-(μ : ℝ) / 2 - 2) := (abs_sub _ _).trans
    (by linarith [hf_end_le (x + h) ⟨hx_lt_xh.le, le_rfl⟩, hf_end_le x ⟨le_rfl, hx_lt_xh.le⟩])
  have hterm_a : |f (x + h) - f x| / h ≤ 2 * C₁ * K₁ * (-x) ^ (-2 : ℝ) :=
    (div_le_div_of_nonneg_right hnum hh_pos.le).trans_eq (by
      dsimp [h]; rw [mul_div_assoc, ← Real.rpow_sub hnx]; congr 2; ring)
  have hterm_b : |(ξ - x) * deriv (deriv f) η| ≤ (C_y + C_g) * K₂ * (-x) ^ (-2 : ℝ) := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hξ.1)]
    exact (mul_le_mul (by linarith [hξ.2]) hd2f_η (abs_nonneg _) hh_pos.le).trans_eq (by
      dsimp [h]; rw [mul_left_comm, ← Real.rpow_add hnx]; congr 2; ring)
  rw [← hderiv_f_x, h2]
  have h1' : |deriv f ξ| = |f (x + h) - f x| / h := by rw [h1, abs_div, abs_of_pos hh_pos]
  exact (abs_sub _ _).trans (by dsimp [C_out]; linarith)

/-- Leading ratios `y(x) / (-x)^{μ/2} → 1 / √2` and `y'(x) / (-x)^{μ/2 - 1} → -μ / (2√2)` as
`x → -∞` for any `IsRealHastingsMcLeodType` solution (`Odd μ`). -/
theorem tendsto_sub_neg_half_pow_isRealHastingsMcLeodType {μ : ℕ} (hμ : Odd μ) {y : ℝ → ℝ}
    (hy : IsRealHastingsMcLeodType μ y) :
    Tendsto (fun x : ℝ ↦ y x / (-x) ^ ((μ : ℝ) / 2)) atBot (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (fun x : ℝ ↦ deriv y x / (-x) ^ ((μ : ℝ) / 2 - 1)) atBot
        (𝓝 (-((μ : ℝ) / (2 * Real.sqrt 2)))) := by
  have h_div : ∀ (g : ℝ → ℝ) (L α δ : ℝ) (hδ : 0 < δ),
      (∃ C ≥ (0 : ℝ), ∀ᶠ x in atBot, |g x - L * (-x) ^ α| ≤ C * (-x) ^ (α - δ)) →
      Tendsto (fun x : ℝ ↦ g x / (-x) ^ α) atBot (𝓝 L) := by
    rintro g L α δ hδ ⟨C, _, hC⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ ↦ C * (-x) ^ (-δ)) atBot (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_neg_atBot_atTop).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_lt_atBot (0 : ℝ), hC] with x hx hCx
    have hnx : 0 < -x := neg_pos.mpr hx
    have hp : 0 < (-x) ^ α := Real.rpow_pos_of_pos hnx α
    rw [Real.norm_eq_abs, show g x / (-x) ^ α - L = (g x - L * (-x) ^ α) / (-x) ^ α by
      field_simp [hp.ne'], abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hCx.trans_eq (by rw [mul_assoc, ← Real.rpow_add hnx]; congr 2; ring)
  refine ⟨h_div y (1 / Real.sqrt 2) ((μ : ℝ) / 2) ((μ : ℝ) + 2) (by positivity) ?_,
    h_div (deriv y) (-((μ : ℝ) / (2 * Real.sqrt 2))) ((μ : ℝ) / 2 - 1) ((μ : ℝ) / 2 + 1)
      (by positivity) ?_⟩
  · obtain ⟨C, hC0, hC⟩ := isBigO_sub_leading_of_isRealHastingsMcLeodType hμ hy
    exact ⟨C, hC0, hC.mono fun x hx ↦ hx.trans_eq (by congr 2; ring)⟩
  · obtain ⟨C, hC0, hC⟩ := isBigO_deriv_sub_leading_of_isRealHastingsMcLeodType hμ hy
    refine ⟨C, hC0, hC.mono fun x hx ↦ ?_⟩
    simpa only [neg_mul, sub_neg_eq_add] using hx.trans_eq (by congr 2; ring)

end Papers.arxiv_2209_01523
