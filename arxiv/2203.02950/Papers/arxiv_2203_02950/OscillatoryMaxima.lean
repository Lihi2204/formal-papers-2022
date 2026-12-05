module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2203_02950.RootSymmetryEngine
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.OrderClosedExtr

/-!
# Oscillatory $n$-Maxima, Interior Collisions, and Global Collision-Time Uniqueness

Provides the 1D oscillatory critical-point, $n$-arch local-maxima, interior-collision, and global
$n$-th collision-time uniqueness engines underlying the physical characterization and global
uniqueness of $n$-ejection-collision ($n$-EC) orbits in the restricted three-body problem and the
Hill problem (`arXiv:2203.02950v1`):

1. **Oscillatory $n$-Maxima and Interior-Collision Engine (`oscillatoryMaxRoot`,
   `oscillatoryMinRoot`, `natCard_isLocalMax_and_pos_of_oscillatory`)**: proves `Nat.card = n`
   interior local maxima on $(0, T^*)$ and characterizes strict positivity on $(0, T^*)$ via the
   $n - 1$ interior local-minimum critical points near $(j + 1)\pi / n$.
2. **Global $n$-th Collision-Time Uniqueness (`eq_nth_min_of_first_collision_natCard_isLocalMax`)**:
   proves without any a priori upper bound on $T_{\mathrm{col}}$ that any positive collision time
   whose trajectory agrees with $R$ on $(0, \min(T_{\mathrm{col}}, 2\pi))$ and has `Nat.card = n`
   interior local maxima on $(0, T_{\mathrm{col}})$ necessarily satisfies
   $T_{\mathrm{col}} \le \pi + 5\pi / (6n) < 2\pi$, $T_{\mathrm{col}} = T^*$, and $R(T^*) = 0$.

## Main declarations

- `Papers.arxiv_2203_02950.oscillatoryMaxRoot`,
  `Papers.arxiv_2203_02950.oscillatoryMinRoot`,
  `Papers.arxiv_2203_02950.natCard_isLocalMax_and_pos_of_oscillatory`,
  `Papers.arxiv_2203_02950.eq_nth_min_of_first_collision_natCard_isLocalMax`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Definition 2.1 (`main.tex:397–405`) and Theorem 1 / Theorem 2 (`main.tex:486–497, 825–834,
  1552–1560`): exact $n$ distance maxima, absence of intermediate collisions along
  $(0, \hat{\mathcal{T}}^*)$, and global uniqueness of the $n$-th collision time.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Shared trigonometric, monotonicity, and cardinality helpers -/

private lemma cos_ge_half_of_abs_le_pi_div_three {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx

private lemma cos_gt_half_of_abs_lt_pi_div_three {x : ℝ} (hx : |x| < Real.pi / 3) :
    1 / 2 < Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx

private lemma sin_gt_half_of_mem_Icc_third_two_thirds {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) : 1 / 2 < Real.sin x := by
  rw [← Real.cos_pi_div_two_sub]
  exact cos_gt_half_of_abs_lt_pi_div_three
    (abs_lt.mpr ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1, Real.pi_pos]⟩)

private lemma sin_ge_half_of_mem_Icc_sixth_five_sixths {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) : 1 / 2 ≤ Real.sin x := by
  rw [← Real.cos_pi_div_two_sub]
  exact cos_ge_half_of_abs_le_pi_div_three (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)

private lemma sin_sub_sin_ge_half {x y : ℝ} (hx : |x| ≤ Real.pi / 3) (hy : |y| ≤ Real.pi / 3)
    (hxy : x ≤ y) : (1 / 2) * (y - x) ≤ Real.sin y - Real.sin x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
      Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
    have hc_abs : |c| ≤ Real.pi / 3 := by
      rw [abs_le] at hx hy ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hcos : 1 / 2 ≤ Real.cos c := cos_ge_half_of_abs_le_pi_div_three hc_abs
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    nlinarith [sub_pos.mpr hlt]

private lemma abs_sin_ge_half_abs {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    (1 / 2) * |x| ≤ |Real.sin x| := by
  have h0 : |(0 : ℝ)| ≤ Real.pi / 3 := by rw [abs_zero]; positivity
  rcases le_total 0 x with hnonneg | hnonpos
  · have h := sin_sub_sin_ge_half h0 hx hnonneg
    rw [Real.sin_zero, sub_zero, sub_zero] at h
    rw [abs_of_nonneg hnonneg]; exact h.trans (le_abs_self _)
  · have h := sin_sub_sin_ge_half hx h0 hnonpos
    rw [Real.sin_zero, zero_sub, zero_sub] at h
    rw [abs_of_nonpos hnonpos, ← abs_neg (Real.sin x)]; exact h.trans (le_abs_self _)

private lemma strictMonoOn_Icc_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) : StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
  · rw [interior_Icc]; exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hpos

private lemma strictAntiOn_Icc_of_deriv_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) : StrictAntiOn f (Set.Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
  · rw [interior_Icc]; exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hneg

private lemma natCard_eq_of_eq_range_fin {n : ℕ} {S : Set ℝ} {f : Fin n → ℝ}
    (hinj : Function.Injective f) (hS : S = Set.range f) : Nat.card S = n := by
  rw [hS]
  exact (Nat.card_congr (Equiv.ofInjective f hinj).symm).trans (Nat.card_fin n)

private lemma not_isLocalMax_of_strictAntiOn_left {R : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hanti : StrictAntiOn R (Set.Icc a b)) : ¬ IsLocalMax R b := by
  intro hmax
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨r, hr, hball⟩ := hmax
  let δ := min (r / 2) ((b - a) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_ba : δ ≤ (b - a) / 2 := min_le_right _ _
  have hgt : R b < R (b - δ) := hanti ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩ (by linarith)
  have hle : R (b - δ) ≤ R b := hball (by
    rw [Real.dist_eq, show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (by linarith))
  linarith

/-! ### Engine 3: 1D Oscillatory `n`-Maxima and Interior-Collision Characterization -/

/-- Canonical `k`-th interior local-maximum critical point (`k ∈ Fin n`) of an oscillatory
squared-distance profile `R` on `(0, T_star)`, near `(2k + 1) * π / (2n)`. -/
@[expose] def oscillatoryMaxRoot (R' : ℝ → ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  implicitRootIcc (fun T ↦ -R' T)
    ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) (Real.pi / (6 * (n : ℝ)))

/-- Unfolding equation for `oscillatoryMaxRoot`. -/
theorem oscillatoryMaxRoot_def (R' : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    oscillatoryMaxRoot R' n k =
      implicitRootIcc (fun T ↦ -R' T)
        ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) (Real.pi / (6 * (n : ℝ))) := rfl

/-- Canonical `j`-th interior local-minimum critical point (`j ∈ Fin (n - 1)`) of an oscillatory
squared-distance profile `R` on `(0, T_star)`, near `(j + 1) * π / n`. -/
@[expose] def oscillatoryMinRoot (R' : ℝ → ℝ) (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  implicitRootIcc R'
    ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) (Real.pi / (6 * (n : ℝ)))

/-- Unfolding equation for `oscillatoryMinRoot`. -/
theorem oscillatoryMinRoot_def (R' : ℝ → ℝ) (n : ℕ) (j : Fin (n - 1)) :
    oscillatoryMinRoot R' n j =
      implicitRootIcc R'
        ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) (Real.pi / (6 * (n : ℝ))) := rfl

/-- Unified critical-point box analysis around `p * π / (2n)` inside any open ambient interval
`Set.Ioo 0 B`, covering both odd `p = 2k + 1` (local maxima) and even `p = 2m` (local minima). -/
private lemma oscillatory_crit_box_root {n p : ℕ} {R' R'' : ℝ → ℝ} {B ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hsub_Ioo : Set.Icc ((p : ℝ) * Real.pi / (2 * (n : ℝ)) - Real.pi / (6 * (n : ℝ)))
      ((p : ℝ) * Real.pi / (2 * (n : ℝ)) + Real.pi / (6 * (n : ℝ))) ⊆ Set.Ioo 0 B)
    (hR'_cont : ContinuousOn R' (Set.Icc 0 B))
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 B, HasDerivAt R' (R'' T) T)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 B,
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 B,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    let c_p := (p : ℝ) * Real.pi / (2 * (n : ℝ))
    let w := Real.pi / (6 * (n : ℝ))
    let g := fun T ↦ ((-1 : ℝ) ^ p) * R' T
    StrictMonoOn g (Set.Icc (c_p - w) (c_p + w)) ∧
      implicitRootIcc g c_p w ∈ Set.Ioo (c_p - w) (c_p + w) ∧
      R' (implicitRootIcc g c_p w) = 0 ∧
      |implicitRootIcc g c_p w - c_p| ≤ ε₁ / (n : ℝ) ∧
      ∀ T ∈ Set.Icc (c_p - w) (c_p + w), R' T = 0 → T = implicitRootIcc g c_p w := by
  intro c_p w g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hsub_Icc : Set.Icc (c_p - w) (c_p + w) ⊆ Set.Icc 0 B :=
    hsub_Ioo.trans Set.Ioo_subset_Icc_self
  let σ : ℝ := (-1 : ℝ) ^ p
  have hσ_sq : σ * ((-1 : ℝ) ^ p) = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hσ_abs : |σ| = 1 := by simp [σ]
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hσ_abs; norm_num at hσ_abs
  have hw_eq : 2 * (n : ℝ) * w = Real.pi / 3 := by dsimp [w]; field_simp [hn_pos.ne']; ring
  have hg_cont : ContinuousOn g (Set.Icc (c_p - w) (c_p + w)) :=
    (hR'_cont.mono hsub_Icc).const_mul σ
  have hg_mono : StrictMonoOn g (Set.Icc (c_p - w) (c_p + w)) := by
    refine strictMonoOn_Icc_of_deriv_pos hg_cont
      (fun T hT ↦ (hR'_deriv T (hsub_Ioo (Set.Ioo_subset_Icc_self hT))).const_mul σ) fun T hT ↦ ?_
    have hT_Ioo := hsub_Ioo (Set.Ioo_subset_Icc_self hT)
    have harg : 2 * (n : ℝ) * T = 2 * (n : ℝ) * (T - c_p) + (p : ℕ) * Real.pi := by
      dsimp [c_p]; field_simp [hn_pos.ne']; ring
    have hd : |2 * (n : ℝ) * (T - c_p)| ≤ Real.pi / 3 := abs_le.mpr
      ⟨by linarith [mul_le_mul_of_nonneg_left hT.1.le (by positivity : 0 ≤ 2 * (n : ℝ))],
       by linarith [mul_le_mul_of_nonneg_left hT.2.le (by positivity : 0 ≤ 2 * (n : ℝ))]⟩
    have hcos : 1 / 2 ≤ σ * Real.cos (2 * (n : ℝ) * T) := by
      rw [harg, Real.cos_add_nat_mul_pi, ← mul_assoc, hσ_sq, one_mul]
      exact cos_ge_half_of_abs_le_pi_div_three hd
    have hrem : |σ * R'' T - 2 * (n : ℝ) ^ 2 * (σ * Real.cos (2 * (n : ℝ) * T))| ≤
        (n : ℝ) ^ 2 * ε₂ := by
      rw [show σ * R'' T - 2 * (n : ℝ) ^ 2 * (σ * Real.cos (2 * (n : ℝ) * T)) =
          σ * (R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)) by ring,
        abs_mul, hσ_abs, one_mul]
      exact hR''_approx T hT_Ioo
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith [(abs_le.mp hrem).1]
  have hsin_shift : ∀ T : ℝ, σ * Real.sin (2 * (n : ℝ) * T) =
      Real.sin (2 * (n : ℝ) * (T - c_p)) := fun T ↦ by
    rw [show 2 * (n : ℝ) * T = 2 * (n : ℝ) * (T - c_p) + (p : ℕ) * Real.pi by
      dsimp [c_p]; field_simp [hn_pos.ne']; ring, Real.sin_add_nat_mul_pi,
      ← mul_assoc, hσ_sq, one_mul]
  have hg_rem : ∀ T ∈ Set.Ioo 0 B,
      |g T - (n : ℝ) * Real.sin (2 * (n : ℝ) * (T - c_p))| ≤ (n : ℝ) * ε₁ := fun T hT ↦ by
    rw [← hsin_shift T, show g T - (n : ℝ) * (σ * Real.sin (2 * (n : ℝ) * T)) =
        σ * (R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)) by dsimp [g]; ring,
      abs_mul, hσ_abs, one_mul]
    exact hR'_approx T hT
  have hsin3 : 1 / 2 < Real.sin (Real.pi / 3) :=
    sin_gt_half_of_mem_Icc_third_two_thirds ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hL_sign : g (c_p - w) < 0 := by
    have hap := (abs_le.mp (hg_rem (c_p - w) (hsub_Ioo ⟨le_rfl, by linarith⟩))).2
    rw [show 2 * (n : ℝ) * (c_p - w - c_p) = -(Real.pi / 3) by linarith, Real.sin_neg] at hap
    nlinarith [mul_le_mul_of_nonneg_left hε₁ hn_pos.le]
  have hR_sign : 0 < g (c_p + w) := by
    have hap := (abs_le.mp (hg_rem (c_p + w) (hsub_Ioo ⟨by linarith, le_rfl⟩))).1
    rw [show 2 * (n : ℝ) * (c_p + w - c_p) = Real.pi / 3 by linarith] at hap
    nlinarith [mul_le_mul_of_nonneg_left hε₁ hn_pos.le]
  obtain ⟨ht_Ioo, hg_zero, huniq⟩ := implicitRootIcc_mem_Ioo_of_strictMonoOn (g := g)
    hw_pos hg_cont hg_mono hL_sign hR_sign
  have ht_zero : R' (implicitRootIcc g c_p w) = 0 := (mul_eq_zero.mp hg_zero).resolve_left hσ_ne
  have ht_est : |implicitRootIcc g c_p w - c_p| ≤ ε₁ / (n : ℝ) := by
    let t₀ := implicitRootIcc g c_p w
    have hd : |2 * (n : ℝ) * (t₀ - c_p)| ≤ Real.pi / 3 := abs_le.mpr
      ⟨by linarith [mul_le_mul_of_nonneg_left ht_Ioo.1.le (by positivity : 0 ≤ 2 * (n : ℝ))],
       by linarith [mul_le_mul_of_nonneg_left ht_Ioo.2.le (by positivity : 0 ≤ 2 * (n : ℝ))]⟩
    have hsin_lb : (n : ℝ) * |t₀ - c_p| ≤ |Real.sin (2 * (n : ℝ) * (t₀ - c_p))| := by
      have habs2n : |2 * (n : ℝ) * (t₀ - c_p)| = 2 * (n : ℝ) * |t₀ - c_p| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      linarith [abs_sin_ge_half_abs hd]
    have hap := hg_rem t₀ (hsub_Ioo (Set.Ioo_subset_Icc_self ht_Ioo))
    have hg0 : g t₀ = 0 := hg_zero
    rw [hg0, zero_sub, abs_neg, abs_mul, abs_of_pos hn_pos] at hap
    rw [le_div_iff₀ hn_pos]; nlinarith
  exact ⟨hg_mono, ht_Ioo, ht_zero, ht_est,
    fun T hT h0 ↦ huniq T hT (mul_eq_zero_of_right σ h0)⟩

private lemma oscillatory_odd_box_spec {n : ℕ} (k : ℕ) {R R' R'' : ℝ → ℝ} {B ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hsub : Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - Real.pi / (6 * (n : ℝ)))
      ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + Real.pi / (6 * (n : ℝ))) ⊆ Set.Ioo 0 B)
    (hR_cont : ContinuousOn R (Set.Icc 0 B))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 B))
    (hR_deriv : ∀ T ∈ Set.Ioo 0 B, HasDerivAt R (R' T) T)
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 B, HasDerivAt R' (R'' T) T)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 B,
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 B,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    let c_k := (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
    let w := Real.pi / (6 * (n : ℝ))
    let t_k := implicitRootIcc (fun T ↦ -R' T) c_k w
    t_k ∈ Set.Ioo (c_k - w) (c_k + w) ∧
      R' t_k = 0 ∧
      IsLocalMax R t_k ∧
      |t_k - c_k| ≤ ε₁ / (n : ℝ) ∧
      ∀ T ∈ Set.Icc (c_k - w) (c_k + w), IsLocalMax R T ↔ T = t_k := by
  intro c_k w t_k
  have hcp_eq : ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = c_k := by
    dsimp [c_k]; push_cast; ring
  have hsub' : Set.Icc (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) - w)
      (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) + w) ⊆ Set.Ioo 0 B := by
    rwa [hcp_eq]
  have hcrit := oscillatory_crit_box_root (p := 2 * k + 1) hn hε₁ hε₂ hsub' hR'_cont hR'_deriv
    hR'_approx hR''_approx
  have hg_eq : (fun T ↦ ((-1 : ℝ) ^ (2 * k + 1)) * R' T) = fun T ↦ -R' T := by
    ext T; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  dsimp only at hcrit
  rw [hg_eq, hcp_eq] at hcrit
  change StrictMonoOn (fun T ↦ -R' T) (Set.Icc (c_k - w) (c_k + w)) ∧
    t_k ∈ Set.Ioo (c_k - w) (c_k + w) ∧ R' t_k = 0 ∧ |t_k - c_k| ≤ ε₁ / (n : ℝ) ∧
    ∀ T ∈ Set.Icc (c_k - w) (c_k + w), R' T = 0 → T = t_k at hcrit
  rcases hcrit with ⟨hneg_mono, ht_Ioo, ht_zero, ht_est, huniq⟩
  have hsub_Icc := hsub.trans Set.Ioo_subset_Icc_self
  have hlmax : IsLocalMax R t_k := by
    have hmL : MonotoneOn R (Set.Icc (c_k - w) t_k) :=
      (strictMonoOn_Icc_of_deriv_pos
        (hR_cont.mono (fun x hx ↦ hsub_Icc ⟨hx.1, hx.2.trans ht_Ioo.2.le⟩))
        (fun x hx ↦ hR_deriv x (hsub ⟨hx.1.le, hx.2.le.trans ht_Ioo.2.le⟩)) fun x hx ↦ by
          have hlt := hneg_mono ⟨hx.1.le, hx.2.le.trans ht_Ioo.2.le⟩
            (Set.Ioo_subset_Icc_self ht_Ioo) hx.2
          dsimp only at hlt; linarith).monotoneOn
    have haR : AntitoneOn R (Set.Icc t_k (c_k + w)) :=
      (strictAntiOn_Icc_of_deriv_neg
        (hR_cont.mono (fun x hx ↦ hsub_Icc ⟨ht_Ioo.1.le.trans hx.1, hx.2⟩))
        (fun x hx ↦ hR_deriv x (hsub ⟨ht_Ioo.1.le.trans hx.1.le, hx.2.le⟩)) fun x hx ↦ by
          have hlt := hneg_mono (Set.Ioo_subset_Icc_self ht_Ioo)
            ⟨ht_Ioo.1.le.trans hx.1.le, hx.2.le⟩ hx.1
          dsimp only at hlt; linarith).antitoneOn
    exact isLocalMax_of_mono_anti ht_Ioo.1 ht_Ioo.2
      (hmL.mono Set.Ioc_subset_Icc_self) (haR.mono Set.Ico_subset_Icc_self)
  exact ⟨ht_Ioo, ht_zero, hlmax, ht_est, fun T hT ↦
    ⟨fun hm ↦ huniq T hT (hm.hasDerivAt_eq_zero (hR_deriv T (hsub hT))),
     fun heq ↦ heq ▸ hlmax⟩⟩

private lemma oscillatory_even_box_spec {n : ℕ} (j : Fin (n - 1)) {R R' R'' : ℝ → ℝ}
    {T_star η ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hR_cont : ContinuousOn R (Set.Icc 0 T_star))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 T_star))
    (hR_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R (R' T) T)
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R' (R'' T) T)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    let c_j := (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    let w := Real.pi / (6 * (n : ℝ))
    Set.Icc (c_j - w) (c_j + w) ⊆ Set.Ioo 0 T_star ∧
      oscillatoryMinRoot R' n j ∈ Set.Ioo (c_j - w) (c_j + w) ∧
      R' (oscillatoryMinRoot R' n j) = 0 ∧
      |oscillatoryMinRoot R' n j - c_j| ≤ ε₁ / (n : ℝ) ∧
      (∀ T ∈ Set.Icc (c_j - w) (c_j + w), ¬ IsLocalMax R T) ∧
      ∀ T ∈ Set.Icc (c_j - w) (c_j + w), R (oscillatoryMinRoot R' n j) ≤ R T := by
  intro c_j w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have hT_lb : (6 * (n : ℝ) - 1 / 2) * w ≤ T_star := by
    have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
    linarith [(abs_le.mp hT_star).1]
  have hj_le : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt : (j : ℕ) + 1 ≤ n - 1 := Nat.succ_le_of_lt j.isLt
    have h1 : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    rwa [Nat.cast_sub hn, Nat.cast_one] at h1
  have hj_ge1 : (1 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hcj_eq : c_j = 6 * (((j : ℕ) + 1 : ℕ) : ℝ) * w := by
    dsimp [c_j, w]; field_simp [hn_pos.ne']
  have hsub : Set.Icc (c_j - w) (c_j + w) ⊆ Set.Ioo 0 T_star := fun T hT ↦
    ⟨by nlinarith [hT.1], by nlinarith [hT.2]⟩
  have hcp_eq : ((2 * ((j : ℕ) + 1) : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) = c_j := by
    dsimp [c_j]; push_cast; field_simp [hn_pos.ne']
  have hsub' : Set.Icc (((2 * ((j : ℕ) + 1) : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) - w)
      (((2 * ((j : ℕ) + 1) : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) + w) ⊆ Set.Ioo 0 T_star := by
    rwa [hcp_eq]
  have hcrit := oscillatory_crit_box_root (p := 2 * ((j : ℕ) + 1)) hn hε₁ hε₂ hsub' hR'_cont
    hR'_deriv hR'_approx hR''_approx
  have hg_eq : (fun T ↦ ((-1 : ℝ) ^ (2 * ((j : ℕ) + 1))) * R' T) = R' := by
    ext T; rw [pow_mul, neg_one_sq, one_pow, one_mul]
  dsimp only at hcrit
  rw [hg_eq, hcp_eq] at hcrit
  change StrictMonoOn R' (Set.Icc (c_j - w) (c_j + w)) ∧
    oscillatoryMinRoot R' n j ∈ Set.Ioo (c_j - w) (c_j + w) ∧
    R' (oscillatoryMinRoot R' n j) = 0 ∧ |oscillatoryMinRoot R' n j - c_j| ≤ ε₁ / (n : ℝ) ∧
    ∀ T ∈ Set.Icc (c_j - w) (c_j + w), R' T = 0 → T = oscillatoryMinRoot R' n j at hcrit
  rcases hcrit with ⟨hR'_mono, ht_Ioo, ht_zero, ht_est, huniq⟩
  have hsub_Icc := hsub.trans Set.Ioo_subset_Icc_self
  have haL : StrictAntiOn R (Set.Icc (c_j - w) (oscillatoryMinRoot R' n j)) :=
    strictAntiOn_Icc_of_deriv_neg
      (hR_cont.mono (fun x hx ↦ hsub_Icc ⟨hx.1, hx.2.trans ht_Ioo.2.le⟩))
      (fun x hx ↦ hR_deriv x (hsub ⟨hx.1.le, hx.2.le.trans ht_Ioo.2.le⟩)) fun x hx ↦ by
        have hlt := hR'_mono ⟨hx.1.le, hx.2.le.trans ht_Ioo.2.le⟩
          (Set.Ioo_subset_Icc_self ht_Ioo) hx.2
        linarith
  have hmR : StrictMonoOn R (Set.Icc (oscillatoryMinRoot R' n j) (c_j + w)) :=
    strictMonoOn_Icc_of_deriv_pos
      (hR_cont.mono (fun x hx ↦ hsub_Icc ⟨ht_Ioo.1.le.trans hx.1, hx.2⟩))
      (fun x hx ↦ hR_deriv x (hsub ⟨ht_Ioo.1.le.trans hx.1.le, hx.2.le⟩)) fun x hx ↦ by
        have hlt := hR'_mono (Set.Ioo_subset_Icc_self ht_Ioo)
          ⟨ht_Ioo.1.le.trans hx.1.le, hx.2.le⟩ hx.1
        linarith
  refine ⟨hsub, ht_Ioo, ht_zero, ht_est, fun T hT hmax ↦ ?_, fun T hT ↦ ?_⟩
  · rcases eq_or_ne T (oscillatoryMinRoot R' n j) with rfl | hne
    · exact not_isLocalMax_of_strictAntiOn_left ht_Ioo.1 haL hmax
    · exact hne (huniq T hT (hmax.hasDerivAt_eq_zero (hR_deriv T (hsub hT))))
  · rcases le_total T (oscillatoryMinRoot R' n j) with hle | hge
    · exact haL.antitoneOn ⟨hT.1, hle⟩ ⟨ht_Ioo.1.le, le_rfl⟩ hle
    · exact hmR.monotoneOn ⟨le_rfl, ht_Ioo.2.le⟩ ⟨hge, hT.2⟩ hge

private lemma oscillatory_arch_pos {n : ℕ} (k : ℕ) {R : ℝ → ℝ} {B ε₀ T : ℝ}
    (hn : 1 ≤ n) (hε₀ : ε₀ ≤ 1 / 8)
    (hR_approx : ∀ x ∈ Set.Ioo 0 B, |R x - Real.sin ((n : ℝ) * x) ^ 2| ≤ ε₀)
    (hT_B : T ∈ Set.Ioo 0 B)
    (hT_arch : T ∈ Set.Icc
      ((6 * (k : ℝ) + 1) * (Real.pi / (6 * (n : ℝ))))
      ((6 * (k : ℝ) + 5) * (Real.pi / (6 * (n : ℝ))))) :
    1 / 8 ≤ R T := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw6 : (n : ℝ) * (Real.pi / (6 * (n : ℝ))) = Real.pi / 6 := by
    field_simp [hn_pos.ne']
  have hmem6 : (n : ℝ) * T - (k : ℝ) * Real.pi ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6) :=
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hT_arch.1 hn_pos.le],
     by nlinarith [mul_le_mul_of_nonneg_left hT_arch.2 hn_pos.le]⟩
  have hsin_ge := sin_ge_half_of_mem_Icc_sixth_five_sixths hmem6
  have hsq : 1 / 4 ≤ Real.sin ((n : ℝ) * T) ^ 2 := by
    have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    rw [show (n : ℝ) * T = ((n : ℝ) * T - (k : ℝ) * Real.pi) + (k : ℕ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi, mul_pow, h1, one_mul]
    nlinarith
  linarith [(abs_le.mp (hR_approx T hT_B)).1]

private lemma oscillatory_arch_isLocalMax_iff {n : ℕ} (k : Fin n) {R R' R'' : ℝ → ℝ}
    {T_star η ε₁ ε₂ T : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hR_cont : ContinuousOn R (Set.Icc 0 T_star))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 T_star))
    (hR_deriv : ∀ x ∈ Set.Ioo 0 T_star, HasDerivAt R (R' x) x)
    (hR'_deriv : ∀ x ∈ Set.Ioo 0 T_star, HasDerivAt R' (R'' x) x)
    (hR'_approx : ∀ x ∈ Set.Ioo 0 T_star,
      |R' x - (n : ℝ) * Real.sin (2 * (n : ℝ) * x)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ x ∈ Set.Ioo 0 T_star,
      |R'' x - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * x)| ≤ (n : ℝ) ^ 2 * ε₂)
    (hT : T ∈ Set.Ioo
      ((6 * (k : ℝ) + 1) * (Real.pi / (6 * (n : ℝ))))
      ((6 * (k : ℝ) + 5) * (Real.pi / (6 * (n : ℝ))))) :
    IsLocalMax R T ↔ T = oscillatoryMaxRoot R' n k := by
  let w : ℝ := Real.pi / (6 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have hT_lb : (6 * (n : ℝ) - 1 / 2) * w ≤ T_star := by linarith [(abs_le.mp hT_star).1]
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hc_left : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w = (6 * (k : ℝ) + 2) * w := by
    dsimp [w]; field_simp [hn_pos.ne']; ring
  have hc_right : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w = (6 * (k : ℝ) + 4) * w := by
    dsimp [w]; field_simp [hn_pos.ne']; ring
  have hsub_box : Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
      ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) ⊆ Set.Ioo 0 T_star := fun x hx ↦
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hmk := oscillatory_odd_box_spec (k : ℕ) hn hε₁ hε₂ hsub_box hR_cont hR'_cont hR_deriv
    hR'_deriv hR'_approx hR''_approx
  dsimp only at hmk
  have hmk_Ioo : oscillatoryMaxRoot R' n k ∈
      Set.Ioo ((6 * (k : ℝ) + 2) * w) ((6 * (k : ℝ) + 4) * w) := by
    have h1 : oscillatoryMaxRoot R' n k ∈
        Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) := hmk.1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hT_Ioo : T ∈ Set.Ioo 0 T_star :=
    ⟨by nlinarith [hT.1], by nlinarith [hT.2]⟩
  have hw_eq3 : 2 * (n : ℝ) * w = Real.pi / 3 := by dsimp [w]; field_simp [hn_pos.ne']; ring
  rcases lt_or_ge T ((6 * (k : ℝ) + 2) * w) with hlt2 | hge2
  · have hm3 : 2 * (n : ℝ) * T - 2 * (k : ℝ) * Real.pi ∈
        Set.Icc (Real.pi / 3) (2 * Real.pi / 3) :=
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hT.1.le (by positivity : 0 ≤ 2 * (n : ℝ))],
       by nlinarith [mul_le_mul_of_nonneg_left hlt2.le (by positivity : 0 ≤ 2 * (n : ℝ))]⟩
    have hsin : 1 / 2 < Real.sin (2 * (n : ℝ) * T) := by
      rw [show 2 * (n : ℝ) * T =
          (2 * (n : ℝ) * T - 2 * (k : ℝ) * Real.pi) + ((2 * (k : ℕ) : ℕ) : ℝ) * Real.pi by
          push_cast; ring,
        Real.sin_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul]
      exact sin_gt_half_of_mem_Icc_third_two_thirds hm3
    have hR'_pos : 0 < R' T := by
      nlinarith [(abs_le.mp (hR'_approx T hT_Ioo)).1, mul_le_mul_of_nonneg_left hε₁ hn_pos.le]
    have hne_tk : T ≠ oscillatoryMaxRoot R' n k := by linarith [hmk_Ioo.1]
    exact ⟨fun hm ↦ absurd (hm.hasDerivAt_eq_zero (hR_deriv T hT_Ioo)) hR'_pos.ne',
      fun heq ↦ absurd heq hne_tk⟩
  · rcases le_or_gt T ((6 * (k : ℝ) + 4) * w) with hle4 | hgt4
    · exact hmk.2.2.2.2 T ⟨by linarith, by linarith⟩
    · have hm3 : 2 * (n : ℝ) * T - (2 * (k : ℝ) + 1) * Real.pi ∈
          Set.Icc (Real.pi / 3) (2 * Real.pi / 3) :=
        ⟨by nlinarith [mul_le_mul_of_nonneg_left hgt4.le (by positivity : 0 ≤ 2 * (n : ℝ))],
         by nlinarith [mul_le_mul_of_nonneg_left hT.2.le (by positivity : 0 ≤ 2 * (n : ℝ))]⟩
      have hsin : Real.sin (2 * (n : ℝ) * T) < -1 / 2 := by
        rw [show 2 * (n : ℝ) * T = (2 * (n : ℝ) * T - (2 * (k : ℝ) + 1) * Real.pi) +
            ((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_add_nat_mul_pi, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
          neg_one_mul]
        linarith [sin_gt_half_of_mem_Icc_third_two_thirds hm3]
      have hR'_neg : R' T < 0 := by
        nlinarith [(abs_le.mp (hR'_approx T hT_Ioo)).2, mul_le_mul_of_nonneg_left hε₁ hn_pos.le]
      have hne_tk : T ≠ oscillatoryMaxRoot R' n k := by linarith [hmk_Ioo.2]
      exact ⟨fun hm ↦ absurd (hm.hasDerivAt_eq_zero (hR_deriv T hT_Ioo)) hR'_neg.ne,
        fun heq ↦ absurd heq hne_tk⟩

private lemma oscillatory_partition_Ioo {n : ℕ} {T_star η T : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hT : T ∈ Set.Ioo 0 T_star) :
    let w := Real.pi / (6 * (n : ℝ))
    T ∈ Set.Ioc 0 w ∨ T ∈ Set.Ico ((6 * (n : ℝ) - 1) * w) T_star ∨
      (∃ j : Fin (n - 1), T ∈ Set.Icc ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - w)
        ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) + w)) ∨
      (∃ k : Fin n, T ∈ Set.Ioo ((6 * (k : ℝ) + 1) * w) ((6 * (k : ℝ) + 5) * w)) := by
  intro w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have hT_ub : T_star ≤ (6 * (n : ℝ) + 1 / 2) * w := by linarith [(abs_le.mp hT_star).2]
  rcases le_or_gt T w with hle_w | hgt_w
  · exact Or.inl ⟨hT.1, hle_w⟩
  rcases le_or_gt ((6 * (n : ℝ) - 1) * w) T with hge_end | hlt_end
  · exact Or.inr (Or.inl ⟨hge_end, hT.2⟩)
  right; right
  have h6w_pos : 0 < 6 * w := by positivity
  let k : ℕ := ⌊T / (6 * w)⌋₊
  have hdiv_nn : 0 ≤ T / (6 * w) := div_nonneg hT.1.le h6w_pos.le
  have hk_lt : k < n := by rw [Nat.floor_lt hdiv_nn, div_lt_iff₀ h6w_pos]; nlinarith
  have hk_lb : 6 * (k : ℝ) * w ≤ T := by
    have h := (le_div_iff₀ h6w_pos).mp (Nat.floor_le hdiv_nn); linarith
  have hk_ub : T < 6 * ((k : ℝ) + 1) * w := by
    have h : T / (6 * w) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ h6w_pos] at h; linarith
  rcases le_or_gt T ((6 * (k : ℝ) + 1) * w) with hle1 | hgt1
  · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0] at hle1
      simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul] at hle1; linarith
    · left; refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · have hs : (k - 1 + 1 : ℕ) = k := Nat.sub_add_cancel hk_pos
        dsimp only; rw [hs, show (k : ℝ) * Real.pi / (n : ℝ) - w = (6 * (k : ℝ) - 1) * w by
          dsimp [w]; field_simp [hn_pos.ne']]; linarith
      · have hs : (k - 1 + 1 : ℕ) = k := Nat.sub_add_cancel hk_pos
        dsimp only; rw [hs, show (k : ℝ) * Real.pi / (n : ℝ) + w = (6 * (k : ℝ) + 1) * w by
          dsimp [w]; field_simp [hn_pos.ne']]; exact hle1
  · rcases le_or_gt ((6 * (k : ℝ) + 5) * w) T with hge5 | hlt5
    · have hk1_lt : k + 1 < n := by
        by_contra hge_n
        have hcast : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show k + 1 = n by omega)
        nlinarith
      left; refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · dsimp only; rw [show (((k + 1 : ℕ) : ℝ)) * Real.pi / (n : ℝ) - w =
            (6 * (k : ℝ) + 5) * w by push_cast; dsimp [w]; field_simp [hn_pos.ne']; ring]
        exact hge5
      · dsimp only; rw [show (((k + 1 : ℕ) : ℝ)) * Real.pi / (n : ℝ) + w =
            (6 * (k : ℝ) + 7) * w by push_cast; dsimp [w]; field_simp [hn_pos.ne']; ring]
        linarith
    · exact Or.inr ⟨⟨k, hk_lt⟩, hgt1, hlt5⟩

private lemma strictMonoOn_R'_near_pi {n : ℕ} {R' R'' : ℝ → ℝ} {a b B ε₂ : ℝ}
    (hn : 1 ≤ n) (hε₂ : ε₂ ≤ 1 / 2)
    (ha : Real.pi - Real.pi / (6 * (n : ℝ)) ≤ a)
    (hb : b ≤ Real.pi + Real.pi / (6 * (n : ℝ)))
    (hsub_cc : Set.Icc a b ⊆ Set.Icc 0 B)
    (hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 B)
    (hR'_cont : ContinuousOn R' (Set.Icc 0 B))
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 B, HasDerivAt R' (R'' T) T)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 B,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    StrictMonoOn R' (Set.Icc a b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_eq3 : 2 * (n : ℝ) * (Real.pi / (6 * (n : ℝ))) = Real.pi / 3 := by
    field_simp [hn_pos.ne']; ring
  refine strictMonoOn_Icc_of_deriv_pos (hR'_cont.mono hsub_cc)
    (fun x hx ↦ hR'_deriv x (hsub_oo hx)) fun x hx ↦ ?_
  have harg : 2 * (n : ℝ) * x =
      2 * (n : ℝ) * (x - Real.pi) + ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  have hd_l : -(Real.pi / 3) ≤ 2 * (n : ℝ) * (x - Real.pi) := by
    have h1 : -(Real.pi / (6 * (n : ℝ))) ≤ x - Real.pi := by linarith [ha, hx.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))
    linarith
  have hd_r : 2 * (n : ℝ) * (x - Real.pi) ≤ Real.pi / 3 := by
    have h1 : x - Real.pi ≤ Real.pi / (6 * (n : ℝ)) := by linarith [hb, hx.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))
    linarith
  have hcos : 1 / 2 ≤ Real.cos (2 * (n : ℝ) * x) := by
    rw [harg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul]
    exact cos_ge_half_of_abs_le_pi_div_three (abs_le.mpr ⟨hd_l, hd_r⟩)
  have hap := (abs_le.mp (hR''_approx x (hsub_oo hx))).1
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  nlinarith

private lemma isLocalMax_Ioo_eq_range_oscillatoryMaxRoot {n : ℕ} {R R' R'' : ℝ → ℝ}
    {T_star η ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hR_cont : ContinuousOn R (Set.Icc 0 T_star))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 T_star))
    (hR'T_star : R' T_star = 0)
    (hR_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R (R' T) T)
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R' (R'' T) T)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    let w := Real.pi / (6 * (n : ℝ))
    StrictMono (oscillatoryMaxRoot R' n) ∧
      (∀ k : Fin n,
        oscillatoryMaxRoot R' n k ∈ Set.Ioo ((6 * (k : ℝ) + 2) * w) ((6 * (k : ℝ) + 4) * w) ∧
        oscillatoryMaxRoot R' n k ∈ Set.Ioo 0 T_star ∧
        IsLocalMax R (oscillatoryMaxRoot R' n k) ∧
        R' (oscillatoryMaxRoot R' n k) = 0 ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| ≤
          ε₁ / (n : ℝ)) ∧
      {T : ℝ | T ∈ Set.Ioo 0 T_star ∧ IsLocalMax R T} = Set.range (oscillatoryMaxRoot R' n) := by
  intro w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
  have h6w_le_pi : 6 * w ≤ Real.pi := by nlinarith
  have hw_eq3 : 2 * (n : ℝ) * w = Real.pi / 3 := by dsimp [w]; field_simp [hn_pos.ne']; ring
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have h_m1 : (6 * (n : ℝ) - 1) * w = Real.pi - w := by linear_combination hw_pi
  have hT_lb : Real.pi - w / 2 ≤ T_star := by linarith [(abs_le.mp hT_star).1]
  have hT_ub : T_star ≤ Real.pi + w / 2 := by linarith [(abs_le.mp hT_star).2]
  have hmax_box : ∀ k : Fin n,
      oscillatoryMaxRoot R' n k ∈ Set.Ioo ((6 * (k : ℝ) + 2) * w) ((6 * (k : ℝ) + 4) * w) ∧
      oscillatoryMaxRoot R' n k ∈ Set.Ioo 0 T_star ∧
      IsLocalMax R (oscillatoryMaxRoot R' n k) ∧
      R' (oscillatoryMaxRoot R' n k) = 0 ∧
      |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| ≤
        ε₁ / (n : ℝ) := fun k ↦ by
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hc_left : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w = (6 * (k : ℝ) + 2) * w := by
      dsimp [w]; field_simp [hn_pos.ne']; ring
    have hc_right : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w = (6 * (k : ℝ) + 4) * w := by
      dsimp [w]; field_simp [hn_pos.ne']; ring
    have h6k4_le : (6 * (k : ℝ) + 4) * w ≤ Real.pi - 2 * w := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : 6 * (k : ℝ) + 4 ≤ 6 * (n : ℝ) - 2)
        hw_pos.le
      linarith
    have h6k2_ge : 2 * w ≤ (6 * (k : ℝ) + 2) * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
    have hsub : Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
        ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) ⊆ Set.Ioo 0 T_star := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmk := oscillatory_odd_box_spec (k : ℕ) hn hε₁ hε₂ hsub hR_cont hR'_cont hR_deriv
      hR'_deriv hR'_approx hR''_approx
    dsimp only at hmk
    have hmk1 : oscillatoryMaxRoot R' n k ∈
        Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) := hmk.1
    exact ⟨⟨by linarith [hmk1.1], by linarith [hmk1.2]⟩,
      hsub (Set.Ioo_subset_Icc_self hmk.1), hmk.2.2.1, hmk.2.1, hmk.2.2.2.1⟩
  have hmax_mono : StrictMono (oscillatoryMaxRoot R' n) := fun k₁ k₂ hlt ↦ by
    have hk_le : ((k₁ : ℕ) : ℝ) + 1 ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hgap : (6 * (k₁ : ℝ) + 4) * w < (6 * (k₂ : ℝ) + 2) * w :=
      mul_lt_mul_of_pos_right (by linarith) hw_pos
    linarith [(hmax_box k₁).1.2, (hmax_box k₂).1.1]
  have hno_left : ∀ T ∈ Set.Ioc 0 w, ¬ IsLocalMax R T := fun T hT hmax ↦ by
    have hw_lt : w < T_star := by linarith
    have hd0 : R' T = 0 := hmax.hasDerivAt_eq_zero (hR_deriv T ⟨hT.1, hT.2.trans_lt hw_lt⟩)
    rcases eq_or_lt_of_le hT.2 with heq_w | hlt_w
    · have hsin3 : 1 / 2 < Real.sin (Real.pi / 3) :=
        sin_gt_half_of_mem_Icc_third_two_thirds ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hap := (abs_le.mp (hR'_approx T ⟨hT.1, heq_w.trans_lt hw_lt⟩)).1
      rw [heq_w] at hd0 hap
      rw [hw_eq3, hd0] at hap
      nlinarith [mul_le_mul_of_nonneg_left hε₁ hn_pos.le]
    · have hR'_m0 : StrictMonoOn R' (Set.Icc (T / 2) T) := strictMonoOn_Icc_of_deriv_pos
        (hR'_cont.mono (fun x hx ↦ ⟨by linarith [hT.1, hx.1], hx.2.trans (hlt_w.trans hw_lt).le⟩))
        (fun x hx ↦ hR'_deriv x ⟨by linarith [hT.1, hx.1], hx.2.trans (hlt_w.trans hw_lt)⟩)
        fun x hx ↦ by
          have hx_nn : 0 ≤ x := by linarith [hT.1, hx.1]
          have hx_lb : 0 ≤ 2 * (n : ℝ) * x := mul_nonneg (by positivity) hx_nn
          have hx_ub : 2 * (n : ℝ) * x ≤ 2 * (n : ℝ) * w :=
            mul_le_mul_of_nonneg_left (hx.2.le.trans hlt_w.le) (by positivity)
          have hd : |2 * (n : ℝ) * x| ≤ Real.pi / 3 :=
            abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
          have hcos := cos_ge_half_of_abs_le_pi_div_three hd
          have hap := (abs_le.mp (hR''_approx x
            ⟨by linarith [hT.1, hx.1], hx.2.trans (hlt_w.trans hw_lt)⟩)).1
          have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
          nlinarith
      have hanti : StrictAntiOn R (Set.Icc (T / 2) T) := strictAntiOn_Icc_of_deriv_neg
        (hR_cont.mono (fun x hx ↦ ⟨by linarith [hT.1, hx.1], hx.2.trans (hlt_w.trans hw_lt).le⟩))
        (fun x hx ↦ hR_deriv x ⟨by linarith [hT.1, hx.1], hx.2.trans (hlt_w.trans hw_lt)⟩)
        fun x hx ↦ by
          have hlt := hR'_m0 ⟨hx.1.le, hx.2.le⟩ ⟨by linarith [hT.1], le_rfl⟩ hx.2
          linarith
      exact not_isLocalMax_of_strictAntiOn_left (by linarith [hT.1]) hanti hmax
  have hno_right : ∀ T ∈ Set.Ico ((6 * (n : ℝ) - 1) * w) T_star, R' T < 0 := fun T hT ↦ by
    have hR'_m1 : StrictMonoOn R' (Set.Icc ((6 * (n : ℝ) - 1) * w) T_star) :=
      strictMonoOn_R'_near_pi hn hε₂ (by dsimp [w] at h_m1; linarith)
        (by dsimp [w] at hT_ub hw_pos; linarith)
        (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
        hR'_cont hR'_deriv hR''_approx
    linarith [hR'_m1 ⟨hT.1, hT.2.le⟩ ⟨hT.1.trans hT.2.le, le_rfl⟩ hT.2]
  refine ⟨hmax_mono, hmax_box, ?_⟩
  ext T; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨hT, hmax⟩ ↦ ?_, ?_⟩
  · rcases oscillatory_partition_Ioo hn hT_star hη hT with hL | hR | ⟨j, hj⟩ | ⟨k, hk⟩
    · exact absurd hmax (hno_left T hL)
    · exact absurd (hmax.hasDerivAt_eq_zero (hR_deriv T hT)) (hno_right T hR).ne
    · have hmj := oscillatory_even_box_spec j hn hT_star hη hε₁ hε₂ hR_cont hR'_cont hR_deriv
        hR'_deriv hR'_approx hR''_approx
      dsimp only at hmj; exact absurd hmax (hmj.2.2.2.2.1 T hj)
    · exact ⟨k, ((oscillatory_arch_isLocalMax_iff k hn hT_star hη hε₁ hε₂ hR_cont hR'_cont
        hR_deriv hR'_deriv hR'_approx hR''_approx hk).mp hmax).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(hmax_box k).2.1, (hmax_box k).2.2.1⟩

/-- Complete oscillatory $n$-maxima and interior-collision theorem on `(0, T_star)`. -/
theorem natCard_isLocalMax_and_pos_of_oscillatory {n : ℕ} {R R' R'' : ℝ → ℝ}
    {T_star η ε₀ ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hε₀ : ε₀ ≤ 1 / 8) (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hR_cont : ContinuousOn R (Set.Icc 0 T_star))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 T_star))
    (hR0 : R 0 = 0) (hRT_star : 0 ≤ R T_star)
    (hR'0 : R' 0 = 0) (hR'T_star : R' T_star = 0)
    (hR_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R (R' T) T)
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 T_star, HasDerivAt R' (R'' T) T)
    (hR_approx : ∀ T ∈ Set.Ioo 0 T_star, |R T - Real.sin ((n : ℝ) * T) ^ 2| ≤ ε₀)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 T_star,
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂) :
    StrictMono (oscillatoryMaxRoot R' n) ∧
      (∀ k : Fin n, oscillatoryMaxRoot R' n k ∈ Set.Ioo 0 T_star ∧
        IsLocalMax R (oscillatoryMaxRoot R' n k) ∧
        R' (oscillatoryMaxRoot R' n k) = 0 ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| ≤
          ε₁ / (n : ℝ) ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      {T : ℝ | T ∈ Set.Ioo 0 T_star ∧ IsLocalMax R T} = Set.range (oscillatoryMaxRoot R' n) ∧
      Nat.card {T : ℝ | T ∈ Set.Ioo 0 T_star ∧ IsLocalMax R T} = n ∧
      StrictMono (oscillatoryMinRoot R' n) ∧
      (∀ j : Fin (n - 1), oscillatoryMinRoot R' n j ∈ Set.Ioo 0 T_star ∧
        R' (oscillatoryMinRoot R' n j) = 0 ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ≤
          ε₁ / (n : ℝ) ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      ((∀ T ∈ Set.Ioo 0 T_star, 0 < R T) ↔
        ∀ j : Fin (n - 1), 0 < R (oscillatoryMinRoot R' n j)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let w : ℝ := Real.pi / (6 * (n : ℝ))
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
  have h6w_le_pi : 6 * w ≤ Real.pi := by nlinarith
  have hw_eq3 : 2 * (n : ℝ) * w = Real.pi / 3 := by dsimp [w]; field_simp [hn_pos.ne']; ring
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have h_m1 : (6 * (n : ℝ) - 1) * w = Real.pi - w := by linear_combination hw_pi
  have hT_lb : Real.pi - w / 2 ≤ T_star := by linarith [(abs_le.mp hT_star).1]
  have hT_ub : T_star ≤ Real.pi + w / 2 := by linarith [(abs_le.mp hT_star).2]
  obtain ⟨hmax_mono, hmax_box, hrange_max⟩ := isLocalMax_Ioo_eq_range_oscillatoryMaxRoot hn
    hT_star hη hε₁ hε₂ hR_cont hR'_cont hR'T_star hR_deriv hR'_deriv hR'_approx hR''_approx
  have hmin_spec := fun j : Fin (n - 1) ↦ oscillatory_even_box_spec j hn hT_star hη hε₁ hε₂
    hR_cont hR'_cont hR_deriv hR'_deriv hR'_approx hR''_approx
  have hmin_mono : StrictMono (oscillatoryMinRoot R' n) := fun j₁ j₂ hlt ↦ by
    have hj_le : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hm1 := hmin_spec j₁; have hm2 := hmin_spec j₂; dsimp only at hm1 hm2
    have hgap : (((j₁ : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) + w <
        (((j₂ : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - w := by
      rw [show (((j₁ : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) + w = (6 * (j₁ : ℝ) + 7) * w by
          push_cast; dsimp [w]; field_simp [hn_pos.ne']; ring,
        show (((j₂ : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) - w = (6 * (j₂ : ℝ) + 5) * w by
          push_cast; dsimp [w]; field_simp [hn_pos.ne']; ring]
      exact mul_lt_mul_of_pos_right (by linarith) hw_pos
    linarith [hm1.2.1.2, hm2.2.1.1]
  have hleft_pos : ∀ T ∈ Set.Ioc 0 w, 0 < R T := by
    have hw_lt : w < T_star := by linarith
    have hR'_m0 : StrictMonoOn R' (Set.Icc 0 w) := strictMonoOn_Icc_of_deriv_pos
      (hR'_cont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans hw_lt.le⟩))
      (fun x hx ↦ hR'_deriv x ⟨hx.1, hx.2.trans_le hw_lt.le⟩) fun x hx ↦ by
        have hd : |2 * (n : ℝ) * x| ≤ Real.pi / 3 := abs_le.mpr
          ⟨by linarith [mul_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)) hx.1.le, Real.pi_pos],
           by linarith [mul_le_mul_of_nonneg_left hx.2.le (by positivity : 0 ≤ 2 * (n : ℝ))]⟩
        have hcos := cos_ge_half_of_abs_le_pi_div_three hd
        have hap := (abs_le.mp (hR''_approx x ⟨hx.1, hx.2.trans_le hw_lt.le⟩)).1
        have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
        nlinarith
    have hR_m0 : StrictMonoOn R (Set.Icc 0 w) := strictMonoOn_Icc_of_deriv_pos
      (hR_cont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans hw_lt.le⟩))
      (fun x hx ↦ hR_deriv x ⟨hx.1, hx.2.trans_le hw_lt.le⟩) fun x hx ↦ by
        linarith [hR'_m0 ⟨le_rfl, hw_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1]
    exact fun T hT ↦ by linarith [hR_m0 ⟨le_rfl, hw_pos.le⟩ ⟨hT.1.le, hT.2⟩ hT.1]
  have hright_pos : ∀ T ∈ Set.Ico ((6 * (n : ℝ) - 1) * w) T_star, 0 < R T := by
    have ha_lt : (6 * (n : ℝ) - 1) * w < T_star := by linarith
    have hR'_m1 : StrictMonoOn R' (Set.Icc ((6 * (n : ℝ) - 1) * w) T_star) :=
      strictMonoOn_R'_near_pi hn hε₂ (by dsimp [w] at h_m1; linarith)
        (by dsimp [w] at hT_ub hw_pos; linarith)
        (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
        hR'_cont hR'_deriv hR''_approx
    have hR_a1 : StrictAntiOn R (Set.Icc ((6 * (n : ℝ) - 1) * w) T_star) :=
      strictAntiOn_Icc_of_deriv_neg
        (hR_cont.mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩))
        (fun x hx ↦ hR_deriv x ⟨by linarith [hx.1], hx.2⟩) fun x hx ↦ by
          linarith [hR'_m1 ⟨hx.1.le, hx.2.le⟩ ⟨ha_lt.le, le_rfl⟩ hx.2]
    exact fun T hT ↦ by linarith [hR_a1 ⟨hT.1, hT.2.le⟩ ⟨ha_lt.le, le_rfl⟩ hT.2]
  refine ⟨hmax_mono, fun k ↦ ?_, hrange_max,
    natCard_eq_of_eq_range_fin hmax_mono.injective hrange_max, hmin_mono, fun j ↦ ?_, ?_⟩
  · obtain ⟨hIoo_box, hIoo, hlmax, hz, hest⟩ := hmax_box k
    have hc_eq : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) = (6 * (k : ℝ) + 3) * w := by
      dsimp [w]; field_simp [hn_pos.ne']; ring
    exact ⟨hIoo, hlmax, hz, hest,
      abs_lt.mpr ⟨by linarith [hIoo_box.1], by linarith [hIoo_box.2]⟩⟩
  · have hmj := hmin_spec j; dsimp only at hmj
    exact ⟨hmj.1 (Set.Ioo_subset_Icc_self hmj.2.1), hmj.2.2.1, hmj.2.2.2.1,
      abs_lt.mpr ⟨by linarith [hmj.2.1.1], by linarith [hmj.2.1.2]⟩⟩
  · refine ⟨fun hpos j ↦ ?_, fun hmin_pos T hT ↦ ?_⟩
    · have hmj := hmin_spec j; dsimp only at hmj
      exact hpos _ (hmj.1 (Set.Ioo_subset_Icc_self hmj.2.1))
    · rcases oscillatory_partition_Ioo hn hT_star hη hT with hL | hR | ⟨j, hj⟩ | ⟨k, hk⟩
      · exact hleft_pos T hL
      · exact hright_pos T hR
      · have hmj := hmin_spec j; dsimp only at hmj
        exact (hmin_pos j).trans_le (hmj.2.2.2.2.2 T hj)
      · have hge := oscillatory_arch_pos (k : ℕ) hn hε₀ hR_approx hT (Set.Ioo_subset_Icc_self hk)
        linarith

/-! ### Global `n`-th Collision-Time Uniqueness on `(0, ∞)` -/

/-- Global $n$-th collision-time uniqueness theorem on `(0, ∞)`: for any oscillatory profile `R`
on `[0, 2π]` with `0 ≤ R T_star` and `R' T_star = 0` near `π`, if an orbit squared-radius profile
`R_orb` agrees with `R` on `(0, min T_col (2π))`, vanishes at `T_col` whenever `T_col ≤ 2π`, and
has `Nat.card = n` interior local maxima on `(0, T_col)`, then necessarily `0 < T_col`,
`T_col ≤ π + 5π / (6n) < 2π`, `T_col = T_star`, and `R T_star = 0`. -/
theorem eq_nth_min_of_first_collision_natCard_isLocalMax {n : ℕ} {R R' R'' R_orb : ℝ → ℝ}
    {T_star T_col η ε₀ ε₁ ε₂ : ℝ}
    (hn : 1 ≤ n) (hT_star : |T_star - Real.pi| ≤ η) (hη : (n : ℝ) * η ≤ Real.pi / 12)
    (hε₀ : ε₀ ≤ 1 / 8) (hε₁ : ε₁ ≤ 1 / 2) (hε₂ : ε₂ ≤ 1 / 2)
    (hR_cont : ContinuousOn R (Set.Icc 0 (2 * Real.pi)))
    (hR'_cont : ContinuousOn R' (Set.Icc 0 (2 * Real.pi)))
    (hRT_star : 0 ≤ R T_star) (hR'T_star : R' T_star = 0)
    (hR_deriv : ∀ T ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt R (R' T) T)
    (hR'_deriv : ∀ T ∈ Set.Ioo 0 (2 * Real.pi), HasDerivAt R' (R'' T) T)
    (hR_approx : ∀ T ∈ Set.Ioo 0 (2 * Real.pi), |R T - Real.sin ((n : ℝ) * T) ^ 2| ≤ ε₀)
    (hR'_approx : ∀ T ∈ Set.Ioo 0 (2 * Real.pi),
      |R' T - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) * ε₁)
    (hR''_approx : ∀ T ∈ Set.Ioo 0 (2 * Real.pi),
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤ (n : ℝ) ^ 2 * ε₂)
    (hT_col_zero : T_col ≤ 2 * Real.pi → R T_col = 0)
    (hR_orb : ∀ T ∈ Set.Ioo 0 (min T_col (2 * Real.pi)), R_orb T = R T)
    (hcard : Nat.card {T : ℝ | T ∈ Set.Ioo 0 T_col ∧ IsLocalMax R_orb T} = n) :
    0 < T_col ∧
      T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) ∧
      T_col < 2 * Real.pi ∧
      T_col = T_star ∧
      R T_star = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let w : ℝ := Real.pi / (6 * (n : ℝ))
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_pi : 6 * (n : ℝ) * w = Real.pi := by dsimp [w]; field_simp [hn_pos.ne']
  have h6w_le_pi : 6 * w ≤ Real.pi := by nlinarith
  have h_m5 : (6 * (n : ℝ) - 5) * w = Real.pi - 5 * w := by linear_combination hw_pi
  have h_m1 : (6 * (n : ℝ) - 1) * w = Real.pi - w := by linear_combination hw_pi
  have h_p1 : (6 * (n : ℝ) + 1) * w = Real.pi + w := by linear_combination hw_pi
  have h_p4 : (6 * (n : ℝ) + 4) * w = Real.pi + 4 * w := by linear_combination hw_pi
  have h_p5 : (6 * (n : ℝ) + 5) * w = Real.pi + 5 * w := by linear_combination hw_pi
  have hη_le : η ≤ w / 2 := by
    dsimp [w]
    rw [show Real.pi / (6 * (n : ℝ)) / 2 = Real.pi / (12 * (n : ℝ)) by ring,
      le_div_iff₀ (by positivity : 0 < 12 * (n : ℝ))]; linarith
  have hT_lb : Real.pi - w / 2 ≤ T_star := by linarith [(abs_le.mp hT_star).1]
  have hT_ub : T_star ≤ Real.pi + w / 2 := by linarith [(abs_le.mp hT_star).2]
  have hlocal_orb : ∀ {T : ℝ}, T ∈ Set.Ioo 0 (min T_col (2 * Real.pi)) →
      (IsLocalMax R_orb T ↔ IsLocalMax R T) := fun {T} hT ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 (min T_col (2 * Real.pi)), isOpen_Ioo.mem_nhds hT,
        fun x hx ↦ hR_orb x hx⟩).isLocalMax_iff
  let S := {T : ℝ | T ∈ Set.Ioo 0 T_col ∧ IsLocalMax R_orb T}
  -- Step 1: Exclude `T_col > (6n + 4)w` via `n + 1` interior local maxima
  have hcol_le4 : T_col ≤ (6 * (n : ℝ) + 4) * w := by
    by_contra hgt4
    push Not at hgt4
    have h4_lt_2pi : (6 * (n : ℝ) + 4) * w < 2 * Real.pi := by linarith
    have h4_lt_min : (6 * (n : ℝ) + 4) * w < min T_col (2 * Real.pi) := lt_min hgt4 h4_lt_2pi
    have hfinS : Finite S := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    have hbox_n1 : ∀ k : Fin (n + 1),
        let t_k := implicitRootIcc (fun T ↦ -R' T)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) w
        t_k ∈ Set.Ioo ((6 * (k : ℝ) + 2) * w) ((6 * (k : ℝ) + 4) * w) ∧ t_k ∈ S := fun k ↦ by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hc_l : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w = (6 * (k : ℝ) + 2) * w := by
        dsimp [w]; field_simp [hn_pos.ne']; ring
      have hc_r : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w = (6 * (k : ℝ) + 4) * w := by
        dsimp [w]; field_simp [hn_pos.ne']; ring
      have h6k2_ge : 2 * w ≤ (6 * (k : ℝ) + 2) * w :=
        mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      have h6k4_le : (6 * (k : ℝ) + 4) * w ≤ (6 * (n : ℝ) + 4) * w :=
        mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      have hsub_min : Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) ⊆
          Set.Ioo 0 (min T_col (2 * Real.pi)) := fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsub_2pi : Set.Icc ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) ⊆ Set.Ioo 0 (2 * Real.pi) :=
        fun x hx ↦ ⟨(hsub_min hx).1, (hsub_min hx).2.trans_le (min_le_right _ _)⟩
      have hmk := oscillatory_odd_box_spec (k : ℕ) hn hε₁ hε₂ hsub_2pi hR_cont hR'_cont
        hR_deriv hR'_deriv hR'_approx hR''_approx
      dsimp only at hmk
      have ht_min := hsub_min (Set.Ioo_subset_Icc_self hmk.1)
      have hmk1 : implicitRootIcc (fun T ↦ -R' T)
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) w ∈
          Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - w)
            ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + w) := hmk.1
      exact ⟨⟨by linarith [hmk1.1], by linarith [hmk1.2]⟩,
        ⟨ht_min.1, ht_min.2.trans_le (min_le_left _ _)⟩, (hlocal_orb ht_min).mpr hmk.2.2.1⟩
    let f : Fin (n + 1) → S := fun k ↦
      ⟨implicitRootIcc (fun T ↦ -R' T) ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) w,
        (hbox_n1 k).2⟩
    have hf_mono : StrictMono (fun k : Fin (n + 1) ↦ (f k : ℝ)) := fun k₁ k₂ hlt ↦ by
      have hk_le : ((k₁ : ℕ) : ℝ) + 1 ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hgap : (6 * (k₁ : ℝ) + 4) * w < (6 * (k₂ : ℝ) + 2) * w :=
        mul_lt_mul_of_pos_right (by linarith) hw_pos
      linarith [(hbox_n1 k₁).1.2, (hbox_n1 k₂).1.1]
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦
      hf_mono.injective (congrArg Subtype.val heq)
    have hle_card := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_fin, hcard] at hle_card
    omega
  have hcol_le5 : T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) := by
    have h5_eq : Real.pi + 5 * Real.pi / (6 * (n : ℝ)) = Real.pi + 5 * w := by
      dsimp [w]; ring
    linarith
  have hcol_lt_2pi : T_col < 2 * Real.pi := by linarith
  have hR_col_zero : R T_col = 0 := hT_col_zero hcol_lt_2pi.le
  -- Step 2: Strict positivity of `R` on `[(6n - 1)w, (6n + 1)w] \ {T_star}`
  have hR'_mono_pi : StrictMonoOn R' (Set.Icc ((6 * (n : ℝ) - 1) * w) ((6 * (n : ℝ) + 1) * w)) :=
    strictMonoOn_R'_near_pi hn hε₂ (by dsimp [w] at h_m1; linarith)
      (by dsimp [w] at h_p1; linarith)
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      hR'_cont hR'_deriv hR''_approx
  have hle_star : T_col ≤ T_star := by
    by_contra hgt_star
    push Not at hgt_star
    rcases le_or_gt T_col ((6 * (n : ℝ) + 1) * w) with hle1 | hgt1
    · have hR_inc : StrictMonoOn R (Set.Icc T_star ((6 * (n : ℝ) + 1) * w)) :=
        strictMonoOn_Icc_of_deriv_pos
          (hR_cont.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
          (fun x hx ↦ hR_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun x hx ↦ by
            have hlt := hR'_mono_pi ⟨by linarith, by linarith⟩
              ⟨by linarith [hx.1], hx.2.le⟩ hx.1
            linarith
      have hgtR := hR_inc ⟨le_rfl, by linarith⟩ ⟨hgt_star.le, hle1⟩ hgt_star
      linarith
    · have hgeR := oscillatory_arch_pos n hn hε₀ hR_approx ⟨by linarith, hcol_lt_2pi⟩
        ⟨by dsimp [w] at hgt1; linarith, by dsimp [w] at hcol_le4 h_p4 h_p5 hw_pos; linarith⟩
      linarith
  -- Step 3: Exclude `T_col < T_star` via `≤ n - 1` interior local maxima
  have hge_star : T_star ≤ T_col := by
    by_contra hlt_star
    push Not at hlt_star
    have hlt_m5 : T_col < (6 * (n : ℝ) - 5) * w := by
      by_contra hge_m5
      push Not at hge_m5
      rcases le_or_gt ((6 * (n : ℝ) - 1) * w) T_col with hge_m1 | hlt_m1
      · have hR_dec : StrictAntiOn R (Set.Icc ((6 * (n : ℝ) - 1) * w) T_star) :=
          strictAntiOn_Icc_of_deriv_neg
            (hR_cont.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
            (fun x hx ↦ hR_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun x hx ↦ by
              have hlt := hR'_mono_pi ⟨hx.1.le, by linarith [hx.2]⟩
                ⟨by linarith, by linarith⟩ hx.2
              linarith
        have hgtR := hR_dec ⟨hge_m1, hlt_star.le⟩ ⟨by linarith, le_rfl⟩ hlt_star
        linarith
      · have hm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        have hgeR := oscillatory_arch_pos (n - 1) hn hε₀ hR_approx ⟨by linarith, hcol_lt_2pi⟩
          ⟨by rw [hm1_cast]; dsimp [w] at hge_m5; linarith,
           by rw [hm1_cast]; dsimp [w] at hlt_m1; linarith⟩
        linarith
    have hsub_star : Set.Icc 0 T_star ⊆ Set.Icc 0 (2 * Real.pi) := fun x hx ↦
      ⟨hx.1, by linarith [hx.2]⟩
    have hsub_star_oo : Set.Ioo 0 T_star ⊆ Set.Ioo 0 (2 * Real.pi) := fun x hx ↦
      ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨hmax_mono, hmax_box, hrange_max⟩ := isLocalMax_Ioo_eq_range_oscillatoryMaxRoot hn
      hT_star hη hε₁ hε₂ (hR_cont.mono hsub_star) (hR'_cont.mono hsub_star) hR'T_star
      (fun x hx ↦ hR_deriv x (hsub_star_oo hx)) (fun x hx ↦ hR'_deriv x (hsub_star_oo hx))
      (fun x hx ↦ hR'_approx x (hsub_star_oo hx)) (fun x hx ↦ hR''_approx x (hsub_star_oo hx))
    have hex_k : ∀ x : S, ∃ k : Fin n, oscillatoryMaxRoot R' n k = x.1 ∧ (k : ℕ) < n - 1 := by
      intro x
      have hx_min : x.1 ∈ Set.Ioo 0 (min T_col (2 * Real.pi)) := by
        rw [min_eq_left hcol_lt_2pi.le]; exact x.2.1
      have hx_range : x.1 ∈ Set.range (oscillatoryMaxRoot R' n) := by
        rw [← hrange_max]
        exact ⟨⟨x.2.1.1, x.2.1.2.trans hlt_star⟩, (hlocal_orb hx_min).mp x.2.2⟩
      obtain ⟨k, hk⟩ := hx_range
      refine ⟨k, hk, ?_⟩
      have hk_lt := k.isLt
      by_contra hge_nm1
      have hk_eq : (k : ℕ) = n - 1 := by omega
      have hk_cast : (k : ℝ) = (n : ℝ) - 1 := by
        rw [hk_eq, Nat.cast_sub hn, Nat.cast_one]
      have hbox_k : oscillatoryMaxRoot R' n k > (6 * (k : ℝ) + 2) * w := (hmax_box k).1.1
      rw [hk, hk_cast] at hbox_k
      linarith [x.2.1.2]
    let g : S → Fin (n - 1) := fun x ↦ ⟨((hex_k x).choose : ℕ), (hex_k x).choose_spec.2⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ heq ↦ by
      have hk1 := (hex_k x₁).choose_spec.1
      have hk2 := (hex_k x₂).choose_spec.1
      have hval : ((hex_k x₁).choose : ℕ) = ((hex_k x₂).choose : ℕ) :=
        congrArg (fun z : Fin (n - 1) ↦ (z : ℕ)) heq
      have hkeq : (hex_k x₁).choose = (hex_k x₂).choose := Fin.ext hval
      exact Subtype.ext (hk1.symm.trans ((congrArg (oscillatoryMaxRoot R' n) hkeq).trans hk2))
    have hle_card := Nat.card_le_card_of_injective g hg_inj
    rw [hcard, Nat.card_fin] at hle_card
    omega
  have heq_star : T_col = T_star := le_antisymm hle_star hge_star
  exact ⟨by linarith, hcol_le5, hcol_lt_2pi, heq_star, heq_star ▸ hR_col_zero⟩

end

end Papers.arxiv_2203_02950
