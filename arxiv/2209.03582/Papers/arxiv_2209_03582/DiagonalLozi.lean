module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2209_03582.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Lozi Map ($a = b$), Boundary Case $a = -1/2$, and Boundary Periodic Orbits

Formalization of the diagonal Lozi map $F_a(x, y) = (y, 1 - a|y| + a x)$ (Section 4 intro),
the boundary case $a = -1/2$ (Subsection 4.2), and the exact periodic orbits of $(0, 0)$ at
$a = \pm 1$ (Subsection 5.2) from Antonio Linero Bas and Daniel Nieves Roldán,
*On the relationship between Lozi maps and max-type difference equations* (`arXiv:2209.03582v1`).

## Main results

- Equilibrium classification (`loziDiagMap_isFixedPt_iff_le_half`,
  `loziDiagMap_isFixedPt_iff_gt_half`) and global asymptotic stability for $|a| < 1/2$
  (`loziDiagMap_globallyAsymptoticallyStable_of_abs_lt_half`,
  `loziDiagMap_tendsto_one_of_abs_lt_half`).
- 2-periodic orbit classification (`loziDiagMap_minimalPeriod_two_iff`), local asymptotic
  stability for $a \in (1/2, 1)$ (`loziDiagMap_twoPeriodic_locallyAsymptoticallyStable`,
  `loziDiagMap_twoPeriodic_swap_locallyAsymptoticallyStable`), and Fréchet derivatives.
- Boundary case $a = -1/2$: invariance and trigonometric closed form on $C_{0,0}$ (`solNegHalf`,
  `loziNegHalfMap_iterate_on_gridSquare_zero`), square inclusions (`loziNegHalfMap_image_C0m1`,
  `loziNegHalfMap_iter3_Cm10`), 3-step Lyapunov contraction (`lyapNegHalf`, `lyapNegHalf_iter3_le`),
  global asymptotic stability, and global entry into $C_{0,0}$.
- Exact minimal periods $6$ and $12$ of $(0, 0)$ at $a = \pm 1$.

Corresponds to lines 376–417, 704–725, and 767–802 of
`Linero_Nieves_Lozi_max_eq.tex` (`arXiv:2209.03582v1`), proved
under standard Lean axioms.
-/

namespace Papers.arxiv_2209_03582

open Dynamics Filter Function Set Topology

public section

/-! ### Private utility lemmas -/

private lemma norm_prod_eq_max (p : ℝ × ℝ) : ‖p‖ = max |p.1| |p.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma minimalPeriod_eq_of_isPeriodicPt {X : Type*} {f : X → X} {p : X} {n : ℕ}
    (hn : 0 < n) (hper : f^[n] p = p)
    (hmin : ∀ d : ℕ, 0 < d → d < n → d ∣ n → f^[d] p ≠ p) : minimalPeriod f p = n := by
  have hper' : IsPeriodicPt f n p := hper
  have hdvd : minimalPeriod f p ∣ n := hper'.minimalPeriod_dvd
  by_contra hne
  exact hmin _ (hper'.minimalPeriod_pos hn) (lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne) hdvd
    iterate_minimalPeriod

private lemma minimalPeriod_eq_two_iff {X : Type*} {f : X → X} {p : X} :
    minimalPeriod f p = 2 ↔ f (f p) = p ∧ f p ≠ p := by
  constructor
  · intro h
    refine ⟨by simpa [iterate_succ_apply'] using (h ▸ iterate_minimalPeriod : f^[2] p = p),
      fun hfix ↦ ?_⟩
    have := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · rintro ⟨h2, h1⟩
    refine minimalPeriod_eq_of_isPeriodicPt (by decide)
      (by simpa [iterate_succ_apply'] using h2) fun d hd1 hd2 _ ↦ ?_
    have hd : d = 1 := by omega
    subst hd; simpa using h1

private lemma tendsto_div_const_atTop_nat {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨k * b, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hn)⟩

private lemma loziDiagMap_iterate_snd_eq_fst (a : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    ((loziDiagMap a)^[n] p).2 = ((loziDiagMap a)^[n + 1] p).1 := by
  rw [iterate_succ_apply']; rcases (loziDiagMap a)^[n] p with ⟨x, y⟩; simp only [loziDiagMap_apply]

private lemma loziDiagMap_iterate_fst_add_two (a : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    ((loziDiagMap a)^[n + 2] p).1 =
      1 - a * |((loziDiagMap a)^[n + 1] p).1| + a * ((loziDiagMap a)^[n] p).1 := by
  rcases h : (loziDiagMap a)^[n] p with ⟨x, y⟩
  have h1 : (loziDiagMap a)^[n + 1] p = (y, 1 - a * |y| + a * x) := by
    rw [iterate_succ_apply', h, loziDiagMap_apply]
  have h2 : (loziDiagMap a)^[n + 2] p = loziDiagMap a (y, 1 - a * |y| + a * x) := by
    rw [show n + 2 = (n + 1) + 1 by rfl, iterate_succ_apply', h1]
  rw [h2, h1, loziDiagMap_apply]

private lemma hasFDerivAt_lozi_affine (c α β : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2, c + α * q.1 + β * q.2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h := (L.hasFDerivAt (x := p)).add (hasFDerivAt_const ((0 : ℝ), c) p)
  rw [add_zero] at h
  convert h using 1; funext ⟨x, y⟩; apply Prod.ext
  · simp [L]
  · simp [L]; ring

/-! ### Equilibrium points of the diagonal Lozi map -/

/-- For $a \le 1/2$, the diagonal Lozi map $F_a(x, y) = (y, 1 - a|y| + a x)$ has the unique fixed
point $(1, 1)$. -/
theorem loziDiagMap_isFixedPt_iff_le_half {a : ℝ} (ha : a ≤ 1 / 2) {p : ℝ × ℝ} :
    IsFixedPt (loziDiagMap a) p ↔ p = (1, 1) := by
  rcases p with ⟨x, y⟩
  simp only [IsFixedPt, loziDiagMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hyx, h2⟩; subst hyx
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h2; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hy] at h2
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * a by linarith) hy.le]
  · rintro ⟨rfl, rfl⟩; norm_num

/-- For $a > 1/2$, the fixed points of the diagonal Lozi map $F_a(x, y) = (y, 1 - a|y| + a x)$ are
precisely $(1, 1)$ and $((1 - 2a)^{-1}, (1 - 2a)^{-1})$. -/
theorem loziDiagMap_isFixedPt_iff_gt_half {a : ℝ} (ha : 1 / 2 < a) {p : ℝ × ℝ} :
    IsFixedPt (loziDiagMap a) p ↔ p = (1, 1) ∨ p = (1 / (1 - 2 * a), 1 / (1 - 2 * a)) := by
  rcases p with ⟨x, y⟩
  have hden : 1 - 2 * a < 0 := by linarith
  simp only [IsFixedPt, loziDiagMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hyx, h2⟩; subst hyx
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h2; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hy] at h2
      have hy' : y = 1 / (1 - 2 * a) := (eq_div_iff hden.ne).mpr (by linarith)
      exact Or.inr ⟨hy', hy'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · rw [abs_of_neg (div_neg_of_pos_of_neg one_pos hden)]; exact ⟨rfl, by grind⟩

/-! ### Global asymptotic stability for $|a| < 1/2$ -/

private lemma loziDiagMap_err_bound {a : ℝ} (ha : |a| < 1 / 2) (p : ℝ × ℝ) (n : ℕ) :
    |((loziDiagMap a)^[n] p).1 - 1| ≤ ‖p - (1, 1)‖ * (2 * |a|) ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [norm_prod_eq_max]
    | 1 =>
      have h1 : (loziDiagMap a p).1 = p.2 := by rcases p with ⟨x, y⟩; simp only [loziDiagMap_apply]
      simp [h1, norm_prod_eq_max]
    | k + 2 =>
      rw [loziDiagMap_iterate_fst_add_two]
      rw [show 1 - a * |((loziDiagMap a)^[k + 1] p).1| + a * ((loziDiagMap a)^[k] p).1 - 1 =
        a * ((((loziDiagMap a)^[k] p).1 - 1) + (1 - |((loziDiagMap a)^[k + 1] p).1|)) by ring,
        abs_mul]
      have habs :
          |1 - (|((loziDiagMap a)^[k + 1] p).1|)| ≤ |((loziDiagMap a)^[k + 1] p).1 - 1| := by
        have h := abs_abs_sub_abs_le_abs_sub ((loziDiagMap a)^[k + 1] p).1 (1 : ℝ)
        rw [abs_one, abs_sub_comm] at h; exact h
      have htri := (abs_add_le (((loziDiagMap a)^[k] p).1 - 1)
        (1 - |((loziDiagMap a)^[k + 1] p).1|)).trans (add_le_add le_rfl habs)
      have hpow : (2 * |a|) ^ ((k + 1) / 2) ≤ (2 * |a|) ^ (k / 2) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.div_le_div_right (by omega))
      have ih1 := (ih (k + 1) (by omega)).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
      have hstep :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add (ih k (by omega)) ih1)) (abs_nonneg a)
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]; linarith

private lemma loziDiagMap_norm_iterate_le {a : ℝ} (ha : |a| < 1 / 2) (p : ℝ × ℝ) (n : ℕ) :
    ‖(loziDiagMap a)^[n] p - (1, 1)‖ ≤ ‖p - (1, 1)‖ * (2 * |a|) ^ (n / 2) := by
  rw [norm_prod_eq_max, Prod.fst_sub, Prod.snd_sub, loziDiagMap_iterate_snd_eq_fst]
  have hpow : (2 * |a|) ^ ((n + 1) / 2) ≤ (2 * |a|) ^ (n / 2) :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.div_le_div_right (by omega))
  exact max_le (loziDiagMap_err_bound ha p n)
    ((loziDiagMap_err_bound ha p (n + 1)).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)))

/-- For $|a| < 1/2$, the fixed point $(1, 1)$ of the diagonal Lozi map $F_a$ is globally
asymptotically stable on $\mathbb{R}^2$. -/
theorem loziDiagMap_globallyAsymptoticallyStable_of_abs_lt_half {a : ℝ} (ha : |a| < 1 / 2) :
    IsDiscreteGloballyAsymptoticallyStableIn (loziDiagMap a) Set.univ (1, 1) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun p _ hp n ↦ ?_⟩, fun p _ ↦ ?_⟩
  · have hpow : (2 * |a|) ^ (n / 2) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    calc ‖(loziDiagMap a)^[n] p - (1, 1)‖
        ≤ ‖p - (1, 1)‖ * (2 * |a|) ^ (n / 2) := loziDiagMap_norm_iterate_le ha p n
      _ ≤ ‖p - (1, 1)‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ < ε := by linarith
  · have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by linarith : 2 * |a| < 1)).comp (tendsto_div_const_atTop_nat (by decide : 0 < 2))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (loziDiagMap_norm_iterate_le ha p)
      (by simpa using hpow0.const_mul ‖p - (1, 1)‖)

/-- For $|a| < 1/2$, every orbit of the diagonal Lozi map $F_a$ converges to $(1, 1)$. -/
theorem loziDiagMap_tendsto_one_of_abs_lt_half {a : ℝ} (ha : |a| < 1 / 2) (p : ℝ × ℝ) :
    Tendsto (fun n ↦ (loziDiagMap a)^[n] p) atTop (𝓝 (1, 1)) :=
  (loziDiagMap_globallyAsymptoticallyStable_of_abs_lt_half ha).tendsto (mem_univ p)

/-! ### 2-periodic orbits for $|a| > 1/2$ and local asymptotic stability for $a \in (1/2, 1)$ -/

private lemma twoPeriodic_denom_pos (a : ℝ) : 0 < 2 * a ^ 2 - 2 * a + 1 := by
  nlinarith [sq_nonneg (a - 1 / 2)]

/-- For $|a| > 1/2$, the diagonal Lozi map $F_a$ has a minimal 2-periodic orbit if and only if
$a > 1/2$, in which case the unique 2-periodic orbit consists of
$\bigl((2a^2 - 2a + 1)^{-1}, (1 - 2a)(2a^2 - 2a + 1)^{-1}\bigr)$ and its coordinate swap. -/
theorem loziDiagMap_minimalPeriod_two_iff {a : ℝ} (ha : 1 / 2 < |a|) {p : ℝ × ℝ} :
    minimalPeriod (loziDiagMap a) p = 2 ↔
      1 / 2 < a ∧
        (p = (1 / (2 * a ^ 2 - 2 * a + 1), (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1)) ∨
         p = ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1), 1 / (2 * a ^ 2 - 2 * a + 1))) := by
  rcases p with ⟨x, y⟩
  have hd : 0 < 2 * a ^ 2 - 2 * a + 1 := twoPeriodic_denom_pos a
  rw [minimalPeriod_eq_two_iff]
  simp only [loziDiagMap_apply, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩; rw [h1] at h2
    have hxy : x ≠ y := fun heq ↦ hne ⟨heq.symm, by rw [h1, heq]⟩
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hx] at h2; rw [abs_of_nonneg hy] at h1
      rcases mul_eq_zero.mp (show (2 * a - 1) * (x - y) = 0 by linarith) with _ | _
      · rw [show a = 1 / 2 by linarith] at ha; norm_num at ha
      · exact (hxy (by linarith)).elim
    · rw [abs_of_nonneg hx] at h2; rw [abs_of_neg hy] at h1
      exact ⟨by nlinarith, Or.inl ⟨(eq_div_iff hd.ne').mpr (by nlinarith),
        (eq_div_iff hd.ne').mpr (by nlinarith)⟩⟩
    · rw [abs_of_neg hx] at h2; rw [abs_of_nonneg hy] at h1
      exact ⟨by nlinarith, Or.inr ⟨(eq_div_iff hd.ne').mpr (by nlinarith),
        (eq_div_iff hd.ne').mpr (by nlinarith)⟩⟩
    · rw [abs_of_neg hx] at h2; rw [abs_of_neg hy] at h1; exact (hxy (by linarith)).elim
  · rintro ⟨hgt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hpos : 0 < 1 / (2 * a ^ 2 - 2 * a + 1) := div_pos one_pos hd
      have hneg : (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hd
      have h1 : 1 - a * |(1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1)| +
          a * (1 / (2 * a ^ 2 - 2 * a + 1)) = 1 / (2 * a ^ 2 - 2 * a + 1) := by
        rw [abs_of_neg hneg]; grind
      exact ⟨⟨h1, by rw [h1, abs_of_pos hpos]; grind⟩, fun ⟨heq, _⟩ ↦ by linarith⟩
    · have hneg : (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hd
      have hpos : 0 < 1 / (2 * a ^ 2 - 2 * a + 1) := div_pos one_pos hd
      have h1 : 1 - a * |1 / (2 * a ^ 2 - 2 * a + 1)| +
          a * ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1)) = (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1) := by
        rw [abs_of_pos hpos]; grind
      exact ⟨⟨h1, by rw [h1, abs_of_neg hneg]; grind⟩, fun ⟨heq, _⟩ ↦ by linarith⟩

private noncomputable def twoPerPt (a : ℝ) : ℝ × ℝ :=
  (1 / (2 * a ^ 2 - 2 * a + 1), (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1))

private def twoPerQuad (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * p.1 ^ 2 + a * p.1 * p.2 + p.2 ^ 2

private lemma twoPerQuad_bounds {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 1) (p : ℝ × ℝ) :
    3 / 8 * ‖p‖ ^ 2 ≤ twoPerQuad a p ∧ twoPerQuad a p ≤ 3 * ‖p‖ ^ 2 := by
  rcases p with ⟨u, v⟩; rw [norm_prod_eq_max, twoPerQuad]; constructor
  · have hu : 3 / 8 * u ^ 2 ≤ a * u ^ 2 + a * u * v + v ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ a - a ^ 2 / 4 - 3 / 8 by nlinarith) (sq_nonneg u),
        sq_nonneg (v + a / 2 * u)]
    have hv : 3 / 8 * v ^ 2 ≤ a * u ^ 2 + a * u * v + v ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (u + v / 2)),
        mul_nonneg (show 0 ≤ 1 - a / 4 - 3 / 8 by linarith) (sq_nonneg v)]
    rcases max_cases |u| |v| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sq_abs]
    · exact hu
    · exact hv
  · have hu := sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg u) (le_max_left |u| |v|) 2
    have hv := sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg v) (le_max_right |u| |v|) 2
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (u - v)),
      mul_le_mul_of_nonneg_right (show a / 2 ≤ 1 / 2 by linarith)
        (show 0 ≤ u ^ 2 + v ^ 2 by positivity),
      mul_le_of_le_one_left (sq_nonneg u) ha2.le]

private lemma loziDiagMap_iter2_quad_step {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 1) {p : ℝ × ℝ}
    (hp : ‖p - twoPerPt a‖ <
      min ((2 * a - 1) / (2 * a ^ 2 - 2 * a + 1)) (1 / (2 * (2 * a ^ 2 - 2 * a + 1)))) :
    twoPerQuad a ((loziDiagMap a)^[2] p - twoPerPt a) = a ^ 2 * twoPerQuad a (p - twoPerPt a) := by
  have hd : 0 < 2 * a ^ 2 - 2 * a + 1 := twoPeriodic_denom_pos a
  rcases p with ⟨x, y⟩; rw [norm_prod_eq_max, Prod.fst_sub, Prod.snd_sub] at hp
  have hu_lo := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) (hp.trans_le (min_le_right _ _)))).1
  have hv_hi := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_left _ _)))).2
  have hv_lo := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_right _ _)))).1
  have hy_neg : y < 0 := by
    have : (twoPerPt a).2 + (2 * a - 1) / (2 * a ^ 2 - 2 * a + 1) = 0 := by
      simp only [twoPerPt]; grind
    linarith
  have hstep1 : 1 - a * |y| + a * x =
      (twoPerPt a).1 + a * (x - (twoPerPt a).1) + a * (y - (twoPerPt a).2) := by
    rw [abs_of_neg hy_neg]; simp only [twoPerPt]; grind
  have hy1_pos : 0 < 1 - a * |y| + a * x := by
    rw [hstep1]
    have hhalf : (twoPerPt a).1 = 2 * (1 / (2 * (2 * a ^ 2 - 2 * a + 1))) := by
      simp only [twoPerPt]; grind
    nlinarith [show 0 < 1 / (2 * (2 * a ^ 2 - 2 * a + 1)) by positivity]
  have haff : (loziDiagMap a)^[2] (x, y) - twoPerPt a =
      (a * (x - (twoPerPt a).1) + a * (y - (twoPerPt a).2),
        -(a ^ 2) * (x - (twoPerPt a).1) + (a - a ^ 2) * (y - (twoPerPt a).2)) := by
    apply Prod.ext
    · simp only [iterate_succ_apply', iterate_zero_apply, loziDiagMap_apply, Prod.fst_sub, hstep1]
      ring
    · simp only [iterate_succ_apply', iterate_zero_apply, loziDiagMap_apply, Prod.snd_sub]
      rw [abs_of_pos hy1_pos, hstep1]; simp only [twoPerPt]; grind
  rw [haff, twoPerQuad, twoPerQuad]; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- For $a \in (1/2, 1)$, the 2-periodic point
$\bigl((2a^2 - 2a + 1)^{-1}, (1 - 2a)(2a^2 - 2a + 1)^{-1}\bigr)$ is locally asymptotically stable
for the second iterate $F_a^2$ of the diagonal Lozi map. -/
theorem loziDiagMap_twoPeriodic_locallyAsymptoticallyStable {a : ℝ}
    (ha1 : 1 / 2 < a) (ha2 : a < 1) :
    IsDiscreteLocallyAsymptoticallyStable ((loziDiagMap a)^[2])
      (1 / (2 * a ^ 2 - 2 * a + 1), (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1)) := by
  change IsDiscreteLocallyAsymptoticallyStable ((loziDiagMap a)^[2]) (twoPerPt a)
  set r₀ : ℝ := min ((2 * a - 1) / (2 * a ^ 2 - 2 * a + 1)) (1 / (2 * (2 * a ^ 2 - 2 * a + 1)))
  have hr₀ : 0 < r₀ := lt_min (div_pos (by linarith) (twoPeriodic_denom_pos a))
    (div_pos one_pos (mul_pos two_pos (twoPeriodic_denom_pos a)))
  have hQ0 : ∀ q : ℝ × ℝ, 0 ≤ twoPerQuad a q := fun q ↦
    (mul_nonneg (by norm_num) (sq_nonneg _)).trans (twoPerQuad_bounds ha1 ha2 q).1
  have hball : ∀ {r : ℝ}, 0 < r → ∀ {p : ℝ × ℝ}, ‖p - twoPerPt a‖ < r / 4 →
      twoPerQuad a (p - twoPerPt a) < 3 / 8 * r ^ 2 := fun {r} hr {p} hp ↦ by
    nlinarith [(twoPerQuad_bounds ha1 ha2 (p - twoPerPt a)).2,
      pow_lt_pow_left₀ hp (norm_nonneg _) (by decide : 2 ≠ 0), sq_pos_of_pos hr]
  have hQ_iter : ∀ p : ℝ × ℝ, twoPerQuad a (p - twoPerPt a) < 3 / 8 * r₀ ^ 2 → ∀ n : ℕ,
      twoPerQuad a (((loziDiagMap a)^[2])^[n] p - twoPerPt a) =
        (a ^ 2) ^ n * twoPerQuad a (p - twoPerPt a) := by
    intro p hQp n; induction n with
    | zero => simp
    | succ k ih =>
      set q := ((loziDiagMap a)^[2])^[k] p
      have hQq : twoPerQuad a (q - twoPerPt a) < 3 / 8 * r₀ ^ 2 :=
        ih ▸ (mul_le_of_le_one_left (hQ0 _) (pow_le_one₀ (sq_nonneg a) (by nlinarith))).trans_lt hQp
      have hq : ‖q - twoPerPt a‖ < r₀ := by
        nlinarith [(twoPerQuad_bounds ha1 ha2 (q - twoPerPt a)).1, norm_nonneg (q - twoPerPt a)]
      rw [iterate_succ_apply', loziDiagMap_iter2_quad_step ha1 ha2 hq, ih, ← mul_assoc, ← pow_succ']
  rw [isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ⟨min r₀ ε / 4, by positivity, fun p hp n ↦ ?_⟩,
    ⟨r₀ / 4, by positivity, fun p hp ↦ ?_⟩⟩
  · have hQp_min := hball (lt_min hr₀ hε) hp
    have hQp_r0 : twoPerQuad a (p - twoPerPt a) < 3 / 8 * r₀ ^ 2 := by
      linarith [pow_le_pow_left₀ (le_min hr₀.le hε.le) (min_le_left r₀ ε) 2]
    have hQn_le : twoPerQuad a (((loziDiagMap a)^[2])^[n] p - twoPerPt a) ≤
        twoPerQuad a (p - twoPerPt a) := (hQ_iter p hQp_r0 n) ▸
      mul_le_of_le_one_left (hQ0 _) (pow_le_one₀ (sq_nonneg a) (by nlinarith))
    nlinarith [(twoPerQuad_bounds ha1 ha2 (((loziDiagMap a)^[2])^[n] p - twoPerPt a)).1,
      pow_le_pow_left₀ (le_min hr₀.le hε.le) (min_le_right r₀ ε) 2,
      norm_nonneg (((loziDiagMap a)^[2])^[n] p - twoPerPt a)]
  · have hsq_tendsto :
        Tendsto (fun n : ℕ ↦ ‖((loziDiagMap a)^[2])^[n] p - twoPerPt a‖ ^ 2) atTop (𝓝 0) := by
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) (by nlinarith : a ^ 2 < 1)
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa using (hpow0.mul_const (twoPerQuad a (p - twoPerPt a))).const_mul (8 / 3 : ℝ))
      have hlo := (twoPerQuad_bounds ha1 ha2 (((loziDiagMap a)^[2])^[n] p - twoPerPt a)).1
      rw [hQ_iter p (hball hr₀ hp) n] at hlo; linarith
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto

private noncomputable def loziDiagHomeomorph {a : ℝ} (ha : a ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := loziDiagMap a
  invFun p := ((p.2 - 1 + a * |p.1|) / a, p.1)
  left_inv p := by rcases p with ⟨x, y⟩; apply Prod.ext <;> simp only [loziDiagMap_apply]; grind
  right_inv p := by
    rcases p with ⟨x, y⟩; apply Prod.ext
    · simp only [loziDiagMap_apply]
    · simp only [loziDiagMap_apply]; grind
  continuous_toFun := by
    rw [loziDiagMap_def]
    exact continuous_snd.prodMk
      ((continuous_const.sub (continuous_const.mul continuous_snd.abs)).add
        (continuous_const.mul continuous_fst))
  continuous_invFun := (((continuous_snd.sub continuous_const).add
    (continuous_const.mul continuous_fst.abs)).div_const a).prodMk continuous_fst

/-- For $a \in (1/2, 1)$, the swapped 2-periodic point
$\bigl((1 - 2a)(2a^2 - 2a + 1)^{-1}, (2a^2 - 2a + 1)^{-1}\bigr)$ is also locally asymptotically
stable for $F_a^2$. -/
theorem loziDiagMap_twoPeriodic_swap_locallyAsymptoticallyStable {a : ℝ}
    (ha1 : 1 / 2 < a) (ha2 : a < 1) :
    IsDiscreteLocallyAsymptoticallyStable ((loziDiagMap a)^[2])
      ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1), 1 / (2 * a ^ 2 - 2 * a + 1)) := by
  have hd : 0 < 2 * a ^ 2 - 2 * a + 1 := twoPeriodic_denom_pos a
  let e := loziDiagHomeomorph (a := a) (by linarith)
  have hconj : Semiconj e ((loziDiagMap a)^[2]) ((loziDiagMap a)^[2]) := fun _ ↦ rfl
  have heq : e (twoPerPt a) =
      ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1), 1 / (2 * a ^ 2 - 2 * a + 1)) := by
    have hyneg : (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hd
    apply Prod.ext
    · change (loziDiagMap a (twoPerPt a)).1 = _; simp only [twoPerPt, loziDiagMap_apply]
    · change (loziDiagMap a (twoPerPt a)).2 = _
      simp only [twoPerPt, loziDiagMap_apply, abs_of_neg hyneg]; grind
  rw [← heq]
  exact (isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e hconj).mpr
    (loziDiagMap_twoPeriodic_locallyAsymptoticallyStable ha1 ha2)

/-- Exact Fréchet derivative of $F_a$ at the 2-periodic point with negative second coordinate:
$DF_a(p_1)(u, v) = (v, a u + a v)$. -/
theorem loziDiagMap_hasFDerivAt_twoPeriodic {a : ℝ} (ha : 1 / 2 < a) :
    HasFDerivAt (loziDiagMap a)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (1 / (2 * a ^ 2 - 2 * a + 1), (1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1)) := by
  have hyneg : (twoPerPt a).2 < 0 := div_neg_of_neg_of_pos (by linarith) (twoPeriodic_denom_pos a)
  refine (hasFDerivAt_lozi_affine 1 a a (twoPerPt a)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hyneg] with ⟨x, y⟩ hq
  apply Prod.ext <;> simp only [loziDiagMap_apply, abs_of_neg hq]; ring

/-- Exact Fréchet derivative of $F_a$ at the 2-periodic point with positive second coordinate:
$DF_a(p_2)(u, v) = (v, a u - a v)$. -/
theorem loziDiagMap_hasFDerivAt_twoPeriodic_swap {a : ℝ} :
    HasFDerivAt (loziDiagMap a)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1), 1 / (2 * a ^ 2 - 2 * a + 1)) := by
  set p₂ : ℝ × ℝ := ((1 - 2 * a) / (2 * a ^ 2 - 2 * a + 1), 1 / (2 * a ^ 2 - 2 * a + 1))
  have hlin := hasFDerivAt_lozi_affine 1 a (-a) p₂
  rw [neg_smul, ← sub_eq_add_neg] at hlin
  refine hlin.congr_of_eventuallyEq ?_
  have hypos : 0 < p₂.2 := div_pos one_pos (twoPeriodic_denom_pos a)
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hypos] with ⟨x, y⟩ hq
  apply Prod.ext <;> simp only [loziDiagMap_apply, abs_of_pos hq]; ring

/-! ### Boundary case $a = -1/2$ -/

/-- The unique fixed point of $F_{-1/2}(x, y) = (y, 1 + \frac{1}{2}|y| - \frac{1}{2} x)$ is
$(1, 1)$. -/
theorem loziNegHalfMap_isFixedPt_iff {p : ℝ × ℝ} :
    IsFixedPt loziNegHalfMap p ↔ p = (1, 1) := by
  rw [loziNegHalfMap_def]; exact loziDiagMap_isFixedPt_iff_le_half (by norm_num)

/-- Exact Fréchet derivative of $F_{-1/2}$ at $(1, 1)$:
$DF_{-1/2}(1, 1)(u, v) = (v, -\frac{1}{2} u + \frac{1}{2} v)$. -/
theorem loziNegHalfMap_hasFDerivAt_one :
    HasFDerivAt loziNegHalfMap
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-(1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (1, 1) := by
  refine (hasFDerivAt_lozi_affine 1 (-(1 / 2)) (1 / 2) (1, 1)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds one_pos] with ⟨x, y⟩ hq
  apply Prod.ext <;> simp only [loziNegHalfMap_apply, abs_of_pos hq]; ring

/-- The fundamental square $C_{0,0} = [0, 2]^2$ is positively invariant under $F_{-1/2}$. -/
theorem loziNegHalfMap_mapsTo_gridSquare_zero :
    MapsTo loziNegHalfMap (gridSquare 0 0) (gridSquare 0 0) := by
  rintro ⟨x, y⟩ hp
  rw [mem_gridSquare_iff] at hp ⊢; simp only [Int.cast_zero, mul_zero, zero_add] at hp ⊢
  rcases hp with ⟨hx0, hx2, hy0, hy2⟩
  simp only [loziNegHalfMap_apply, abs_of_nonneg hy0]
  exact ⟨hy0, hy2, by linarith, by linarith⟩

/-- Explicit trigonometric closed-form solution of the linear recurrence
$x_{n+1} = 1 + \frac{1}{2} x_n - \frac{1}{2} x_{n-1}$ on $C_{0,0}$, indexed by $n \in \mathbb{N}$
with $x_0 = x$ and $x_1 = y$, where $\theta = \arctan(\sqrt{7})$. -/
noncomputable def solNegHalf (x y : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((n : ℝ) / 2) *
    ((x - 1) * Real.cos (n * Real.arctan (Real.sqrt 7)) +
      ((y - 1) * Real.sqrt 2 / Real.sin (Real.arctan (Real.sqrt 7)) +
        (1 - x) * (Real.cos (Real.arctan (Real.sqrt 7)) /
          Real.sin (Real.arctan (Real.sqrt 7)))) *
      Real.sin (n * Real.arctan (Real.sqrt 7))) + 1

lemma solNegHalf_def (x y : ℝ) (n : ℕ) :
    solNegHalf x y n =
      (1 / 2 : ℝ) ^ ((n : ℝ) / 2) *
        ((x - 1) * Real.cos (n * Real.arctan (Real.sqrt 7)) +
          ((y - 1) * Real.sqrt 2 / Real.sin (Real.arctan (Real.sqrt 7)) +
            (1 - x) * (Real.cos (Real.arctan (Real.sqrt 7)) /
              Real.sin (Real.arctan (Real.sqrt 7)))) *
          Real.sin (n * Real.arctan (Real.sqrt 7))) + 1 := by rfl

private lemma half_rpow_div_two (n : ℕ) :
    (1 / 2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ n := by
  have h1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    conv_lhs => arg 1; rw [one_div]
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  calc (1 / 2 : ℝ) ^ ((n : ℝ) / 2)
      = (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by ring_nf
    _ = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (n : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = (Real.sqrt 2)⁻¹ ^ n := by rw [h1, Real.rpow_natCast]

private lemma cos_arctan_sqrt_seven :
    Real.cos (Real.arctan (Real.sqrt 7)) = (2 * Real.sqrt 2)⁻¹ := by
  rw [Real.cos_arctan, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
    show (1 + 7 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num), one_div]

private lemma sin_arctan_sqrt_seven_ne_zero :
    Real.sin (Real.arctan (Real.sqrt 7)) ≠ 0 := by
  rw [Real.sin_arctan]
  exact (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by positivity))).ne'

@[simp] lemma solNegHalf_zero (x y : ℝ) : solNegHalf x y 0 = x := by rw [solNegHalf_def]; simp

@[simp] lemma solNegHalf_one (x y : ℝ) : solNegHalf x y 1 = y := by
  rw [solNegHalf_def, half_rpow_div_two]
  have hsin := sin_arctan_sqrt_seven_ne_zero
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Nat.cast_one, one_mul, pow_one]; field_simp; ring

/-- The trigonometric sequence `solNegHalf x y` satisfies the linear second-order recurrence
$u_{n+2} = 1 + \frac{1}{2} u_{n+1} - \frac{1}{2} u_n$. -/
lemma solNegHalf_recurrence (x y : ℝ) (n : ℕ) :
    solNegHalf x y (n + 2) = 1 + 1 / 2 * solNegHalf x y (n + 1) - 1 / 2 * solNegHalf x y n := by
  set θ := Real.arctan (Real.sqrt 7)
  set A := x - 1
  set B := (y - 1) * Real.sqrt 2 / Real.sin θ + (1 - x) * (Real.cos θ / Real.sin θ)
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have hcos_sum : Real.cos (((n + 2 : ℕ) : ℝ) * θ) + Real.cos ((n : ℝ) * θ) =
      2 * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hsin_sum : Real.sin (((n + 2 : ℕ) : ℝ) * θ) + Real.sin ((n : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [solNegHalf_def, solNegHalf_def, solNegHalf_def,
    half_rpow_div_two, half_rpow_div_two, half_rpow_div_two]
  have hr2 : (Real.sqrt 2)⁻¹ ^ (n + 2) = 1 / 2 * (Real.sqrt 2)⁻¹ ^ n := by
    rw [pow_add, inv_pow (Real.sqrt 2) 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      one_div 2, mul_comm]
  have hcoeff : (1 / 2 : ℝ) * (2 * Real.cos θ) = 1 / 2 * (Real.sqrt 2)⁻¹ := by
    rw [cos_arctan_sqrt_seven]; field_simp
  rw [hr2, pow_succ']
  linear_combination (1 / 2 * (Real.sqrt 2)⁻¹ ^ n * A) * hcos_sum +
    (1 / 2 * (Real.sqrt 2)⁻¹ ^ n * B) * hsin_sum +
    ((Real.sqrt 2)⁻¹ ^ n *
      (A * Real.cos (((n + 1 : ℕ) : ℝ) * θ) + B * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) * hcoeff

/-- On the invariant square $C_{0,0} = [0, 2]^2$, iterates of $F_{-1/2}$ are given explicitly by
the trigonometric closed form `solNegHalf`. -/
theorem loziNegHalfMap_iterate_on_gridSquare_zero {x y : ℝ} (hxy : (x, y) ∈ gridSquare 0 0)
    (n : ℕ) : loziNegHalfMap^[n] (x, y) = (solNegHalf x y n, solNegHalf x y (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmem := (loziNegHalfMap_mapsTo_gridSquare_zero.iterate k) hxy
    rw [ih, mem_gridSquare_iff] at hmem; simp only [Int.cast_zero, mul_zero, zero_add] at hmem
    rw [iterate_succ_apply', ih, loziNegHalfMap_apply, abs_of_nonneg hmem.2.2.1]
    exact Prod.ext rfl (solNegHalf_recurrence x y k).symm

/-- Every orbit of $F_{-1/2}$ starting in $C_{0,0}$ converges to $(1, 1)$. -/
theorem loziNegHalfMap_tendsto_one_of_mem_gridSquare_zero {x y : ℝ}
    (hxy : (x, y) ∈ gridSquare 0 0) :
    Tendsto (fun n ↦ loziNegHalfMap^[n] (x, y)) atTop (𝓝 (1, 1)) := by
  have hsol : Tendsto (fun n ↦ solNegHalf x y n) atTop (𝓝 1) := by
    set θ := Real.arctan (Real.sqrt 7)
    set A := x - 1
    set B := (y - 1) * Real.sqrt 2 / Real.sin θ + (1 - x) * (Real.cos θ / Real.sin θ)
    have hlt1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hbound : Tendsto (fun n : ℕ ↦ (Real.sqrt 2)⁻¹ ^ n * (|A| + |B|)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).mul_const (|A| + |B|)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound
    have hnn : 0 ≤ (Real.sqrt 2)⁻¹ ^ n := by positivity
    rw [Real.norm_eq_abs, solNegHalf_def, half_rpow_div_two, add_sub_cancel_right, abs_mul,
      abs_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    have h3 := abs_add_le (A * Real.cos ((n : ℝ) * θ)) (B * Real.sin ((n : ℝ) * θ))
    rw [abs_mul, abs_mul] at h3
    linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((n : ℝ) * θ)) (abs_nonneg A),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((n : ℝ) * θ)) (abs_nonneg B)]
  rw [show (fun n ↦ loziNegHalfMap^[n] (x, y)) = fun n ↦ (solNegHalf x y n, solNegHalf x y (n + 1))
    from funext (loziNegHalfMap_iterate_on_gridSquare_zero hxy)]
  exact hsol.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).mpr hsol)

/-- Explicit square inclusion $F_{-1/2}(C_{0,-1}) \subseteq C_{-1,0}$. -/
theorem loziNegHalfMap_image_C0m1 : loziNegHalfMap '' gridSquare 0 (-1) ⊆ gridSquare (-1) 0 := by
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  rw [mem_gridSquare_iff] at hxy ⊢; simp only [loziNegHalfMap_apply]; norm_num at hxy ⊢
  rw [abs_of_nonpos hxy.2.2.2]; exact ⟨hxy.2.2.1, hxy.2.2.2, by linarith, by linarith⟩

/-- Explicit three-step square inclusion $F_{-1/2}^3(C_{-1,0}) \subseteq C_{0,0}$. -/
theorem loziNegHalfMap_iter3_Cm10 : loziNegHalfMap^[3] '' gridSquare (-1) 0 ⊆ gridSquare 0 0 := by
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  rw [mem_gridSquare_iff] at hxy ⊢
  simp only [iterate_succ_apply', iterate_zero_apply, loziNegHalfMap_apply]
  norm_num at hxy ⊢; rcases hxy with ⟨hx0, hx2, hy0, hy2⟩
  have hy1 : 0 ≤ 1 + 1 / 2 * y - 1 / 2 * x := by linarith
  have hy2' : 0 ≤ 1 + 1 / 2 * (1 + 1 / 2 * y - 1 / 2 * x) - 1 / 2 * y := by linarith
  rw [abs_of_nonneg hy0, abs_of_nonneg hy1, abs_of_nonneg hy2']
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Quadratic Lyapunov function $V(x, y) = (x - 1)^2 + 2(y - 1)^2$ for $F_{-1/2}$. -/
def lyapNegHalf (p : ℝ × ℝ) : ℝ := (p.1 - 1) ^ 2 + 2 * (p.2 - 1) ^ 2

lemma lyapNegHalf_def : lyapNegHalf = fun p ↦ (p.1 - 1) ^ 2 + 2 * (p.2 - 1) ^ 2 := by rfl

@[simp] lemma lyapNegHalf_apply (x y : ℝ) :
    lyapNegHalf (x, y) = (x - 1) ^ 2 + 2 * (y - 1) ^ 2 := by rfl

/-- The Lyapunov function `lyapNegHalf` is non-increasing along every step of $F_{-1/2}$. -/
theorem lyapNegHalf_step_le (p : ℝ × ℝ) :
    lyapNegHalf (loziNegHalfMap p) ≤ lyapNegHalf p := by
  rcases p with ⟨x, y⟩; simp only [loziNegHalfMap_apply, lyapNegHalf_apply]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg (x + y - 2)]
  · rw [abs_of_neg hy]; nlinarith [sq_nonneg (x - y - 2)]

/-- Every three steps of $F_{-1/2}$ contract the Lyapunov function `lyapNegHalf` by at least $1/2$.
-/
theorem lyapNegHalf_iter3_le (p : ℝ × ℝ) :
    lyapNegHalf (loziNegHalfMap^[3] p) ≤ 1 / 2 * lyapNegHalf p := by
  rcases p with ⟨x, y⟩
  set y₁ : ℝ := 1 + 1 / 2 * |y| - 1 / 2 * x
  set y₂ : ℝ := 1 + 1 / 2 * |y₁| - 1 / 2 * y
  set y₃ : ℝ := 1 + 1 / 2 * |y₂| - 1 / 2 * y₁
  set D : ℝ := 32 * (1 / 2 * ((x - 1) ^ 2 + 2 * (y - 1) ^ 2) - ((y₂ - 1) ^ 2 + 2 * (y₃ - 1) ^ 2))
  have hy1 : y₁ = 1 + 1 / 2 * |y| - 1 / 2 * x := rfl
  have hy2 : y₂ = 1 + 1 / 2 * |y₁| - 1 / 2 * y := rfl
  have hy3 : y₃ = 1 + 1 / 2 * |y₂| - 1 / 2 * y₁ := rfl
  have hiter : loziNegHalfMap^[3] (x, y) = (y₂, y₃) := by
    simp only [iterate_succ_apply', iterate_zero_apply, loziNegHalfMap_apply, y₁, y₂, y₃]
  rw [hiter, lyapNegHalf_apply, lyapNegHalf_apply]
  suffices h : 0 ≤ D by dsimp only [D] at h; linarith
  rcases le_or_gt 0 y with h0 | h0 <;> rcases le_or_gt 0 y₁ with h1 | h1 <;>
    rcases le_or_gt 0 y₂ with h2 | h2
  · rw [show D = (x + y - 2) ^ 2 + 12 * (x - 1) ^ 2 + 20 * (y - 1) ^ 2 by
      dsimp only [D]; rw [hy3, abs_of_nonneg h2, hy2, abs_of_nonneg h1, hy1, abs_of_nonneg h0]
      ring]; positivity
  · have hg2 : 0 ≤ -y₂ := by linarith
    rw [show D = 8 * (2 * y₁ - 1) ^ 2 + 96 * y₁ * (-y₂) + 144 * (-y₂) ^ 2 + 256 * (-y₂) + 136 by
      dsimp only [D]; rw [hy3, abs_of_neg h2, hy2, abs_of_nonneg h1, hy1, abs_of_nonneg h0]
      ring]; positivity
  · have hg1 : 0 ≤ -y₁ := by linarith
    rw [show D = (6 * y - 2) ^ 2 + 104 * y * (-y₁) + 8 * y + 20 * (-y₁) ^ 2 + 16 * (-y₁) + 28 by
      dsimp only [D]; rw [hy3, abs_of_nonneg h2, hy2, abs_of_neg h1, hy1, abs_of_nonneg h0]
      ring]; positivity
  · have hg1 : 0 ≤ -y₁ := by linarith
    have hg2 : 0 ≤ -y₂ := by linarith
    rw [show D = 160 * (-y₁) ^ 2 + 288 * (-y₁) * (-y₂) + 352 * (-y₁) + 144 * (-y₂) ^ 2 +
      256 * (-y₂) + 144 by
      dsimp only [D]; rw [hy3, abs_of_neg h2, hy2, abs_of_neg h1, hy1, abs_of_nonneg h0]
      ring]; positivity
  · have hg0 : 0 ≤ -y := by linarith
    rw [show D = (6 * (-y) - 6 * y₁ + 4) ^ 2 + 16 * y₁ ^ 2 + 32 * (-y) + 16 by
      dsimp only [D]; rw [hy3, abs_of_nonneg h2, hy2, abs_of_nonneg h1, hy1, abs_of_neg h0]
      ring]; positivity
  · exfalso; linarith [abs_nonneg y₁]
  · have hg0 : 0 ≤ -y := by linarith
    have hg1 : 0 ≤ -y₁ := by linarith
    rw [show D = 36 * (-y) ^ 2 + 24 * (-y) * (-y₁) + 80 * (-y) + 20 * (-y₁) ^ 2 + 16 * (-y₁) + 32
      by dsimp only [D]; rw [hy3, abs_of_nonneg h2, hy2, abs_of_neg h1, hy1, abs_of_neg h0]
         ring]; positivity
  · exfalso; linarith [abs_nonneg y₁]

private lemma lyapNegHalf_iterate_le (p : ℝ × ℝ) (n : ℕ) :
    lyapNegHalf (loziNegHalfMap^[n] p) ≤ (1 / 2 : ℝ) ^ (n / 3) * lyapNegHalf p := by
  have hmono : ∀ (r : ℕ) (q : ℝ × ℝ), lyapNegHalf (loziNegHalfMap^[r] q) ≤ lyapNegHalf q := by
    intro r; induction r with
    | zero => intro q; simp
    | succ k ih => intro q; rw [iterate_succ_apply']; exact (lyapNegHalf_step_le _).trans (ih q)
  have hmul3 : ∀ (k : ℕ) (q : ℝ × ℝ),
      lyapNegHalf (loziNegHalfMap^[3 * k] q) ≤ (1 / 2 : ℝ) ^ k * lyapNegHalf q := by
    intro k; induction k with
    | zero => intro q; simp
    | succ m ih =>
      intro q; rw [show 3 * (m + 1) = 3 + 3 * m by omega, iterate_add_apply, pow_succ', mul_assoc]
      exact (lyapNegHalf_iter3_le _).trans
        (mul_le_mul_of_nonneg_left (ih q) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  conv_lhs => rw [show n = n % 3 + 3 * (n / 3) by omega, iterate_add_apply]
  exact (hmono (n % 3) _).trans (hmul3 (n / 3) p)

private lemma lyapNegHalf_norm_bounds (p : ℝ × ℝ) :
    ‖p - (1, 1)‖ ^ 2 ≤ lyapNegHalf p ∧ lyapNegHalf p ≤ 3 * ‖p - (1, 1)‖ ^ 2 := by
  rcases p with ⟨x, y⟩; rw [norm_prod_eq_max, Prod.fst_sub, Prod.snd_sub, lyapNegHalf_apply]
  constructor
  · rcases max_cases |x - 1| |y - 1| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sq_abs]
    · nlinarith [sq_nonneg (y - 1)]
    · nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1)]
  · linarith [sq_abs (x - 1) ▸ pow_le_pow_left₀ (abs_nonneg (x - 1)) (le_max_left _ |y - 1|) 2,
      sq_abs (y - 1) ▸ pow_le_pow_left₀ (abs_nonneg (y - 1)) (le_max_right |x - 1| _) 2]

/-- The fixed point $(1, 1)$ of $F_{-1/2}$ is globally asymptotically stable on $\mathbb{R}^2$. -/
theorem loziNegHalfMap_globallyAsymptoticallyStable :
    IsDiscreteGloballyAsymptoticallyStableIn loziNegHalfMap Set.univ (1, 1) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε / 2, by positivity, fun p _ hp n ↦ ?_⟩, fun p _ ↦ ?_⟩
  · have hV0 : 0 ≤ lyapNegHalf p := (sq_nonneg _).trans (lyapNegHalf_norm_bounds p).1
    have hpow : (1 / 2 : ℝ) ^ (n / 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : ‖loziNegHalfMap^[n] p - (1, 1)‖ ^ 2 ≤ 3 * ‖p - (1, 1)‖ ^ 2 :=
      (lyapNegHalf_norm_bounds _).1.trans ((lyapNegHalf_iterate_le p n).trans
        ((mul_le_mul_of_nonneg_right hpow hV0).trans (by linarith [(lyapNegHalf_norm_bounds p).2])))
    nlinarith [norm_nonneg (p - (1, 1)), norm_nonneg (loziNegHalfMap^[n] p - (1, 1))]
  · have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_div_const_atTop_nat (by decide : 0 < 3))
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ (lyapNegHalf_norm_bounds _).1.trans (lyapNegHalf_iterate_le p n))
      (by simpa using hpow0.mul_const (lyapNegHalf p))
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Every orbit of $F_{-1/2}$ converges to $(1, 1)$. -/
theorem loziNegHalfMap_tendsto_one (p : ℝ × ℝ) :
    Tendsto (fun n ↦ loziNegHalfMap^[n] p) atTop (𝓝 (1, 1)) :=
  loziNegHalfMap_globallyAsymptoticallyStable.tendsto (mem_univ p)

/-- The fixed point $(1, 1)$ of $F_{-1/2}$ is locally asymptotically stable. -/
theorem loziNegHalfMap_locallyAsymptoticallyStable :
    IsDiscreteLocallyAsymptoticallyStable loziNegHalfMap (1, 1) :=
  isDiscreteLocallyAsymptoticallyStable_iff_in_univ.mpr
    loziNegHalfMap_globallyAsymptoticallyStable.isDiscreteLocallyAsymptoticallyStableIn

/-- Every orbit of $F_{-1/2}$ eventually enters the fundamental square $C_{0,0} = [0, 2]^2$. -/
theorem loziNegHalfMap_eventually_mem_gridSquare_zero (p : ℝ × ℝ) :
    ∃ N : ℕ, loziNegHalfMap^[N] p ∈ gridSquare 0 0 := by
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (loziNegHalfMap_tendsto_one p)
  rcases (hnorm.eventually (gt_mem_nhds one_pos)).exists with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [mem_gridSquare_iff]; simp only [Int.cast_zero, mul_zero, zero_add]
  rw [norm_prod_eq_max, Prod.fst_sub, Prod.snd_sub] at hN
  have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hN)
  have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hN)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every grid square $C_{m,n}$ is uniformly mapped into $C_{0,0}$ by some iterate of $F_{-1/2}$. -/
theorem loziNegHalfMap_gridSquare_eventually_subset (m n : ℤ) :
    ∃ N : ℕ, loziNegHalfMap^[N] '' gridSquare m n ⊆ gridSquare 0 0 := by
  set M : ℝ := (2 * |(m : ℝ)| + 3) ^ 2 + 2 * (2 * |(n : ℝ)| + 3) ^ 2
  have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp (tendsto_div_const_atTop_nat (by decide : 0 < 3))
  have hM0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / 3) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using hpow0.mul_const M
  rcases (hM0.eventually (gt_mem_nhds one_pos)).exists with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  rw [mem_gridSquare_iff] at hxy
  have hxm : |x - 1| ≤ 2 * |(m : ℝ)| + 3 := by
    rw [abs_le]; have := neg_abs_le (m : ℝ); have := le_abs_self (m : ℝ); constructor <;> linarith
  have hyn : |y - 1| ≤ 2 * |(n : ℝ)| + 3 := by
    rw [abs_le]; have := neg_abs_le (n : ℝ); have := le_abs_self (n : ℝ); constructor <;> linarith
  have hVle : lyapNegHalf (x, y) ≤ M := by
    rw [lyapNegHalf_apply]
    have hx2 : (x - 1) ^ 2 ≤ (2 * |(m : ℝ)| + 3) ^ 2 :=
      sq_abs (x - 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hxm 2
    have hy2 : (y - 1) ^ 2 ≤ (2 * |(n : ℝ)| + 3) ^ 2 :=
      sq_abs (y - 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hyn 2
    dsimp only [M]; linarith
  have hnorm_sq : ‖loziNegHalfMap^[N] (x, y) - (1, 1)‖ ^ 2 < 1 := by
    calc ‖loziNegHalfMap^[N] (x, y) - (1, 1)‖ ^ 2
        ≤ lyapNegHalf (loziNegHalfMap^[N] (x, y)) := (lyapNegHalf_norm_bounds _).1
      _ ≤ (1 / 2 : ℝ) ^ (N / 3) * lyapNegHalf (x, y) := lyapNegHalf_iterate_le _ N
      _ ≤ (1 / 2 : ℝ) ^ (N / 3) * M := mul_le_mul_of_nonneg_left hVle (by positivity)
      _ < 1 := by simpa using hN
  have hnorm_lt : ‖loziNegHalfMap^[N] (x, y) - (1, 1)‖ < 1 := by
    nlinarith [norm_nonneg (loziNegHalfMap^[N] (x, y) - (1, 1))]
  rw [norm_prod_eq_max, Prod.fst_sub, Prod.snd_sub] at hnorm_lt
  have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hnorm_lt)
  have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hnorm_lt)
  rw [mem_gridSquare_iff]; simp only [Int.cast_zero, mul_zero, zero_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Exact periodic orbits of the origin at $a = b = \pm 1$ -/

/-- At $a = b = -1$, the origin $(0, 0)$ generates a periodic orbit of minimal period $6$. -/
theorem loziDiagMap_neg_one_minimalPeriod_zero :
    minimalPeriod (loziDiagMap (-1)) (0, 0) = 6 := by
  refine minimalPeriod_eq_of_isPeriodicPt (by decide)
    (by norm_num [iterate_succ_apply', loziDiagMap_apply]) fun d hd1 hd2 hdvd ↦ ?_
  interval_cases d <;> first | omega | norm_num [iterate_succ_apply', loziDiagMap_apply]

/-- At $a = b = 1$, the origin $(0, 0)$ generates a periodic orbit of minimal period $12$. -/
theorem loziDiagMap_one_minimalPeriod_zero :
    minimalPeriod (loziDiagMap 1) (0, 0) = 12 := by
  refine minimalPeriod_eq_of_isPeriodicPt (by decide)
    (by norm_num [iterate_succ_apply', loziDiagMap_apply]) fun d hd1 hd2 hdvd ↦ ?_
  interval_cases d <;> first | omega | norm_num [iterate_succ_apply', loziDiagMap_apply]

end

end Papers.arxiv_2209_03582
