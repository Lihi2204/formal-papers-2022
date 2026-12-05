module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulius Norvidas, "A note on n-divisible
   positive definite functions", arXiv:2210.03503, https://arxiv.org/abs/2210.03503. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Bochner.PolyaCriterion
public import Papers.arxiv_2210_03503.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# N-Divisible Positive-Definite Functions: Truncated Powers, Example 3, and Infinite Divisibility

This module formalizes the truncated power kernels $\Lambda_\alpha$, Example 3 (bounded
$5$-component essential support and exact root count $n^2$), and the infinite-divisibility
nonvanishing and root-uniqueness theorems from Saulius Norvidas, *A note on n-divisible positive
definite functions* (`arXiv:2210.03503v1`).

## Main declarations

* `Papers.arxiv_2210_03503.truncatedPower`,
  `Papers.arxiv_2210_03503.isPositiveDefiniteSub_truncatedPower_iff`,
  `Papers.arxiv_2210_03503.isNontrivialContPosDef_truncatedPower_iff`: the truncated power kernel
  $\Lambda_\alpha(x) = \max(1 - |x|, 0)^\alpha$ and its positive-definiteness characterization
  $\Lambda_\alpha \in PD(\mathbb{R}) \iff \alpha \ge 1$ ($\alpha > 0$).
* `Papers.arxiv_2210_03503.exampleF1`, `Papers.arxiv_2210_03503.essentialSupport_exampleF1`,
  `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF1`,
  `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF1`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1_ne`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1`:
  Example 3 ($5$-component bounded support, `compCount = 5`, $n$-divisible with
  $\mathrm{card}(D_n(f_1)) = n^2 \ne n^5$).
* `Papers.arxiv_2210_03503.essentialSupport_eq_univ_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.card_posDefRoots_eq_one_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.existsUnique_root_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.not_isInfDivisiblePosDef_exampleF1`,
  `Papers.arxiv_2210_03503.exists_nDivisible_not_infDivisible_nonunique_root`,
  `Papers.arxiv_2210_03503.isInfDivisiblePosDef_exp_neg_abs`:
  nonvanishing of infinitely divisible positive-definite functions, uniqueness of their $n$-th
  roots, explicit separation between $PD_n(\mathbb{R})$ and $PD_\infty(\mathbb{R})$, and an
  explicit non-constant witness $x \mapsto e^{-|x|} \in PD_\infty(\mathbb{R})$.

## Source correspondence

* Section 1, Equation (10): `Papers.arxiv_2210_03503.truncatedPower`,
  `Papers.arxiv_2210_03503.isPositiveDefiniteSub_truncatedPower_iff`,
  `Papers.arxiv_2210_03503.isNontrivialContPosDef_truncatedPower_iff`.
* Section 1, Example 3 (Equations (11)–(13)) and Section 2, Proof of Example 3:
  `Papers.arxiv_2210_03503.exampleF1`, `Papers.arxiv_2210_03503.essentialSupport_exampleF1`,
  `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF1`,
  `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF1`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1_ne`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1`.
* Abstract, Section 1 (nonuniqueness vs. infinite divisibility), and Section 3 (Conclusion):
  `Papers.arxiv_2210_03503.essentialSupport_eq_univ_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.card_posDefRoots_eq_one_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.existsUnique_root_of_isInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.not_isInfDivisiblePosDef_exampleF1`,
  `Papers.arxiv_2210_03503.exists_nDivisible_not_infDivisible_nonunique_root`.

## Formalization Notes

* Example 3, Equation (13): `arXiv:2210.03503v1` writes $\mathrm{card}(D_n(f_1)) = n^5$ where
  $\mathrm{comp}(S_{f_1}) = 5 = 2 \cdot 3 - 1$, so the sharp root count is $n^{k - 1} = n^2$
  (`Papers.arxiv_2210_03503.card_posDefRoots_exampleF1_ne`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1`).
-/

public section

namespace Papers.arxiv_2210_03503

open ComplexConjugate Filter TauCeti
open scoped ComplexOrder Topology

/-! ### Truncated power kernel $\Lambda_\alpha$ -/
section TruncatedPower

/-- The truncated power kernel $\Lambda_\alpha(x) = \max(1 - |x|, 0)^\alpha$ on `ℝ`. -/
noncomputable def truncatedPower (α x : ℝ) : ℝ :=
  (max (1 - |x|) 0) ^ α

/-- Definitional expansion of `Papers.arxiv_2210_03503.truncatedPower`. -/
theorem truncatedPower_def (α : ℝ) :
    truncatedPower α = fun x ↦ (max (1 - |x|) 0) ^ α := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.truncatedPower`. -/
@[grind =]
theorem truncatedPower_apply (α x : ℝ) :
    truncatedPower α x = (max (1 - |x|) 0) ^ α := by
  rfl

/-- `truncatedPower α` is even. -/
@[simp, grind =]
theorem truncatedPower_neg (α x : ℝ) :
    truncatedPower α (-x) = truncatedPower α x := by
  simp only [truncatedPower_apply, abs_neg]

/-- `truncatedPower α x` is nonnegative everywhere. -/
theorem truncatedPower_nonneg (α x : ℝ) : 0 ≤ truncatedPower α x := by
  rw [truncatedPower_apply]
  exact Real.rpow_nonneg (le_max_right _ _) α

/-- At the origin `x = 0`, `truncatedPower α 0 = 1`. -/
@[simp, grind =]
theorem truncatedPower_zero_right (α : ℝ) :
    truncatedPower α 0 = 1 := by
  rw [truncatedPower_apply, abs_zero, sub_zero, max_eq_left zero_le_one, Real.one_rpow]

/-- `truncatedPower 1` agrees with `TauCeti.tentKernel 1`. -/
theorem truncatedPower_one_eq_tentKernel :
    truncatedPower 1 = tentKernel 1 := by
  ext x
  rw [truncatedPower_apply, Real.rpow_one, tentKernel_of_pos zero_lt_one, div_one, max_comm]

/-- For every `n : ℕ`, `truncatedPower (n : ℝ) x = (truncatedPower 1 x) ^ n`. -/
theorem truncatedPower_natCast (n : ℕ) (x : ℝ) :
    truncatedPower (n : ℝ) x = (truncatedPower 1 x) ^ n := by
  rw [truncatedPower_apply, truncatedPower_apply, Real.rpow_one, Real.rpow_natCast]

/-- For `α > 0`, `truncatedPower α` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_truncatedPower {α : ℝ} (hα : 0 < α) :
    Continuous (truncatedPower α) := by
  rw [truncatedPower_def]
  exact ((continuous_const.sub continuous_abs).max continuous_const).rpow_const
    fun _ ↦ Or.inr hα.le

/-- For `α > 0`, the support of `truncatedPower α` is the open interval `(-1, 1)`. -/
theorem support_truncatedPower {α : ℝ} (hα : 0 < α) :
    {x : ℝ | truncatedPower α x ≠ 0} = Set.Ioo (-1) 1 := by
  ext x
  rw [Set.mem_ofPred_eq, truncatedPower_apply, Set.mem_Ioo]
  have hmax : 0 ≤ max (1 - |x|) 0 := le_max_right _ _
  constructor
  · intro hne
    have hpos : 0 < max (1 - |x|) 0 := lt_of_le_of_ne hmax fun h0 ↦ hne <| by
      rw [← h0, Real.zero_rpow hα.ne']
    rcases lt_max_iff.mp hpos with h1 | h0
    · exact abs_lt.mp (by linarith)
    · exact absurd h0 (lt_irrefl 0)
  · intro hx
    have hpos : 0 < max (1 - |x|) 0 := lt_max_of_lt_left (by linarith [abs_lt.mpr hx])
    exact (Real.rpow_pos_of_pos hpos α).ne'

private lemma truncatedPower_eq_zero_of_one_le_abs {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx : 1 ≤ |x|) : truncatedPower α x = 0 := by
  rw [truncatedPower_apply, max_eq_right (by linarith), Real.zero_rpow hα.ne']

private lemma truncatedPower_of_abs_le_one (α : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    truncatedPower α x = (1 - |x|) ^ α := by
  rw [truncatedPower_apply, max_eq_left (by linarith)]

private lemma convexOn_Ici_truncatedPower {α : ℝ} (hα : 1 ≤ α) :
    ConvexOn ℝ (Set.Ici 0) (truncatedPower α) := by
  have hpos : 0 ≤ α := zero_le_one.trans hα
  have hf_cvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ max (1 - x) 0) :=
    ((convexOn_const (1 : ℝ) (convex_Ici 0)).sub (concaveOn_id (convex_Ici 0))).sup
      (convexOn_const 0 (convex_Ici 0))
  have hcvx_nonneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ (max (1 - x) 0) ^ α) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hineq : max (1 - (a * x + b * y)) 0 ≤ a * max (1 - x) 0 + b * max (1 - y) 0 := by
      simpa [smul_eq_mul] using hf_cvx.2 hx hy ha hb hab
    have hpow_mono :
        (max (1 - (a * x + b * y)) 0) ^ α ≤ (a * max (1 - x) 0 + b * max (1 - y) 0) ^ α :=
      Real.rpow_le_rpow (le_max_right _ _) hineq hpos
    have hrpow_cvx := (convexOn_rpow hα).2 (le_max_right (1 - x) 0) (le_max_right (1 - y) 0)
      ha hb hab
    simpa [smul_eq_mul] using hpow_mono.trans hrpow_cvx
  exact hcvx_nonneg.congr fun x hx ↦ by
    rw [truncatedPower_apply, abs_of_nonneg hx]

private lemma isPositiveDefiniteSub_truncatedPower_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    IsPositiveDefiniteSub (fun x : ℝ ↦ (truncatedPower α x : ℂ)) := by
  have hEven : Function.Even (truncatedPower α) := truncatedPower_neg α
  have hNonneg : ∀ t ≥ 0, 0 ≤ truncatedPower α t := fun t _ ↦ truncatedPower_nonneg α t
  have hBdd : BddAbove (truncatedPower α '' Set.Ici 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [truncatedPower_apply]
    exact Real.rpow_le_one (le_max_right _ _) (max_le (by linarith [abs_nonneg t]) zero_le_one)
      (zero_le_one.trans hα)
  exact isPositiveDefiniteSub_of_polya hEven hNonneg hBdd (convexOn_Ici_truncatedPower hα)

private lemma sum_tridiag_ite (N : ℕ) (r : ℝ) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      if i = j then (1 : ℝ)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -r
      else 0) = (N + 1 : ℝ) - 2 * (N : ℝ) * r := by
  have hdiag : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i = j then (1 : ℝ) else 0) = N + 1 := by
    simp
  have hsub :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        if i = j then (1 : ℝ)
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -r else 0) =
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i = j then (1 : ℝ) else 0) +
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + 1 = j.val then -r else 0) +
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if j.val + 1 = i.val then -r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases h1 : i.val + 1 = j.val
      · have h2 : ¬ (j.val + 1 = i.val) := by omega
        simp [hij, h1, h2]
      · by_cases h2 : j.val + 1 = i.val
        · simp [hij, h1, h2]
        · simp [hij, h1, h2]
  have hoff₁ :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + 1 = j.val then -r else (0 : ℝ)) =
        -(N : ℝ) * r := by
    have hinner : ∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1), if i.val + 1 = j.val then -r else (0 : ℝ)) =
          if i.val < N then -r else 0 := by
      intro i
      by_cases hi : i.val < N
      · have hin : i.val + 1 < N + 1 := by omega
        let j₀ : Fin (N + 1) := ⟨i.val + 1, hin⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀, hi]
        · intro j _ hjne
          have hjval : i.val + 1 ≠ j.val := fun h ↦ hjne (Fin.ext h.symm)
          simp [hjval]
        · intro hj
          exact absurd (Finset.mem_univ j₀) hj
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hjval : i.val + 1 ≠ j.val := by omega
        simp [hjval]
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc]
    have hlast : (if (Fin.last N : Fin (N + 1)).val < N then -r else (0 : ℝ)) = 0 := by
      simp
    have hcast : ∀ k : Fin N,
        (if (Fin.castSucc k : Fin (N + 1)).val < N then -r else (0 : ℝ)) = -r := by
      intro k
      simp [Fin.val_castSucc, k.isLt]
    simp_rw [hlast, hcast, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hoff₂ :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if j.val + 1 = i.val then -r else (0 : ℝ)) =
        -(N : ℝ) * r := by
    rw [Finset.sum_comm]
    exact hoff₁
  rw [hsub, hdiag, hoff₁, hoff₂]
  ring

private lemma not_isPositiveDefiniteSub_truncatedPower_of_lt_one {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IsPositiveDefiniteSub (fun x : ℝ ↦ (truncatedPower α x : ℂ)) := by
  intro hPD
  have hhalf_gt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ α :=
    Real.self_lt_rpow_of_lt_one (by norm_num) (by norm_num) hα1
  have hcont_at : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ α) (1 / 2) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα0.le).continuousAt
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 ((1 - (1 / 2 : ℝ)) ^ α) :=
    isOpen_Ioi.mem_nhds (by rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num])
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds hmem)
  let δ : ℝ := 1 / 2 + min (ε / 2) (1 / 4)
  have hδ_gt : 1 / 2 < δ := by
    dsimp [δ]
    linarith [lt_min (half_pos hε_pos) (show (0 : ℝ) < 1 / 4 by norm_num)]
  have hδ_lt : δ < 1 := by
    dsimp [δ]
    linarith [min_le_right (ε / 2) (1 / 4)]
  have hδ_dist : dist δ (1 / 2) < ε := by
    rw [Real.dist_eq, show δ - 1 / 2 = min (ε / 2) (1 / 4) by dsimp [δ]; ring,
      abs_of_nonneg (le_min (half_pos hε_pos).le (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  set r : ℝ := (1 - δ) ^ α
  have hr_gt : 1 / 2 < r := hball hδ_dist
  have h2r_sub : 0 < 2 * r - 1 := by linarith
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (1 / (2 * r - 1))
  let c : Fin (N + 1) → ℂ := fun j ↦ (-1 : ℂ) ^ j.val
  let v : Fin (N + 1) → ℝ := fun j ↦ (j.val : ℝ) * δ
  have hquad := (Complex.nonneg_iff.mp (hPD.sum_nonneg c v)).1
  have hterm : ∀ i j : Fin (N + 1),
      (c i * conj (c j) * (truncatedPower α (v i - v j) : ℂ)).re =
        if i = j then 1
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -r
        else 0 := by
    intro i j
    have hcoeff : c i * conj (c j) = (-1 : ℂ) ^ (i.val + j.val) := by
      dsimp [c]
      rw [map_pow, map_neg, map_one, pow_add]
    have hre_coeff : ((-1 : ℂ) ^ (i.val + j.val) * (truncatedPower α (v i - v j) : ℂ)).re =
        (-1 : ℝ) ^ (i.val + j.val) * truncatedPower α (v i - v j) := by
      norm_cast
    rw [hcoeff, hre_coeff]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_self, truncatedPower_zero_right, mul_one, ← two_mul]
      rw [pow_mul, neg_one_sq, one_pow]
    · simp only [hij, ↓reduceIte]
      have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · simp only [hadj, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ (i.val + j.val) = -1 := by
          rcases hadj with h | h
          · rw [← h, show i.val + (i.val + 1) = 2 * i.val + 1 by ring, pow_add, pow_mul]
            norm_num
          · rw [← h, show j.val + 1 + j.val = 2 * j.val + 1 by ring, pow_add, pow_mul]
            norm_num
        have habs : |v i - v j| = δ := by
          dsimp [v]
          rcases hadj with h | h
          · rw [← h, Nat.cast_add, Nat.cast_one,
              show (i.val : ℝ) * δ - ((i.val : ℝ) + 1) * δ = -δ by ring,
              abs_neg, abs_of_pos (by linarith)]
          · rw [← h, Nat.cast_add, Nat.cast_one,
              show ((j.val : ℝ) + 1) * δ - (j.val : ℝ) * δ = δ by ring,
              abs_of_pos (by linarith)]
        rw [hpow, truncatedPower_of_abs_le_one α (habs ▸ hδ_lt.le), habs]
        ring
      · simp only [hadj, ↓reduceIte]
        have hgap : (2 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
          rcases lt_or_gt_of_ne hij_val with h | h
          · have hge : i.val + 2 ≤ j.val := by omega
            have hgeR : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast hge
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have hge : j.val + 2 ≤ i.val := by omega
            have hgeR : (j.val : ℝ) + 2 ≤ i.val := by exact_mod_cast hge
            rw [abs_of_nonneg (by linarith)]
            linarith
        have habs1 : 1 ≤ |v i - v j| := by
          dsimp [v]
          rw [show (i.val : ℝ) * δ - (j.val : ℝ) * δ = ((i.val : ℝ) - (j.val : ℝ)) * δ by ring,
            abs_mul, abs_of_pos (show 0 < δ by linarith)]
          nlinarith [hgap, hδ_gt]
        rw [truncatedPower_eq_zero_of_one_le_abs hα0 habs1, mul_zero]
  have hsum_re :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * conj (c j) * (truncatedPower α (v i - v j) : ℂ)).re =
        (N + 1 : ℝ) - 2 * (N : ℝ) * r := by
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum, hterm]
    exact sum_tridiag_ite N r
  rw [hsum_re] at hquad
  have hlt : 1 < (N : ℝ) * (2 * r - 1) := (div_lt_iff₀ h2r_sub).mp hN
  linarith

/-- For `α > 0`, `x ↦ (truncatedPower α x : ℂ)` is subtraction-form positive definite if and only if
`1 ≤ α`. -/
theorem isPositiveDefiniteSub_truncatedPower_iff {α : ℝ} (hα : 0 < α) :
    IsPositiveDefiniteSub (fun x : ℝ ↦ (truncatedPower α x : ℂ)) ↔ 1 ≤ α := by
  refine ⟨fun hPD ↦ ?_, isPositiveDefiniteSub_truncatedPower_of_one_le⟩
  by_contra! hlt
  exact not_isPositiveDefiniteSub_truncatedPower_of_lt_one hα hlt hPD

/-- For `α > 0`, `x ↦ (truncatedPower α x : ℂ)` belongs to $PD(\mathbb{R})$ if and only if
`1 ≤ α`. -/
theorem isNontrivialContPosDef_truncatedPower_iff {α : ℝ} (hα : 0 < α) :
    IsNontrivialContPosDef (fun x : ℝ ↦ (truncatedPower α x : ℂ)) ↔ 1 ≤ α := by
  rw [isNontrivialContPosDef_iff]
  constructor
  · rintro ⟨-, -, hPD⟩
    exact (isPositiveDefiniteSub_truncatedPower_iff hα).mp hPD
  · intro h1
    refine ⟨Complex.continuous_ofReal.comp (continuous_truncatedPower hα), fun h0 ↦ ?_,
      (isPositiveDefiniteSub_truncatedPower_iff hα).mpr h1⟩
    have hval := congr_fun h0 0
    simp only [Pi.zero_apply, truncatedPower_zero_right, Complex.ofReal_one, one_ne_zero] at hval

end TruncatedPower

/-! ### Bounded 5-component essential support and sharp root count $n^2$ -/

section Example3

/-- Explicit $5$-component bounded-support sum of $n$-th powers of shifted tent kernels `Λ₁` on
`(-15, -10) ∪ (-2π, -π) ∪ (-1, 1) ∪ (π, 2π) ∪ (10, 15)`. -/
noncomputable def exampleF1 (n : ℕ) (x : ℝ) : ℂ :=
  (truncatedPower n x : ℂ) +
    (1 / (2 : ℂ) ^ (3 * n)) *
      (((truncatedPower 1 (x - Real.pi - 1) +
          truncatedPower 1 (x - 2 * Real.pi + 1) : ℝ) : ℂ) ^ n +
       ((truncatedPower 1 (x + Real.pi + 1) +
          truncatedPower 1 (x + 2 * Real.pi - 1) : ℝ) : ℂ) ^ n) +
    (1 / (2 : ℂ) ^ (4 * n)) *
      (((truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
         truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14) : ℝ) : ℂ) ^ n +
       ((truncatedPower 1 (x + 11) + truncatedPower 1 (x + 12) +
         truncatedPower 1 (x + 13) + truncatedPower 1 (x + 14) : ℝ) : ℂ) ^ n)

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF1`. -/
theorem exampleF1_def (n : ℕ) :
    exampleF1 n = fun x ↦
      (truncatedPower n x : ℂ) +
        (1 / (2 : ℂ) ^ (3 * n)) *
          (((truncatedPower 1 (x - Real.pi - 1) +
              truncatedPower 1 (x - 2 * Real.pi + 1) : ℝ) : ℂ) ^ n +
           ((truncatedPower 1 (x + Real.pi + 1) +
              truncatedPower 1 (x + 2 * Real.pi - 1) : ℝ) : ℂ) ^ n) +
        (1 / (2 : ℂ) ^ (4 * n)) *
          (((truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
             truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14) : ℝ) : ℂ) ^ n +
           ((truncatedPower 1 (x + 11) + truncatedPower 1 (x + 12) +
             truncatedPower 1 (x + 13) + truncatedPower 1 (x + 14) : ℝ) : ℂ) ^ n) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF1`. -/
@[grind =]
theorem exampleF1_apply (n : ℕ) (x : ℝ) :
    exampleF1 n x =
      (truncatedPower n x : ℂ) +
        (1 / (2 : ℂ) ^ (3 * n)) *
          (((truncatedPower 1 (x - Real.pi - 1) +
              truncatedPower 1 (x - 2 * Real.pi + 1) : ℝ) : ℂ) ^ n +
           ((truncatedPower 1 (x + Real.pi + 1) +
              truncatedPower 1 (x + 2 * Real.pi - 1) : ℝ) : ℂ) ^ n) +
        (1 / (2 : ℂ) ^ (4 * n)) *
          (((truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
             truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14) : ℝ) : ℂ) ^ n +
           ((truncatedPower 1 (x + 11) + truncatedPower 1 (x + 12) +
             truncatedPower 1 (x + 13) + truncatedPower 1 (x + 14) : ℝ) : ℂ) ^ n) := by
  rfl

/-- Positivity characterization of the tent kernel `truncatedPower 1`. -/
theorem truncatedPower_one_pos_iff {x : ℝ} :
    0 < truncatedPower 1 x ↔ x ∈ Set.Ioo (-1) 1 := by
  rw [← support_truncatedPower zero_lt_one, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (truncatedPower_nonneg 1 x) h.symm⟩

/-- Vanishing characterization of the tent kernel `truncatedPower 1`. -/
theorem truncatedPower_one_eq_zero_iff {x : ℝ} :
    truncatedPower 1 x = 0 ↔ x ∉ Set.Ioo (-1) 1 := by
  rw [← support_truncatedPower zero_lt_one, Set.mem_ofPred_eq, not_not]

/-- Two-tent bump $v_1(x) = \Lambda_1(x - \pi - 1) + \Lambda_1(x - 2\pi + 1)$ supported on
`(π, 2π)`. -/
noncomputable def exV1 (x : ℝ) : ℝ :=
  truncatedPower 1 (x - Real.pi - 1) + truncatedPower 1 (x - 2 * Real.pi + 1)

/-- Definitional expansion of `Papers.arxiv_2210_03503.exV1`. -/
theorem exV1_def : exV1 = fun x ↦
    truncatedPower 1 (x - Real.pi - 1) + truncatedPower 1 (x - 2 * Real.pi + 1) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exV1`. -/
@[grind =]
theorem exV1_apply (x : ℝ) :
    exV1 x = truncatedPower 1 (x - Real.pi - 1) + truncatedPower 1 (x - 2 * Real.pi + 1) := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2210_03503.exV1`. -/
theorem exV1_nonneg (x : ℝ) : 0 ≤ exV1 x :=
  add_nonneg (truncatedPower_nonneg 1 _) (truncatedPower_nonneg 1 _)

/-- Positivity characterization of `Papers.arxiv_2210_03503.exV1`. -/
theorem exV1_pos_iff {x : ℝ} : 0 < exV1 x ↔ x ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  rw [exV1]
  constructor
  · intro hpos
    rcases lt_or_ge 0 (truncatedPower 1 (x - Real.pi - 1)) with h1 | h1
    · rw [truncatedPower_one_pos_iff, Set.mem_Ioo] at h1
      exact ⟨by linarith, by linarith⟩
    · have h1_eq : truncatedPower 1 (x - Real.pi - 1) = 0 :=
        le_antisymm h1 (truncatedPower_nonneg 1 _)
      have h2 : 0 < truncatedPower 1 (x - 2 * Real.pi + 1) := by linarith
      rw [truncatedPower_one_pos_iff, Set.mem_Ioo] at h2
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    rcases lt_or_ge x (Real.pi + 2) with hx1 | hx1
    · refine add_pos_of_pos_of_nonneg ?_ (truncatedPower_nonneg 1 _)
      rw [truncatedPower_one_pos_iff, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    · refine add_pos_of_nonneg_of_pos (truncatedPower_nonneg 1 _) ?_
      rw [truncatedPower_one_pos_iff, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩

/-- Vanishing of `Papers.arxiv_2210_03503.exV1` outside `(π, 2π)`. -/
theorem exV1_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo Real.pi (2 * Real.pi)) :
    exV1 x = 0 := by
  by_contra hne
  exact hx (exV1_pos_iff.mp (lt_of_le_of_ne (exV1_nonneg x) (Ne.symm hne)))

/-- Four-tent bump $v_2(x) = \sum_{s=11}^{14} \Lambda_1(x - s)$ supported on `(10, 15)`. -/
noncomputable def exV2 (x : ℝ) : ℝ :=
  truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
    truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14)

/-- Definitional expansion of `Papers.arxiv_2210_03503.exV2`. -/
theorem exV2_def : exV2 = fun x ↦
    truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
      truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exV2`. -/
@[grind =]
theorem exV2_apply (x : ℝ) :
    exV2 x = truncatedPower 1 (x - 11) + truncatedPower 1 (x - 12) +
      truncatedPower 1 (x - 13) + truncatedPower 1 (x - 14) := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2210_03503.exV2`. -/
theorem exV2_nonneg (x : ℝ) : 0 ≤ exV2 x :=
  add_nonneg (add_nonneg (add_nonneg (truncatedPower_nonneg 1 _) (truncatedPower_nonneg 1 _))
    (truncatedPower_nonneg 1 _)) (truncatedPower_nonneg 1 _)

/-- Positivity characterization of `Papers.arxiv_2210_03503.exV2`. -/
theorem exV2_pos_iff {x : ℝ} : 0 < exV2 x ↔ x ∈ Set.Ioo 10 15 := by
  rw [exV2]
  constructor
  · intro hpos
    by_contra hx
    have h1 : truncatedPower 1 (x - 11) = 0 :=
      truncatedPower_one_eq_zero_iff.mpr fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : truncatedPower 1 (x - 12) = 0 :=
      truncatedPower_one_eq_zero_iff.mpr fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have h3 : truncatedPower 1 (x - 13) = 0 :=
      truncatedPower_one_eq_zero_iff.mpr fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have h4 : truncatedPower 1 (x - 14) = 0 :=
      truncatedPower_one_eq_zero_iff.mpr fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    linarith
  · rintro ⟨hlo, hhi⟩
    rcases lt_or_ge x 12 with hx12 | hx12
    · have h1 : 0 < truncatedPower 1 (x - 11) :=
        truncatedPower_one_pos_iff.mpr ⟨by linarith, by linarith⟩
      linarith [truncatedPower_nonneg 1 (x - 12), truncatedPower_nonneg 1 (x - 13),
        truncatedPower_nonneg 1 (x - 14)]
    · rcases lt_or_ge x 13 with hx13 | hx13
      · have h2 : 0 < truncatedPower 1 (x - 12) :=
          truncatedPower_one_pos_iff.mpr ⟨by linarith, by linarith⟩
        linarith [truncatedPower_nonneg 1 (x - 11), truncatedPower_nonneg 1 (x - 13),
          truncatedPower_nonneg 1 (x - 14)]
      · rcases lt_or_ge x 14 with hx14 | hx14
        · have h3 : 0 < truncatedPower 1 (x - 13) :=
            truncatedPower_one_pos_iff.mpr ⟨by linarith, by linarith⟩
          linarith [truncatedPower_nonneg 1 (x - 11), truncatedPower_nonneg 1 (x - 12),
            truncatedPower_nonneg 1 (x - 14)]
        · have h4 : 0 < truncatedPower 1 (x - 14) :=
            truncatedPower_one_pos_iff.mpr ⟨by linarith, by linarith⟩
          linarith [truncatedPower_nonneg 1 (x - 11), truncatedPower_nonneg 1 (x - 12),
            truncatedPower_nonneg 1 (x - 13)]

/-- Vanishing of `Papers.arxiv_2210_03503.exV2` outside `(10, 15)`. -/
theorem exV2_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo 10 15) :
    exV2 x = 0 := by
  by_contra hne
  exact hx (exV2_pos_iff.mp (lt_of_le_of_ne (exV2_nonneg x) (Ne.symm hne)))

/-- Positivity characterization of `fun x ↦ exV1 (-x)`. -/
theorem exV1_neg_pos_iff {x : ℝ} :
    0 < exV1 (-x) ↔ x ∈ Set.Ioo (-2 * Real.pi) (-Real.pi) := by
  rw [exV1_pos_iff, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Positivity characterization of `fun x ↦ exV2 (-x)`. -/
theorem exV2_neg_pos_iff {x : ℝ} :
    0 < exV2 (-x) ↔ x ∈ Set.Ioo (-15) (-10) := by
  rw [exV2_pos_iff, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma exV1_neg_eq (x : ℝ) :
    exV1 (-x) = truncatedPower 1 (x + Real.pi + 1) + truncatedPower 1 (x + 2 * Real.pi - 1) := by
  rw [exV1]
  have h1 : truncatedPower 1 (-x - Real.pi - 1) = truncatedPower 1 (x + Real.pi + 1) := by
    rw [← truncatedPower_neg]
    ring_nf
  have h2 : truncatedPower 1 (-x - 2 * Real.pi + 1) = truncatedPower 1 (x + 2 * Real.pi - 1) := by
    rw [← truncatedPower_neg]
    ring_nf
  rw [h1, h2]

private lemma exV2_neg_eq (x : ℝ) :
    exV2 (-x) = truncatedPower 1 (x + 11) + truncatedPower 1 (x + 12) +
      truncatedPower 1 (x + 13) + truncatedPower 1 (x + 14) := by
  rw [exV2]
  have h1 : truncatedPower 1 (-x - 11) = truncatedPower 1 (x + 11) := by
    rw [← truncatedPower_neg]; ring_nf
  have h2 : truncatedPower 1 (-x - 12) = truncatedPower 1 (x + 12) := by
    rw [← truncatedPower_neg]; ring_nf
  have h3 : truncatedPower 1 (-x - 13) = truncatedPower 1 (x + 13) := by
    rw [← truncatedPower_neg]; ring_nf
  have h4 : truncatedPower 1 (-x - 14) = truncatedPower 1 (x + 14) := by
    rw [← truncatedPower_neg]; ring_nf
  rw [h1, h2, h3, h4]

/-- Decomposition of `exampleF1 n x` into powers of `Λ₁`, `exV1`, and `exV2`. -/
theorem exampleF1_eq_sum (n : ℕ) (x : ℝ) :
    exampleF1 n x =
      (truncatedPower 1 x : ℂ) ^ n +
        (1 / 8 : ℂ) ^ n * ((exV1 x : ℂ) ^ n + (exV1 (-x) : ℂ) ^ n) +
        (1 / 16 : ℂ) ^ n * ((exV2 x : ℂ) ^ n + (exV2 (-x) : ℂ) ^ n) := by
  rw [exampleF1_apply, truncatedPower_natCast n x, Complex.ofReal_pow, ← exV1_neg_eq x,
    ← exV2_neg_eq x]
  simp only [exV1, exV2, Complex.ofReal_add]
  have hpow3 : (1 / (2 : ℂ) ^ (3 * n)) = (1 / 8 : ℂ) ^ n := by
    rw [one_div, one_div, inv_pow, pow_mul]
    norm_num
  have hpow4 : (1 / (2 : ℂ) ^ (4 * n)) = (1 / 16 : ℂ) ^ n := by
    rw [one_div, one_div, inv_pow, pow_mul]
    norm_num
  rw [hpow3, hpow4]

/-- For `2 ≤ n`, the essential support of `exampleF1 n` is the union of five disjoint open
intervals `(-15, -10) ∪ (-2π, -π) ∪ (-1, 1) ∪ (π, 2π) ∪ (10, 15)`. -/
theorem essentialSupport_exampleF1 {n : ℕ} (hn : 2 ≤ n) :
    essentialSupport (exampleF1 n) =
      Set.Ioo (-15) (-10) ∪ Set.Ioo (-2 * Real.pi) (-Real.pi) ∪
        Set.Ioo (-1) 1 ∪ Set.Ioo Real.pi (2 * Real.pi) ∪ Set.Ioo 10 15 := by
  have hn0 : n ≠ 0 := by omega
  ext x
  rw [mem_essentialSupport_iff, exampleF1_eq_sum n x]
  have hre :
      ((truncatedPower 1 x : ℂ) ^ n +
        (1 / 8 : ℂ) ^ n * ((exV1 x : ℂ) ^ n + (exV1 (-x) : ℂ) ^ n) +
        (1 / 16 : ℂ) ^ n * ((exV2 x : ℂ) ^ n + (exV2 (-x) : ℂ) ^ n)) =
      (((truncatedPower 1 x ^ n +
        (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
        (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hre, Complex.ofReal_ne_zero]
  have hsum_pos_iff :
      truncatedPower 1 x ^ n +
        (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
        (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) ≠ 0 ↔
      0 < truncatedPower 1 x ∨ 0 < exV1 x ∨ 0 < exV1 (-x) ∨ 0 < exV2 x ∨ 0 < exV2 (-x) := by
    have ht0 : 0 ≤ truncatedPower 1 x ^ n := pow_nonneg (truncatedPower_nonneg 1 x) n
    have hv1p : 0 ≤ (1 / 8 : ℝ) ^ n * exV1 x ^ n :=
      mul_nonneg (by positivity) (pow_nonneg (exV1_nonneg x) n)
    have hv1n : 0 ≤ (1 / 8 : ℝ) ^ n * exV1 (-x) ^ n :=
      mul_nonneg (by positivity) (pow_nonneg (exV1_nonneg (-x)) n)
    have hv2p : 0 ≤ (1 / 16 : ℝ) ^ n * exV2 x ^ n :=
      mul_nonneg (by positivity) (pow_nonneg (exV2_nonneg x) n)
    have hv2n : 0 ≤ (1 / 16 : ℝ) ^ n * exV2 (-x) ^ n :=
      mul_nonneg (by positivity) (pow_nonneg (exV2_nonneg (-x)) n)
    have hnonneg : 0 ≤ truncatedPower 1 x ^ n +
        (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
        (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) := by
      linarith
    constructor
    · intro hne
      have hpos := lt_of_le_of_ne hnonneg hne.symm
      by_contra hnone
      simp only [not_or, not_lt] at hnone
      have e0 : truncatedPower 1 x = 0 := le_antisymm hnone.1 (truncatedPower_nonneg 1 x)
      have e1 : exV1 x = 0 := le_antisymm hnone.2.1 (exV1_nonneg x)
      have e2 : exV1 (-x) = 0 := le_antisymm hnone.2.2.1 (exV1_nonneg (-x))
      have e3 : exV2 x = 0 := le_antisymm hnone.2.2.2.1 (exV2_nonneg x)
      have e4 : exV2 (-x) = 0 := le_antisymm hnone.2.2.2.2 (exV2_nonneg (-x))
      simp [e0, e1, e2, e3, e4, hn0] at hpos
    · rintro (h | h | h | h | h)
      · exact ne_of_gt (by linarith [pow_pos h n])
      · have hpos : 0 < (1 / 8 : ℝ) ^ n * exV1 x ^ n := mul_pos (by positivity) (pow_pos h n)
        exact ne_of_gt (by linarith)
      · have hpos : 0 < (1 / 8 : ℝ) ^ n * exV1 (-x) ^ n := mul_pos (by positivity) (pow_pos h n)
        exact ne_of_gt (by linarith)
      · have hpos : 0 < (1 / 16 : ℝ) ^ n * exV2 x ^ n := mul_pos (by positivity) (pow_pos h n)
        exact ne_of_gt (by linarith)
      · have hpos : 0 < (1 / 16 : ℝ) ^ n * exV2 (-x) ^ n :=
          mul_pos (by positivity) (pow_pos h n)
        exact ne_of_gt (by linarith)
  rw [hsum_pos_iff, truncatedPower_one_pos_iff, exV1_pos_iff, exV1_neg_pos_iff,
    exV2_pos_iff, exV2_neg_pos_iff]
  simp only [Set.mem_union]
  tauto

/-- Component count of the essential support of `exampleF1 n` for `2 ≤ n` is `5`. -/
theorem compCount_essentialSupport_exampleF1 {n : ℕ} (hn : 2 ≤ n) :
    compCount (essentialSupport (exampleF1 n)) = 5 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let I : Fin 5 → Set ℝ := ![
    Set.Ioo (-15) (-10),
    Set.Ioo (-2 * Real.pi) (-Real.pi),
    Set.Ioo (-1) 1,
    Set.Ioo Real.pi (2 * Real.pi),
    Set.Ioo 10 15
  ]
  have hS_eq : essentialSupport (exampleF1 n) = ⋃ i, I i := by
    rw [essentialSupport_exampleF1 hn]
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, I, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_union]
    tauto
  have hconn : ∀ i : Fin 5, IsConnected (I i) := by
    intro i
    fin_cases i
    · exact isConnected_Ioo (by norm_num)
    · exact isConnected_Ioo (by linarith)
    · exact isConnected_Ioo (by norm_num)
    · exact isConnected_Ioo (by linarith)
    · exact isConnected_Ioo (by norm_num)
  have hopen : ∀ i : Fin 5, IsOpen (I i) := by
    intro i
    fin_cases i <;> exact isOpen_Ioo
  have hfront_pt : ∀ (i : Fin 5) {z : ℝ}, z ∈ frontier (I i) →
      ∀ j : Fin 5, z ∉ I j := by
    have hlt1 : (-2 : ℝ) * Real.pi < -Real.pi := by linarith
    have hlt2 : Real.pi < 2 * Real.pi := by linarith
    intro i z hz j hj
    have hsub : z = -15 ∨ z = -10 ∨ z = -2 * Real.pi ∨ z = -Real.pi ∨
        z = -1 ∨ z = 1 ∨ z = Real.pi ∨ z = 2 * Real.pi ∨ z = 10 ∨ z = 15 := by
      fin_cases i <;> dsimp [I] at hz
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo hlt1] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo hlt2] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
    fin_cases j <;> dsimp [I] at hj <;> rw [Set.mem_Ioo] at hj <;>
      rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hdisj : Pairwise fun i j : Fin 5 ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> dsimp [I] at hxi hxj
    · exact hij rfl
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · exact hij rfl
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · exact hij rfl
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · exact hij rfl
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · simp only [Set.mem_Ioo] at hxi hxj; linarith
    · exact hij rfl
  have hfront : ∀ i : Fin 5, Disjoint (frontier (I i)) (⋃ j, I j) := by
    intro i
    rw [Set.disjoint_left]
    intro z hz hU
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    exact hfront_pt i hz j hj
  rw [hS_eq, compCount_iUnion_of_disjoint_frontier hconn hopen hdisj hfront,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num

/-- Phase-indexed `n`-th root family `(p₁, p₂) : ZMod n × ZMod n` for
`Papers.arxiv_2210_03503.exampleF1`. -/
noncomputable def exampleF1Root (n : ℕ) (p : ZMod n × ZMod n) (x : ℝ) : ℂ :=
  (truncatedPower 1 x : ℂ) +
    (1 / 8 : ℂ) * (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
    (1 / 16 : ℂ) * (unitPhase n p.2 * (exV2 x : ℂ) + conj (unitPhase n p.2) * (exV2 (-x) : ℂ))

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF1Root`. -/
theorem exampleF1Root_def (n : ℕ) (p : ZMod n × ZMod n) :
    exampleF1Root n p = fun x ↦
      (truncatedPower 1 x : ℂ) +
        (1 / 8 : ℂ) *
          (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
        (1 / 16 : ℂ) *
          (unitPhase n p.2 * (exV2 x : ℂ) + conj (unitPhase n p.2) * (exV2 (-x) : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF1Root`. -/
@[grind =]
theorem exampleF1Root_apply (n : ℕ) (p : ZMod n × ZMod n) (x : ℝ) :
    exampleF1Root n p x =
      (truncatedPower 1 x : ℂ) +
        (1 / 8 : ℂ) *
          (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
        (1 / 16 : ℂ) *
          (unitPhase n p.2 * (exV2 x : ℂ) + conj (unitPhase n p.2) * (exV2 (-x) : ℂ)) := by
  rfl

private lemma exampleF1Root_continuous (n : ℕ) (p : ZMod n × ZMod n) :
    Continuous (exampleF1Root n p) := by
  have h1 : Continuous (fun x : ℝ ↦ (truncatedPower 1 x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_truncatedPower zero_lt_one)
  have h2 : Continuous (fun x : ℝ ↦ (exV1 x : ℂ)) := by
    unfold exV1
    simp_rw [Complex.ofReal_add]
    exact (h1.comp (by fun_prop)).add (h1.comp (by fun_prop))
  have h3 : Continuous (fun x : ℝ ↦ (exV2 x : ℂ)) := by
    unfold exV2
    simp_rw [Complex.ofReal_add]
    exact (((h1.comp (by fun_prop)).add (h1.comp (by fun_prop))).add
      (h1.comp (by fun_prop))).add (h1.comp (by fun_prop))
  exact (h1.add (continuous_const.mul ((continuous_const.mul h2).add
    (continuous_const.mul (h2.comp continuous_neg))))).add
    (continuous_const.mul ((continuous_const.mul h3).add
    (continuous_const.mul (h3.comp continuous_neg))))

/-- Positive definiteness of each `exampleF1Root n p`. -/
theorem exampleF1Root_isPositiveDefiniteSub (n : ℕ) (p : ZMod n × ZMod n) :
    IsPositiveDefiniteSub (exampleF1Root n p) := by
  have hΛ : IsPositiveDefiniteSub (fun x : ℝ ↦ (truncatedPower 1 x : ℂ)) :=
    (isPositiveDefiniteSub_truncatedPower_iff zero_lt_one).mpr le_rfl
  have hterm : ∀ (τ : ℝ) (z : ℂ), ‖z‖ = 1 →
      IsPositiveDefiniteSub (fun x : ℝ ↦
        2 * (truncatedPower 1 x : ℂ) + z * (truncatedPower 1 (x - τ) : ℂ) +
          conj z * (truncatedPower 1 (x + τ) : ℂ)) := by
    intro τ z hz
    simpa [truncatedPower_neg, sub_eq_add_neg] using
      isPositiveDefiniteSub_two_mul_add_unit_shift hΛ τ hz
  have hsum_eq :
      exampleF1Root n p = fun x : ℝ ↦
        (1 / 8 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.1 * (truncatedPower 1 (x - (Real.pi + 1)) : ℂ) +
            conj (unitPhase n p.1) * (truncatedPower 1 (x + (Real.pi + 1)) : ℂ)) +
        (1 / 8 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.1 * (truncatedPower 1 (x - (2 * Real.pi - 1)) : ℂ) +
            conj (unitPhase n p.1) * (truncatedPower 1 (x + (2 * Real.pi - 1)) : ℂ)) +
        (1 / 16 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.2 * (truncatedPower 1 (x - 11) : ℂ) +
            conj (unitPhase n p.2) * (truncatedPower 1 (x + 11) : ℂ)) +
        (1 / 16 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.2 * (truncatedPower 1 (x - 12) : ℂ) +
            conj (unitPhase n p.2) * (truncatedPower 1 (x + 12) : ℂ)) +
        (1 / 16 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.2 * (truncatedPower 1 (x - 13) : ℂ) +
            conj (unitPhase n p.2) * (truncatedPower 1 (x + 13) : ℂ)) +
        (1 / 16 : ℂ) *
          (2 * (truncatedPower 1 x : ℂ) +
            unitPhase n p.2 * (truncatedPower 1 (x - 14) : ℂ) +
            conj (unitPhase n p.2) * (truncatedPower 1 (x + 14) : ℂ)) := by
    ext x
    simp only [exampleF1Root, exV1, exV2, Complex.ofReal_add]
    have e1 : x - (Real.pi + 1) = x - Real.pi - 1 := by ring
    have e2 : x - (2 * Real.pi - 1) = x - 2 * Real.pi + 1 := by ring
    have e3 : x + (Real.pi + 1) = x + Real.pi + 1 := by ring
    have e4 : x + (2 * Real.pi - 1) = x + 2 * Real.pi - 1 := by ring
    have e5 : -x - Real.pi - 1 = -(x + Real.pi + 1) := by ring
    have e6 : -x - 2 * Real.pi + 1 = -(x + 2 * Real.pi - 1) := by ring
    have e7 : -x - 11 = -(x + 11) := by ring
    have e8 : -x - 12 = -(x + 12) := by ring
    have e9 : -x - 13 = -(x + 13) := by ring
    have e10 : -x - 14 = -(x + 14) := by ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      truncatedPower_neg, truncatedPower_neg, truncatedPower_neg,
      truncatedPower_neg, truncatedPower_neg, truncatedPower_neg]
    ring
  rw [hsum_eq]
  have h8 : (0 : ℂ) ≤ (1 / 8 : ℂ) := by
    rw [show (1 / 8 : ℂ) = (((1 / 8 : ℝ) : ℂ)) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  have h16 : (0 : ℂ) ≤ (1 / 16 : ℂ) := by
    rw [show (1 / 16 : ℂ) = (((1 / 16 : ℝ) : ℂ)) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  exact ((((((hterm _ _ (norm_unitPhase n p.1)).const_mul h8).add
    ((hterm _ _ (norm_unitPhase n p.1)).const_mul h8)).add
    ((hterm _ _ (norm_unitPhase n p.2)).const_mul h16)).add
    ((hterm _ _ (norm_unitPhase n p.2)).const_mul h16)).add
    ((hterm _ _ (norm_unitPhase n p.2)).const_mul h16)).add
    ((hterm _ _ (norm_unitPhase n p.2)).const_mul h16)

private lemma exampleF1Root_pow {n : ℕ} (hn : n ≠ 0) (p : ZMod n × ZMod n) :
    exampleF1Root n p ^ n = exampleF1 n := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  ext x
  change (exampleF1Root n p x) ^ n = exampleF1 n x
  rw [exampleF1Root, exampleF1_eq_sum n x]
  by_cases hx0 : x ∈ Set.Ioo (-1) 1
  · have hv1p : exV1 x = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx0.2, h.1])
    have hv1n : exV1 (-x) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx0.1, h.1])
    have hv2p : exV2 x = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx0.2, h.1])
    have hv2n : exV2 (-x) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx0.1, h.1])
    simp [hv1p, hv1n, hv2p, hv2n, hn]
  · have ht0 : truncatedPower 1 x = 0 := truncatedPower_one_eq_zero_iff.mpr hx0
    by_cases hx1 : x ∈ Set.Ioo Real.pi (2 * Real.pi)
    · have hv1n : exV1 (-x) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx1.1, h.1])
      have hv2p : exV2 x = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1.2, h.1])
      have hv2n : exV2 (-x) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1.1, h.1])
      simp only [ht0, Complex.ofReal_zero, hv1n, hv2p, hv2n, mul_zero, add_zero, zero_add,
        zero_pow hn]
      rw [mul_pow, mul_pow, unitPhase_pow hn p.1, one_mul]
    · have hv1p : exV1 x = 0 := exV1_eq_zero_of_notMem hx1
      by_cases hx1n : -x ∈ Set.Ioo Real.pi (2 * Real.pi)
      · have hv2p : exV2 x = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1n.1, h.1])
        have hv2n : exV2 (-x) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1n.2, h.1])
        simp only [ht0, Complex.ofReal_zero, hv1p, hv2p, hv2n, mul_zero, zero_add, add_zero,
          zero_pow hn]
        rw [mul_pow, mul_pow, ← map_pow, unitPhase_pow hn p.1, map_one, one_mul]
      · have hv1n : exV1 (-x) = 0 := exV1_eq_zero_of_notMem hx1n
        by_cases hx2 : x ∈ Set.Ioo 10 15
        · have hv2n : exV2 (-x) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx2.1, h.1])
          simp only [ht0, Complex.ofReal_zero, hv1p, hv1n, hv2n, mul_zero, add_zero, zero_add,
            zero_pow hn]
          rw [mul_pow, mul_pow, unitPhase_pow hn p.2, one_mul]
        · have hv2p : exV2 x = 0 := exV2_eq_zero_of_notMem hx2
          by_cases hx2n : -x ∈ Set.Ioo 10 15
          · simp only [ht0, Complex.ofReal_zero, hv1p, hv1n, hv2p, mul_zero, zero_add, add_zero,
              zero_pow hn]
            rw [mul_pow, mul_pow, ← map_pow, unitPhase_pow hn p.2, map_one, one_mul]
          · have hv2n : exV2 (-x) = 0 := exV2_eq_zero_of_notMem hx2n
            simp [ht0, hv1p, hv1n, hv2p, hv2n, hn]

/-- For `n ≠ 0` and any phase pair `p : ZMod n × ZMod n`, `exampleF1Root n p` is an `n`-th
positive-definite root of `exampleF1 n`. -/
theorem exampleF1Root_mem_posDefRoots {n : ℕ} (hn : n ≠ 0) (p : ZMod n × ZMod n) :
    exampleF1Root n p ∈ posDefRoots n (exampleF1 n) := by
  rw [mem_posDefRoots_iff, isNontrivialContPosDef_iff]
  refine ⟨⟨exampleF1Root_continuous n p, fun h0 ↦ ?_, exampleF1Root_isPositiveDefiniteSub n p⟩,
    exampleF1Root_pow hn p⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hz := congr_fun h0 0
  have hv1 : exV1 0 = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2 : exV2 0 = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  simp [exampleF1Root, hv1, hv2] at hz

/-- For `n ≠ 0`, `exampleF1Root n` is injective on `ZMod n × ZMod n`. -/
theorem exampleF1Root_injective {n : ℕ} [NeZero n] :
    Function.Injective (exampleF1Root n) := by
  intro p q hpq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hval₁ := congr_fun hpq (Real.pi + 1)
  have ht₁ : truncatedPower 1 (Real.pi + 1) = 0 :=
    truncatedPower_one_eq_zero_iff.mpr fun h ↦ by linarith [h.2]
  have hv1p₁ : exV1 (Real.pi + 1) ≠ 0 :=
    (exV1_pos_iff.mpr ⟨by linarith, by linarith⟩).ne'
  have hv1n₁ : exV1 (-(Real.pi + 1)) = 0 :=
    exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2p₁ : exV2 (Real.pi + 1) = 0 :=
    exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2n₁ : exV2 (-(Real.pi + 1)) = 0 :=
    exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  simp only [exampleF1Root, ht₁, hv1n₁, hv2p₁, hv2n₁, Complex.ofReal_zero, mul_zero,
    add_zero, zero_add] at hval₁
  have h8 : (1 / 8 : ℂ) ≠ 0 := by norm_num
  have hp1 : unitPhase n p.1 = unitPhase n q.1 := by
    have hmul := mul_left_cancel₀ h8 hval₁
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv1p₁) hmul
  have hval₂ := congr_fun hpq 11
  have ht₂ : truncatedPower 1 11 = 0 :=
    truncatedPower_one_eq_zero_iff.mpr fun h ↦ by linarith [h.2]
  have hv1p₂ : exV1 11 = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.2])
  have hv1n₂ : exV1 (-11) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2p₂ : exV2 11 ≠ 0 := (exV2_pos_iff.mpr ⟨by norm_num, by norm_num⟩).ne'
  have hv2n₂ : exV2 (-11) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  simp only [exampleF1Root, ht₂, hv1p₂, hv1n₂, hv2n₂, Complex.ofReal_zero, mul_zero,
    add_zero, zero_add] at hval₂
  have h16 : (1 / 16 : ℂ) ≠ 0 := by norm_num
  have hp2 : unitPhase n p.2 = unitPhase n q.2 := by
    have hmul := mul_left_cancel₀ h16 hval₂
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv2p₂) hmul
  exact Prod.ext (unitPhase_injective hp1) (unitPhase_injective hp2)

/-- For `n ≥ 2`, `exampleF1 n` is `n`-divisible in $PD(\mathbb{R})$. -/
theorem isNDivisiblePosDef_exampleF1 {n : ℕ} (hn : 2 ≤ n) :
    IsNDivisiblePosDef n (exampleF1 n) := by
  have hn0 : n ≠ 0 := by omega
  have hmem := mem_posDefRoots_iff.mp (exampleF1Root_mem_posDefRoots hn0 (0, 0))
  exact isNDivisiblePosDef_iff_exists.mpr ⟨exampleF1Root n (0, 0), hmem.1, hmem.2⟩

/-- For `n ≥ 2`, the family of `n`-th positive-definite roots of `exampleF1 n` has cardinality
`n ^ 2`. -/
theorem card_posDefRoots_exampleF1 {n : ℕ} (hn : 2 ≤ n) :
    (posDefRoots n (exampleF1 n)).encard = (n : ℕ∞) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have hle : (posDefRoots n (exampleF1 n)).encard ≤ (n : ℕ∞) ^ 2 := by
    have hcomp : compCount (essentialSupport (exampleF1 n)) = ((2 * 3 - 1 : ℕ) : ℕ∞) := by
      rw [compCount_essentialSupport_exampleF1 hn]
      norm_num
    simpa using card_posDefRoots_le hn (show 1 ≤ 3 by norm_num)
      (isNDivisiblePosDef_exampleF1 hn) hcomp
  have hge : (n : ℕ∞) ^ 2 ≤ (posDefRoots n (exampleF1 n)).encard := by
    have hinj : Function.Injective
        (fun p : ZMod n × ZMod n ↦ (⟨exampleF1Root n p, exampleF1Root_mem_posDefRoots hn0 p⟩ :
          posDefRoots n (exampleF1 n))) := by
      intro p q h
      exact exampleF1Root_injective (congrArg Subtype.val h)
    have hcard := ENat.card_le_card_of_injective hinj
    rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card,
      Nat.cast_mul, ← sq] at hcard
    exact hcard
  exact le_antisymm hle hge

/-- For `n ≥ 2`, the root count of `exampleF1 n` is not `n ^ 5`. -/
theorem card_posDefRoots_exampleF1_ne {n : ℕ} (hn : 2 ≤ n) :
    (posDefRoots n (exampleF1 n)).encard ≠ (n : ℕ∞) ^ 5 := by
  rw [card_posDefRoots_exampleF1 hn]
  intro h
  have hnat : n ^ 2 = n ^ 5 := by exact_mod_cast h
  have hlt : n ^ 2 < n ^ 5 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end Example3

/-! ### Infinite divisibility implies nonvanishing and unique $n$-th roots -/

section InfiniteDivisibility

private lemma one_sub_re_two_mul_le {ψ : ℝ → ℂ} (hψ : IsPositiveDefiniteSub ψ)
    (h0 : ψ 0 = 1) (s : ℝ) :
    1 - (ψ (2 * s)).re ≤ 4 * (1 - (ψ s).re) := by
  let c : Fin 3 → ℂ := ![(1 : ℂ), -2, 1]
  let v : Fin 3 → ℝ := ![0, s, 2 * s]
  have hquad := (Complex.nonneg_iff.mp (hψ.sum_nonneg c v)).1
  have hsym : ∀ t : ℝ, (ψ (-t)).re = (ψ t).re := fun t ↦ by
    rw [hψ.map_neg, Complex.conj_re]
  have him : ∀ t : ℝ, (ψ (-t)).im = -(ψ t).im := fun t ↦ by
    rw [hψ.map_neg, Complex.conj_im]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    c, v, sub_self, zero_sub, sub_zero, show s - 2 * s = -s by ring,
    show 2 * s - s = s by ring, show (0 : ℝ) - 2 * s = -(2 * s) by ring, h0,
    map_one, map_neg, map_ofNat, Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im] at hquad
  simp only [Complex.re_ofNat, Complex.im_ofNat, hsym s, hsym (2 * s), him s, him (2 * s)] at hquad
  linarith

private lemma one_sub_re_two_pow_mul_le {ψ : ℝ → ℂ} (hψ : IsPositiveDefiniteSub ψ)
    (h0 : ψ 0 = 1) (s : ℝ) (m : ℕ) :
    1 - (ψ (2 ^ m * s)).re ≤ 4 ^ m * (1 - (ψ s).re) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, pow_succ']
    have hstep := one_sub_re_two_mul_le hψ h0 (2 ^ m * s)
    nlinarith [show (0 : ℝ) ≤ 4 by norm_num]

private lemma subsingleton_on_Icc_of_pow_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {φ ψ : ℝ → ℂ} (hφ_cont : ContinuousOn φ (Set.Icc 0 a))
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 a))
    (hφ_ne : ∀ x ∈ Set.Icc 0 a, φ x ≠ 0)
    (hpow : ∀ x ∈ Set.Icc 0 a, ψ x ^ n = φ x ^ n)
    (h0 : ψ 0 = φ 0) :
    ∀ x ∈ Set.Icc 0 a, ψ x = φ x := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have hratio_cont : ContinuousOn (fun x ↦ ψ x / φ x) (Set.Icc 0 a) :=
    hψ_cont.div hφ_cont hφ_ne
  have hratio_pow : ∀ x ∈ Set.Icc 0 a, (ψ x / φ x) ^ n = 1 := fun x hx ↦ by
    rw [div_pow, hpow x hx, div_self (pow_ne_zero n (hφ_ne x hx))]
  have hsub_range : (fun x ↦ ψ x / φ x) '' Set.Icc 0 a ⊆
      ((Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · simp [Polynomial.IsRoot, hratio_pow x hx]
    · exact Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  have hfin : ((fun x ↦ ψ x / φ x) '' Set.Icc 0 a).Finite :=
    Finset.finite_toSet _ |>.subset hsub_range
  have hconn : IsPreconnected ((fun x ↦ ψ x / φ x) '' Set.Icc 0 a) :=
    (isConnected_Icc ha).isPreconnected.image _ hratio_cont
  have hss : ((fun x ↦ ψ x / φ x) '' Set.Icc 0 a).Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    by_contra hne
    have hU : IsOpen (({z₁} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
    have hV : IsOpen (((fun x ↦ ψ x / φ x) '' Set.Icc 0 a \ {z₁})ᶜ) :=
      hfin.sdiff.isClosed.isOpen_compl
    have hcov : (fun x ↦ ψ x / φ x) '' Set.Icc 0 a ⊆
        ({z₁} : Set ℂ)ᶜ ∪ ((fun x ↦ ψ x / φ x) '' Set.Icc 0 a \ {z₁})ᶜ := fun z _ ↦ by
      by_cases hz : z = z₁
      · exact Or.inr fun h ↦ h.2 hz
      · exact Or.inl hz
    obtain ⟨z, hzI, hzne, hznot⟩ := hconn _ _ hU hV hcov
      ⟨z₂, hz₂, Ne.symm hne⟩ ⟨z₁, hz₁, fun h ↦ h.2 rfl⟩
    exact hznot ⟨hzI, hzne⟩
  intro x hx
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_rfl, ha⟩
  have hq : ψ x / φ x = ψ 0 / φ 0 := hss ⟨x, hx, rfl⟩ ⟨0, h0_mem, rfl⟩
  rw [h0, div_self (hφ_ne 0 h0_mem)] at hq
  exact (div_eq_one_iff_eq (hφ_ne x hx)).mp hq

/-- Every infinitely divisible function in $PD_\infty(\mathbb{R})$ is nowhere vanishing on `ℝ`. -/
theorem essentialSupport_eq_univ_of_isInfDivisiblePosDef {f : ℝ → ℂ}
    (hf : IsInfDivisiblePosDef f) : essentialSupport f = Set.univ := by
  by_contra hne
  have hex : ∃ t : ℝ, f t = 0 := by
    by_contra hno
    apply hne
    ext x
    simp only [mem_essentialSupport_iff, Set.mem_univ, iff_true]
    exact fun h ↦ hno ⟨x, h⟩
  obtain ⟨t, ht⟩ := hex
  let c₀ : ℝ := (f 0).re
  have hc₀ : 0 < c₀ := hf.isNontrivialContPosDef.map_zero_re_pos
  let F : ℝ → ℂ := fun x ↦ (c₀⁻¹ : ℂ) * f x
  have hF0 : F 0 = 1 := hf.isNontrivialContPosDef.isPositiveDefiniteSub.normalize_apply_zero
    hf.isNontrivialContPosDef.map_zero_ne_zero
  have hF_cont : Continuous F := continuous_const.mul hf.isNontrivialContPosDef.continuous
  have hF_neg : ∀ x : ℝ, F (-x) = conj (F x) := fun x ↦ by
    dsimp [F]
    rw [hf.isNontrivialContPosDef.map_neg x, map_mul]
    simp
  let Z : Set ℝ := {s : ℝ | 0 ≤ s ∧ F s = 0}
  have hZ_nonempty : Z.Nonempty := by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact ⟨t, ht0, by simp [F, ht]⟩
    · refine ⟨-t, by linarith, ?_⟩
      rw [hF_neg]
      simp [F, ht]
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.inter (isClosed_singleton.preimage hF_cont)
  have hZ_bdd : BddBelow Z := ⟨0, fun s hs ↦ hs.1⟩
  let x₀ : ℝ := sInf Z
  have hx₀_mem : x₀ ∈ Z := hZ_closed.csInf_mem hZ_nonempty hZ_bdd
  have hx₀_pos : 0 < x₀ := by
    refine lt_of_le_of_ne hx₀_mem.1 ?_
    rintro h0
    have hz : F 0 = 0 := h0 ▸ hx₀_mem.2
    rw [hF0] at hz
    exact one_ne_zero hz
  have hF_re_cont : ContinuousAt (fun x : ℝ ↦ (F x).re) 0 :=
    Complex.continuous_re.continuousAt.comp hF_cont.continuousAt
  have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 (F 0).re :=
    isOpen_Ioi.mem_nhds (by rw [hF0, Complex.one_re]; exact zero_lt_one)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hF_re_cont.preimage_mem_nhds hnhds)
  obtain ⟨m : ℕ, hm⟩ : ∃ m : ℕ, x₀ / 2 ^ m < δ := by
    have hlim : Tendsto (fun m : ℕ ↦ x₀ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim δ hδ_pos
    have hm' := hM M le_rfl
    refine ⟨M, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm'
    simpa [div_eq_mul_inv, one_div, inv_pow] using hm'
  let s₀ : ℝ := x₀ / 2 ^ m
  have hs₀_pos : 0 < s₀ := div_pos hx₀_pos (by positivity)
  have hI_re_pos : ∀ x ∈ Set.Icc 0 s₀, 0 < (F x).re := fun x hx ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hm
  have hI_slit : ∀ x ∈ Set.Icc 0 s₀, F x ∈ Complex.slitPlane := fun x hx ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hI_re_pos x hx))
  let φ : ℕ → ℝ → ℂ := fun n x ↦ Complex.exp (Complex.log (F x) / (n : ℂ))
  have hφ_tendsto : Tendsto (fun n : ℕ ↦ φ n s₀) atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ Complex.log (F s₀) / (n : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Complex.log (F s₀))
    have hcexp : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.log (F s₀) / (n : ℂ))) atTop
        (𝓝 (Complex.exp 0)) :=
      Complex.continuous_exp.continuousAt.tendsto.comp harg
    simpa [φ, Complex.exp_zero] using hcexp
  have hφ_re_tendsto : Tendsto (fun n : ℕ ↦ 4 ^ m * (1 - (φ n s₀).re)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (φ n s₀).re) atTop (𝓝 (1 : ℝ)) := by
      have hc := Complex.continuous_re.continuousAt.tendsto.comp hφ_tendsto
      simpa [Function.comp_def] using hc
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (φ n s₀).re) atTop (𝓝 (1 - 1 : ℝ)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at h2
    simpa using (tendsto_const_nhds (x := (4 : ℝ) ^ m)).mul h2
  obtain ⟨N : ℕ, hN⟩ := Metric.tendsto_atTop.mp hφ_re_tendsto (1 / 2) (by norm_num)
  let n : ℕ := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hN_le : N ≤ n := le_max_left N 2
  have hbound : 4 ^ m * (1 - (φ n s₀).re) < 1 / 2 := by
    have hd := hN n hN_le
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    exact hd.2
  have hndiv := hf.isNDivisiblePosDef hn2
  obtain ⟨g, hg⟩ := hndiv.posDefRoots_nonempty
  have hg_mem := mem_posDefRoots_iff.mp hg
  let cₙ : ℝ := (g 0).re
  have hcₙ_pos : 0 < cₙ := hg_mem.1.map_zero_re_pos
  let ψ : ℝ → ℂ := fun x ↦ (cₙ⁻¹ : ℂ) * g x
  have hψ0 : ψ 0 = 1 := hg_mem.1.isPositiveDefiniteSub.normalize_apply_zero
    hg_mem.1.map_zero_ne_zero
  have hψ_pd : IsPositiveDefiniteSub ψ := hg_mem.1.isPositiveDefiniteSub.normalize
  have hψ_cont : Continuous ψ := continuous_const.mul hg_mem.1.continuous
  have hcₙ_pow : cₙ ^ n = c₀ := by
    have h0 : g 0 ^ n = f 0 := congr_fun hg_mem.2 0
    rw [hg_mem.1.map_zero_eq_ofReal_re, hf.isNontrivialContPosDef.map_zero_eq_ofReal_re] at h0
    exact_mod_cast h0
  have hψ_pow : ∀ x : ℝ, ψ x ^ n = F x := fun x ↦ by
    dsimp [ψ, F]
    have hx : g x ^ n = f x := congr_fun hg_mem.2 x
    rw [mul_pow, hx]
    congr 1
    norm_cast
    rw [inv_pow, hcₙ_pow]
  have hφ_cont : ContinuousOn (φ n) (Set.Icc 0 s₀) := by
    refine ContinuousOn.cexp (ContinuousOn.div_const ?_ _)
    exact ContinuousOn.clog hF_cont.continuousOn hI_slit
  have hφ_ne : ∀ x ∈ Set.Icc 0 s₀, φ n x ≠ 0 := fun x _ ↦ Complex.exp_ne_zero _
  have hφ_pow : ∀ x ∈ Set.Icc 0 s₀, φ n x ^ n = F x := fun x hx ↦ by
    dsimp [φ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_log (Complex.slitPlane_ne_zero (hI_slit x hx))]
  have hφ0 : φ n 0 = 1 := by
    dsimp [φ]
    rw [hF0, Complex.log_one, zero_div, Complex.exp_zero]
  have heq_s₀ : ψ s₀ = φ n s₀ := subsingleton_on_Icc_of_pow_eq hn2 hs₀_pos.le
    hφ_cont hψ_cont.continuousOn hφ_ne
    (fun x hx ↦ (hψ_pow x).trans (hφ_pow x hx).symm)
    (hψ0.trans hφ0.symm) s₀ ⟨hs₀_pos.le, le_rfl⟩
  have hψ_x₀ : ψ x₀ = 0 := by
    have hp := hψ_pow x₀
    rw [hx₀_mem.2] at hp
    exact pow_eq_zero_iff (by omega) |>.mp hp
  have hineq := one_sub_re_two_pow_mul_le hψ_pd hψ0 s₀ m
  have hmul_eq : 2 ^ m * s₀ = x₀ := by
    dsimp [s₀]
    field_simp
  rw [hmul_eq, hψ_x₀, Complex.zero_re, sub_zero, heq_s₀] at hineq
  linarith

/-- For an infinitely divisible positive-definite function `f` and any `n ≥ 2`, `posDefRoots n f`
has cardinality `1`. -/
theorem card_posDefRoots_eq_one_of_isInfDivisiblePosDef {f : ℝ → ℂ}
    (hf : IsInfDivisiblePosDef f) {n : ℕ} (hn : 2 ≤ n) :
    (posDefRoots n f).encard = 1 := by
  have hcomp : compCount (essentialSupport f) = ((2 * 1 - 1 : ℕ) : ℕ∞) := by
    rw [essentialSupport_eq_univ_of_isInfDivisiblePosDef hf, compCount_def]
    have huniv : openComponents (Set.univ : Set ℝ) = {Set.univ} := by
      ext C
      rw [mem_openComponents_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, -, rfl⟩
        exact isPreconnected_univ.connectedComponentIn (Set.mem_univ x)
      · rintro rfl
        exact ⟨0, Set.mem_univ 0,
          (isPreconnected_univ.connectedComponentIn (Set.mem_univ 0)).symm⟩
    rw [huniv, Set.encard_singleton]
    norm_num
  have hle : (posDefRoots n f).encard ≤ 1 := by
    simpa using card_posDefRoots_le hn le_rfl (hf.isNDivisiblePosDef hn) hcomp
  obtain ⟨g, hg⟩ := (hf.isNDivisiblePosDef hn).posDefRoots_nonempty
  have hge : 1 ≤ (posDefRoots n f).encard := Set.one_le_encard_iff_nonempty.mpr ⟨g, hg⟩
  exact le_antisymm hle hge

/-- For an infinitely divisible positive-definite function `f` and any `n ≥ 2`, there is a unique
`g ∈ PD(ℝ)` such that `g ^ n = f`. -/
theorem existsUnique_root_of_isInfDivisiblePosDef {f : ℝ → ℂ}
    (hf : IsInfDivisiblePosDef f) {n : ℕ} (hn : 2 ≤ n) :
    ∃! g : ℝ → ℂ, IsNontrivialContPosDef g ∧ g ^ n = f := by
  have hcard := card_posDefRoots_eq_one_of_isInfDivisiblePosDef hf hn
  obtain ⟨g, hg⟩ := Set.encard_eq_one.mp hcard
  refine ⟨g, mem_posDefRoots_iff.mp (by rw [hg]; exact Set.mem_singleton g), fun g' hg' ↦ ?_⟩
  have hmem : g' ∈ ({g} : Set (ℝ → ℂ)) := by
    rw [← hg, mem_posDefRoots_iff]
    exact hg'
  exact Set.mem_singleton_iff.mp hmem

/-- For `n ≥ 2`, `exampleF1 n` is not infinitely divisible (`exampleF1 n ∈ PD_n(ℝ) \ PD_∞(ℝ)`). -/
theorem not_isInfDivisiblePosDef_exampleF1 {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsInfDivisiblePosDef (exampleF1 n) := by
  intro hinf
  have huniv := essentialSupport_eq_univ_of_isInfDivisiblePosDef hinf
  rw [essentialSupport_exampleF1 hn] at huniv
  have hmem : (100 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ 100
  rw [← huniv] at hmem
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  simp only [Set.mem_union, Set.mem_Ioo] at hmem
  rcases hmem with ((((h | h) | h) | h) | h) <;> linarith

/-- For every `n ≥ 2`, there exists an `n`-divisible positive-definite function that is not
infinitely divisible and admits strictly more than one `n`-th positive-definite root. -/
theorem exists_nDivisible_not_infDivisible_nonunique_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℝ → ℂ, IsNDivisiblePosDef n f ∧ ¬ IsInfDivisiblePosDef f ∧
      1 < (posDefRoots n f).encard := by
  refine ⟨exampleF1 n, isNDivisiblePosDef_exampleF1 hn, not_isInfDivisiblePosDef_exampleF1 hn, ?_⟩
  rw [card_posDefRoots_exampleF1 hn]
  have hgt : 1 < n ^ 2 := by nlinarith
  exact_mod_cast hgt

private lemma isNontrivialContPosDef_exp_neg_mul_abs {c : ℝ} (hc : 0 ≤ c) :
    IsNontrivialContPosDef (fun x : ℝ ↦ (Real.exp (-c * |x|) : ℂ)) := by
  rw [isNontrivialContPosDef_iff]
  refine ⟨by fun_prop, fun h0 ↦ Real.exp_ne_zero 0 (by simpa using congr_fun h0 0), ?_⟩
  simpa using isPositiveDefiniteSub_exp_neg_mul_abs_rpow zero_le_one le_rfl hc

/-- The Cauchy characteristic function `x ↦ (Real.exp (-|x|) : ℂ)` is a non-constant infinitely
divisible positive-definite function in $PD_\infty(\mathbb{R})$. -/
theorem isInfDivisiblePosDef_exp_neg_abs :
    IsInfDivisiblePosDef (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) := by
  rw [isInfDivisiblePosDef_iff]
  refine ⟨by simpa using isNontrivialContPosDef_exp_neg_mul_abs zero_le_one, fun n hn ↦ ?_⟩
  rw [isNDivisiblePosDef_iff_exists]
  refine ⟨fun x : ℝ ↦ (Real.exp (-(1 / (n : ℝ)) * |x|) : ℂ),
    isNontrivialContPosDef_exp_neg_mul_abs (by positivity), ?_⟩
  ext x
  simp only [Pi.pow_apply, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, mul_neg, mul_one_div_cancel hn0, neg_one_mul]

end InfiniteDivisibility

end Papers.arxiv_2210_03503
