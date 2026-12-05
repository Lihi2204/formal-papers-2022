module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_17168.ShrinkingIter
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main complexity theorems for uniform read-once threshold formulae (Theorems 1–3)

This module proves the three headline theorems of `arXiv:2203.17168` ("Lower bounds for uniform
read-once threshold formulae in the randomized decision tree model" by Nikos Leonardos) from the
directional upper bounds in `Directional.lean` and the generalized-cost shrinking lower bounds in
`Shrinking.lean`, together with the sign-slip counterexample for the literal statement of
Theorem 3 (`thm:main`) and joint non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2203_17168.andOrBase`: the asymptotic base in Theorem 1 (`thm:andor`).
* `Papers.arxiv_2203_17168.directionalBase`: the asymptotic upper-bound base in Theorem 2
  (`thm:directional`).
* `Papers.arxiv_2203_17168.mainLowerBase`: the repaired asymptotic lower-bound base in Theorem 3
  (`thm:main`) with `+ n` in the numerator of the radicand.

## Main results

* `Papers.arxiv_2203_17168.thm_andor_exact`, `thm_andor_bounds`, `thm_andor`: Theorem 1
  (`thm:andor`) — exact optimality of the directional algorithm and `Θ(λ^{d/2})` complexity for
  alternating `n`-ary AND-OR trees `F^d_{∧,n}` and `F^d_{∨,n}`.
* `Papers.arxiv_2203_17168.thm_directional_bounds`, `thm_directional`: Theorem 2
  (`thm:directional`) — `O(λ_dir^d)` upper bound for `F^d_{k,n}` (`1 < k < n`).
* `Papers.arxiv_2203_17168.thm_main_bounds`, `thm_main`: Theorem 3 (`thm:main`, repaired with
  `+ n`) — `Ω(λ_lb^d)` lower bound for `F^d_{k,n}` (`1 < k < n`).
* `Papers.arxiv_2203_17168.thm_main_literal_counterexample`: refutation of the literal `- n`
  expression printed in `arxiv.tex:252, 1073` at `(k, n) = (2, 3)`.
* `Papers.arxiv_2203_17168.main_theorems_nonvacuity_witness`: unconditional concrete joint
  instantiation of Theorems 1, 2, and 3 on non-degenerate parameters.
-/

public section

namespace Papers.arxiv_2203_17168

open Asymptotics Cslib Filter
open scoped BigOperators

/-! ### Positive-eigenvector sandwich lemma for `2 × 2` nonnegative matrices -/

/-- One step of the `2 × 2` linear recurrence `[[a, b], [c, d]]`. -/
private def mat2Step (a b c d : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

/-- `m`-fold iteration of the `2 × 2` linear recurrence `[[a, b], [c, d]]`. -/
private def mat2Iter (a b c d : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, v => v
  | m + 1, v => mat2Step a b c d (mat2Iter a b c d m v)

private theorem mat2Iter_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {u v : ℝ × ℝ} (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) :
    ∀ m : ℕ, (mat2Iter a b c d m u).1 ≤ (mat2Iter a b c d m v).1 ∧
      (mat2Iter a b c d m u).2 ≤ (mat2Iter a b c d m v).2
  | 0 => ⟨h1, h2⟩
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := mat2Iter_mono ha hb hc hd h1 h2 m
    exact ⟨by dsimp [mat2Iter, mat2Step]; nlinarith, by dsimp [mat2Iter, mat2Step]; nlinarith⟩

private theorem mat2Iter_smul (a b c d r : ℝ) (v : ℝ × ℝ) :
    ∀ m : ℕ, mat2Iter a b c d m (r * v.1, r * v.2) =
      (r * (mat2Iter a b c d m v).1, r * (mat2Iter a b c d m v).2)
  | 0 => rfl
  | m + 1 => by
    simp only [mat2Iter, mat2Step, mat2Iter_smul a b c d r v m]
    ext <;> ring

/-- Perron–Frobenius positive-eigenvector sandwich for any `2 × 2` matrix `[[a, b], [c, d]]` with
`a, d ≥ 0` and `b, c > 0`: letting `λ = (a + d) / 2 + √(((a - d) / 2)^2 + b c)`, there exist
constants `0 < C₁ ≤ C₂` independent of `m` such that
`C₁ * λ ^ m ≤ (M^m (1, 1)).i ≤ C₂ * λ ^ m` for both coordinates `i ∈ {1, 2}`. -/
private theorem mat2Iter_sandwich {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) :
    let lam : ℝ := (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b * c)
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ m : ℕ,
      C₁ * lam ^ m ≤ (mat2Iter a b c d m (1, 1)).1 ∧
      C₁ * lam ^ m ≤ (mat2Iter a b c d m (1, 1)).2 ∧
      (mat2Iter a b c d m (1, 1)).1 ≤ C₂ * lam ^ m ∧
      (mat2Iter a b c d m (1, 1)).2 ≤ C₂ * lam ^ m := by
  intro lam
  have hdisc_pos : 0 < ((a - d) / 2) ^ 2 + b * c := by positivity
  have hsqrt_gt : |(a - d) / 2| < Real.sqrt (((a - d) / 2) ^ 2 + b * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hlam_gt_a : a < lam := by
    have h1 : (a - d) / 2 ≤ |(a - d) / 2| := le_abs_self _
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt ha hlam_gt_a
  -- Positive eigenvector `v = (b, lam - a)`
  let v₁ : ℝ := b
  let v₂ : ℝ := lam - a
  have hv₁_pos : 0 < v₁ := hb
  have hv₂_pos : 0 < v₂ := sub_pos.mpr hlam_gt_a
  have heig_step : mat2Step a b c d (v₁, v₂) = (lam * v₁, lam * v₂) := by
    ext
    · dsimp [mat2Step, v₁, v₂]; ring
    · dsimp [mat2Step, v₁, v₂]
      have hsq : (Real.sqrt (((a - d) / 2) ^ 2 + b * c)) ^ 2 = ((a - d) / 2) ^ 2 + b * c :=
        Real.sq_sqrt hdisc_pos.le
      have hprod : (lam - a) * (lam - d) = b * c := by
        have h1 : lam - a = Real.sqrt (((a - d) / 2) ^ 2 + b * c) - (a - d) / 2 := by
          dsimp [lam]; ring
        have h2 : lam - d = Real.sqrt (((a - d) / 2) ^ 2 + b * c) + (a - d) / 2 := by
          dsimp [lam]; ring
        rw [h1, h2]
        nlinarith [hsq]
      nlinarith
  have heig_iter : ∀ m : ℕ, mat2Iter a b c d m (v₁, v₂) = (lam ^ m * v₁, lam ^ m * v₂) := by
    intro m
    induction m with
    | zero => simp [mat2Iter]
    | succ m ih =>
      simp only [mat2Iter, ih]
      have h := mat2Iter_smul a b c d (lam ^ m) (v₁, v₂) 1
      dsimp only [mat2Iter] at h
      rw [h, heig_step]
      ext <;> ring
  let vmin : ℝ := min v₁ v₂
  let vmax : ℝ := max v₁ v₂
  have hvmin_pos : 0 < vmin := lt_min hv₁_pos hv₂_pos
  have hvmax_pos : 0 < vmax := lt_max_of_lt_left hv₁_pos
  refine ⟨vmin / vmax, vmax / vmin, div_pos hvmin_pos hvmax_pos, div_pos hvmax_pos hvmin_pos,
    fun m ↦ ?_⟩
  have hlo1 : (vmax⁻¹ * v₁, vmax⁻¹ * v₂).1 ≤ (1, 1).1 := by
    dsimp only; rw [inv_mul_le_iff₀ hvmax_pos, mul_one]; exact le_max_left v₁ v₂
  have hlo2 : (vmax⁻¹ * v₁, vmax⁻¹ * v₂).2 ≤ (1, 1).2 := by
    dsimp only; rw [inv_mul_le_iff₀ hvmax_pos, mul_one]; exact le_max_right v₁ v₂
  have hhi1 : (1, 1).1 ≤ (vmin⁻¹ * v₁, vmin⁻¹ * v₂).1 := by
    dsimp only; rw [le_inv_mul_iff₀ hvmin_pos, mul_one]; exact min_le_left v₁ v₂
  have hhi2 : (1, 1).2 ≤ (vmin⁻¹ * v₁, vmin⁻¹ * v₂).2 := by
    dsimp only; rw [le_inv_mul_iff₀ hvmin_pos, mul_one]; exact min_le_right v₁ v₂
  have hlow := mat2Iter_mono ha hb.le hc.le hd
    (u := (vmax⁻¹ * v₁, vmax⁻¹ * v₂)) (v := (1, 1)) hlo1 hlo2 m
  have hhigh := mat2Iter_mono ha hb.le hc.le hd
    (u := (1, 1)) (v := (vmin⁻¹ * v₁, vmin⁻¹ * v₂)) hhi1 hhi2 m
  rw [mat2Iter_smul a b c d vmax⁻¹ (v₁, v₂) m, heig_iter] at hlow
  rw [mat2Iter_smul a b c d vmin⁻¹ (v₁, v₂) m, heig_iter] at hhigh
  dsimp only at hlow hhigh
  have hlam_m_nonneg : 0 ≤ lam ^ m := pow_nonneg hlam_pos.le m
  have h1l : vmin / vmax * lam ^ m ≤ vmax⁻¹ * (lam ^ m * v₁) := by
    have : vmin ≤ v₁ := min_le_left v₁ v₂
    rw [div_eq_mul_inv, mul_comm vmin, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hvmax_pos.le)
  have h2l : vmin / vmax * lam ^ m ≤ vmax⁻¹ * (lam ^ m * v₂) := by
    have : vmin ≤ v₂ := min_le_right v₁ v₂
    rw [div_eq_mul_inv, mul_comm vmin, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hvmax_pos.le)
  have h1u : vmin⁻¹ * (lam ^ m * v₁) ≤ vmax / vmin * lam ^ m := by
    have : v₁ ≤ vmax := le_max_left v₁ v₂
    rw [div_eq_mul_inv, mul_comm vmax, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hvmin_pos.le)
  have h2u : vmin⁻¹ * (lam ^ m * v₂) ≤ vmax / vmin * lam ^ m := by
    have : v₂ ≤ vmax := le_max_right v₁ v₂
    rw [div_eq_mul_inv, mul_comm vmax, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hvmin_pos.le)
  exact ⟨h1l.trans hlow.1, h2l.trans hlow.2, hhigh.1.trans h1u, hhigh.2.trans h2u⟩

/-! ### Theorem 1 (`thm:andor`): uniform alternating `n`-ary AND-OR trees -/

/-- Exact optimality of the directional algorithm for uniform alternating `n`-ary AND-OR trees
`F^d_{∧,n}` (`rootAnd = true`) and `F^d_{∨,n}` (`rootAnd = false`) (Theorem 1, part 1,
`arxiv.tex:226-228`): for every `n ≥ 1` and depth `d`,
`R₀(F^d) = max (Φ_d, Ψ_d)`. -/
theorem thm_andor_exact {n : ℕ} (hn : 1 ≤ n) (rootAnd : Bool) (d : ℕ) :
    QueryComplexity.zeroErrorComplexity (alternatingAndOrFn rootAnd n d) =
      max (andOrPhi rootAnd n d) (andOrPsi rootAnd n d) := by
  rw [zeroErrorComplexity_alternatingAndOrFn]
  exact le_antisymm
    (zeroErrorComplexity_andOrTree_le_directional hn rootAnd d)
    (andOrPair_le_zeroErrorComplexity_andOrTree hn rootAnd d)

/-- The asymptotic eigenvalue base appearing in Theorem 1 (`thm:andor`, `arxiv.tex:230-233`):
`((n + 1) / 2)^2 + 2n / (1 + √(1 + 16n / (n - 1)^2))`. -/
@[expose] noncomputable def andOrBase (n : ℕ) : ℝ :=
  (((n : ℝ) + 1) / 2) ^ 2 +
    (2 * (n : ℝ)) / (1 + Real.sqrt (1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2))

private theorem andOrBase_eq_eigen {n : ℕ} (hn2 : 2 ≤ n) :
    let a : ℝ := (n : ℝ)
    let b : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
    let c : ℝ := ((n : ℝ) - 1) / 2
    let d : ℝ := (((n : ℝ) + 1) / 2) ^ 2
    andOrBase n = (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b * c) := by
  intro a b c d
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hrad_pos : 0 < 1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by positivity
  set s : ℝ := Real.sqrt (1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2)
  have hs_sq : s ^ 2 = 1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have h1s_ne : 1 + s ≠ 0 := by linarith
  have hrat : (2 * (n : ℝ)) / (1 + s) = ((n : ℝ) - 1) ^ 2 / 8 * (s - 1) := by
    have hmul : (s - 1) * (1 + s) = 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
      nlinarith [hs_sq]
    rw [div_eq_iff h1s_ne]
    calc 2 * (n : ℝ)
        = ((n : ℝ) - 1) ^ 2 / 8 * (16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) := by
          field_simp [hn1.ne']; ring
      _ = ((n : ℝ) - 1) ^ 2 / 8 * ((s - 1) * (1 + s)) := by rw [hmul]
      _ = ((n : ℝ) - 1) ^ 2 / 8 * (s - 1) * (1 + s) := by ring
  have hsqrt_eq : Real.sqrt (((a - d) / 2) ^ 2 + b * c) = ((n : ℝ) - 1) ^ 2 / 8 * s := by
    have hfac : ((a - d) / 2) ^ 2 + b * c =
        (((n : ℝ) - 1) ^ 2 / 8) ^ 2 * (1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) := by
      dsimp only [a, b, c, d]
      field_simp [hn1.ne']
      ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [andOrBase, hrat, hsqrt_eq]
  dsimp only [a, d]
  ring

private theorem andOrPair_two_mul_true (n : ℕ) :
    ∀ m : ℕ, andOrPair n true (2 * m) =
      mat2Iter (n : ℝ) ((n : ℝ) * ((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)
        ((((n : ℝ) + 1) / 2) ^ 2) m (1, 1)
  | 0 => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, andOrPair_true_succ, andOrPhi_false_succ, andOrPsi_false_succ,
      ← andOrPair_fst, ← andOrPair_snd, andOrPair_two_mul_true n m]
    simp only [mat2Iter, mat2Step]
    ext <;> ring

private theorem andOrPair_two_mul_false (n : ℕ) :
    ∀ m : ℕ, andOrPair n false (2 * m) =
      mat2Iter ((((n : ℝ) + 1) / 2) ^ 2) (((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1) / 2) (n : ℝ) m (1, 1)
  | 0 => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, andOrPair_false_succ, andOrPhi_true_succ, andOrPsi_true_succ,
      ← andOrPair_fst, ← andOrPair_snd, andOrPair_two_mul_false n m]
    simp only [mat2Iter, mat2Step]
    ext <;> ring

/-- Explicit uniform-in-`d` two-sided constants for Theorem 1 (`thm:andor`) for all `n ≥ 2`. -/
theorem thm_andor_bounds {n : ℕ} (hn2 : 2 ≤ n) (rootAnd : Bool) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ d : ℕ,
      C₁ * (andOrBase n) ^ ((d : ℝ) / 2) ≤
        QueryComplexity.zeroErrorComplexity (alternatingAndOrFn rootAnd n d) ∧
      QueryComplexity.zeroErrorComplexity (alternatingAndOrFn rootAnd n d) ≤
        C₂ * (andOrBase n) ^ ((d : ℝ) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hbase_pos : 0 < andOrBase n := by
    rw [andOrBase]
    have : (0 : ℝ) ≤ Real.sqrt (1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) := Real.sqrt_nonneg _
    positivity
  have hsqrt_pos : 0 < Real.sqrt (andOrBase n) := Real.sqrt_pos.mpr hbase_pos
  -- Two-sided sandwich for even depths `2 * m` (both `rootAnd = true` and `false`)
  have heven : ∀ b : Bool, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m : ℕ,
      c₁ * (andOrBase n) ^ m ≤ max (andOrPhi b n (2 * m)) (andOrPsi b n (2 * m)) ∧
      max (andOrPhi b n (2 * m)) (andOrPsi b n (2 * m)) ≤ c₂ * (andOrBase n) ^ m := by
    intro b
    cases b with
    | true =>
      obtain ⟨c₁, c₂, hc₁, hc₂, hsand⟩ := mat2Iter_sandwich
        (a := (n : ℝ)) (b := (n : ℝ) * ((n : ℝ) - 1) / 2)
        (c := ((n : ℝ) - 1) / 2) (d := (((n : ℝ) + 1) / 2) ^ 2)
        (by positivity) (by nlinarith) (by linarith) (by positivity)
      rw [← andOrBase_eq_eigen hn2] at hsand
      refine ⟨c₁, c₂, hc₁, hc₂, fun m ↦ ?_⟩
      obtain ⟨h1, _, h3, h4⟩ := hsand m
      rw [← andOrPair_fst, ← andOrPair_snd, andOrPair_two_mul_true n m]
      exact ⟨h1.trans (le_max_left _ _), max_le h3 h4⟩
    | false =>
      obtain ⟨c₁, c₂, hc₁, hc₂, hsand⟩ := mat2Iter_sandwich
        (a := (((n : ℝ) + 1) / 2) ^ 2) (b := ((n : ℝ) - 1) / 2)
        (c := (n : ℝ) * ((n : ℝ) - 1) / 2) (d := (n : ℝ))
        (by positivity) (by linarith) (by nlinarith) (by positivity)
      have heig_symm :
          ((((n : ℝ) + 1) / 2) ^ 2 + (n : ℝ)) / 2 +
            Real.sqrt ((((((n : ℝ) + 1) / 2) ^ 2 - (n : ℝ)) / 2) ^ 2 +
              (((n : ℝ) - 1) / 2) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) = andOrBase n := by
        rw [andOrBase_eq_eigen hn2]
        congr 1
        · ring
        · congr 1; ring
      rw [heig_symm] at hsand
      refine ⟨c₁, c₂, hc₁, hc₂, fun m ↦ ?_⟩
      obtain ⟨h1, _, h3, h4⟩ := hsand m
      rw [← andOrPair_fst, ← andOrPair_snd, andOrPair_two_mul_false n m]
      exact ⟨h1.trans (le_max_left _ _), max_le h3 h4⟩
  obtain ⟨c₁T, c₂T, hc₁T, hc₂T, hT⟩ := heven rootAnd
  obtain ⟨c₁F, c₂F, hc₁F, hc₂F, hF⟩ := heven (!rootAnd)
  let C₁ : ℝ := min c₁T (c₁F / Real.sqrt (andOrBase n))
  let C₂ : ℝ := max c₂T (((n : ℝ) * c₂F) / Real.sqrt (andOrBase n))
  refine ⟨C₁, C₂, lt_min hc₁T (div_pos hc₁F hsqrt_pos),
    lt_max_of_lt_left hc₂T, fun d ↦ ?_⟩
  rw [thm_andor_exact hn1 rootAnd d]
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdm : d = 2 * m := by omega
    subst hdm
    have hpow : (andOrBase n) ^ (((2 * m : ℕ) : ℝ) / 2) = (andOrBase n) ^ m := by
      have : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hpow]
    obtain ⟨hl, hu⟩ := hT m
    have hpow_nn : 0 ≤ (andOrBase n) ^ m := pow_nonneg hbase_pos.le m
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_nn).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn)⟩
  · subst hm
    have hpow : (andOrBase n) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) =
        (andOrBase n) ^ m * Real.sqrt (andOrBase n) := by
      have hexp : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add hbase_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [hpow]
    obtain ⟨hl, hu⟩ := hF m
    obtain ⟨hΦ0, hΨ0⟩ := andOrPair_nonneg hn1 (!rootAnd) (2 * m)
    -- One step `A` or `B` preserves `max` up to factor `[1, n]`
    have hstep_lo :
        max (andOrPhi (!rootAnd) n (2 * m)) (andOrPsi (!rootAnd) n (2 * m)) ≤
          max (andOrPhi rootAnd n (2 * m + 1)) (andOrPsi rootAnd n (2 * m + 1)) := by
      cases rootAnd with
      | true =>
        simp only [Bool.not_true] at hΦ0 hΨ0 ⊢
        rw [andOrPhi_true_succ, andOrPsi_true_succ]
        exact max_le (le_trans (by nlinarith) (le_max_left _ _))
          (le_trans (by nlinarith) (le_max_right _ _))
      | false =>
        simp only [Bool.not_false] at hΦ0 hΨ0 ⊢
        rw [andOrPhi_false_succ, andOrPsi_false_succ]
        exact max_le (le_trans (by nlinarith) (le_max_left _ _))
          (le_trans (by nlinarith) (le_max_right _ _))
    have hstep_hi :
        max (andOrPhi rootAnd n (2 * m + 1)) (andOrPsi rootAnd n (2 * m + 1)) ≤
          (n : ℝ) * max (andOrPhi (!rootAnd) n (2 * m)) (andOrPsi (!rootAnd) n (2 * m)) := by
      cases rootAnd with
      | true =>
        simp only [Bool.not_true] at hΦ0 hΨ0 ⊢
        rw [andOrPhi_true_succ, andOrPsi_true_succ]
        refine max_le ?_ ?_
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        · have h1 := le_max_left (andOrPhi false n (2 * m)) (andOrPsi false n (2 * m))
          have h2 := le_max_right (andOrPhi false n (2 * m)) (andOrPsi false n (2 * m))
          nlinarith
      | false =>
        simp only [Bool.not_false] at hΦ0 hΨ0 ⊢
        rw [andOrPhi_false_succ, andOrPsi_false_succ]
        refine max_le ?_ ?_
        · have h1 := le_max_left (andOrPhi true n (2 * m)) (andOrPsi true n (2 * m))
          have h2 := le_max_right (andOrPhi true n (2 * m)) (andOrPsi true n (2 * m))
          nlinarith
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hpow_nn : 0 ≤ (andOrBase n) ^ m * Real.sqrt (andOrBase n) := by positivity
    constructor
    · calc C₁ * ((andOrBase n) ^ m * Real.sqrt (andOrBase n))
          ≤ (c₁F / Real.sqrt (andOrBase n)) * ((andOrBase n) ^ m * Real.sqrt (andOrBase n)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_nn
        _ = c₁F * (andOrBase n) ^ m := by field_simp [hsqrt_pos.ne']
        _ ≤ max (andOrPhi (!rootAnd) n (2 * m)) (andOrPsi (!rootAnd) n (2 * m)) := hl
        _ ≤ max (andOrPhi rootAnd n (2 * m + 1)) (andOrPsi rootAnd n (2 * m + 1)) := hstep_lo
    · calc max (andOrPhi rootAnd n (2 * m + 1)) (andOrPsi rootAnd n (2 * m + 1))
          ≤ (n : ℝ) * max (andOrPhi (!rootAnd) n (2 * m)) (andOrPsi (!rootAnd) n (2 * m)) :=
            hstep_hi
        _ ≤ (n : ℝ) * (c₂F * (andOrBase n) ^ m) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((n : ℝ) * c₂F / Real.sqrt (andOrBase n)) *
              ((andOrBase n) ^ m * Real.sqrt (andOrBase n)) := by
            field_simp [hsqrt_pos.ne']
        _ ≤ C₂ * ((andOrBase n) ^ m * Real.sqrt (andOrBase n)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn

/-- **Theorem 1 (`thm:andor`, `arxiv.tex:226-236`)**: for every `n ≥ 2` and `rootAnd ∈ Bool`,
`R₀(F^d_{∧,n})` and `R₀(F^d_{∨,n})` are `Θ((andOrBase n)^{d / 2})`. -/
theorem thm_andor {n : ℕ} (hn2 : 2 ≤ n) (rootAnd : Bool) :
    (fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (alternatingAndOrFn rootAnd n d)) =Θ[atTop]
      (fun d : ℕ ↦ (andOrBase n) ^ ((d : ℝ) / 2)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbounds⟩ := thm_andor_bounds hn2 rootAnd
  have hn1 : 1 ≤ n := by omega
  have hbase_pos : 0 < andOrBase n := by
    rw [andOrBase]
    have : (0 : ℝ) ≤ Real.sqrt (1 + 16 * (n : ℝ) / ((n : ℝ) - 1) ^ 2) := Real.sqrt_nonneg _
    positivity
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound C₂ (Eventually.of_forall fun d ↦ ?_)
    rw [Real.norm_of_nonneg QueryComplexity.zeroErrorComplexity_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hbase_pos.le _)]
    exact (hbounds d).2
  · refine IsBigO.of_bound C₁⁻¹ (Eventually.of_forall fun d ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase_pos.le _),
      Real.norm_of_nonneg QueryComplexity.zeroErrorComplexity_nonneg]
    have h1 := (hbounds d).1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC₁.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC₁.ne', one_mul] at h2

/-! ### Theorem 2 (`thm:directional`): directional upper bound for `F^d_{k,n}` -/

/-- The asymptotic upper-bound base in Theorem 2 (`thm:directional`, `arxiv.tex:240-244`):
`(n + 1) / 2 + ((n + 1) / 2) * √(1 - 8 k (n - k + 1) / ((n - k + 2)(k + 1)(n + 1)))`. -/
@[expose] noncomputable def directionalBase (k n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / 2 +
    ((n : ℝ) + 1) / 2 *
      Real.sqrt (1 - 8 * (k : ℝ) * ((n : ℝ) - k + 1) /
        (((n : ℝ) - k + 2) * ((k : ℝ) + 1) * ((n : ℝ) + 1)))

private theorem directionalBase_eq_eigen {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    let a : ℝ := (k : ℝ)
    let b : ℝ := ((n : ℝ) - k) * ((k : ℝ) / ((k : ℝ) + 1))
    let c : ℝ := ((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2))
    let d : ℝ := (n : ℝ) - k + 1
    directionalBase k n = (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b * c) := by
  intro a b c d
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hnk2 : (0 : ℝ) < (n : ℝ) - k + 2 := by linarith
  have hfac : ((a - d) / 2) ^ 2 + b * c =
      (((n : ℝ) + 1) / 2) ^ 2 *
        (1 - 8 * (k : ℝ) * ((n : ℝ) - k + 1) /
          (((n : ℝ) - k + 2) * ((k : ℝ) + 1) * ((n : ℝ) + 1))) := by
    dsimp only [a, b, c, d]
    field_simp [hn1.ne', hk1.ne', hnk2.ne']
    ring
  rw [directionalBase, hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  dsimp only [a, d]
  ring

private theorem dirRecPair_eq_mat2Iter (k n : ℕ) :
    ∀ d : ℕ, dirRecPair k n d =
      mat2Iter (k : ℝ) (((n : ℝ) - k) * ((k : ℝ) / ((k : ℝ) + 1)))
        (((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2)))
        ((n : ℝ) - k + 1) d (1, 1)
  | 0 => rfl
  | d + 1 => by
    rw [dirRecPair_succ, ← dirRecPair_fst, ← dirRecPair_snd, dirRecPair_eq_mat2Iter k n d]
    rfl

/-- Explicit constant upper bound for Theorem 2 (`thm:directional`, `1 < k < n`). -/
theorem thm_directional_bounds {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      QueryComplexity.zeroErrorComplexity (uniformThresholdFn k n d) ≤
        C * (directionalBase k n) ^ d := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  obtain ⟨_, C, _, hC, hsand⟩ := mat2Iter_sandwich
    (a := (k : ℝ))
    (b := ((n : ℝ) - k) * ((k : ℝ) / ((k : ℝ) + 1)))
    (c := ((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2)))
    (d := (n : ℝ) - k + 1)
    (by linarith)
    (mul_pos (by linarith) (div_pos (by linarith) (by linarith)))
    (mul_pos (by linarith) (div_pos (by linarith) (by linarith)))
    (by linarith)
  rw [← directionalBase_eq_eigen hk2 hkn] at hsand
  refine ⟨C, hC, fun d ↦ ?_⟩
  rw [zeroErrorComplexity_uniformThresholdFn]
  refine (zeroErrorComplexity_uniformTree_le_directional (by omega) hkn.le d).trans ?_
  obtain ⟨_, _, h1, h2⟩ := hsand d
  rw [← dirRecPair_fst, ← dirRecPair_snd, dirRecPair_eq_mat2Iter]
  exact max_le h1 h2

/-- **Theorem 2 (`thm:directional`, `arxiv.tex:237-246`)**: for `1 < k < n`,
`R₀(F^d_{k,n}) = O((directionalBase k n)^d)`. -/
theorem thm_directional {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (uniformThresholdFn k n d)) =O[atTop]
      (fun d : ℕ ↦ (directionalBase k n) ^ d) := by
  obtain ⟨C, hC, hbounds⟩ := thm_directional_bounds hk2 hkn
  have hbase_nn : 0 ≤ directionalBase k n := by
    rw [directionalBase]; positivity
  refine IsBigO.of_bound C (Eventually.of_forall fun d ↦ ?_)
  rw [Real.norm_of_nonneg QueryComplexity.zeroErrorComplexity_nonneg,
    Real.norm_of_nonneg (pow_nonneg hbase_nn d)]
  exact hbounds d

/-! ### Theorem 3 (`thm:main`): repaired `+ n` lower bound and literal `- n` counterexample -/

/-- The repaired asymptotic lower-bound base in Theorem 3 (`thm:main`, `arxiv.tex:247-254` and
`1061-1081`):
`(n + 1) / 2 + ((n + 1) / 2) * √(1 - (3 k (n - k + 1) + n) / (n + 1)^2)`,
correcting the compiled sign slip `- n` to `+ n` matching
`4 D = 4 k (n - k + 1) - (k - 1)(n - k)`. -/
@[expose] noncomputable def mainLowerBase (k n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / 2 +
    ((n : ℝ) + 1) / 2 *
      Real.sqrt (1 - (3 * (k : ℝ) * ((n : ℝ) - k + 1) + (n : ℝ)) / ((n : ℝ) + 1) ^ 2)

private theorem mainLowerBase_eq_eigen {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    let a : ℝ := (k : ℝ)
    let b : ℝ := ((n : ℝ) - k) / 2
    let c : ℝ := ((k : ℝ) - 1) / 2
    let d : ℝ := (n : ℝ) - k + 1
    mainLowerBase k n = (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b * c) := by
  intro a b c d
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hfac : ((a - d) / 2) ^ 2 + b * c =
      (((n : ℝ) + 1) / 2) ^ 2 *
        (1 - (3 * (k : ℝ) * ((n : ℝ) - k + 1) + (n : ℝ)) / ((n : ℝ) + 1) ^ 2) := by
    dsimp only [a, b, c, d]
    field_simp [hn1.ne']
    ring
  rw [mainLowerBase, hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  dsimp only [a, d]
  ring

private theorem gammaIter_half_ratio_eq_mat2Iter {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    let α : ℝ := ((n : ℝ) - k) / (2 * (k : ℝ))
    let β : ℝ := ((k : ℝ) - 1) / (2 * ((n : ℝ) - k + 1))
    ∀ d : ℕ, gammaIter k n α β d (1, 1) =
      mat2Iter (k : ℝ) (((n : ℝ) - k) / 2) (((k : ℝ) - 1) / 2)
        ((n : ℝ) - k + 1) d (1, 1) := by
  intro α β d
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hnk1_ne : (n : ℝ) - k + 1 ≠ 0 := by linarith
  have hcast_nk : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [gammaIter_succ, ih]
    simp only [mat2Iter, mat2Step]
    ext
    · rw [gammaStep_fst]
      dsimp only [α]
      field_simp [hk_ne]
    · rw [gammaStep_snd, hcast_nk]
      dsimp only [β]
      field_simp [hnk1_ne]

/-- Explicit constant lower bound for Theorem 3 (`thm:main`, repaired with `+ n`, for `1 < k < n`).
-/
theorem thm_main_bounds {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      C * (mainLowerBase k n) ^ d ≤
        QueryComplexity.zeroErrorComplexity (uniformThresholdFn k n d) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hknR : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  let α : ℝ := ((n : ℝ) - k) / (2 * (k : ℝ))
  let β : ℝ := ((k : ℝ) - 1) / (2 * ((n : ℝ) - k + 1))
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hα : α ≤ layerThreshold k n := layerThreshold_ge_half_ratio (by omega) hkn
  have hβ : β ≤ layerThreshold (n - k + 1) n := by
    have h := layerThreshold_ge_half_ratio (k := n - k + 1) (n := n) (by omega) (by omega)
    have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one]
    rw [hcast] at h
    refine le_trans (le_of_eq ?_) h
    dsimp only [β]
    congr 1
    ring
  obtain ⟨C, _, hC, _, hsand⟩ := mat2Iter_sandwich
    (a := (k : ℝ)) (b := ((n : ℝ) - k) / 2) (c := ((k : ℝ) - 1) / 2) (d := (n : ℝ) - k + 1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← mainLowerBase_eq_eigen hk2 hkn] at hsand
  refine ⟨C, hC, fun d ↦ ?_⟩
  rw [zeroErrorComplexity_uniformThresholdFn]
  have hlb := gammaIter_le_zeroErrorComplexity_uniformTree (by omega) hkn.le hα0 hβ0 hα hβ d
  rw [gammaIter_half_ratio_eq_mat2Iter hk2 hkn d] at hlb
  exact ((hsand d).1.trans (le_max_left _ _)).trans hlb

/-- **Theorem 3 (`thm:main`, `arxiv.tex:247-254`, sharp repaired form with `+ n`)**: for
`1 < k < n`, `R₀(F^d_{k,n}) = Ω((mainLowerBase k n)^d)`. -/
theorem thm_main {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (fun d : ℕ ↦ (mainLowerBase k n) ^ d) =O[atTop]
      (fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (uniformThresholdFn k n d)) := by
  obtain ⟨C, hC, hbounds⟩ := thm_main_bounds hk2 hkn
  have hbase_nn : 0 ≤ mainLowerBase k n := by
    rw [mainLowerBase]; positivity
  refine IsBigO.of_bound C⁻¹ (Eventually.of_forall fun d ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hbase_nn d),
    Real.norm_of_nonneg QueryComplexity.zeroErrorComplexity_nonneg]
  have h1 := hbounds d
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h2

/-- **Counterexample for the literal `- n` sign slip in Theorem 3 (`arxiv.tex:252, 1073`)**:
at `k = 2, n = 3` (the ternary majority tree `F^d_{2,3}`), the literal base
`((3 + 1) / 2) + ((3 + 1) / 2) * √(1 - (3 * 2 * (3 - 2 + 1) - 3) / (3 + 1)^2)` equals
`2 + √7 / 2 > 3`, while the directional algorithm gives `R₀(F^d_{2,3}) ≤ (8 / 3)^d` for every `d`.
Hence `R₀(F^d_{2,3}) ≠ Ω((2 + √7 / 2)^d)`. -/
theorem thm_main_literal_counterexample :
    let literalBase : ℝ :=
      ((3 : ℝ) + 1) / 2 +
        ((3 : ℝ) + 1) / 2 *
          Real.sqrt (1 - (3 * (2 : ℝ) * ((3 : ℝ) - 2 + 1) - (3 : ℝ)) / ((3 : ℝ) + 1) ^ 2)
    3 < literalBase ∧
      (∀ d : ℕ, QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d) ≤ (8 / 3 : ℝ) ^ d) ∧
      ¬ ((fun d : ℕ ↦ literalBase ^ d) =O[atTop]
          (fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d))) := by
  intro literalBase
  have hbase_eq : literalBase = 2 + Real.sqrt 7 / 2 := by
    dsimp only [literalBase]
    have hrad : (1 : ℝ) - (3 * (2 : ℝ) * ((3 : ℝ) - 2 + 1) - (3 : ℝ)) / ((3 : ℝ) + 1) ^ 2 =
        7 / 16 := by norm_num
    rw [hrad, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hgt3 : 3 < literalBase := by
    rw [hbase_eq]
    have hsq7 : (2 : ℝ) < Real.sqrt 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdir23 : ∀ d : ℕ, dirRecPair 2 3 d = ((8 / 3 : ℝ) ^ d, (8 / 3 : ℝ) ^ d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [dirRecPair_succ, ← dirRecPair_fst, ← dirRecPair_snd, ih, pow_succ]
      ext <;> norm_num <;> ring
  have hub : ∀ d : ℕ,
      QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d) ≤ (8 / 3 : ℝ) ^ d := by
    intro d
    rw [zeroErrorComplexity_uniformThresholdFn]
    have h := zeroErrorComplexity_uniformTree_le_directional (k := 2) (n := 3)
      (by omega) (by omega) d
    rw [← dirRecPair_fst, ← dirRecPair_snd, hdir23 d] at h
    simpa using h
  refine ⟨hgt3, hub, ?_⟩
  intro hbigO
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC⟩ := hbigO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hratio_gt : 1 < literalBase / (8 / 3 : ℝ) := by
    rw [one_lt_div (by norm_num : (0 : ℝ) < 8 / 3)]
    linarith
  have htend : Tendsto (fun d : ℕ ↦ (literalBase / (8 / 3 : ℝ)) ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨M, hM⟩ := htend (max C 0 + 1)
  let d0 : ℕ := max N M
  have h1 := hN d0 (le_max_left N M)
  have h2 := hM d0 (le_max_right N M)
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) d0),
    Real.norm_of_nonneg QueryComplexity.zeroErrorComplexity_nonneg] at h1
  have h3 : literalBase ^ d0 ≤ max C 0 * (8 / 3 : ℝ) ^ d0 := by
    calc literalBase ^ d0
        ≤ C * QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d0) := h1
      _ ≤ max C 0 * QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d0) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) QueryComplexity.zeroErrorComplexity_nonneg
      _ ≤ max C 0 * (8 / 3 : ℝ) ^ d0 :=
          mul_le_mul_of_nonneg_left (hub d0) (le_max_right C 0)
  have hpos83 : (0 : ℝ) < (8 / 3 : ℝ) ^ d0 := by positivity
  have hdiv : (literalBase / (8 / 3 : ℝ)) ^ d0 ≤ max C 0 := by
    rw [div_pow, div_le_iff₀ hpos83]
    exact h3
  linarith [le_max_right C 0]

/-! ### Unconditional non-degenerate joint witness for Theorems 1, 2, and 3 -/

/-- Joint non-vacuity witness demonstrating that Theorems 1, 2, and 3 apply simultaneously to
concrete non-degenerate families (binary AND-OR trees `n = 2` and ternary majority trees
`k = 2, n = 3`), with explicit nontrivial base values `5/2 < 8/3` and strict gap at `(2, 4)`. -/
theorem main_theorems_nonvacuity_witness :
    ((fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (alternatingAndOrFn true 2 d)) =Θ[atTop]
      (fun d : ℕ ↦ (andOrBase 2) ^ ((d : ℝ) / 2))) ∧
    ((fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d)) =O[atTop]
      (fun d : ℕ ↦ (directionalBase 2 3) ^ d)) ∧
    ((fun d : ℕ ↦ (mainLowerBase 2 3) ^ d) =O[atTop]
      (fun d : ℕ ↦ QueryComplexity.zeroErrorComplexity (uniformThresholdFn 2 3 d))) ∧
    mainLowerBase 2 3 = 5 / 2 ∧
    directionalBase 2 3 = 8 / 3 ∧
    (4 - 2 : ℝ) / (2 * 2) < layerThreshold 2 4 := by
  refine ⟨thm_andor (by omega) true, thm_directional (by omega) (by omega),
    thm_main (by omega) (by omega), ?_, ?_,
    by simpa using layerThreshold_gt_half_ratio (k := 2) (n := 4) (by omega) (by omega)⟩
  · rw [mainLowerBase]
    push_cast
    have hrad : (1 : ℝ) - (3 * (2 : ℝ) * ((3 : ℝ) - 2 + 1) + (3 : ℝ)) / ((3 : ℝ) + 1) ^ 2 =
        1 / 16 := by norm_num
    rw [hrad, show Real.sqrt (1 / 16) = 1 / 4 by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  · rw [directionalBase]
    push_cast
    have hrad : (1 : ℝ) - 8 * (2 : ℝ) * ((3 : ℝ) - 2 + 1) /
        (((3 : ℝ) - 2 + 2) * ((2 : ℝ) + 1) * ((3 : ℝ) + 1)) = 1 / 9 := by norm_num
    rw [hrad, show Real.sqrt (1 / 9) = 1 / 3 by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num

end Papers.arxiv_2203_17168
