module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.SpecialCase

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Main Lemma, Tightness, and Arbitrary-Step Extension (`arXiv:2202.04982`, Sections 3.2–3.4)

Proves `lemma_main` (`lem:main`), `lemma_main_informal` (`lem:main-informal`),
`lemma_alman_williams` (`lem:AW`), `theorem_tight` and `theorem_tight_asymptotic` (`thm:tight`),
`lemma_main_extension` (`lem:main-extension`), and `lemma_main_nonvacuous`.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
  PaperLib.Probability
open scoped BigOperators

/-- Apply `lemma_special_case` (lower neighbor) or `lemma_special_case_upper` (upper neighbor) on
an even dimension `N = 2 M`. -/
private lemma apply_special_even {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {q a : ℕ} (hq_pow : q = p ^ a) (lower : Bool)
    (N : ℕ) (Q : MvPolynomial (Fin N) F) (εs ℓs : ℝ)
    (hNeven : Even N) (h1 : (2 : ℝ) ^ (-(N : ℝ) / 100) ≤ εs) (h2 : εs ≤ Real.exp (-200))
    (h3 : (q : ℝ) = Real.sqrt ((N : ℝ) * ℓs)) (h4 : 100 ≤ ℓs)
    (h5 : ℓs ≤ (1 / 2) * Real.log (1 / εs))
    (hlo : layerNonzeroProb (if lower then N / 2 - q else N / 2 + q) Q ≤ εs)
    (hhi : Real.exp (-ℓs / 2) ≤ layerNonzeroProb (N / 2) Q) :
    (q : ℝ) / 25 ≤ (Q.totalDegree : ℝ) := by
  obtain ⟨M, rfl⟩ := hNeven
  cases lower
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlo
    rw [show (M + M) / 2 + q = (M + M + 1) / 2 + q by omega] at hlo
    rw [show (M + M) / 2 = (M + M + 1) / 2 by omega] at hhi
    exact lemma_special_case_upper hp h1 h2 hq_pow h3 h4 h5 hlo hhi
  · simp only [↓reduceIte] at hlo
    exact lemma_special_case hp h1 h2 hq_pow h3 h4 h5 hlo hhi

/-- Small-`ℓ'` regime (`q² / (2 K') < 100`, `q > 3000`) of Lemma 3.0 (`lem:main`): amplifies `P'`
by `r₀ ≤ 60` via `lemma_repetition` and restricts to `n'' = 2 ⌊q² / 200⌋`. -/
private lemma lemma_main_small_ell {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {q a K' k' : ℕ} (hq_pow : q = p ^ a) (hq_gt : 3000 < q) (hK'_pos : 0 < K') (lower : Bool)
    (hk'_eq : k' = if lower then K' - q else K' + q)
    (hℓ'_lt : (q : ℝ) ^ 2 / ((2 * K' : ℕ) : ℝ) < 100)
    (P' : MvPolynomial (Fin (2 * K')) F)
    (hψ₀_le : layerNonzeroProb k' P' ≤ 1 / 400)
    (hψ₁_ge_e5 : Real.exp (-5) ≤ layerNonzeroProb K' P')
    (hψ₁_ge_pow : (layerNonzeroProb k' P') ^ (1 / 7 : ℝ) ≤ layerNonzeroProb K' P') :
    (q : ℝ) / 3000 ≤ (P'.totalDegree : ℝ) := by
  classical
  let n' := 2 * K'
  let ψ₀ := layerNonzeroProb k' P'
  let ψ₁ := layerNonzeroProb K' P'
  have hψ₀_nn : 0 ≤ ψ₀ := layerNonzeroProb_nonneg k' P'
  have hψ₀_pow_nn : 0 ≤ ψ₀ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hψ₀_nn _
  have hex_r : ∃ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ ≤ 60 ∧ ψ₀ ^ r₀ ≤ Real.exp (-300) := by
    refine ⟨60, by omega, le_rfl, ?_⟩
    have he5 : Real.exp 5 ≤ 400 := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) he1 5
        _ ≤ 400 := by norm_num
    have h400 : (1 / 400 : ℝ) ≤ Real.exp (-5) := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 5) he5
    calc ψ₀ ^ 60 ≤ (1 / 400 : ℝ) ^ 60 := pow_le_pow_left₀ hψ₀_nn hψ₀_le 60
      _ ≤ (Real.exp (-5)) ^ 60 := pow_le_pow_left₀ (by norm_num) h400 60
      _ = Real.exp (-300) := by rw [← Real.exp_nat_mul]; norm_num
  let r₀ := Nat.find hex_r
  obtain ⟨hr₀_lo, hr₀_hi, hr₀_pow⟩ := Nat.find_spec hex_r
  have hr₀_prev : Real.exp (-300) < ψ₀ ^ (r₀ - 1) := by
    by_cases hr1 : r₀ = 1
    · rw [hr1, Nat.sub_self, pow_zero]; exact Real.exp_lt_one_iff.mpr (by norm_num)
    · have hnot := Nat.find_min hex_r (show r₀ - 1 < r₀ by omega)
      push Not at hnot; exact hnot (by omega) (by omega)
  set ε₀' := ψ₀ ^ r₀
  set ε₁' := ψ₁ ^ r₀
  have hε₁'_ge : Real.exp (-48) ≤ ε₁' := by
    have hprev : Real.exp (-300 / 7) ≤ ψ₁ ^ (r₀ - 1) :=
      calc Real.exp (-300 / 7) = (Real.exp (-300)) ^ (1 / 7 : ℝ) := by
            rw [← Real.exp_mul]; ring_nf
        _ ≤ (ψ₀ ^ (r₀ - 1)) ^ (1 / 7 : ℝ) :=
            Real.rpow_le_rpow (Real.exp_nonneg _) hr₀_prev.le (by norm_num)
        _ = (ψ₀ ^ (1 / 7 : ℝ)) ^ (r₀ - 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hψ₀_nn, mul_comm,
              Real.rpow_mul hψ₀_nn, Real.rpow_natCast]
        _ ≤ ψ₁ ^ (r₀ - 1) := pow_le_pow_left₀ hψ₀_pow_nn hψ₁_ge_pow _
    rw [show ε₁' = ψ₁ ^ (r₀ - 1) * ψ₁ by rw [← pow_succ, show r₀ - 1 + 1 = r₀ by omega]]
    calc Real.exp (-48) ≤ Real.exp (-300 / 7 + (-5)) := Real.exp_le_exp.mpr (by norm_num)
      _ = Real.exp (-300 / 7) * Real.exp (-5) := Real.exp_add _ _
      _ ≤ ψ₁ ^ (r₀ - 1) * ψ₁ := mul_le_mul hprev hψ₁_ge_e5 (Real.exp_nonneg _)
          (pow_nonneg (layerNonzeroProb_nonneg K' P') _)
  obtain ⟨Qr, hQr_deg, _, hQr_avg⟩ := lemma_repetition P' hr₀_lo
  set m'' := q ^ 2 / 200
  set n'' := 2 * m''
  have hm''_ge : 45000 ≤ m'' := by
    have : 3000 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_gt.le 2; omega
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by dsimp [n']; omega)
  have hn''_lt_n' : n'' < n' := by
    have hq2 : (q : ℝ) ^ 2 < 100 * (n' : ℝ) := (div_lt_iff₀ hn'_pos).mp hℓ'_lt
    have hq2_nat : q ^ 2 < 100 * n' := by exact_mod_cast hq2
    dsimp [n'] at hq2_nat ⊢; omega
  set r₂ := K' - m''
  have hlen2 : 1 * n'' + r₂ ≤ n' := by dsimp [n'] at hn''_lt_n' ⊢; omega
  set k'' := if lower then m'' - q else m'' + q
  have hq_lt_m'' : q < m'' := by
    have h1 : 3000 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_gt.le
    omega
  have hk''_le : k'' ≤ n'' := by
    cases lower
    · change m'' + q ≤ n''; omega
    · change m'' - q ≤ n''; omega
  have hm''_le : m'' ≤ n'' := by omega
  have hk''_add : 1 * k'' + r₂ = k' := by
    rw [hk'_eq]
    cases lower
    · change 1 * (m'' + q) + r₂ = K' + q; omega
    · change 1 * (m'' - q) + r₂ = K' - q; omega
  have hm''_add : 1 * m'' + r₂ = K' := by omega
  let hQr2 := ProbPoly.ofFinDist
    (Ω := Qr.dist.support × Equiv.Perm (Fin n'))
    (fun ω ↦ Qr.dist ω.1.1 / (n'.factorial : ℝ))
    (fun ω ↦ div_nonneg (Qr.weight_nonneg _) (Nat.cast_nonneg _))
    (by
      rw [Fintype.sum_prod_type]
      calc ∑ q : Qr.dist.support, ∑ _σ : Equiv.Perm (Fin n'),
            Qr.dist q.1 / (n'.factorial : ℝ)
          = ∑ q ∈ Qr.dist.support.attach, Qr.dist q.1 := sum_congr rfl fun q _ ↦ by
              have hnf : (n'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n')
              rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel₀ _ hnf]
        _ = 1 := by rw [sum_attach]; exact Qr.sum_eq_one)
    (fun ω ↦ blockPermRestrict (n' := n'') (r := r₂) le_rfl ω.2 ω.1.1)
  have hQr2_deg : hQr2.degree ≤ Qr.degree :=
    ProbPoly.degree_ofFinDist_le fun ω _ ↦
      (totalDegree_blockPermRestrict_le (r := r₂) le_rfl ω.2 ω.1.1).trans
        (Qr.totalDegree_le_degree ω.1.2)
  have havg₂ : ∀ (w : ℕ) (hw : w ≤ n''),
      hQr2.expect (layerNonzeroProb w) = layerNonzeroProb (1 * w + r₂) P' ^ r₀ := by
    intro w hw
    rw [ProbPoly.expect_ofFinDist, Fintype.sum_prod_type]
    calc ∑ q : Qr.dist.support, ∑ σ : Equiv.Perm (Fin n'),
          (Qr.dist q.1 / (n'.factorial : ℝ)) *
            layerNonzeroProb w (blockPermRestrict (r := r₂) le_rfl σ q.1)
        = ∑ q ∈ Qr.dist.support.attach, Qr.dist q.1 *
            ((∑ σ : Equiv.Perm (Fin n'),
              layerNonzeroProb w (blockPermRestrict (r := r₂) le_rfl σ q.1)) /
              (n'.factorial : ℝ)) := sum_congr rfl fun q _ ↦ by
            rw [← mul_sum, div_mul_eq_mul_div, ← mul_div_assoc]
      _ = Qr.expect (layerNonzeroProb (1 * w + r₂)) := by
          simp_rw [avg_layerNonzeroProb_blockPermRestrict le_rfl hlen2 hw]
          exact sum_attach _ (fun R ↦ Qr.dist R * layerNonzeroProb (1 * w + r₂) R)
      _ = layerNonzeroProb (1 * w + r₂) P' ^ r₀ := hQr_avg _ (by omega)
  obtain ⟨P'', hP''_d0, hω₀_lo, hω₀_hi⟩ := exists_probPoly_le_ge_ratio hQr2
    (u := layerNonzeroProb k'') (v := layerNonzeroProb m'')
    (fun R ↦ layerNonzeroProb_nonneg k'' R) (fun R ↦ layerNonzeroProb_le_one hm''_le R)
    (by rw [havg₂ k'' hk''_le, hk''_add]) (by rw [havg₂ m'' hm''_le, hm''_add])
    (lt_of_lt_of_le (Real.exp_pos _) hε₁'_ge)
  have hn''_pos : (0 : ℝ) < (n'' : ℝ) := Nat.cast_pos.mpr (by omega)
  set ℓ'' : ℝ := (q : ℝ) ^ 2 / (n'' : ℝ)
  have hℓ''_lo : 100 ≤ ℓ'' :=
    (le_div_iff₀ hn''_pos).mpr (by exact_mod_cast (show 100 * n'' ≤ q ^ 2 by omega))
  have hℓ''_hi : ℓ'' ≤ 101 :=
    (div_le_iff₀ hn''_pos).mpr (by exact_mod_cast (show q ^ 2 ≤ 101 * n'' by omega))
  set εs := Real.exp (-2 * ℓ'')
  have hεs_lo : (2 : ℝ) ^ (-(n'' : ℝ) / 100) ≤ εs := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn''_r : (90000 : ℝ) ≤ (n'' : ℝ) := by exact_mod_cast (show 90000 ≤ n'' by omega)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hP''_lo : layerNonzeroProb k'' P'' ≤ εs := by
    have hrat : 2 * ε₀' / ε₁' ≤ Real.exp (-251) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hε₁'_ge)]
      calc 2 * ε₀' ≤ Real.exp 1 * Real.exp (-300) :=
            mul_le_mul h2e hr₀_pow (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (-251) * Real.exp (-48) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
        _ ≤ Real.exp (-251) * ε₁' := mul_le_mul_of_nonneg_left hε₁'_ge (Real.exp_nonneg _)
    exact hω₀_lo.trans (hrat.trans (Real.exp_le_exp.mpr (by linarith)))
  have hP''_hi : Real.exp (-ℓ'' / 2) ≤ layerNonzeroProb m'' P'' := by
    have he49 : 2 * Real.exp (-49) ≤ Real.exp (-48) :=
      (mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)).trans
        (by rw [← Real.exp_add]; norm_num)
    calc Real.exp (-ℓ'' / 2) ≤ Real.exp (-49) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ε₁' / 2 := by linarith [he49, hε₁'_ge]
      _ ≤ layerNonzeroProb m'' P'' := hω₀_hi
  have hlog_εs : ℓ'' ≤ (1 / 2) * Real.log (1 / εs) := by
    change ℓ'' ≤ (1 / 2) * Real.log (1 / Real.exp (-2 * ℓ''))
    rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; linarith
  have hdeg25 := apply_special_even hp hq_pow lower n'' P'' εs ℓ'' ⟨m'', by omega⟩
    hεs_lo (Real.exp_le_exp.mpr (by linarith))
    (by rw [mul_div_cancel₀ _ hn''_pos.ne', Real.sqrt_sq (Nat.cast_nonneg q)])
    hℓ''_lo hlog_εs
    (by simpa [k'', show n'' / 2 = m'' by omega] using hP''_lo)
    (by simpa [show n'' / 2 = m'' by omega] using hP''_hi)
  have hP''_r : (P''.totalDegree : ℝ) ≤ 60 * (P'.totalDegree : ℝ) := by
    exact_mod_cast hP''_d0.trans (hQr2_deg.trans (hQr_deg.trans
      (Nat.mul_le_mul_right P'.totalDegree hr₀_hi)))
  linarith [hdeg25, hP''_r]

/-- Unified core of Lemma 3.0 (`lem:main`) and Lemma 1.2 (`lem:main-informal`): proves
`q / 3000 ≤ deg(P)` whenever `ψ_k(P) ≤ min (exp (-100 δ² n / α)) (1 / 1000)` and
`ψ_K(P) ≥ min (exp (-δ² n / (100 α))) ((1 / 1000)^{1 / 10000})`. -/
private lemma lemma_main_core {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k q K a : ℕ} (hq_pow : q = p ^ a)
    (hk_lo : 100 * q < k) (hk_hi : k + 100 * q < n)
    (hK : K = k + q ∨ K = k - q)
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb k P ≤
      min (Real.exp (-100 * ((q : ℝ) / n) ^ 2 * n / min ((k : ℝ) / n) (1 - (k : ℝ) / n)))
        (1 / 1000))
    (hP_hi : min (Real.exp (-((q : ℝ) / n) ^ 2 * n /
        (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n))))
        ((1 / 1000 : ℝ) ^ (1 / 10000 : ℝ)) ≤ layerNonzeroProb K P) :
    (q : ℝ) / 3000 ≤ (P.totalDegree : ℝ) := by
  classical
  -- Step 0: Reduce by input negation to `2 * k ≤ n`
  suffices hhalf : ∀ (k₀ K₀ : ℕ) (P₀ : MvPolynomial (Fin n) F),
      2 * k₀ ≤ n → 100 * q < k₀ → k₀ + 100 * q < n → (K₀ = k₀ + q ∨ K₀ = k₀ - q) →
      layerNonzeroProb k₀ P₀ ≤ min (Real.exp (-100 * (q : ℝ) ^ 2 / k₀)) (1 / 1000) →
      min (Real.exp (-(q : ℝ) ^ 2 / (100 * k₀))) ((1 / 1000 : ℝ) ^ (1 / 10000 : ℝ)) ≤
        layerNonzeroProb K₀ P₀ →
      (q : ℝ) / 3000 ≤ (P₀.totalDegree : ℝ) by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases h2k : 2 * k ≤ n
    · have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k : ℝ) / n := by
        apply min_eq_left
        rw [le_sub_iff_add_le, ← two_mul, ← mul_div_assoc, div_le_one hn_pos]
        exact_mod_cast h2k
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX1 : -100 * ((q : ℝ) / n) ^ 2 * n / ((k : ℝ) / n) = -100 * (q : ℝ) ^ 2 / k := by
        field_simp
      have hX2 : -((q : ℝ) / n) ^ 2 * n / (100 * ((k : ℝ) / n)) = -(q : ℝ) ^ 2 / (100 * k) := by
        field_simp
      rw [hα, hX1] at hP_lo
      rw [hα, hX2] at hP_hi
      exact hhalf k K P h2k hk_lo hk_hi hK hP_lo hP_hi
    · set k₀ := n - k
      set K₀ := n - K
      have h2k₀ : 2 * k₀ ≤ n := by omega
      have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k₀ : ℝ) / n := by
        have hsub : 1 - (k : ℝ) / n = (k₀ : ℝ) / n := by
          have hk_le : k ≤ n := by omega
          rw [one_sub_div (ne_of_gt hn_pos), ← Nat.cast_sub hk_le]
        rw [hsub]
        apply min_eq_right
        rw [div_le_div_iff_of_pos_right hn_pos]
        exact_mod_cast (show n - k ≤ k by omega)
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX1 : -100 * ((q : ℝ) / n) ^ 2 * n / ((k₀ : ℝ) / n) = -100 * (q : ℝ) ^ 2 / k₀ := by
        field_simp
      have hX2 : -((q : ℝ) / n) ^ 2 * n / (100 * ((k₀ : ℝ) / n)) =
          -(q : ℝ) ^ 2 / (100 * k₀) := by field_simp
      rw [hα, hX1] at hP_lo
      rw [hα, hX2] at hP_hi
      have hK₀ : K₀ = k₀ + q ∨ K₀ = k₀ - q := by
        rcases hK with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hdeg := hhalf k₀ K₀ (negateInputsPoly P) h2k₀ (by omega) (by omega) hK₀
        (by rwa [layerNonzeroProb_negateInputsPoly (by omega), show n - k₀ = k by omega])
        (by rwa [layerNonzeroProb_negateInputsPoly (by omega), show n - K₀ = K by omega])
      exact hdeg.trans (by exact_mod_cast totalDegree_negateInputsPoly_le P)
  clear hP_lo hP_hi hK hk_lo hk_hi k K P
  intro k K P h2k hk_lo hk_hi hK hP_lo hP_hi
  have hq_pos : 1 ≤ q := hq_pow ▸ Nat.one_le_pow a p hp.pos
  -- Small-`q` shortcut: if `q ≤ 3000`, `P` is nonconstant so `deg(P) ≥ 1 ≥ q / 3000`
  by_cases hq_small : q ≤ 3000
  · have hlo1 : layerNonzeroProb k P < 1 := lt_of_le_of_lt hP_lo (lt_of_le_of_lt (min_le_right _ _)
      (by norm_num))
    have hhi0 : 0 < layerNonzeroProb K P := lt_of_lt_of_le
      (lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)) hP_hi
    have h1 : 1 ≤ P.totalDegree :=
      one_le_totalDegree_of_layerNonzeroProb (by omega) hlo1 hhi0
    have hqr : (q : ℝ) / 3000 ≤ 1 := by
      have : (q : ℝ) ≤ 3000 := by exact_mod_cast hq_small
      linarith
    exact hqr.trans (by exact_mod_cast h1)
  have hq_gt : 3000 < q := by omega
  -- Step 1: Choose `r ≤ 2 * q` and `s` with `2 * (K - r) = n - r - s`
  have hrs_ex : ∃ r s : ℕ, r ≤ 2 * q ∧ r + q < k ∧ r ≤ K ∧
      2 * (K - r) + r + s = n := by
    rcases hK with rfl | rfl
    · by_cases hgap : 2 * (k + q) ≤ n
      · exact ⟨0, n - 2 * (k + q), by omega, by omega, by omega, by omega⟩
      · exact ⟨2 * (k + q) - n, 0, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, n - 2 * (k - q), by omega, by omega, by omega, by omega⟩
  obtain ⟨r, s, hr_le, hrk, hrK, hn_eq⟩ := hrs_ex
  set K' := K - r
  set k' := k - r
  set n' := 2 * K'
  have hlen1 : 1 * n' + r ≤ n := by omega
  have hk'_le : k' ≤ n' := by rcases hK with rfl | rfl <;> omega
  have hK'_le : K' ≤ n' := by omega
  set ε₀ := min (Real.exp (-100 * (q : ℝ) ^ 2 / k)) (1 / 1000)
  set ε₁ := min (Real.exp (-(q : ℝ) ^ 2 / (100 * k))) ((1 / 1000 : ℝ) ^ (1 / 10000 : ℝ))
  have hε₁_pos : 0 < ε₁ := lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hε₁_ge_pow : ε₀ ^ (1 / 100 : ℝ) ≤ ε₁ := by
    refine le_min ?_ ?_
    · calc
        ε₀ ^ (1 / 100 : ℝ)
          ≤ (Real.exp (-100 * (q : ℝ) ^ 2 / k)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (le_min (Real.exp_nonneg _) (by norm_num)) (min_le_left _ _)
              (by norm_num)
        _ = Real.exp (-(q : ℝ) ^ 2 / k) := by
            rw [← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (-(q : ℝ) ^ 2 / (100 * k)) := Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            exact div_le_div_of_nonneg_left (sq_nonneg _) hk0 (by linarith))
    · calc
        ε₀ ^ (1 / 100 : ℝ) ≤ (1 / 1000 : ℝ) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (le_min (Real.exp_nonneg _) (by norm_num)) (min_le_right _ _)
              (by norm_num)
        _ ≤ (1 / 1000 : ℝ) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h2ε₀_div : 2 * ε₀ / ε₁ ≤ 2 * ε₀ ^ (99 / 100 : ℝ) := by
    by_cases h0 : ε₀ = 0
    · simp [h0]
    · have hε₀_pos : 0 < ε₀ := lt_of_le_of_ne (le_min (Real.exp_nonneg _) (by norm_num))
        (Ne.symm h0)
      rw [div_le_iff₀ hε₁_pos]
      have hsplit : ε₀ = ε₀ ^ (99 / 100 : ℝ) * ε₀ ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_add hε₀_pos]; norm_num
      calc
        2 * ε₀ = 2 * ε₀ ^ (99 / 100 : ℝ) * ε₀ ^ (1 / 100 : ℝ) := by
            rw [mul_assoc, ← hsplit]
        _ ≤ 2 * ε₀ ^ (99 / 100 : ℝ) * ε₁ :=
            mul_le_mul_of_nonneg_left hε₁_ge_pow (by positivity)
  have havg_k' : (∑ σ : Equiv.Perm (Fin n),
      layerNonzeroProb k' (blockPermRestrict (n' := n') (r := r) le_rfl σ P)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε₀ := by
    rw [Fintype.card_perm, Fintype.card_fin,
      avg_layerNonzeroProb_blockPermRestrict le_rfl hlen1 hk'_le P,
      show 1 * k' + r = k by omega]
    exact hP_lo
  have havg_K' : ε₁ ≤ (∑ σ : Equiv.Perm (Fin n),
      layerNonzeroProb K' (blockPermRestrict (n' := n') (r := r) le_rfl σ P)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin,
      avg_layerNonzeroProb_blockPermRestrict le_rfl hlen1 hK'_le P,
      show 1 * K' + r = K by omega]
    exact hP_hi
  obtain ⟨σ₁, hπ₁_lo, hπ₁_hi⟩ := exists_of_avg_le_ge_ratio
    (fun _ ↦ layerNonzeroProb_nonneg k' _)
    (fun _ ↦ layerNonzeroProb_nonneg K' _)
    (fun _ ↦ layerNonzeroProb_le_one hK'_le _)
    havg_k' havg_K' hε₁_pos
  set P' := blockPermRestrict (n' := n') (r := r) le_rfl σ₁ P
  have hP'_deg : P'.totalDegree ≤ P.totalDegree :=
    totalDegree_blockPermRestrict_le (r := r) le_rfl σ₁ P
  have hn'_ge_k : k ≤ n' := by rcases hK with rfl | rfl <;> omega
  have hn'_le_4k : n' ≤ 4 * k := by rcases hK with rfl | rfl <;> omega
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set ℓ' : ℝ := (q : ℝ) ^ 2 / (n' : ℝ)
  have hℓ'_hi : ℓ' ≤ (n' : ℝ) / 10000 := by
    have hqn' : 100 * (q : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 100 * q ≤ n' by omega)
    rw [div_le_div_iff₀ hn'_pos (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]
  -- Case 1: `100 ≤ ℓ'`
  by_cases hcase1 : 100 ≤ ℓ'
  · set εs := Real.exp (-2 * ℓ')
    have hεs_lo : (2 : ℝ) ^ (-(n' : ℝ) / 100) ≤ εs := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hεs_hi : εs ≤ Real.exp (-200) := Real.exp_le_exp.mpr (by linarith)
    have hq_sqrt : (q : ℝ) = Real.sqrt ((n' : ℝ) * ℓ') := by
      have : (n' : ℝ) * ℓ' = (q : ℝ) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hn'_pos)
      rw [this, Real.sqrt_sq (Nat.cast_nonneg q)]
    have hℓ'_log : ℓ' ≤ (1 / 2) * Real.log (1 / εs) := by
      change ℓ' ≤ (1 / 2) * Real.log (1 / Real.exp (-2 * ℓ'))
      rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; linarith
    have hk'_eq : k' = (if decide (K = k + q) then n' / 2 - q else n' / 2 + q) := by
      rcases hK with h | h
      · simp only [h, decide_true, ↓reduceIte]; omega
      · have hne : K ≠ k + q := by omega
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    have hK'_eq : K' = n' / 2 := by omega
    have hP'_k'_le : layerNonzeroProb k' P' ≤ εs := by
      have h1 : ε₀ ^ (99 / 100 : ℝ) ≤ Real.exp (-99 * ℓ') := by
        have hqk : ℓ' ≤ (q : ℝ) ^ 2 / k :=
          div_le_div_of_nonneg_left (sq_nonneg _) hk_pos (by exact_mod_cast hn'_ge_k)
        calc
          ε₀ ^ (99 / 100 : ℝ)
            ≤ (Real.exp (-100 * (q : ℝ) ^ 2 / k)) ^ (99 / 100 : ℝ) :=
              Real.rpow_le_rpow (le_min (Real.exp_nonneg _) (by norm_num)) (min_le_left _ _)
                (by norm_num)
          _ = Real.exp (-99 * ((q : ℝ) ^ 2 / k)) := by rw [← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (-99 * ℓ') := Real.exp_le_exp.mpr (by linarith)
      have h2 : 2 * Real.exp (-99 * ℓ') ≤ Real.exp (-2 * ℓ') := by
        have h2le : (2 : ℝ) ≤ Real.exp (97 * ℓ') := by
          linarith [Real.add_one_le_exp (97 * ℓ')]
        calc
          2 * Real.exp (-99 * ℓ') ≤ Real.exp (97 * ℓ') * Real.exp (-99 * ℓ') :=
            mul_le_mul_of_nonneg_right h2le (Real.exp_nonneg _)
          _ = Real.exp (-2 * ℓ') := by rw [← Real.exp_add]; ring_nf
      linarith
    have hP'_K'_ge : Real.exp (-ℓ' / 2) ≤ layerNonzeroProb K' P' := by
      have hqk : (q : ℝ) ^ 2 / (100 * k) ≤ ℓ' / 25 := by
        have : (n' : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn'_le_4k
        rw [show ℓ' / 25 = (q : ℝ) ^ 2 / (25 * n') by unfold ℓ'; ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h1 : Real.exp (-ℓ' / 25) ≤ ε₁ := by
        refine le_min (Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)) ?_
        calc
          Real.exp (-ℓ' / 25) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ (1 / 1000 : ℝ) ^ (1 / 10000 : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
              refine Real.exp_le_exp.mpr ?_
              have h1000 : (1000 : ℝ) ≤ Real.exp 10 := by
                have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have h1024 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
                  pow_le_pow_left₀ (by norm_num) h2 10
                rw [← Real.exp_nat_mul] at h1024
                norm_num at h1024 ⊢; linarith
              have hlog : Real.log (1 / 1000) ≥ -10 := by
                rw [one_div, Real.log_inv]
                linarith [Real.log_le_log (by norm_num) h1000, Real.log_exp (10 : ℝ)]
              linarith
      have h2 : Real.exp (-ℓ' / 2) ≤ Real.exp (-ℓ' / 25) / 2 := by
        have h2le : (2 : ℝ) ≤ Real.exp (23 * ℓ' / 50) := by
          linarith [Real.add_one_le_exp (23 * ℓ' / 50)]
        have : 2 * Real.exp (-ℓ' / 2) ≤ Real.exp (-ℓ' / 25) := by
          calc
            2 * Real.exp (-ℓ' / 2) ≤ Real.exp (23 * ℓ' / 50) * Real.exp (-ℓ' / 2) :=
              mul_le_mul_of_nonneg_right h2le (Real.exp_nonneg _)
            _ = Real.exp (-ℓ' / 25) := by rw [← Real.exp_add]; ring_nf
        linarith
      linarith
    have hdeg25 := apply_special_even hp hq_pow (decide (K = k + q)) n' P' εs ℓ'
      ⟨K', by omega⟩ hεs_lo hεs_hi hq_sqrt hcase1 hℓ'_log
      (hk'_eq ▸ hP'_k'_le) (hK'_eq ▸ hP'_K'_ge)
    calc
      (q : ℝ) / 3000 ≤ (q : ℝ) / 25 := by
        have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; linarith
      _ ≤ (P'.totalDegree : ℝ) := hdeg25
      _ ≤ (P.totalDegree : ℝ) := by exact_mod_cast hP'_deg
  -- Case 2: `ℓ' < 100`
  · have hℓ'_lt : ℓ' < 100 := not_le.mp hcase1
    set ψ₀ := layerNonzeroProb k' P'
    set ψ₁ := layerNonzeroProb K' P'
    have hψ₀_nn : 0 ≤ ψ₀ := layerNonzeroProb_nonneg k' P'
    have hψ₁_nn : 0 ≤ ψ₁ := layerNonzeroProb_nonneg K' P'
    -- Bound `(1 / 1000)^{99 / 100} ≤ 1 / 800`, giving `ψ₀ ≤ 1 / 400`
    have h1000_le : Real.log 1000 ≤ 10 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1024 : (1000 : ℝ) ≤ Real.exp 10 := by
        have hp10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
        rw [← Real.exp_nat_mul] at hp10; norm_num at hp10 ⊢; linarith
      simpa using Real.log_le_log (by norm_num) h1024
    have hψ₀_le : ψ₀ ≤ 1 / 400 := by
      have hpow : (1 / 1000 : ℝ) ^ (99 / 100 : ℝ) ≤ 1 / 800 := by
        have h1 : (1 / 1000 : ℝ) ^ (1 / 100 : ℝ) ≥ 4 / 5 := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 1000), one_div (1000 : ℝ),
            Real.log_inv]
          have : Real.exp (-1 / 10) ≤ Real.exp (-Real.log 1000 * (1 / 100)) :=
            Real.exp_le_exp.mpr (by linarith)
          have h45 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 10) := by
            linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
          linarith
        have hsplit : (1 / 1000 : ℝ) ^ (99 / 100 : ℝ) * (1 / 1000 : ℝ) ^ (1 / 100 : ℝ) =
            1 / 1000 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 1000)]; norm_num
        have hnn : 0 ≤ (1 / 1000 : ℝ) ^ (99 / 100 : ℝ) := by positivity
        nlinarith
      have h1 : ε₀ ^ (99 / 100 : ℝ) ≤ (1 / 1000 : ℝ) ^ (99 / 100 : ℝ) :=
        Real.rpow_le_rpow (le_min (Real.exp_nonneg _) (by norm_num)) (min_le_right _ _)
          (by norm_num)
      linarith
    have hψ₁_ge_e5 : Real.exp (-5) ≤ ψ₁ := by
      have hqk : (q : ℝ) ^ 2 / (100 * k) ≤ 4 := by
        have : (n' : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn'_le_4k
        have h1 : (q : ℝ) ^ 2 / (100 * k) ≤ ℓ' / 25 := by
          rw [show ℓ' / 25 = (q : ℝ) ^ 2 / (25 * n') by unfold ℓ'; ring]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        linarith
      have he4 : Real.exp (-4) ≤ ε₁ := by
        refine le_min (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) ?_
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 1000), one_div (1000 : ℝ),
          Real.log_inv]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he5 : Real.exp (-5) ≤ Real.exp (-4) / 2 := by
        have : 2 * Real.exp (-5) ≤ Real.exp (-4) := by
          calc
            2 * Real.exp (-5) ≤ Real.exp 1 * Real.exp (-5) :=
              mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
            _ = Real.exp (-4) := by rw [← Real.exp_add]; norm_num
        linarith
      linarith
    have hψ₁_ge_pow : ψ₀ ^ (1 / 7 : ℝ) ≤ ψ₁ := by
      by_cases hψ0 : ψ₀ = 0
      · rw [hψ0, Real.zero_rpow (by norm_num)]; exact hψ₁_nn
      · have hψ₀_pos : 0 < ψ₀ := lt_of_le_of_ne hψ₀_nn (Ne.symm hψ0)
        have h1 : (ψ₀ / 2) ^ (1 / 99 : ℝ) ≤ ε₀ ^ (1 / 100 : ℝ) := by
          have hle : ψ₀ / 2 ≤ ε₀ ^ (99 / 100 : ℝ) := by linarith
          calc
            (ψ₀ / 2) ^ (1 / 99 : ℝ) ≤ (ε₀ ^ (99 / 100 : ℝ)) ^ (1 / 99 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by norm_num)
            _ = ε₀ ^ (1 / 100 : ℝ) := by
              have hε₀_nn : 0 ≤ ε₀ := le_min (Real.exp_nonneg _) (by norm_num)
              rw [← Real.rpow_mul hε₀_nn]; norm_num
        have h2 : ψ₀ ^ (1 / 7 : ℝ) ≤ (ψ₀ / 2) ^ (1 / 99 : ℝ) / 2 := by
          have htrue : ψ₀ ^ (92 / 693 : ℝ) * (2 : ℝ) ^ (100 / 99 : ℝ) ≤ 1 := by
            have hcmp : (2 : ℝ) ^ (700 : ℕ) ≤ (400 : ℝ) ^ (92 : ℕ) := by
              have h1 : (2 : ℝ) ^ 61 ≤ (400 : ℝ) ^ 8 := by norm_num
              have h2 : ((2 : ℝ) ^ 61) ^ 11 ≤ ((400 : ℝ) ^ 8) ^ 11 :=
                pow_le_pow_left₀ (by norm_num) h1 11
              have h3 : (2 : ℝ) ^ 29 ≤ (400 : ℝ) ^ 4 := by norm_num
              have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
              simpa only [← pow_mul, ← pow_add] using h4
            have hrpow : (2 : ℝ) ^ (100 / 99 : ℝ) ≤ (400 : ℝ) ^ (92 / 693 : ℝ) := by
              have h7 : ((2 : ℝ) ^ (100 / 99 : ℝ)) ^ (693 : ℕ) ≤
                  ((400 : ℝ) ^ (92 / 693 : ℝ)) ^ (693 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  show (100 / 99 : ℝ) * (693 : ℕ) = ((700 : ℕ) : ℝ) by norm_num,
                  show (92 / 693 : ℝ) * (693 : ℕ) = ((92 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, Real.rpow_natCast]
                exact hcmp
              exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h7
            calc
              ψ₀ ^ (92 / 693 : ℝ) * (2 : ℝ) ^ (100 / 99 : ℝ)
                ≤ (1 / 400 : ℝ) ^ (92 / 693 : ℝ) * (400 : ℝ) ^ (92 / 693 : ℝ) :=
                  mul_le_mul (Real.rpow_le_rpow hψ₀_nn hψ₀_le (by norm_num)) hrpow
                    (by positivity) (by positivity)
              _ = ((1 / 400 : ℝ) * 400) ^ (92 / 693 : ℝ) :=
                  (Real.mul_rpow (by norm_num) (by norm_num)).symm
              _ = 1 := by norm_num
          have hsplit : ψ₀ ^ (1 / 7 : ℝ) = ψ₀ ^ (92 / 693 : ℝ) * ψ₀ ^ (1 / 99 : ℝ) := by
            rw [← Real.rpow_add hψ₀_pos]; norm_num
          have hdiv2 : (ψ₀ / 2) ^ (1 / 99 : ℝ) / 2 =
              ψ₀ ^ (1 / 99 : ℝ) / (2 : ℝ) ^ (100 / 99 : ℝ) := by
            rw [Real.div_rpow hψ₀_nn (by norm_num), div_div,
              show (2 : ℝ) ^ (1 / 99 : ℝ) * 2 = (2 : ℝ) ^ (1 / 99 : ℝ) * (2 : ℝ) ^ (1 : ℝ) by
                norm_num, ← Real.rpow_add (by norm_num)]
            norm_num
          rw [hsplit, hdiv2, le_div_iff₀ (by positivity)]
          calc
            ψ₀ ^ (92 / 693 : ℝ) * ψ₀ ^ (1 / 99 : ℝ) * (2 : ℝ) ^ (100 / 99 : ℝ)
              = (ψ₀ ^ (92 / 693 : ℝ) * (2 : ℝ) ^ (100 / 99 : ℝ)) * ψ₀ ^ (1 / 99 : ℝ) := by ring
            _ ≤ 1 * ψ₀ ^ (1 / 99 : ℝ) := mul_le_mul_of_nonneg_right htrue (by positivity)
            _ = ψ₀ ^ (1 / 99 : ℝ) := one_mul _
        linarith
    have hk'_eq2 : k' = if decide (K = k + q) then K' - q else K' + q := by
      rcases hK with h | h
      · simp only [h, decide_true, ↓reduceIte]; omega
      · have hne : K ≠ k + q := by omega
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact (lemma_main_small_ell hp hq_pow hq_gt (by omega) (decide (K = k + q)) hk'_eq2
      (by simpa [ℓ', n'] using hℓ'_lt) P' hψ₀_le hψ₁_ge_e5 hψ₁_ge_pow).trans
      (by exact_mod_cast hP'_deg)

/-- **Lemma 3.0 (`lem:main`, `main.tex:384–395`, A Robust Version of Hegedűs's Lemma)**: over a
field `F` of prime characteristic `p`, for any positive integers `n, k, q` with
`100 q < k < n - 100 q` and `q = p^a` a power of `p`, setting `α = min {k / n, 1 - k / n}` and
`δ = q / n`, any polynomial `P ∈ F[x₁, …, xₙ]` such that for some `K ∈ {k + q, k - q}`,
`Pr_{a ~ {0, 1}^n_k}[P(a) ≠ 0] ≤ min {e^{-100 δ² n / α}, 1 / 1000}` and
`Pr_{a ~ {0, 1}^n_K}[P(a) ≠ 0] ≥ e^{-δ² n / (100 α)}`, satisfies `deg(P) ≥ q / 3000` (so
`deg(P) = Ω(q)` with absolute constant `1 / 3000`). -/
theorem lemma_main {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k q K a : ℕ} (hq_pow : q = p ^ a)
    (hk_lo : 100 * q < k) (hk_hi : k + 100 * q < n)
    (hK : K = k + q ∨ K = k - q)
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb k P ≤
      min (Real.exp (-100 * ((q : ℝ) / n) ^ 2 * n / min ((k : ℝ) / n) (1 - (k : ℝ) / n)))
        (1 / 1000))
    (hP_hi : Real.exp (-((q : ℝ) / n) ^ 2 * n /
        (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n))) ≤ layerNonzeroProb K P) :
    (q : ℝ) / 3000 ≤ (P.totalDegree : ℝ) :=
  lemma_main_core hp hq_pow hk_lo hk_hi hK hP_lo ((min_le_left _ _).trans hP_hi)

/-- The explicit threshold function `ε(n, k, q) = min {e^{-100 δ² n / α}, 1 / 1000}` realizing
Lemma 1.2 (`lem:main-informal`, `main.tex:181–184`). -/
noncomputable def robustHegedusThreshold (n k q : ℕ) : ℝ :=
  min (Real.exp (-100 * ((q : ℝ) / n) ^ 2 * n / min ((k : ℝ) / n) (1 - (k : ℝ) / n))) (1 / 1000)

/-- **Lemma 1.2 (`lem:main-informal`, `main.tex:181–184`, Main Result in `ε` / `ε^{0.0001}`
form)**: with `ε = robustHegedusThreshold n k q ∈ (0, 1 / 1000]`, any `P ∈ F[x₁, …, xₙ]` vanishing
on at least a `(1 - ε)`-fraction of `{0, 1}^n_k` and not vanishing on at least an `ε^{0.0001}`
fraction of `{0, 1}^n_{k + q}` has `deg(P) ≥ q / 3000`. -/
theorem lemma_main_informal {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k q a : ℕ} (hq_pow : q = p ^ a)
    (hk_lo : 100 * q < k) (hk_hi : k + 100 * q < n)
    {P : MvPolynomial (Fin n) F}
    (hP_lo : layerNonzeroProb k P ≤ robustHegedusThreshold n k q)
    (hP_hi : (robustHegedusThreshold n k q) ^ (1 / 10000 : ℝ) ≤ layerNonzeroProb (k + q) P) :
    (q : ℝ) / 3000 ≤ (P.totalDegree : ℝ) := by
  refine lemma_main_core hp hq_pow hk_lo hk_hi (Or.inl rfl) hP_lo (le_trans ?_ hP_hi)
  set α := min ((k : ℝ) / n) (1 - (k : ℝ) / n)
  set δ := (q : ℝ) / n
  by_cases hcmp : Real.exp (-100 * δ ^ 2 * n / α) ≤ 1 / 1000
  · have heq : robustHegedusThreshold n k q = Real.exp (-100 * δ ^ 2 * n / α) := min_eq_left hcmp
    rw [heq, ← Real.exp_mul]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    congr 1; ring
  · have heq : robustHegedusThreshold n k q = 1 / 1000 := min_eq_right (le_of_not_ge hcmp)
    rw [heq]
    exact min_le_right _ _

/-! ### Section 3.3: Tightness of the main lemma (`lem:AW`, `thm:tight`) -/

/-- **Lemma 3.10 (`lem:AW`, `main.tex:694–697`, Alman–Williams integer interval interpolation)**:
for any `n`, any integer interval `I = [a, a + L] ⊆ [0, n]` (of cardinality `|I| = L + 1`), and
any `f : ℕ → Bool`, there exists a multilinear polynomial `Q ∈ ℤ[x₁, …, xₙ]` of degree at most
`|I| - 1 = L` such that `Q(x) = f(|x|)` for all `x ∈ {0, 1}^n` with `|x| ∈ I`. -/
theorem lemma_alman_williams (n a L : ℕ) (f : ℕ → Bool) :
    ∃ Q : MvPolynomial (Fin n) ℤ,
      Q ∈ restrictDegree (Fin n) ℤ 1 ∧
      Q.totalDegree ≤ L ∧
      ∀ x : BitString n, a ≤ weight x → weight x ≤ a + L →
        evalBitString Q x = if f (weight x) then 1 else 0 :=
  PaperLib.BooleanCube.exists_multilinear_interp_interval ℤ n a L f

/-- Subsampling Bernstein tail bound used in the proof of Theorem 3.9 (`thm:tight`). -/
private lemma tight_bernstein_tail {n k q m w : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hk_lo : 100 * q < k) (hk_hi : k + 100 * q < n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hw_le : w ≤ k + q) (hw_n : w ≤ n)
    (hm_pos : 0 < m)
    (hm_ge : 27 * (((k : ℝ) / n) / ((q : ℝ) / n) ^ 2) * Real.log (9 / ε) ≤ (m : ℝ))
    {x : BitString n} (hx : x ∈ weightLayer n w) :
    (#((univ : Finset (Fin m → Fin n)).filter (fun σ ↦
        ((q : ℝ) / n) * m / 3 < |(weight (fun j ↦ x (σ j)) : ℝ) - (m : ℝ) * ((w : ℝ) / n)|)) : ℝ) /
      ((n : ℝ) ^ m) ≤ (2 / 9) * ε := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set α : ℝ := (k : ℝ) / n
  set δ : ℝ := (q : ℝ) / n
  set θ : ℝ := δ * m / 3
  have hα_pos : 0 < α := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hθ_pos : 0 < θ := by positivity
  have h100δ : 100 * δ < α := by
    dsimp [α, δ]; rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn_pos]; exact_mod_cast hk_lo
  have hraw := PaperLib.Probability.card_sample_abs_weight_sub_gt_le x m hθ_pos
  simp only [Fintype.card_fin, mem_weightLayer.mp hx] at hraw
  refine hraw.trans ?_
  set qw : ℝ := (w : ℝ) / n
  have hqw_nn : 0 ≤ qw := by positivity
  have hqw_le1 : qw ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hw_n)
  have hqw_le : qw ≤ α + δ := by
    dsimp [qw, α, δ]; rw [← add_div, div_le_div_iff_of_pos_right hn_pos]; exact_mod_cast hw_le
  have hdenom : 0 < 2 * (m : ℝ) * qw * (1 - qw) + 2 * θ / 3 := by
    have : 0 ≤ 2 * (m : ℝ) * qw * (1 - qw) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hdenom_le : 2 * (m : ℝ) * qw * (1 - qw) + 2 * θ / 3 ≤ 3 * (m : ℝ) * α := by
    have h1 : qw * (1 - qw) ≤ α + δ := by nlinarith
    dsimp [θ]; nlinarith
  have hratio : Real.log (9 / ε) ≤ θ ^ 2 / (2 * (m : ℝ) * qw * (1 - qw) + 2 * θ / 3) :=
    calc Real.log (9 / ε) ≤ δ ^ 2 * (m : ℝ) / (27 * α) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : Real.log (9 / ε) * (27 * α) = δ ^ 2 * (27 * (α / δ ^ 2) * Real.log (9 / ε)) :=
            by field_simp
          rw [h1]; exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
      _ = θ ^ 2 / (3 * (m : ℝ) * α) := by dsimp [θ]; field_simp; norm_num
      _ ≤ θ ^ 2 / (2 * (m : ℝ) * qw * (1 - qw) + 2 * θ / 3) :=
          div_le_div_of_nonneg_left (by positivity) hdenom hdenom_le
  have h9pos : 0 < 9 / ε := div_pos (by norm_num) hε0
  have _ := hε1
  calc 2 * Real.exp (-θ ^ 2 / (2 * (m : ℝ) * qw * (1 - qw) + 2 * θ / 3))
      ≤ 2 * Real.exp (-Real.log (9 / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (by norm_num)
    _ = (2 / 9) * ε := by rw [Real.exp_neg, Real.exp_log h9pos]; field_simp

/-- **Theorem 3.9 (`thm:tight`, `main.tex:683–690`, quantitative form)**: over any field `F`, for
any positive integers `n, k, q` with `100 q < k < n - 100 q`, `K ∈ {k + q, k - q}`,
`α = min {k / n, 1 - k / n}`, `δ = q / n`, and any `ε ∈ (0, 1)`, there exists
`P ∈ F[x₁, …, xₙ]` of degree at most `⌈45 (α / δ) ln (9 / ε)⌉ + 3` such that
`Pr_{a ~ {0, 1}^n_k}[P(a) ≠ 0] ≤ ε` and `Pr_{a ~ {0, 1}^n_K}[P(a) ≠ 0] ≥ 1 - ε`. -/
theorem theorem_tight (F : Type*) [Field F] {n k q K : ℕ} (hq : 1 ≤ q)
    (hk_lo : 100 * q < k) (hk_hi : k + 100 * q < n)
    (hK : K = k + q ∨ K = k - q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let α := min ((k : ℝ) / n) (1 - (k : ℝ) / n)
    let δ := (q : ℝ) / n
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree ≤ Nat.ceil (45 * (α / δ) * Real.log (9 / ε)) + 3 ∧
      layerNonzeroProb k P ≤ ε ∧
      1 - ε ≤ layerNonzeroProb K P := by
  classical
  -- Reduce to `2 * k ≤ n` by input negation
  suffices hhalf : ∀ (k₀ K₀ : ℕ), 2 * k₀ ≤ n → 100 * q < k₀ → k₀ + 100 * q < n →
      (K₀ = k₀ + q ∨ K₀ = k₀ - q) →
      ∃ P₀ : MvPolynomial (Fin n) F,
        P₀.totalDegree ≤ Nat.ceil (45 * ((k₀ : ℝ) / q) * Real.log (9 / ε)) + 3 ∧
        layerNonzeroProb k₀ P₀ ≤ ε ∧
        1 - ε ≤ layerNonzeroProb K₀ P₀ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    by_cases h2k : 2 * k ≤ n
    · have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k : ℝ) / n := by
        apply min_eq_left
        rw [le_sub_iff_add_le, ← two_mul, ← mul_div_assoc, div_le_one hn_pos]
        exact_mod_cast h2k
      have hrat : ((k : ℝ) / n) / ((q : ℝ) / n) = (k : ℝ) / q := by field_simp
      obtain ⟨P₀, hdeg, hlo, hhi⟩ := hhalf k K h2k hk_lo hk_hi hK
      exact ⟨P₀, by simpa [hα, hrat] using hdeg, hlo, hhi⟩
    · set k₀ := n - k
      set K₀ := n - K
      have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k₀ : ℝ) / n := by
        have hsub : 1 - (k : ℝ) / n = (k₀ : ℝ) / n := by
          rw [one_sub_div (ne_of_gt hn_pos), ← Nat.cast_sub (by omega)]
        rw [hsub]; apply min_eq_right
        rw [div_le_div_iff_of_pos_right hn_pos]; exact_mod_cast (show n - k ≤ k by omega)
      have hrat : ((k₀ : ℝ) / n) / ((q : ℝ) / n) = (k₀ : ℝ) / q := by field_simp
      have hK₀ : K₀ = k₀ + q ∨ K₀ = k₀ - q := by
        rcases hK with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      obtain ⟨P₀, hdeg, hlo, hhi⟩ := hhalf k₀ K₀ (by omega) (by omega) (by omega) hK₀
      refine ⟨negateInputsPoly P₀, (totalDegree_negateInputsPoly_le P₀).trans ?_, ?_, ?_⟩
      · simpa [hα, hrat] using hdeg
      · have hk_eq : k = n - k₀ := by omega
        rw [hk_eq, layerNonzeroProb_negateInputsPoly (by omega), Nat.sub_sub_self (by omega)]
        exact hlo
      · have hK_eq : K = n - K₀ := by rcases hK with rfl | rfl <;> omega
        rw [hK_eq, layerNonzeroProb_negateInputsPoly (by omega),
          Nat.sub_sub_self (by rcases hK with rfl | rfl <;> omega)]
        exact hhi
  clear hK hk_lo hk_hi k K
  intro k K h2k hk_lo hk_hi hK
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (k : ℝ) / n
  set δ : ℝ := (q : ℝ) / n
  have hα_pos : 0 < α := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hαδ : α / δ = (k : ℝ) / q := by dsimp [α, δ]; field_simp
  have h100δ : 100 * δ < α := by
    dsimp [α, δ]; rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn_pos]
    exact_mod_cast hk_lo
  have hlog_pos : 0 < Real.log (9 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  set m : ℕ := Nat.ceil (27 * (α / δ ^ 2) * Real.log (9 / ε))
  have hm_ge : 27 * (α / δ ^ 2) * Real.log (9 / ε) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_lt : (m : ℝ) < 27 * (α / δ ^ 2) * Real.log (9 / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  -- Interval `[a, b]` covering both concentrated windows
  set lo : ℝ := if K = k + q then (α - δ / 3) * m else (α - 4 * δ / 3) * m
  set hi : ℝ := if K = k + q then (α + 4 * δ / 3) * m else (α + δ / 3) * m
  have hlo_nn : 0 ≤ lo := by
    dsimp [lo]; split_ifs <;> nlinarith
  set a := Nat.floor lo
  set b := Nat.ceil hi
  set L := b - a
  have ha_le : (a : ℝ) ≤ lo := Nat.floor_le hlo_nn
  have hlo_lt_a : lo - 1 < (a : ℝ) := by linarith [Nat.lt_floor_add_one lo]
  have hhi_le : hi ≤ (b : ℝ) := Nat.le_ceil hi
  have hhi_nn : 0 ≤ hi := by dsimp [hi]; split_ifs <;> nlinarith
  have hb_lt : (b : ℝ) < hi + 1 := Nat.ceil_lt_add_one hhi_nn
  have hab : a ≤ b := by
    have : lo ≤ hi := by dsimp [lo, hi]; split_ifs <;> nlinarith
    exact_mod_cast ha_le.trans (this.trans hhi_le)
  have hhi_sub_lo : hi - lo = (5 / 3) * δ * m := by
    dsimp [hi, lo]; split_ifs <;> ring
  have hL_bound : L ≤ Nat.ceil (45 * ((k : ℝ) / q) * Real.log (9 / ε)) + 3 := by
    have hδ_lt1 : δ < 1 := by
      dsimp [δ]; rw [div_lt_one hn_pos]; exact_mod_cast (show q < n by omega)
    have hδm : (5 / 3) * δ * (m : ℝ) < 45 * ((k : ℝ) / q) * Real.log (9 / ε) + 5 / 3 := by
      have h1 : (5 / 3) * δ * (27 * (α / δ ^ 2) * Real.log (9 / ε)) =
          45 * ((k : ℝ) / q) * Real.log (9 / ε) := by
        rw [← hαδ]; field_simp; ring
      nlinarith
    have hLr : (L : ℝ) < (Nat.ceil (45 * ((k : ℝ) / q) * Real.log (9 / ε)) : ℝ) + 4 := by
      have hceil := Nat.le_ceil (45 * ((k : ℝ) / q) * Real.log (9 / ε))
      have hLsub : (L : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      linarith
    have hLnat : L < Nat.ceil (45 * ((k : ℝ) / q) * Real.log (9 / ε)) + 4 := by
      exact_mod_cast hLr
    omega
  let f : ℕ → Bool := fun w ↦
    if K = k + q then decide ((α + δ / 2) * m < (w : ℝ))
    else decide ((w : ℝ) < (α - δ / 2) * m)
  obtain ⟨Q, _, hQdeg, hQeval⟩ := exists_multilinear_interp_interval F m a L f
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set θ : ℝ := δ * m / 3
  have hθ_pos : 0 < θ := by positivity
  have hbern : ∀ (w : ℕ), (w = k ∨ w = K) → ∀ x ∈ weightLayer n w,
      (#(univ.filter (fun σ : Fin m → Fin n ↦
          θ < |(weight (fun j ↦ x (σ j)) : ℝ) - (m : ℝ) * ((w : ℝ) / n)|)) : ℝ) /
        ((n : ℝ) ^ m) ≤ (2 / 9) * ε := fun w hw x hx ↦
    tight_bernstein_tail hq hk_lo hk_hi hε0 hε1
      (by rcases hw with h | h <;> rcases hK with h' | h' <;> omega)
      (by rcases hw with h | h <;> rcases hK with h' | h' <;> omega)
      hm_pos hm_ge hx
  let Ω := Fin m → Fin n
  have hcardΩ : (Fintype.card Ω : ℝ) = (n : ℝ) ^ m := by simp [Ω]
  have havg_k : (∑ σ : Ω, layerNonzeroProb k (rename σ Q)) / (Fintype.card Ω : ℝ) ≤
      (2 / 9) * ε := by
    have hch : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpt : ∀ x ∈ weightLayer n k,
        (∑ σ : Ω, (if evalBitString (rename σ Q) x ≠ 0 then (1 : ℝ) else 0)) / ((n : ℝ) ^ m) ≤
          (2 / 9) * ε := by
      intro x hx
      refine le_trans ?_ (hbern k (Or.inl rfl) x hx)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsum_card : (∑ σ : Ω, (if evalBitString (rename σ Q) x ≠ 0 then (1 : ℝ) else 0)) =
          (#(univ.filter (fun σ : Ω ↦ evalBitString (rename σ Q) x ≠ 0)) : ℝ) := by
        rw [← sum_filter]; simp
      rw [hsum_card]
      exact_mod_cast card_le_card fun σ hσ ↦ by
        rw [mem_filter] at hσ ⊢
        refine ⟨mem_univ σ, ?_⟩
        by_contra hle
        push Not at hle
        rw [abs_le] at hle
        set wy := weight (fun j ↦ x (σ j))
        have hδm : 0 < δ * (m : ℝ) := mul_pos hδ_pos hm_r_pos
        have hle1 : -(δ * (m : ℝ) / 3) ≤ (wy : ℝ) - (m : ℝ) * α := hle.1
        have hle2 : (wy : ℝ) - (m : ℝ) * α ≤ δ * (m : ℝ) / 3 := hle.2
        have hwy_a : a ≤ wy := by
          have : lo ≤ (wy : ℝ) := by
            by_cases hKk : K = k + q <;> simp only [lo, hKk, ↓reduceIte] <;> linarith
          exact_mod_cast ha_le.trans this
        have hwy_b : wy ≤ a + L := by
          rw [show a + L = b from Nat.add_sub_of_le hab]
          have : (wy : ℝ) ≤ hi := by
            by_cases hKk : K = k + q <;> simp only [hi, hKk, ↓reduceIte] <;> linarith
          exact_mod_cast this.trans hhi_le
        have hf0 : f wy = false := by
          by_cases hKk : K = k + q <;>
            simp only [f, hKk, ↓reduceIte, decide_eq_false_iff_not, not_lt] <;> linarith
        have hev := hQeval (fun j ↦ x (σ j)) hwy_a hwy_b
        rw [hf0, show bitVal F false = 0 from rfl] at hev
        exact hσ.2 (by rw [evalBitString_rename]; exact hev)
    calc
      (∑ σ : Ω, layerNonzeroProb k (rename σ Q)) / (Fintype.card Ω : ℝ)
        = (∑ x ∈ weightLayer n k,
            (∑ σ : Ω, (if evalBitString (rename σ Q) x ≠ 0 then (1 : ℝ) else 0)) /
              ((n : ℝ) ^ m)) / (n.choose k : ℝ) := by
            rw [hcardΩ]; simp_rw [layerNonzeroProb_eq_sum]
            rw [← Finset.sum_div, div_div, mul_comm (n.choose k : ℝ), ← div_div, ← Finset.sum_div]
            congr 2; exact sum_comm
      _ ≤ (∑ _x ∈ weightLayer n k, (2 / 9) * ε) / (n.choose k : ℝ) :=
            div_le_div_of_nonneg_right (sum_le_sum hpt) hch.le
      _ = (2 / 9) * ε := by
            rw [sum_const, card_weightLayer, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hch)]
  have hK_le_n : K ≤ n := by rcases hK with rfl | rfl <;> omega
  have havg_K : (∑ σ : Ω, (1 - layerNonzeroProb K (rename σ Q))) / (Fintype.card Ω : ℝ) ≤
      (2 / 9) * ε := by
    have hch : (0 : ℝ) < (n.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK_le_n)
    have hpt : ∀ x ∈ weightLayer n K,
        (∑ σ : Ω, (if evalBitString (rename σ Q) x = 0 then (1 : ℝ) else 0)) / ((n : ℝ) ^ m) ≤
          (2 / 9) * ε := by
      intro x hx
      refine le_trans ?_ (hbern K (Or.inr rfl) x hx)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsum_card : (∑ σ : Ω, (if evalBitString (rename σ Q) x = 0 then (1 : ℝ) else 0)) =
          (#(univ.filter (fun σ : Ω ↦ evalBitString (rename σ Q) x = 0)) : ℝ) := by
        rw [← sum_filter]; simp
      rw [hsum_card]
      exact_mod_cast card_le_card fun σ hσ ↦ by
        rw [mem_filter] at hσ ⊢
        refine ⟨mem_univ σ, ?_⟩
        by_contra hle
        push Not at hle
        rw [abs_le] at hle
        set wy := weight (fun j ↦ x (σ j))
        have hKn : (K : ℝ) / n = if K = k + q then α + δ else α - δ := by
          rcases hK with h | h
          · simp only [h, ↓reduceIte, Nat.cast_add, add_div]; rfl
          · have hne : K ≠ k + q := by omega
            simp only [hne, ↓reduceIte]; rw [h, Nat.cast_sub (by omega), sub_div]
        rw [hKn] at hle
        have hwy_a : a ≤ wy := by
          have : lo ≤ (wy : ℝ) := by dsimp [lo, θ] at hle ⊢; split_ifs at hle ⊢ <;> linarith
          exact_mod_cast ha_le.trans this
        have hwy_b : wy ≤ a + L := by
          rw [show a + L = b from Nat.add_sub_of_le hab]
          have : (wy : ℝ) ≤ hi := by dsimp [hi, θ] at hle ⊢; split_ifs at hle ⊢ <;> linarith
          exact_mod_cast this.trans hhi_le
        have hf1 : f wy = true := by
          have hδm : 0 < δ * (m : ℝ) := mul_pos hδ_pos hm_r_pos
          dsimp only [f, θ] at hle ⊢
          by_cases hKk : K = k + q <;> simp only [hKk, ↓reduceIte, decide_eq_true_eq] at hle ⊢ <;>
            linarith [hδm, hle.1, hle.2]
        have hev := hQeval (fun j ↦ x (σ j)) hwy_a hwy_b
        rw [hf1, show bitVal F true = 1 from rfl] at hev
        have h10 : (1 : F) = 0 := by
          have hs := hσ.2; rw [evalBitString_rename] at hs; exact hev.symm.trans hs
        exact one_ne_zero h10
    have h1sub : ∀ σ : Ω, 1 - layerNonzeroProb K (rename σ Q) =
        (∑ x ∈ weightLayer n K, (if evalBitString (rename σ Q) x = 0 then (1 : ℝ) else 0)) /
          (n.choose K : ℝ) :=
      fun σ ↦ one_sub_layerNonzeroProb_eq_sum hK_le_n (rename σ Q)
    calc
      (∑ σ : Ω, (1 - layerNonzeroProb K (rename σ Q))) / (Fintype.card Ω : ℝ)
        = (∑ x ∈ weightLayer n K,
            (∑ σ : Ω, (if evalBitString (rename σ Q) x = 0 then (1 : ℝ) else 0)) /
              ((n : ℝ) ^ m)) / (n.choose K : ℝ) := by
            simp only [h1sub, hcardΩ]
            rw [← Finset.sum_div, div_div, mul_comm (n.choose K : ℝ), ← div_div, sum_comm,
              Finset.sum_div]
      _ ≤ (∑ _x ∈ weightLayer n K, (2 / 9) * ε) / (n.choose K : ℝ) :=
            div_le_div_of_nonneg_right (sum_le_sum hpt) hch.le
      _ = (2 / 9) * ε := by
            rw [sum_const, card_weightLayer, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hch)]
  obtain ⟨σ₀, hσ₀_k, hσ₀_K⟩ := exists_of_avg_le_two
    (fun σ : Ω ↦ layerNonzeroProb_nonneg k (rename σ Q))
    (fun σ : Ω ↦ sub_nonneg.mpr (layerNonzeroProb_le_one hK_le_n (rename σ Q)))
    havg_k havg_K
  refine ⟨rename σ₀ Q, ((totalDegree_rename_le σ₀ Q).trans hQdeg).trans hL_bound,
    by linarith, by linarith⟩

/-- **Theorem 3.9 (`thm:tight`, `main.tex:683–690`, asymptotic `o(q)` form)**: for any sequence
of valid parameters `(nᵢ, kᵢ, qᵢ, Kᵢ, εᵢ)` with `εᵢ ∈ (0, 1 / 2]` and
`εᵢ = exp (-o(δᵢ² nᵢ / αᵢ))` (i.e. `ln (1 / εᵢ) / (δᵢ² nᵢ / αᵢ) → 0`), there exist polynomials
`Pᵢ ∈ F[x₁, …, x_{nᵢ}]` with `deg(Pᵢ) / qᵢ → 0` (i.e. `deg(Pᵢ) = o(qᵢ)`),
`Pr_{a ~ {0, 1}^{nᵢ}_{kᵢ}}[Pᵢ(a) ≠ 0] ≤ εᵢ`, and
`Pr_{a ~ {0, 1}^{nᵢ}_{Kᵢ}}[Pᵢ(a) ≠ 0] ≥ 1 - εᵢ`. -/
theorem theorem_tight_asymptotic (F : Type*) [Field F]
    {n k q K : ℕ → ℕ} {ε : ℕ → ℝ}
    (hq : ∀ i, 1 ≤ q i)
    (hk_lo : ∀ i, 100 * q i < k i) (hk_hi : ∀ i, k i + 100 * q i < n i)
    (hK : ∀ i, K i = k i + q i ∨ K i = k i - q i)
    (hε0 : ∀ i, 0 < ε i) (hε_half : ∀ i, ε i ≤ 1 / 2)
    (hε_o : Filter.Tendsto (fun i ↦
        let α := min ((k i : ℝ) / n i) (1 - (k i : ℝ) / n i)
        let δ := (q i : ℝ) / n i
        Real.log (1 / ε i) / (δ ^ 2 * n i / α))
      Filter.atTop (nhds 0)) :
    ∃ P : ∀ i, MvPolynomial (Fin (n i)) F,
      Filter.Tendsto (fun i ↦ ((P i).totalDegree : ℝ) / (q i : ℝ)) Filter.atTop (nhds 0) ∧
      (∀ i, layerNonzeroProb (k i) (P i) ≤ ε i) ∧
      (∀ i, 1 - ε i ≤ layerNonzeroProb (K i) (P i)) := by
  have hex := fun i ↦ theorem_tight F (hq i) (hk_lo i) (hk_hi i) (hK i) (hε0 i)
    (lt_of_le_of_lt (hε_half i) (by norm_num))
  choose P hPdeg hPlo hPhi using hex
  refine ⟨P, ?_, hPlo, hPhi⟩
  set g : ℕ → ℝ := fun i ↦
    let α := min ((k i : ℝ) / n i) (1 - (k i : ℝ) / n i)
    let δ := (q i : ℝ) / n i
    Real.log (1 / ε i) / (δ ^ 2 * n i / α)
  have hbound : ∀ i, ((P i).totalDegree : ℝ) / (q i : ℝ) ≤ 225 * g i + 8 * g i := by
    intro i
    set α := min ((k i : ℝ) / n i) (1 - (k i : ℝ) / n i)
    set δ := (q i : ℝ) / n i
    have hn_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by have := hk_hi i; omega)
    have hq_pos : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq i)
    have hk_pos : (0 : ℝ) < (k i : ℝ) :=
      Nat.cast_pos.mpr (by have := hk_lo i; have := hq i; omega)
    have hα_pos : 0 < α := lt_min (by positivity)
      (sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (show k i < n i by
        have := hk_hi i; omega))))
    have hδ_pos : 0 < δ := by positivity
    have hlog2_pos : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_ge : Real.log 2 ≤ Real.log (1 / ε i) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (hε0 i)]; linarith [hε_half i])
    have hlog9 : Real.log (9 / ε i) ≤ 5 * Real.log (1 / ε i) := by
      have h9 : (9 : ℝ) ≤ 2 ^ 4 := by norm_num
      have hlog9_le : Real.log 9 ≤ 4 * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log (by norm_num) h9
      rw [show 9 / ε i = 9 * (1 / ε i) by ring,
        Real.log_mul (by norm_num) (one_div_pos.mpr (hε0 i)).ne']
      linarith
    have hdeg_r : ((P i).totalDegree : ℝ) ≤ 45 * (α / δ) * Real.log (9 / ε i) + 4 := by
      have h1 : ((P i).totalDegree : ℝ) ≤
          (Nat.ceil (45 * (α / δ) * Real.log (9 / ε i)) : ℝ) + 3 := by exact_mod_cast hPdeg i
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ 45 * (α / δ) * Real.log (9 / ε i) by
        have : 0 < Real.log (9 / ε i) := Real.log_pos (by
          rw [lt_div_iff₀ (hε0 i)]; linarith [hε_half i])
        positivity)
      linarith
    have hterm1 : 45 * (α / δ) * Real.log (9 / ε i) / (q i : ℝ) ≤ 225 * g i := by
      have hid : (α / δ) / (q i : ℝ) = 1 / (δ ^ 2 * n i / α) := by
        dsimp [δ]; field_simp
      calc
        45 * (α / δ) * Real.log (9 / ε i) / (q i : ℝ)
          = 45 * ((α / δ) / (q i : ℝ)) * Real.log (9 / ε i) := by ring
        _ ≤ 45 * (1 / (δ ^ 2 * n i / α)) * (5 * Real.log (1 / ε i)) := by
            rw [hid]; exact mul_le_mul_of_nonneg_left hlog9 (by positivity)
        _ = 225 * g i := by dsimp [g, α, δ]; ring
    have hterm2 : 4 / (q i : ℝ) ≤ 8 * g i := by
      have hX_le_q : δ ^ 2 * n i / α ≤ (q i : ℝ) := by
        have h100 : δ ≤ α := by
          have h1 : (q i : ℝ) ≤ (k i : ℝ) := by
            exact_mod_cast (show q i ≤ k i by have := hk_lo i; omega)
          have h2 : (q i : ℝ) ≤ (n i : ℝ) - (k i : ℝ) := by
            rw [← Nat.cast_sub (by have := hk_hi i; omega)]
            exact_mod_cast (show q i ≤ n i - k i by have := hk_hi i; omega)
          exact le_min (div_le_div_of_nonneg_right h1 hn_pos.le) (by
            rw [one_sub_div (ne_of_gt hn_pos)]
            exact div_le_div_of_nonneg_right h2 hn_pos.le)
        calc
          δ ^ 2 * n i / α = (δ / α) * (δ * n i) := by ring
          _ ≤ 1 * (q i : ℝ) := mul_le_mul ((div_le_one hα_pos).mpr h100)
              (le_of_eq (div_mul_cancel₀ _ (ne_of_gt hn_pos))) (by positivity) zero_le_one
          _ = (q i : ℝ) := one_mul _
      have h1q : 1 / (q i : ℝ) ≤ 1 / (δ ^ 2 * n i / α) :=
        one_div_le_one_div_of_le (by positivity) hX_le_q
      have h12 : (1 : ℝ) ≤ 2 * Real.log (1 / ε i) := by linarith
      calc
        4 / (q i : ℝ) ≤ 4 * (1 / (δ ^ 2 * n i / α)) := by rw [div_eq_mul_one_div]; linarith
        _ ≤ 4 * (2 * Real.log (1 / ε i)) * (1 / (δ ^ 2 * n i / α)) := by
            have hpos : 0 < 1 / (δ ^ 2 * n i / α) := by positivity
            nlinarith
        _ = 8 * g i := by dsimp [g, α, δ]; ring
    calc
      ((P i).totalDegree : ℝ) / (q i : ℝ)
        ≤ (45 * (α / δ) * Real.log (9 / ε i) + 4) / (q i : ℝ) :=
          div_le_div_of_nonneg_right hdeg_r hq_pos.le
      _ = 45 * (α / δ) * Real.log (9 / ε i) / (q i : ℝ) + 4 / (q i : ℝ) := add_div _ _ _
      _ ≤ 225 * g i + 8 * g i := add_le_add hterm1 hterm2
  refine squeeze_zero (fun i ↦ by positivity)
    (fun i ↦ (hbound i).trans (le_of_eq (show 225 * g i + 8 * g i = 233 * g i by ring))) ?_
  simpa only [mul_zero] using hε_o.const_mul (233 : ℝ)

/-! ### Section 3.4: Extension when `q` is not a power of `p` (`lem:main-extension`) -/

/-- **Lemma 3.11 (`lem:main-extension`, `main.tex:725–736`)**: over a field `F` of prime
characteristic `p`, for any positive integers `n, k, q` with `200 q < k < n - 200 q`, letting
`q' = p^{v_p(q)}` be the largest power of `p` dividing `q` and `q = q' s`, `α = min {k / n,
1 - k / n}`, and `δ = q / n`, any polynomial `Q ∈ F[x₁, …, xₙ]` such that for some
`K ∈ {k + q, k - q}`,
`Pr_{a ~ {0, 1}^n_k}[Q(a) ≠ 0] ≤ min {e^{-1000 δ² n / (s α)}, 1 / 2000}` and
`Pr_{a ~ {0, 1}^n_K}[Q(a) ≠ 0] ≥ e^{-δ² n / (1000 s α)}`, satisfies `deg(Q) ≥ q' / 3000` (so
`deg(Q) = Ω(q')` with absolute constant `1 / 3000`). -/
theorem lemma_main_extension {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n k q K q' s : ℕ} (hq : 1 ≤ q)
    (hq' : q' = p ^ padicValNat p q) (hqs : q = q' * s)
    (hk_lo : 200 * q < k) (hk_hi : k + 200 * q < n)
    (hK : K = k + q ∨ K = k - q)
    {Q : MvPolynomial (Fin n) F}
    (hQ_lo : layerNonzeroProb k Q ≤
      min (Real.exp (-1000 * ((q : ℝ) / n) ^ 2 * n /
        ((s : ℝ) * min ((k : ℝ) / n) (1 - (k : ℝ) / n)))) (1 / 2000))
    (hQ_hi : Real.exp (-((q : ℝ) / n) ^ 2 * n /
        (1000 * (s : ℝ) * min ((k : ℝ) / n) (1 - (k : ℝ) / n))) ≤ layerNonzeroProb K Q) :
    (q' : ℝ) / 3000 ≤ (Q.totalDegree : ℝ) := by
  classical
  have hq'_pos : 1 ≤ q' := hq' ▸ Nat.one_le_pow _ p hp.pos
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    rw [this, mul_zero] at hqs; omega
  have hs_le_q : s ≤ q := by rw [hqs]; exact Nat.le_mul_of_pos_left s hq'_pos
  -- Reduce to `2 * k ≤ n` by input negation
  suffices hhalf : ∀ (k₀ K₀ : ℕ) (Q₀ : MvPolynomial (Fin n) F),
      2 * k₀ ≤ n → 200 * q < k₀ → k₀ + 200 * q < n → (K₀ = k₀ + q ∨ K₀ = k₀ - q) →
      layerNonzeroProb k₀ Q₀ ≤ min (Real.exp (-1000 * (q : ℝ) ^ 2 / (s * k₀))) (1 / 2000) →
      Real.exp (-(q : ℝ) ^ 2 / (1000 * s * k₀)) ≤ layerNonzeroProb K₀ Q₀ →
      (q' : ℝ) / 3000 ≤ (Q₀.totalDegree : ℝ) by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_r_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    by_cases h2k : 2 * k ≤ n
    · have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k : ℝ) / n := by
        apply min_eq_left
        rw [le_sub_iff_add_le, ← two_mul, ← mul_div_assoc, div_le_one hn_pos]
        exact_mod_cast h2k
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hα, show -1000 * ((q : ℝ) / n) ^ 2 * n / ((s : ℝ) * ((k : ℝ) / n)) =
          -1000 * (q : ℝ) ^ 2 / (s * k) by field_simp] at hQ_lo
      rw [hα, show -((q : ℝ) / n) ^ 2 * n / (1000 * (s : ℝ) * ((k : ℝ) / n)) =
          -(q : ℝ) ^ 2 / (1000 * s * k) by field_simp] at hQ_hi
      exact hhalf k K Q h2k hk_lo hk_hi hK hQ_lo hQ_hi
    · set k₀ := n - k
      set K₀ := n - K
      have hα : min ((k : ℝ) / n) (1 - (k : ℝ) / n) = (k₀ : ℝ) / n := by
        have hsub : 1 - (k : ℝ) / n = (k₀ : ℝ) / n := by
          rw [one_sub_div (ne_of_gt hn_pos), ← Nat.cast_sub (by omega)]
        rw [hsub]; apply min_eq_right
        rw [div_le_div_iff_of_pos_right hn_pos]; exact_mod_cast (show n - k ≤ k by omega)
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hα, show -1000 * ((q : ℝ) / n) ^ 2 * n / ((s : ℝ) * ((k₀ : ℝ) / n)) =
          -1000 * (q : ℝ) ^ 2 / (s * k₀) by field_simp] at hQ_lo
      rw [hα, show -((q : ℝ) / n) ^ 2 * n / (1000 * (s : ℝ) * ((k₀ : ℝ) / n)) =
          -(q : ℝ) ^ 2 / (1000 * s * k₀) by field_simp] at hQ_hi
      have hK₀ : K₀ = k₀ + q ∨ K₀ = k₀ - q := by
        rcases hK with rfl | rfl
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hdeg := hhalf k₀ K₀ (negateInputsPoly Q) (by omega) (by omega) (by omega) hK₀
        (by rwa [layerNonzeroProb_negateInputsPoly (by omega), show n - k₀ = k by omega])
        (by rwa [layerNonzeroProb_negateInputsPoly (by omega), show n - K₀ = K by omega])
      exact hdeg.trans (by exact_mod_cast totalDegree_negateInputsPoly_le Q)
  clear hQ_lo hQ_hi hK hk_lo hk_hi k K Q
  intro k K Q h2k hk_lo hk_hi hK hQ_lo hQ_hi
  set k' := k / s
  set r₁ := k % s
  set n' := n / s - 1
  have hk_div : s * k' + r₁ = k := Nat.div_add_mod k s
  have hr₁_lt : r₁ < s := Nat.mod_lt k (by omega)
  have hns_ge : 4 ≤ n / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hlen : s * n' + r₁ ≤ n := by
    have hnd := Nat.mul_div_le n s
    have : s * (n' + 1) ≤ n := by rwa [show n' + 1 = n / s by omega]
    nlinarith
  have hk'_lo : 100 * q' < k' := by nlinarith
  have hk'_hi : k' + 100 * q' < n' := by
    have hnd := (Nat.div_add_mod n s).symm
    have hnr : n % s < s := Nat.mod_lt n (by omega)
    have hn_le : n < s * (n' + 2) := by
      have : n / s = n' + 1 := by omega
      nlinarith
    nlinarith
  set K' := if K = k + q then k' + q' else k' - q'
  have hK' : K' = k' + q' ∨ K' = k' - q' := by dsimp [K']; split_ifs <;> simp
  have hK'_add : s * K' + r₁ = K := by
    dsimp [K']
    rcases hK with h | h
    · simp only [h, ↓reduceIte]; rw [hqs]; ring_nf; linarith
    · have hne : K ≠ k + q := by omega
      simp only [hne, ↓reduceIte]; rw [h, hqs, Nat.mul_sub_left_distrib]
      have : q' ≤ k' := by omega
      have : s * q' ≤ s * k' := Nat.mul_le_mul_left s this
      have : s * q' = q' * s := mul_comm s q'
      omega
  have hk'_le : k' ≤ n' := by omega
  have hK'_le : K' ≤ n' := by dsimp [K']; split_ifs <;> omega
  set X : ℝ := (q : ℝ) ^ 2 / ((s : ℝ) * (k : ℝ))
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  set ε₀ := min (Real.exp (-1000 * X)) (1 / 2000)
  set ε₁ := Real.exp (-X / 1000)
  have havg_k' : (∑ σ : Equiv.Perm (Fin n),
      layerNonzeroProb k' (blockPermRestrict (n' := n') (r := r₁) hs_pos σ Q)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε₀ := by
    rw [Fintype.card_perm, Fintype.card_fin,
      avg_layerNonzeroProb_blockPermRestrict hs_pos hlen hk'_le Q, hk_div]
    convert hQ_lo using 3; dsimp only [X]; ring
  have havg_K' : ε₁ ≤ (∑ σ : Equiv.Perm (Fin n),
      layerNonzeroProb K' (blockPermRestrict (n' := n') (r := r₁) hs_pos σ Q)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin,
      avg_layerNonzeroProb_blockPermRestrict hs_pos hlen hK'_le Q, hK'_add]
    convert hQ_hi using 2; dsimp only [X]; ring
  -- Find a fixed `σ` giving `ψ_{k'}(P) ≤ min (exp (-200 X)) (1 / 1000)` and `ψ_{K'}(P) ≥ exp
  -- (-X/200)`
  have hex_P : ∃ P : MvPolynomial (Fin n') F,
      P.totalDegree ≤ Q.totalDegree ∧
      layerNonzeroProb k' P ≤ min (Real.exp (-200 * X)) (1 / 1000) ∧
      Real.exp (-X / 200) ≤ layerNonzeroProb K' P := by
    by_cases hcase1 : 1 / 2 ≤ Real.exp (-X / 250)
    · set ζ₁ := 1 - ε₁
      have havg_ζ : (∑ σ : Equiv.Perm (Fin n),
          (1 - layerNonzeroProb K' (blockPermRestrict (n' := n') (r := r₁) hs_pos σ Q))) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ζ₁ := by
        have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div,
          div_self (ne_of_gt hN)]
        linarith
      obtain ⟨σ₀, hπ₀_k, hπ₀_K⟩ := exists_of_avg_le_two
        (fun _ ↦ layerNonzeroProb_nonneg k' _)
        (fun _ ↦ sub_nonneg.mpr (layerNonzeroProb_le_one hK'_le _))
        havg_k' havg_ζ
      refine ⟨blockPermRestrict (r := r₁) hs_pos σ₀ Q,
        totalDegree_blockPermRestrict_le (r := r₁) hs_pos σ₀ Q, ?_, ?_⟩
      · refine hπ₀_k.trans (le_min ?_ ?_)
        · by_cases hγ : Real.exp (-800 * X) ≤ 1 / 2
          · calc
              2 * ε₀ ≤ 2 * Real.exp (-1000 * X) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
              _ = (2 * Real.exp (-800 * X)) * Real.exp (-200 * X) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
              _ ≤ 1 * Real.exp (-200 * X) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
              _ = Real.exp (-200 * X) := one_mul _
          · have h200 : 1 / 1000 ≤ Real.exp (-200 * X) := by
              have h4 : (1 / 2 : ℝ) ≤ (Real.exp (-200 * X)) ^ 4 := by
                rw [← Real.exp_nat_mul]; ring_nf at hγ ⊢; linarith
              by_contra hlt
              have : (Real.exp (-200 * X)) ^ 4 < (1 / 1000 : ℝ) ^ 4 :=
                pow_lt_pow_left₀ (not_le.mp hlt) (Real.exp_nonneg _) (by omega)
              have hhalf : (1 / 1000 : ℝ) ^ 4 < 1 / 2 := by norm_num
              linarith only [h4, this, hhalf]
            calc
              2 * ε₀ ≤ 2 * (1 / 2000) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
              _ = 1 / 1000 := by norm_num
              _ ≤ Real.exp (-200 * X) := h200
        · calc
            2 * ε₀ ≤ 2 * (1 / 2000) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
            _ = 1 / 1000 := by norm_num
      · have hε₁_ge : (4 / 5 : ℝ) ≤ ε₁ := by
          have h4 : (1 / 2 : ℝ) ≤ ε₁ ^ 4 := by
            rw [← Real.exp_nat_mul]; simpa [ε₁, show (4 : ℝ) * (-X / 1000) = -X / 250 by ring]
              using hcase1
          by_contra hlt
          have : ε₁ ^ 4 < (4 / 5 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ (not_le.mp hlt) (Real.exp_nonneg _) (by omega)
          norm_num at this; linarith
        have hζ₁_le : ζ₁ ≤ 1 / 5 := by dsimp [ζ₁]; linarith
        have hζ₁_nn : 0 ≤ ζ₁ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hpoly : (1 - ζ₁) ^ 5 ≤ 1 - (5 / 2) * ζ₁ := by
          have hid : 1 - (5 / 2) * ζ₁ - (1 - ζ₁) ^ 5 =
              ζ₁ * ((5 / 2 - 10 * ζ₁) + 10 * ζ₁ ^ 2 * (1 - ζ₁ / 2) + ζ₁ ^ 4) := by ring
          have : 0 ≤ 1 - (5 / 2) * ζ₁ - (1 - ζ₁) ^ 5 := by
            rw [hid]
            exact mul_nonneg hζ₁_nn (add_nonneg
              (add_nonneg (by linarith only [hζ₁_le])
                (mul_nonneg (by positivity) (by linarith only [hζ₁_le])))
              (by positivity))
          linarith
        have he5 : Real.exp (-X / 200) = (1 - ζ₁) ^ 5 := by
          dsimp [ζ₁, ε₁]; rw [sub_sub_cancel, ← Real.exp_nat_mul]; congr 1; ring
        linarith
    · have hcase2 : Real.exp (-X / 250) < 1 / 2 := not_le.mp hcase1
      have hX_gt : 125 ≤ X := by
        have hlog := Real.log_lt_log (Real.exp_pos _) hcase2
        rw [Real.log_exp, one_div, Real.log_inv] at hlog
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        linarith
      obtain ⟨σ₀, hπ₀_k, hπ₀_K⟩ := exists_of_avg_le_ge_ratio
        (fun _ ↦ layerNonzeroProb_nonneg k' _)
        (fun _ ↦ layerNonzeroProb_nonneg K' _)
        (fun _ ↦ layerNonzeroProb_le_one hK'_le _)
        havg_k' havg_K' (Real.exp_pos _)
      refine ⟨blockPermRestrict (r := r₁) hs_pos σ₀ Q,
        totalDegree_blockPermRestrict_le (r := r₁) hs_pos σ₀ Q, ?_, ?_⟩
      · have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hrat : 2 * ε₀ / ε₁ ≤ Real.exp (-200 * X) := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          calc
            2 * ε₀ ≤ Real.exp 1 * Real.exp (-1000 * X) :=
              mul_le_mul h2e (min_le_left _ _) (le_min (Real.exp_nonneg _) (by norm_num))
                (Real.exp_nonneg _)
            _ = Real.exp (1 - 1000 * X) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-200 * X + (-X / 1000)) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (-200 * X) * ε₁ := Real.exp_add _ _
        have h1000 : Real.exp (-200 * X) ≤ 1 / 1000 := by
          have he10 : (1000 : ℝ) ≤ Real.exp 10 := by
            have hp10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
            rw [← Real.exp_nat_mul] at hp10; norm_num at hp10 ⊢; linarith
          calc
            Real.exp (-200 * X) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1 / 1000 := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) he10
        exact hπ₀_k.trans (le_min hrat (hrat.trans h1000))
      · have he200 : Real.exp (-X / 200) ≤ ε₁ / 2 := by
          calc
            Real.exp (-X / 200) = ε₁ * Real.exp (-X / 250) := by
              dsimp [ε₁]; rw [← Real.exp_add]; congr 1; ring
            _ ≤ ε₁ * (1 / 2) := mul_le_mul_of_nonneg_left hcase2.le (Real.exp_nonneg _)
            _ = ε₁ / 2 := by ring
        exact he200.trans hπ₀_K
  obtain ⟨P, hPdeg, hPlo, hPhi⟩ := hex_P
  -- Compare `X = q² / (s k)` with `X' = (δ')² n' / α' = (q')² / min(k', n' - k')`
  set α' := min ((k' : ℝ) / n') (1 - (k' : ℝ) / n')
  set δ' := (q' : ℝ) / n'
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin_eq : α' * n' = (min k' (n' - k') : ℕ) := by
    have hsub : (1 - (k' : ℝ) / n') * n' = ((n' - k' : ℕ) : ℝ) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hn'_pos), Nat.cast_sub hk'_le]
    rw [min_mul_of_nonneg _ _ hn'_pos.le, div_mul_cancel₀ _ (ne_of_gt hn'_pos), hsub, Nat.cast_min]
  set m' := min k' (n' - k')
  have hm'_lo : k' - 1 ≤ m' := by
    refine le_min (Nat.sub_le k' 1) ?_
    have : 2 * k' ≤ n' + 1 := by
      have hns : n / s = n' + 1 := by omega
      have hnr := Nat.mod_lt n (show 0 < s by omega)
      have hnd := (Nat.div_add_mod n s).symm
      have h1 : s * (2 * k') < s * (n' + 2) := by nlinarith
      have h2 : 2 * k' < n' + 2 := lt_of_mul_lt_mul_left h1 (Nat.zero_le s)
      omega
    omega
  have hm'_hi : m' ≤ k' := min_le_left _ _
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX'_eq : δ' ^ 2 * n' / α' = (q' : ℝ) ^ 2 / (m' : ℝ) := by
    have hα'_pos : 0 < α' := by
      have : 0 < α' * n' := hmin_eq ▸ hm'_pos
      nlinarith
    dsimp [δ']
    rw [show ((q' : ℝ) / n') ^ 2 * n' / α' = (q' : ℝ) ^ 2 / (α' * n') by field_simp, hmin_eq]
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_le_X' : X ≤ δ' ^ 2 * n' / α' := by
    rw [hX'_eq, show X = (q' : ℝ) ^ 2 * (s : ℝ) / (k : ℝ) by
      dsimp [X]; rw [hqs, Nat.cast_mul]; field_simp]
    rw [div_le_div_iff₀ hk_r_pos hm'_pos]
    have hsm' : s * m' ≤ k :=
      (Nat.mul_le_mul_left s hm'_hi).trans (by linarith only [hk_div])
    have hsm'_r : (s : ℝ) * (m' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsm'
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsm'_r (sq_nonneg (q' : ℝ))
  have hX'_le_2X : δ' ^ 2 * n' / α' ≤ 2 * X := by
    rw [hX'_eq, show 2 * X = (q' : ℝ) ^ 2 * (2 * (s : ℝ)) / (k : ℝ) by
      dsimp [X]; rw [hqs, Nat.cast_mul]; field_simp]
    rw [div_le_div_iff₀ hm'_pos hk_r_pos]
    have hsm' : k ≤ 2 * s * m' := by
      calc
        k ≤ s * (k' + 1) := by linarith only [hk_div, hr₁_lt]
        _ ≤ s * (2 * m') := Nat.mul_le_mul_left s (by omega)
        _ = 2 * s * m' := by ring
    have hsm'_r : (k : ℝ) ≤ 2 * (s : ℝ) * (m' : ℝ) := by exact_mod_cast hsm'
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsm'_r (sq_nonneg (q' : ℝ))
  have hPlo' : layerNonzeroProb k' P ≤ min (Real.exp (-100 * δ' ^ 2 * n' / α')) (1 / 1000) := by
    refine hPlo.trans (min_le_min_right _ (Real.exp_le_exp.mpr ?_))
    rw [show -100 * δ' ^ 2 * n' / α' = -100 * (δ' ^ 2 * n' / α') by ring]
    linarith
  have hPhi' : Real.exp (-δ' ^ 2 * n' / (100 * α')) ≤ layerNonzeroProb K' P := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hPhi
    rw [show -δ' ^ 2 * n' / (100 * α') = -(δ' ^ 2 * n' / α') / 100 by ring]
    linarith
  exact (lemma_main hp hq' hk'_lo hk'_hi hK' hPlo' hPhi').trans (by exact_mod_cast hPdeg)

/-! ### Joint non-vacuity witness for the main lemma -/

/-- Unconditional non-degenerate joint-hypothesis witness for `lemma_main` (`lem:main`) over any
field `F` of prime characteristic `p` and any prime power `q = p^ℓ` (`ℓ ≥ 1`, so `q ≥ 2`): on
`n = 204 q` variables with `k = 101 q` and `K = 102 q`, Lucas's symmetric multilinear layer
separator `P` has `deg(P) = q`, vanishes on all of `{0, 1}^n_k` (`ψ_k(P) = 0`), and vanishes at
no point of `{0, 1}^n_K` (`ψ_K(P) = 1`), strictly satisfying every hypothesis of `lemma_main`. -/
theorem lemma_main_nonvacuous {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let q := p ^ ℓ
    let n := 204 * q
    let k := 101 * q
    let K := k + q
    2 ≤ q ∧ 100 * q < k ∧ k + 100 * q < n ∧
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree = q ∧
      layerNonzeroProb k P = 0 ∧
      layerNonzeroProb K P = 1 ∧
      layerNonzeroProb k P ≤
        min (Real.exp (-100 * ((q : ℝ) / n) ^ 2 * n / min ((k : ℝ) / n) (1 - (k : ℝ) / n)))
          (1 / 1000) ∧
      Real.exp (-((q : ℝ) / n) ^ 2 * n /
          (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n))) ≤ layerNonzeroProb K P := by
  intro q n k K
  let _ : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  refine ⟨hq2, by omega, by omega, ?_⟩
  obtain ⟨Q₀, _, _, hQ₀deg, hQ₀van, hQ₀nz⟩ :=
    corollary_lucas hp (n := n) (i := k) (q := q) (by omega) (by omega)
  have hvp_le : p ^ padicValNat p q ≤ q :=
    Nat.le_of_dvd (by omega) ((multiplicity_dvd_iff_le (by omega)).mpr Nat.padicValNat_def.le)
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  set P : MvPolynomial (Fin n) F := MvPolynomial.map φ Q₀
  have hvanP : ∀ a ∈ weightLayer n k, evalBitString P a = 0 := fun a ha ↦ by
    dsimp only [P]; rw [evalBitString_map, hQ₀van a ha, map_zero]
  have hnzP : ∀ a ∈ weightLayer n K, evalBitString P a ≠ 0 := fun a ha h0 ↦ by
    dsimp only [P] at h0; rw [evalBitString_map] at h0
    exact hQ₀nz a ha (hφ_inj (by rwa [map_zero]))
  have hmap_deg : P.totalDegree ≤ Q₀.totalDegree :=
    Finset.sup_le fun d hd ↦ Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) <|
      mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hd) (by rw [coeff_map, h0, map_zero])
  have hPdeg : P.totalDegree = q :=
    le_antisymm (hmap_deg.trans (hQ₀deg ▸ hvp_le))
      (by
        have hKmem : canonicalWeightVec n K ∈ weightLayer n K :=
          mem_weightLayer.mpr (weight_canonicalWeightVec (by omega))
        exact PaperLib.BooleanCube.hegedus_lemma hp rfl (by omega) hvanP hKmem (hnzP _ hKmem))
  have hPk : layerNonzeroProb k P = 0 := layerNonzeroProb_eq_zero_of_forall hvanP
  have hPK : layerNonzeroProb K P = 1 := layerNonzeroProb_eq_one_of_forall (by omega) hnzP
  refine ⟨P, hPdeg, hPk, hPK, ?_, ?_⟩
  · rw [hPk]; exact le_min (Real.exp_nonneg _) (by norm_num)
  · rw [hPK]; refine Real.exp_le_one_iff.mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_pos : 0 < min ((k : ℝ) / n) (1 - (k : ℝ) / n) :=
      lt_min (by positivity)
        (sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (show k < n by omega))))
    rw [show -((q : ℝ) / n) ^ 2 * n / (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n)) =
      -(((q : ℝ) / n) ^ 2 * n / (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n))) by ring]
    linarith [show 0 ≤ ((q : ℝ) / n) ^ 2 * n / (100 * min ((k : ℝ) / n) (1 - (k : ℝ) / n)) by
      positivity]

end Papers.arxiv_2202_04982
