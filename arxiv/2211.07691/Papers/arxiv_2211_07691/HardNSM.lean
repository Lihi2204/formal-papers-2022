module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.HardNW
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Non-Set-Multilinear Hard Polynomial `P_σ` for `APP`

Formalization of Lemma 4.9 (`lemma: nsm hard poly`, `sec_low_depth_lb.tex:253-257`,
`app_low_depth_lb.tex:209-237`) of `arXiv:2211.07691`:

- `factorial_le_three_mul_div_exp_pow`: elementary Stirling upper bound `m! ≤ 3 m (m / e)^m`.
- `card_my_le_card_mz`: `|M_y| ≤ |M_z|` for `n₀ = ⌊2 (d - k) (n / k)^{k / (d - k)}⌋` and
  `n₁ = n - n₀`.
- `nsmPoly`: `P_σ = ∑_{m ∈ M_y} m * σ(m)` for an injective map `σ : M_y ↪ M_z`.
- `choose_n1_ge_inv_12_pow_mul_monomialCount`: `n₁.choose k ≥ 12^(-k) * M(n, k)`.
- `nsmPoly_hard_app`: over **any** field `K` (including small characteristic), there exists
  `σ : M_y ↪ M_z` and every such `σ` satisfies `APP_{k, n₀}(P_σ) ≥ n₁.choose k ≥ 12^(-k) * M(n, k)`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial

variable {K : Type*} [Field K]

section NonSetMultilinearHardPoly

/-- Elementary upper bound on `m!`: for all `m ≥ 1`, `(m.factorial : ℝ) ≤ 3 * m * (m / e)^m`. -/
theorem factorial_le_three_mul_div_exp_pow {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ 3 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one, one_div]
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hexp_le : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ -(1 / ((m + 1 : ℕ) : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m +
          1 : ℕ) : ℝ) by positivity)
        have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith
      have h2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        have hinv : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have h3 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2 hm1_pos.le
        rwa [mul_one_div_cancel hm1_pos.ne'] at this
      calc Real.exp 1 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))) :=
            Real.exp_le_exp.mpr h3
        _ = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (3 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left ih hm1_pos.le
      _ = 3 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) * Real.exp 1) := by
          rw [pow_succ]
          field_simp [(Real.exp_pos 1).ne']
      _ ≤ 3 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) *
            (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1)) := by gcongr
      _ = 3 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          rw [← mul_pow]
          congr 2
          field_simp [hm_pos.ne', (Real.exp_pos 1).ne']

/-- **Claim `|M_y| ≤ |M_z|`** (`app_low_depth_lb.tex:212-228`): for
`120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, `d ≤ 30 * k`, `k ≤ d / 2 - √d / 8`,
`n₀ = ⌊2 (d - k) (n / k)^{k / (d - k)}⌋`, `n₁ = n - n₀`, we have `n₀ ≤ n / 2` and
`M(n₁, k) ≤ M(n₀, d - k)`. -/
theorem card_my_le_card_mz {n d k : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hk_lo : d ≤ 30 * k) (hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8) :
    let n₀_real : ℝ :=
      2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let n₀ : ℕ := ⌊n₀_real⌋.toNat
    let n₁ : ℕ := n - n₀
    n₀ ≤ n / 2 ∧ monomialCount n₁ k ≤ monomialCount n₀ (d - k) := by
  dsimp only
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have h100d2 : 100 * d ^ 2 ≤ n := (mul_100_sq_le_pow_four hd_lo).trans hd4
  have hk_ge4 : 4 ≤ k := by omega
  have h2k_le : 2 * k ≤ d := by
    have : (2 * k : ℝ) ≤ d := by linarith [Real.sqrt_nonneg d]
    exact_mod_cast this
  have hdk_ge60 : 60 ≤ d - k := by omega
  obtain ⟨hn₀_pos, hn₀_ub, _, _⟩ :=
    nw_param_bounds hd_lo hd_hi (by omega : n ≤ 4 * n) le_rfl hk_lo hk_hi
  set n₀_real : ℝ :=
    2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  set n₀ : ℕ := ⌊n₀_real⌋.toNat
  set n₁ : ℕ := n - n₀
  have hn₀_le_real : (n₀ : ℝ) ≤ n₀_real := by
    have hcast : (n₀ : ℝ) = (⌊n₀_real⌋ : ℝ) := by
      dsimp only [n₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn₀_pos.le)
    rw [hcast]; exact Int.floor_le _
  have hn₀_ge_sub1 : n₀_real - 1 ≤ (n₀ : ℝ) := by
    have hcast : (n₀ : ℝ) = (⌊n₀_real⌋ : ℝ) := by
      dsimp only [n₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn₀_pos.le)
    rw [hcast]; linarith [Int.sub_one_lt_floor n₀_real]
  have hn₀_half : n₀ ≤ n / 2 := by
    have h1 : (n₀ : ℝ) ≤ (n : ℝ) / 2 := by
      calc (n₀ : ℝ) ≤ n₀_real := hn₀_le_real
        _ ≤ (n : ℝ) / (32768 * (d : ℝ)) := hn₀_ub
        _ ≤ (n : ℝ) / 2 := by
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) ?_
            have : (120 : ℝ) ≤ d := by exact_mod_cast hd_lo
            linarith
    have h2 : 2 * n₀ ≤ n := by
      have : (2 * n₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    omega
  refine ⟨hn₀_half, ?_⟩
  have hn_ge_k : k ≤ n := by nlinarith
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [one_le_div (by positivity)]; exact_mod_cast hn_ge_k
  have hn₀_real_ge120 : (120 : ℝ) ≤ n₀_real := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) :=
      Real.one_le_rpow hnk_ge1 (by positivity)
    have h2 : (60 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast hdk_ge60
    dsimp only [n₀_real]
    nlinarith
  have hn₀_ge19 : (19 / 10 : ℝ) * ((d - k : ℕ) : ℝ) *
      ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ)) ≤ (n₀ : ℝ) := by
    have : (19 / 20 : ℝ) * n₀_real ≤ n₀_real - 1 := by linarith
    dsimp only [n₀_real] at this ⊢
    linarith
  have hMy_ub : (monomialCount n₁ k : ℝ) ≤
    ((101 / 100 : ℝ) * Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    have h1 : (monomialCount n₁ k : ℝ) * (k.factorial : ℝ) ≤ ((n₁ + k : ℕ) : ℝ) ^ k := by
      rw [monomialCount_eq_choose]
      have hnat : (n₁ + k - 1).choose k * k.factorial ≤ (n₁ + k) ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) k)
      exact_mod_cast hnat
    have h2 : ((n₁ + k : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (n : ℝ) := by
      have : 100 * k ≤ n := by nlinarith
      have : n₁ ≤ n := Nat.sub_le n n₀
      have : 100 * (n₁ + k) ≤ 101 * n := by omega
      have hR : (100 * (n₁ + k : ℕ) : ℝ) ≤ 101 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hfac := div_exp_pow_le_factorial k
    have hpos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    calc (monomialCount n₁ k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k
        ≤ (monomialCount n₁ k : ℝ) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
      _ ≤ ((n₁ + k : ℕ) : ℝ) ^ k := h1
      _ ≤ ((101 / 100 : ℝ) * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h2 k
      _ = ((101 / 100 : ℝ) * Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k *
            ((k : ℝ) / Real.exp 1) ^ k := by
          rw [← mul_pow]; congr 1
          field_simp [(Real.exp_pos 1).ne', show (k : ℝ) ≠ 0 by positivity]
  have hMz_lb : ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k /
      (3 * ((d - k : ℕ) : ℝ)) ≤ (monomialCount n₀ (d - k) : ℝ) := by
    have h1 : (n₀ : ℝ) ^ (d - k) ≤ (monomialCount n₀ (d - k) : ℝ) * ((d - k).factorial : ℝ) := by
      rw [monomialCount_eq_choose]
      have hnat : n₀ ^ (d - k) ≤ (n₀ + (d - k) - 1).choose (d - k) * (d - k).factorial := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        calc n₀ ^ (d - k) = ∏ _j ∈ Finset.range (d - k), n₀ := by simp
          _ ≤ ∏ j ∈ Finset.range (d - k), (n₀ + (d - k) - 1 - j) := by
              refine Finset.prod_le_prod fun j hj => ?_
              have := Finset.mem_range.mp hj
              omega
      exact_mod_cast hnat
    have hfac := factorial_le_three_mul_div_exp_pow (show 1 ≤ d - k by omega)
    have hpow_n₀ : ((19 / 10 : ℝ) * ((d - k : ℕ) : ℝ)) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k ≤
        (n₀ : ℝ) ^ (d - k) := by
      have h := pow_le_pow_left₀ (by positivity) hn₀_ge19 (d - k)
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / (k : ℝ)) ^ _),
        ← Real.rpow_mul (by positivity)] at h
      have hdk_ne : ((d - k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hdk_ne, Real.rpow_natCast] at h
      exact h
    rw [div_le_iff₀ (by positivity)]
    have hmul : (((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k) *
        (((d - k : ℕ) : ℝ) / Real.exp 1) ^ (d - k) ≤
        (monomialCount n₀ (d - k) : ℝ) * (3 * ((d - k : ℕ) : ℝ)) *
          (((d - k : ℕ) : ℝ) / Real.exp 1) ^ (d - k) := by
      calc (((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k) *
            (((d - k : ℕ) : ℝ) / Real.exp 1) ^ (d - k)
          = (((19 / 10 : ℝ) * Real.exp 1) * (((d - k : ℕ) : ℝ) / Real.exp 1)) ^ (d - k) *
              ((n : ℝ) / (k : ℝ)) ^ k := by rw [mul_pow]; ring
        _ = ((19 / 10 : ℝ) * ((d - k : ℕ) : ℝ)) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k := by
            congr 2; field_simp [(Real.exp_pos 1).ne']
        _ ≤ (n₀ : ℝ) ^ (d - k) := hpow_n₀
        _ ≤ (monomialCount n₀ (d - k) : ℝ) * ((d - k).factorial : ℝ) := h1
        _ ≤ (monomialCount n₀ (d - k) : ℝ) *
              (3 * ((d - k : ℕ) : ℝ) * (((d - k : ℕ) : ℝ) / Real.exp 1) ^ (d - k)) :=
            mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
        _ = (monomialCount n₀ (d - k) : ℝ) * (3 * ((d - k : ℕ) : ℝ)) *
              (((d - k : ℕ) : ℝ) / Real.exp 1) ^ (d - k) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hcomp : ((101 / 100 : ℝ) * Real.exp 1) ^ k * (3 * ((d - k : ℕ) : ℝ)) ≤
      ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) := by
    have h3m : 3 * ((d - k : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (d - k) := by
      suffices ∀ m : ℕ, 10 ≤ m → 3 * (m : ℝ) ≤ (3 / 2 : ℝ) ^ m from this (d - k) (by omega)
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        have hmR : (10 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith
    have h18 : ((101 / 100 : ℝ) * Real.exp 1) ^ k * (3 / 2 : ℝ) ^ (d - k) ≤
        ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) := by
      have hk_le_dk : k ≤ d - k := by omega
      have h1 : ((101 / 100 : ℝ) * Real.exp 1) ^ k ≤ ((101 / 100 : ℝ) * Real.exp 1) ^ (d - k) := by
        refine pow_le_pow_right₀ ?_ hk_le_dk
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc ((101 / 100 : ℝ) * Real.exp 1) ^ k * (3 / 2 : ℝ) ^ (d - k)
          ≤ ((101 / 100 : ℝ) * Real.exp 1) ^ (d - k) * (3 / 2 : ℝ) ^ (d - k) := by gcongr
        _ = ((101 / 100 : ℝ) * (3 / 2 : ℝ) * Real.exp 1) ^ (d - k) := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := Real.exp_pos 1
            nlinarith
    calc ((101 / 100 : ℝ) * Real.exp 1) ^ k * (3 * ((d - k : ℕ) : ℝ))
        ≤ ((101 / 100 : ℝ) * Real.exp 1) ^ k * (3 / 2 : ℝ) ^ (d - k) := by gcongr
      _ ≤ ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) := h18
  have hR : (monomialCount n₁ k : ℝ) ≤ (monomialCount n₀ (d - k) : ℝ) := by
    calc (monomialCount n₁ k : ℝ)
        ≤ ((101 / 100 : ℝ) * Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := hMy_ub
      _ = ((101 / 100 : ℝ) * Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) / (3 * ((d - k : ℕ) : ℝ)) *
            ((n : ℝ) / (k : ℝ)) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by positivity)]
          exact hcomp
      _ = ((19 / 10 : ℝ) * Real.exp 1) ^ (d - k) * ((n : ℝ) / (k : ℝ)) ^ k /
            (3 * ((d - k : ℕ) : ℝ)) := by ring
      _ ≤ (monomialCount n₀ (d - k) : ℝ) := hMz_lb
  exact_mod_cast hR

/-- The non-set-multilinear hard polynomial `P_σ = ∑_{m ∈ M_y} m * σ(m)`
(`sec_low_depth_lb.tex:253`), where `y = {0, …, n₁ - 1}` and `z = {n₁, …, n₁ + n₀ - 1}`. -/
noncomputable def nsmPoly (K : Type*) [CommSemiring K] {n₁ n₀ k m : ℕ}
    (σ : { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } ↪ { e : Fin n₀ →₀ ℕ // e ∈ expSet n₀ m }) :
    MvPolynomial (Fin (n₁ + n₀)) K :=
  ∑ e : { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k },
    monomial (Finsupp.mapDomain (Fin.castAdd n₀) e.1 +
      Finsupp.mapDomain (Fin.natAdd n₁) (σ e).1) 1

theorem isHomogeneous_nsmPoly (K : Type*) [CommSemiring K] {n₁ n₀ k m : ℕ}
    (σ : { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } ↪ { e : Fin n₀ →₀ ℕ // e ∈ expSet n₀ m }) :
    (nsmPoly K σ).IsHomogeneous (k + m) := by
  unfold nsmPoly
  refine IsHomogeneous.sum _ _ _ fun e _ => ?_
  have hdeg : (Finsupp.mapDomain (Fin.castAdd n₀) e.1 +
      Finsupp.mapDomain (Fin.natAdd n₁) (σ e).1).degree = k + m := by
    rw [map_add]
    have h1 : (Finsupp.mapDomain (Fin.castAdd n₀) e.1).degree = k := by
      change (Finsupp.mapDomain (Fin.castAdd n₀) e.1).sum (fun _ v => v) = k
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact mem_expSet_iff.mp e.2
    have h2 : (Finsupp.mapDomain (Fin.natAdd n₁) (σ e).1).degree = m := by
      change (Finsupp.mapDomain (Fin.natAdd n₁) (σ e).1).sum (fun _ v => v) = m
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact mem_expSet_iff.mp (σ e).2
    rw [h1, h2]
  intro u hu
  rw [MvPolynomial.coeff_monomial] at hu
  split_ifs at hu with h
  · subst h; simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hdeg
  · exact absurd rfl hu

/-- **Claim `M(n₁, k) ≥ 2^{-O(k)} M(n, k)`** (`app_low_depth_lb.tex:230-237`):
when `n₀ ≤ n / 2` and `1 ≤ k ≤ n₁ := n - n₀`, both `n₁.choose k` and `M(n₁, k)` are at least
`12^(-k) * M(n, k)`. -/
theorem choose_n1_ge_inv_12_pow_mul_monomialCount {n n₀ k : ℕ} (hn₀ : n₀ ≤ n / 2)
    (hk1 : 1 ≤ k) (hkn1 : k ≤ n - n₀) :
    ((12 : ℝ) ^ k)⁻¹ * (monomialCount n k : ℝ) ≤ ((n - n₀).choose k : ℝ) := by
  set n₁ := n - n₀
  have hn_pos : 0 < n := by omega
  have hkn : k ≤ n := by omega
  have hMk := (monomialCount_bounds hn_pos hk1 hkn).2
  have hchoose_lb : ((n₁ : ℝ) / (k : ℝ)) ^ k ≤ (n₁.choose k : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hmul : (n₁.choose k : ℝ) * (k.factorial : ℝ) =
        ∏ j ∈ Finset.range k, ((n₁ - j : ℕ) : ℝ) := by
      have hnat : n₁.choose k * k.factorial = ∏ j ∈ Finset.range k, (n₁ - j) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast hnat
    have hratio : (n₁.choose k : ℝ) =
        ∏ j ∈ Finset.range k, (((n₁ - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib, ← hmul]
      have hfac : ∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) = (k.factorial : ℝ) := by
        have : ∏ j ∈ Finset.range k, (k - j) = k.factorial := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
        exact_mod_cast this
      rw [hfac, mul_div_cancel_right₀ _ (by positivity)]
    rw [hratio]
    calc ((n₁ : ℝ) / (k : ℝ)) ^ k = ∏ _j ∈ Finset.range k, ((n₁ : ℝ) / (k : ℝ)) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range k, (((n₁ - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hkj : 0 < k - j := by omega
          have hjn : j ≤ n₁ := by omega
          rw [div_le_div_iff₀ hkpos (by exact_mod_cast hkj), Nat.cast_sub hjn, Nat.cast_sub hjk.le]
          have hkn1R : (k : ℝ) ≤ n₁ := by exact_mod_cast hkn1
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hn_le_2n1 : (n : ℝ) ≤ 2 * (n₁ : ℝ) := by
    have : n ≤ 2 * n₁ := by omega
    exact_mod_cast this
  rw [inv_mul_le_iff₀ (by positivity)]
  calc (monomialCount n k : ℝ) ≤ (6 * (n : ℝ) / (k : ℝ)) ^ k := hMk
    _ ≤ (12 * (n₁ : ℝ) / (k : ℝ)) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [div_le_div_iff_of_pos_right (by positivity)]
        linarith
    _ = (12 : ℝ) ^ k * ((n₁ : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ (12 : ℝ) ^ k * (n₁.choose k : ℝ) := mul_le_mul_of_nonneg_left hchoose_lb (by positivity)

/-- **Lemma 4.9 (`APP(P_σ) ≥ 2^{-O(k)} M(n, k)`)** (`lemma: nsm hard poly`,
`sec_low_depth_lb.tex:253-257`, `app_low_depth_lb.tex:209-237`):
over **any** field `K` (including finite fields of small characteristic!), for any
`120 ≤ d ≤ (1/150) * (log₂ n / log₂ log₂ n)²`, `d ≤ 30 * k`, `k ≤ d / 2 - √d / 8`,
`n₀ = ⌊2 (d - k) (n / k)^{k / (d - k)}⌋`, `n₁ = n - n₀`, and **any** injective map
`σ : M_y ↪ M_z`, we have
1. `n₁.choose k ≤ APP_{k, n₀}(P_σ)`;
2. `((12 : ℝ) ^ k)⁻¹ * M(n, k) ≤ APP_{k, n₀}(P_σ)`. -/
theorem nsmPoly_hard_app {n d k : ℕ} (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hk_lo : d ≤ 30 * k) (hk_hi : (k : ℝ) ≤ (d : ℝ) / 2 - Real.sqrt d / 8) :
    let n₀_real : ℝ :=
      2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
    let n₀ : ℕ := ⌊n₀_real⌋.toNat
    let n₁ : ℕ := n - n₀
    Nonempty ({ e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } ↪
      { e : Fin n₀ →₀ ℕ // e ∈ expSet n₀ (d - k) }) ∧
    ∀ σ : { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } ↪
        { e : Fin n₀ →₀ ℕ // e ∈ expSet n₀ (d - k) },
      n₁.choose k ≤ affineProjPartialDim k n₀ (nsmPoly K σ) ∧
      ((12 : ℝ) ^ k)⁻¹ * (monomialCount n k : ℝ) ≤
        (affineProjPartialDim k n₀ (nsmPoly K σ) : ℝ) := by
  classical
  dsimp only
  obtain ⟨hn₀_half, hcard_le⟩ := card_my_le_card_mz hd_lo hd_hi hk_lo hk_hi
  set n₀_real : ℝ :=
    2 * ((d - k : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / ((d - k : ℕ) : ℝ))
  set n₀ : ℕ := ⌊n₀_real⌋.toNat
  set n₁ : ℕ := n - n₀
  have hcard_fintype :
      Fintype.card { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } ≤
        Fintype.card { e : Fin n₀ →₀ ℕ // e ∈ expSet n₀ (d - k) } := by
    rw [Fintype.card_coe, Fintype.card_coe, card_expSet, card_expSet]
    exact hcard_le
  refine ⟨Function.Embedding.nonempty_of_card_le hcard_fintype, fun σ => ?_⟩
  let A : Matrix (Fin (n₁ + n₀)) (Fin n₀) K := Matrix.of fun u j =>
    if u = Fin.natAdd n₁ j then 1 else 0
  let setToExp (S : { S : Finset (Fin n₁) // S.card = k }) :
      { e : Fin n₁ →₀ ℕ // e ∈ expSet n₁ k } :=
    ⟨∑ i ∈ S.1, Finsupp.single i 1, mem_expSet_iff.mpr (by
      rw [map_sum]; simp [Finsupp.degree_single, S.2])⟩
  have hsetToExp_inj : Function.Injective setToExp := by
    intro S₁ S₂ h
    apply Subtype.ext
    ext i
    have hi := congrArg (fun x => x.1 i) h
    simp only [setToExp, Finsupp.finsetSum_apply] at hi
    have hval : ∀ (S : Finset (Fin n₁)), (∑ j ∈ S, Finsupp.single j (1 : ℕ) i) =
        if i ∈ S then 1 else 0 := fun S => by
      by_cases hmem : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp [hmem]
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hmem h
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hmem (h ▸ hj)
        simp [hji]
    rw [hval S₁.1, hval S₂.1] at hi
    by_cases h1 : i ∈ S₁.1 <;> by_cases h2 : i ∈ S₂.1 <;> simp_all
  have hderiv_term : ∀ (S : Finset (Fin n₁)) (e : Fin n₁ →₀ ℕ) (f : Fin n₀ →₀ ℕ),
      e.degree = S.card →
      pderivMultiset (S.val.map (Fin.castAdd n₀))
        (monomial (Finsupp.mapDomain (Fin.castAdd n₀) e +
          Finsupp.mapDomain (Fin.natAdd n₁) f) (1 : K)) =
      if e = ∑ i ∈ S, Finsupp.single i 1 then
        monomial (Finsupp.mapDomain (Fin.natAdd n₁) f) 1
      else 0 := by
    intro S e f hdeg
    induction S using Finset.induction_on generalizing e with
    | empty =>
      simp only [Finset.card_empty, Finset.empty_val, Multiset.map_zero, pderivMultiset_zero,
        Finset.sum_empty] at hdeg ⊢
      have he0 : e = 0 := by
        ext i
        have hle : e i ≤ e.degree := by
          change e i ≤ ∑ j ∈ e.support, e j
          by_cases hi : i ∈ e.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        change e i = 0
        omega
      simp [he0]
    | insert a S ha ih =>
      have hval : (insert a S).val.map (Fin.castAdd n₀) =
          S.val.map (Fin.castAdd n₀) + {Fin.castAdd n₀ a} := by
        rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons]
        conv_rhs => rw [add_comm, Multiset.singleton_add]
      rw [hval, pderivMultiset_add_apply, pderivMultiset_singleton_apply]
      set em := Finsupp.mapDomain (Fin.castAdd n₀) e + Finsupp.mapDomain (Fin.natAdd n₁) f
      have hem_a : em (Fin.castAdd n₀ a) = e a := by
        dsimp only [em]
        rw [Finsupp.add_apply]
        have hmap_e : Finsupp.mapDomain (Fin.castAdd n₀) e (Fin.castAdd n₀ a) = e a := by
          rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
          by_cases ha_supp : a ∈ e.support
          · rw [Finset.sum_eq_single a]
            · simp
            · intro i _ hia
              have hne : Fin.castAdd n₀ i ≠ Fin.castAdd n₀ a :=
                fun h => hia (Fin.castAdd_injective n₁ n₀ h)
              simp [hne]
            · intro h; exact absurd ha_supp h
          · rw [Finsupp.notMem_support_iff.mp ha_supp]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hia : i ≠ a := fun h => ha_supp (h ▸ hi)
            have hne : Fin.castAdd n₀ i ≠ Fin.castAdd n₀ a :=
              fun h => hia (Fin.castAdd_injective n₁ n₀ h)
            simp [hne]
        have h0 : Finsupp.mapDomain (Fin.natAdd n₁) f (Fin.castAdd n₀ a) = 0 := by
          apply Finsupp.mapDomain_of_notMem_range
          rintro ⟨j, hj⟩
          have := congrArg Fin.val hj
          simp at this; omega
        rw [hmap_e, h0, add_zero]
      by_cases hea0 : e a = 0
      · have hpd0 : pderiv (Fin.castAdd n₀ a) (monomial em (1 : K)) = 0 := by
          rw [pderiv_monomial, hem_a, hea0, Nat.cast_zero, mul_zero, map_zero]
        rw [hpd0, map_zero]
        have hne : e ≠ ∑ i ∈ insert a S, Finsupp.single i 1 := by
          intro heq
          have ha1 := congrArg (fun g : Fin n₁ →₀ ℕ => g a) heq
          rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_eq_same] at ha1
          omega
        simp [hne]
      · by_cases hea1 : e a = 1
        · set e' : Fin n₁ →₀ ℕ := e - Finsupp.single a 1
          have he_eq : e = e' + Finsupp.single a 1 := by
            ext i
            simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · simp
          have hsub_em : em - Finsupp.single (Fin.castAdd n₀ a) 1 =
              Finsupp.mapDomain (Fin.castAdd n₀) e' + Finsupp.mapDomain (Fin.natAdd n₁) f := by
            ext u
            simp only [em, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            have h1 : Finsupp.mapDomain (Fin.castAdd n₀) e =
                Finsupp.mapDomain (Fin.castAdd n₀) e' + Finsupp.single (Fin.castAdd n₀ a) 1 := by
              rw [he_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
            rw [h1, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
          have hpd1 : pderiv (Fin.castAdd n₀ a) (monomial em (1 : K)) =
              monomial (Finsupp.mapDomain (Fin.castAdd n₀) e' +
                Finsupp.mapDomain (Fin.natAdd n₁) f) (1 : K) := by
            rw [pderiv_monomial, hem_a, hea1, Nat.cast_one, mul_one, hsub_em]
          have hdeg' : e'.degree = S.card := by
            have hd := congrArg Finsupp.degree he_eq
            rw [map_add, Finsupp.degree_single, hdeg, Finset.card_insert_of_notMem ha] at hd
            omega
          rw [hpd1, ih e' hdeg']
          have hiff : e' = ∑ i ∈ S, Finsupp.single i 1 ↔
              e = ∑ i ∈ insert a S, Finsupp.single i 1 := by
            rw [Finset.sum_insert ha, he_eq, add_comm (Finsupp.single a 1)]
            exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
          by_cases hcond : e' = ∑ i ∈ S, Finsupp.single i 1
          · simp [hcond, hiff.mp hcond]
          · simp [hcond, mt hiff.mpr hcond]
        · set e' : Fin n₁ →₀ ℕ := e - Finsupp.single a 1
          have he_eq : e = e' + Finsupp.single a 1 := by
            ext i
            simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · simp
          have hsub_em : em - Finsupp.single (Fin.castAdd n₀ a) 1 =
              Finsupp.mapDomain (Fin.castAdd n₀) e' + Finsupp.mapDomain (Fin.natAdd n₁) f := by
            ext u
            simp only [em, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            have h1 : Finsupp.mapDomain (Fin.castAdd n₀) e =
                Finsupp.mapDomain (Fin.castAdd n₀) e' + Finsupp.single (Fin.castAdd n₀ a) 1 := by
              rw [he_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
            rw [h1, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs <;> omega
          have hpd : pderiv (Fin.castAdd n₀ a) (monomial em (1 : K)) =
              ((e a : ℕ) : K) • monomial (Finsupp.mapDomain (Fin.castAdd n₀) e' +
                Finsupp.mapDomain (Fin.natAdd n₁) f) (1 : K) := by
            rw [pderiv_monomial, hem_a, one_mul, hsub_em, smul_monomial, smul_eq_mul, mul_one]
          have hdeg' : e'.degree = S.card := by
            have hd := congrArg Finsupp.degree he_eq
            rw [map_add, Finsupp.degree_single, hdeg, Finset.card_insert_of_notMem ha] at hd
            omega
          have hne' : e' ≠ ∑ i ∈ S, Finsupp.single i 1 := by
            intro heq
            have h1 := congrArg (fun g : Fin n₁ →₀ ℕ => g a) heq
            have h2 : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) a = 0 := by
              rw [Finsupp.finsetSum_apply]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hia : i ≠ a := fun h => ha (h ▸ hi)
              simp [hia]
            rw [h2] at h1
            have h3 : e' a = e a - 1 := by simp [e']
            omega
          have hne : e ≠ ∑ i ∈ insert a S, Finsupp.single i 1 := by
            intro heq
            have h1 := congrArg (fun g : Fin n₁ →₀ ℕ => g a) heq
            rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_eq_same] at h1
            have h2 : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) a = 0 := by
              rw [Finsupp.finsetSum_apply]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hia : i ≠ a := fun h => ha (h ▸ hi)
              simp [hia]
            rw [h2] at h1
            omega
          rw [hpd, map_smul, ih e' hdeg']
          simp [hne', hne]
  have hA_z : ∀ f : Fin n₀ →₀ ℕ,
      linearSubst A (monomial (Finsupp.mapDomain (Fin.natAdd n₁) f) (1 : K)) =
        monomial f 1 := by
    intro f
    rw [linearSubst, aeval_monomial, algebraMap_eq, map_one, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have hX : ∀ j : Fin n₀,
        (∑ r : Fin n₀, C (A (Fin.natAdd n₁ j) r) * (X r : MvPolynomial (Fin n₀) K)) = X j := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp [A]
      · intro r _ hrj
        have hne : Fin.natAdd n₁ j ≠ Fin.natAdd n₁ r :=
          fun h => hrj (Fin.natAdd_injective _ _ h).symm
        simp [A, hne]
      · simp
    have hprod : (f.prod fun j v =>
        (∑ r : Fin n₀, C (A (Fin.natAdd n₁ j) r) * (X r : MvPolynomial (Fin n₀) K)) ^ v) =
        f.prod fun j v => (X j : MvPolynomial (Fin n₀) K) ^ v := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [hX j]
    rw [hprod]
    symm
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
  have hmem : ∀ S : { S : Finset (Fin n₁) // S.card = k },
      monomial (σ (setToExp S)).1 (1 : K) ∈ projPartialSpace k A (nsmPoly K σ) := by
    intro S
    rw [projPartialSpace_eq_span, ← hA_z (σ (setToExp S)).1]
    refine Submodule.subset_span ⟨_, Finset.mem_coe.mpr ?_, rfl⟩
    rw [mem_pderivSet_iff]
    refine ⟨S.1.val.map (Fin.castAdd n₀), by rw [Multiset.card_map, ← Finset.card_def]; exact S.2,
      ?_⟩
    rw [nsmPoly, map_sum, Finset.sum_eq_single (setToExp S)]
    · rw [hderiv_term S.1 (setToExp S).1 (σ (setToExp S)).1
        (by rw [S.2]; exact mem_expSet_iff.mp (setToExp S).2)]
      simp [setToExp]
    · intro e _ hne
      rw [hderiv_term S.1 e.1 (σ e).1 (by rw [S.2]; exact mem_expSet_iff.mp e.2)]
      have hne' : e.1 ≠ ∑ i ∈ S.1, Finsupp.single i 1 := fun h => hne (Subtype.ext h)
      simp [hne']
    · simp
  have hlin : LinearIndependent K (fun S : { S : Finset (Fin n₁) // S.card = k } =>
      (⟨monomial (σ (setToExp S)).1 (1 : K), hmem S⟩ : projPartialSpace k A (nsmPoly K σ))) := by
    have hinj : Function.Injective (fun S : { S : Finset (Fin n₁) // S.card = k } =>
        (σ (setToExp S)).1) := fun _ _ h => hsetToExp_inj (σ.injective (Subtype.ext h))
    have hbase : LinearIndependent K (fun S : { S : Finset (Fin n₁) // S.card = k } =>
        (monomial (σ (setToExp S)).1 (1 : K) : MvPolynomial (Fin n₀) K)) :=
      (MvPolynomial.basisMonomials (Fin n₀) K).linearIndependent.comp _ hinj
    exact hbase.of_comp (projPartialSpace k A (nsmPoly K σ)).subtype
  have : FiniteDimensional K (projPartialSpace k A (nsmPoly K σ)) :=
    finiteDimensional_projPartialSpace k A _
  have hcard_S : Fintype.card { S : Finset (Fin n₁) // S.card = k } = n₁.choose k := by
    have heq : { S : Finset (Fin n₁) // S.card = k } ≃
        Finset.powersetCard k (Finset.univ : Finset (Fin n₁)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hdim : n₁.choose k ≤ affineProjPartialDim k n₀ (nsmPoly K σ) := by
    calc n₁.choose k = Fintype.card { S : Finset (Fin n₁) // S.card = k } := hcard_S.symm
      _ ≤ Module.finrank K (projPartialSpace k A (nsmPoly K σ)) := hlin.fintype_card_le_finrank
      _ ≤ affineProjPartialDim k n₀ (nsmPoly K σ) := finrank_projPartialSpace_le_app k n₀ A _
  have hd4 : d ^ 4 ≤ n := deg_pow_four_le_n hd_lo hd_hi
  have h100d2 : 100 * d ^ 2 ≤ n := (mul_100_sq_le_pow_four hd_lo).trans hd4
  have hkn1 : k ≤ n₁ := by
    have h2k : 2 * k ≤ d := by
      have : (2 * k : ℝ) ≤ d := by linarith [Real.sqrt_nonneg d]
      exact_mod_cast this
    have : 2 * d ≤ n := by nlinarith
    omega
  refine ⟨hdim, ?_⟩
  exact (choose_n1_ge_inv_12_pow_mul_monomialCount hn₀_half (by omega) hkn1).trans
    (by exact_mod_cast hdim)

end NonSetMultilinearHardPoly

end Papers.arxiv_2211_07691
