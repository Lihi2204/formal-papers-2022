module

public import Papers.arxiv_2201_07405.IterationScales

/-!
# Nash-Moser Step Lemmas (Lemmas 4.6–4.12) and Initial Step (Proposition 4.13, `\label{prop0}`)

Diagonal homological elimination (Lemma 4.6, `\label{Dklem}`), conjugated perturbation bounds
(Lemma 4.7, `\label{QDTlem}`), off-diagonal homological steps (Lemmas 4.8, 4.10: `\label{Wk1lem}`,
`\label{Vk1lem}`), remainder estimates (Lemmas 4.11–4.12, `\label{Rk1lem1}`, `\label{Rk1lem2}`), and
initial step (Proposition 4.13, `\label{prop0}`).

## Main declarations

- **Step lemmas (`Dklem`, `QDTlem`, `Wk1lem`, `Vk1lem`, `Rk1lem1`, `Rk1lem2`)**:
  `Papers.arxiv_2201_07405.nashMoser_Dk_solve`, `Papers.arxiv_2201_07405.nashMoser_QDT_bounds`,
  `Papers.arxiv_2201_07405.nashMoser_Wk1_Vk1_bounds`,
  `Papers.arxiv_2201_07405.nashMoser_Rk1_prime_bounds`,
  `Papers.arxiv_2201_07405.nashMoser_Rk1_double_prime_bounds`.
- **Initial step**: `Papers.arxiv_2201_07405.nashMoser_init_inverse`,
  `Papers.arxiv_2201_07405.nashMoser_init_inverse_of_diag_zero`.

## Source correspondence

- `main.tex`:
  - Section 4.1, Lemmas 4.6–4.8 and 4.10–4.12 (`\label{Dklem}`–`\label{Rk1lem2}`, lines 1177–1545).
  - Section 4.2, Proposition 4.13 (`\label{prop0}`, lines 1622–1742): `nashMoser_init_inverse`,
    `nashMoser_init_inverse_of_diag_zero`.

## Implementation notes

- In Proposition 4.13 (`\label{prop0}`, line 1646), the proof asserts `\overline{T} = 0`, which is
  absent from the hypotheses of Proposition 4.13, Theorem 5.1 (`\label{itthm}`), and Theorem 2.1
  (`\label{mthm1}`; counterexample in `IterationTheorem.lean`). Setting `D_0 = -\overline{T_0}`
  (`= 0` when `\overline{T} = 0`) solves `[D, W_1] + T_0 + D_0 = 0` and preserves every estimate in
  Proposition 4.13 verbatim.
- In Lemma 4.7 (`\label{QDTlem}`, lines 1244–1256), the high-regularity factor `K_1(s)` from
  `\eqref{Xins}` is omitted in the intermediate display; absorbing
  `\max_{s \in [\alpha_0, \alpha_1]} K_1(s)` into `\theta_0 \ge C` preserves all bounds.
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

/-! ### 1. Step lemmas (`Dklem`, `QDTlem`, `Wk1lem`, `Vk1lem`, `Rk1lem1`, `Rk1lem2`) -/

section StepLemmas

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma inv_one_sub_rpow_pos {r : ℝ} (hr : r < 0) {Θ : ℝ} (hΘ : 1 < Θ) :
    0 < 1 - Θ ^ r := by
  have hlt : Θ ^ r < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ hr
  linarith

private lemma Qk_sub_idMatrix_norm_le {α₀ α₁ α τ δ θ₀ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hκ : α₀ - α + τ + 6 * δ < 0) (hα₁ : α₀ ≤ α₁) (hΘ1 : 1 < Θ) (hθ₀ : 1 < θ₀)
    (hC_sum : (1 - Θ ^ (α₀ - α + τ + 6 * δ))⁻¹ ≤
      θ₀ ^ (-(α₀ - α + τ + 6 * δ)) * (10 * tameC0 d α₀)⁻¹)
    {k : ℕ} {Q Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hQ0 : Q 0 = idMatrix d) (hQinv0 : Qinv 0 = idMatrix d)
    (hQl : ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
      sobolevNorm B s (Qinv l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
      sobolevNorm B s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
      sobolevNorm B s (Qinv l - Qinv (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
      sobolevNorm B s (Q l - Q (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) :
    MemSobolev B α₀ (Q k) ∧ MemSobolev B α₀ (Qinv k) ∧
      tameC0 d α₀ * sobolevNorm B α₀ (Q k - idMatrix d) ≤ 1 / 10 ∧
      tameC0 d α₀ * sobolevNorm B α₀ (Qinv k - idMatrix d) ≤ 1 / 10 := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  have hI := memSobolev_idMatrix (B := B) hα₀_pos.le
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [hQ0, hQinv0, sub_self, sobolevNorm_zero, mul_zero]
    exact ⟨hI, hI, by norm_num, by norm_num⟩
  · obtain ⟨hQk, hQik, _, _, _, _⟩ := hQl k hk1 le_rfl α₀ hα₀_mem
    have htele : ∀ F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ, F 0 = idMatrix d →
        (∀ l, 1 ≤ l → l ≤ k → MemSobolev B α₀ (F l)) →
        (∀ l, 1 ≤ l → l ≤ k →
          sobolevNorm B α₀ (F l - F (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α + τ + 6 * δ)) →
        tameC0 d α₀ * sobolevNorm B α₀ (F k - idMatrix d) ≤ 1 / 10 := by
      intro F hF0 hFm hFdiff
      have hmem_d : ∀ i ∈ Finset.range k, MemSobolev B α₀ (F (i + 1) - F i) := fun i hi ↦ by
        rcases i with _ | i
        · rw [hF0]; exact (hFm 1 (by omega) hk1).sub hI
        · exact (hFm (i + 2) (by omega) (Finset.mem_range.mp hi)).sub
            (hFm (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega))
      have hsum_eq : ∑ i ∈ Finset.range k, (F (i + 1) - F i) = F k - idMatrix d := by
        simpa [hF0] using Finset.sum_range_sub (fun i ↦ F i) k
      have htri := (memSobolev_finset_sum (Finset.range k) hα₀_pos.le
        (fun i ↦ F (i + 1) - F i) hmem_d).2
      rw [hsum_eq] at htri
      have hterm : ∀ i ∈ Finset.range k, sobolevNorm B α₀ (F (i + 1) - F i) ≤
          θ₀ ^ (α₀ - α + τ + 6 * δ) * (Θ ^ (α₀ - α + τ + 6 * δ)) ^ i := fun i hi ↦ by
        have h1 := hFdiff (i + 1) (by omega) (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, scaleTheta_def,
          Real.mul_rpow (zero_le_one.trans hθ₀.le) (pow_nonneg (zero_le_one.trans hΘ1.le) _),
          ← Real.rpow_natCast Θ i, ← Real.rpow_mul (zero_le_one.trans hΘ1.le), mul_comm (i : ℝ),
          Real.rpow_mul (zero_le_one.trans hΘ1.le), Real.rpow_natCast] at h1
        exact h1
      have hsum_le : sobolevNorm B α₀ (F k - idMatrix d) ≤
          θ₀ ^ (α₀ - α + τ + 6 * δ) * (1 - Θ ^ (α₀ - α + τ + 6 * δ))⁻¹ := by
        have hs1 : ∑ i ∈ Finset.range k, sobolevNorm B α₀ (F (i + 1) - F i) ≤
            θ₀ ^ (α₀ - α + τ + 6 * δ) * ∑ i ∈ Finset.range k, (Θ ^ (α₀ - α + τ + 6 * δ)) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        exact (htri.trans hs1).trans (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub
          (Real.rpow_nonneg (zero_le_one.trans hΘ1.le) _)
          (by simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ1 hκ) k)
          (Real.rpow_nonneg (zero_le_one.trans hθ₀.le) _))
      have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans
        (mul_le_mul_of_nonneg_left hC_sum (Real.rpow_nonneg (zero_le_one.trans hθ₀.le) _)))
        (tameC0_pos hα₀).le
      have h1 : θ₀ ^ (α₀ - α + τ + 6 * δ) * θ₀ ^ (-(α₀ - α + τ + 6 * δ)) = 1 := by
        rw [← Real.rpow_add (zero_lt_one.trans hθ₀), add_neg_cancel, Real.rpow_zero]
      have hsimp : tameC0 d α₀ * (θ₀ ^ (α₀ - α + τ + 6 * δ) *
          (θ₀ ^ (-(α₀ - α + τ + 6 * δ)) * (10 * tameC0 d α₀)⁻¹)) = 1 / 10 := by
        calc _ = tameC0 d α₀ * ((θ₀ ^ (α₀ - α + τ + 6 * δ) * θ₀ ^ (-(α₀ - α + τ + 6 * δ))) *
                (10 * tameC0 d α₀)⁻¹) := by ring
          _ = tameC0 d α₀ * (10 * tameC0 d α₀)⁻¹ := by rw [h1, one_mul]
          _ = 1 / 10 := by field_simp [(tameC0_pos hα₀).ne']
      linarith
    exact ⟨hQk, hQik, htele Q hQ0 (fun l hl1 hlk ↦ (hQl l hl1 hlk α₀ hα₀_mem).1)
      (fun l hl1 hlk ↦ (hQl l hl1 hlk α₀ hα₀_mem).2.2.2.2.2),
      htele Qinv hQinv0 (fun l hl1 hlk ↦ (hQl l hl1 hlk α₀ hα₀_mem).2.1)
        (fun l hl1 hlk ↦ (hQl l hl1 hlk α₀ hα₀_mem).2.2.2.2.1)⟩

/-- Diagonal homological elimination: for `k ≥ 1`, solves
`mainDiag (Q_k⁻¹ (D_k + T_k) Q_k + R_k) = 0` with `D_k ∈ ℳ₀^∞` and `‖D_k‖₀ ≤ 3 θ_k^{α₀ - α}`. -/
theorem nashMoser_Dk_solve {α₀ α₁ α τ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ)
    (hκ : α₀ - α + τ + 6 * δ < 0) (hα₁ : α₀ ≤ α₁) (hΘ1 : 1 < Θ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ → Θ ^ (α + 4 * δ - α₀) ≤ θ₀ ^ δ →
      ∀ {T Rk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {k : ℕ}
        {Q Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        1 ≤ k → MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ 1 →
        MemSobolev B α₀ Rk → sobolevNorm B α₀ Rk ≤ scaleTheta θ₀ Θ k ^ (α₀ - α) →
        Q 0 = idMatrix d → Qinv 0 = idMatrix d →
        (∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
          sobolevNorm B s (Qinv l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B s (Qinv l - Qinv (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
          sobolevNorm B s (Q l - Q (l - 1)) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) →
        ∃! Dk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          MemDiagInf B Dk ∧
          mainDiag (mulMatrix (mulMatrix (Qinv k) (Dk + smoothPiece T θ₀ Θ k)) (Q k) + Rk) = 0 ∧
          sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  let C_sum : ℝ := (1 - Θ ^ (α₀ - α + τ + 6 * δ))⁻¹
  have h1sub : 0 < 1 - Θ ^ (α₀ - α + τ + 6 * δ) := inv_one_sub_rpow_pos hκ hΘ1
  let C : ℝ := max 2 (max ((10 * tameC0 d α₀ * C_sum) ^ (-(α₀ - α + τ + 6 * δ))⁻¹)
    ((4 * tameC0 d α₀ ^ 2) ^ (1 / δ)))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro θ₀ hθ₀_ge hθ₀_scale T Rk k Q Qinv hk1 hT hT_le hRk hRk_le hQ0 hQinv0 hQl
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hC_sum_le : C_sum ≤ θ₀ ^ (-(α₀ - α + τ + 6 * δ)) * (10 * tameC0 d α₀)⁻¹ := by
    have hpos : 0 < 10 * tameC0 d α₀ * C_sum := mul_pos (mul_pos (by norm_num) (tameC0_pos hα₀))
      (inv_pos.mpr h1sub)
    have hexp : 0 < -(α₀ - α + τ + 6 * δ) := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge) hexp.le
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hexp.ne', Real.rpow_one] at hpow
    have h10pos : 0 < 10 * tameC0 d α₀ := mul_pos (by norm_num) (tameC0_pos hα₀)
    have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr h10pos.le)
    calc C_sum = (10 * tameC0 d α₀ * C_sum) * (10 * tameC0 d α₀)⁻¹ := by
          rw [mul_comm (10 * tameC0 d α₀) C_sum, mul_assoc,
            mul_inv_cancel₀ h10pos.ne', mul_one]
      _ ≤ _ := hmul
  have h4C0 : 4 * tameC0 d α₀ ^ 2 ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ 4 * tameC0 d α₀ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hθ₀_ge) hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  obtain ⟨hQk, hQik, hQk_sm, hQik_sm⟩ :=
    Qk_sub_idMatrix_norm_le hα₀ hκ hα₁ hΘ1 hθ₀ hC_sum_le hQ0 hQinv0 hQl
  have hTk_mem := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k
  obtain ⟨Dk, ⟨hDk_diag, hDk_eq, hDk_bd⟩, hDk_uniq⟩ :=
    existsUnique_diag_homological hα₀ hQk hQik hTk_mem hRk hQk_sm hQik_sm
  refine ⟨Dk, ⟨hDk_diag, hDk_eq, ?_⟩, fun D' ⟨hD'd, hD'eq, _⟩ ↦ hDk_uniq D' ⟨hD'd, hD'eq, ?_⟩⟩
  · rw [← sobolevNorm_eq_of_memDiagInf hDk_diag α₀]
    obtain ⟨_, _, hQik_bd, hQk_bd, _, _⟩ := hQl k hk1 le_rfl α₀ hα₀_mem
    rw [max_eq_right (by linarith), zero_add] at hQik_bd hQk_bd
    have hTk_le := sobolevNorm_smoothPiece_le_of_step hθ₀.le hΘ1.le hα₀_pos.le hδ.le
      hT hT_le hθ₀_scale le_rfl hk1
    have hQTQ := sobolevNorm_listProdMatrix_base (B := B) hα₀
      (List.cons_ne_nil (Qinv k) [smoothPiece T θ₀ Θ k, Q k]) fun X hX ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
    have hprod_eq : mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k) =
        listProdMatrix d [Qinv k, smoothPiece T θ₀ Θ k, Q k] := by
      simp [mulMatrix_assoc hα₀ hQik hTk_mem hQk]
    rw [hprod_eq] at hDk_bd
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hQTQ
    have hθm_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (k - 1)
    have hθk_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) k
    have h4C0_neg : 4 * tameC0 d α₀ ^ 2 * θ₀ ^ (-δ) ≤ 1 := rpow_cancel_le hθ₀_pos h4C0
    have hQprod : sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ (Q k) ≤
        scaleTheta θ₀ Θ (k - 1) ^ (2 * δ) := by
      calc _ ≤ scaleTheta θ₀ Θ (k - 1) ^ δ * scaleTheta θ₀ Θ (k - 1) ^ δ :=
            mul_le_mul hQik_bd hQk_bd (sobolevNorm_nonneg _ _) (Real.rpow_nonneg hθm_pos.le _)
        _ = _ := by rw [← Real.rpow_add hθm_pos]; congr 1; ring
    have h2δ := Real.rpow_le_rpow hθm_pos.le
      (scaleTheta_mono hθ₀_pos.le hΘ1.le (Nat.sub_le k 1)) (by positivity : 0 ≤ 2 * δ)
    have hθ_comb : scaleTheta θ₀ Θ (k - 1) ^ (2 * δ) * scaleTheta θ₀ Θ k ^ (α₀ - α - 3 * δ) ≤
        θ₀ ^ (-δ) * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
      calc _ ≤ scaleTheta θ₀ Θ k ^ (2 * δ) * scaleTheta θ₀ Θ k ^ (α₀ - α - 3 * δ) :=
            mul_le_mul_of_nonneg_right h2δ (Real.rpow_nonneg hθk_pos.le _)
        _ = scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
            rw [← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith) k)
            (Real.rpow_nonneg hθk_pos.le _)
    have hQTQ_le : 2 * sobolevNorm B α₀ (listProdMatrix d [Qinv k, smoothPiece T θ₀ Θ k, Q k]) ≤
        scaleTheta θ₀ Θ k ^ (α₀ - α) := by
      calc 2 * sobolevNorm B α₀ (listProdMatrix d [Qinv k, smoothPiece T θ₀ Θ k, Q k])
          ≤ 2 * (tameC0 d α₀ ^ 2 * (sobolevNorm B α₀ (Qinv k) *
              (sobolevNorm B α₀ (smoothPiece T θ₀ Θ k) * sobolevNorm B α₀ (Q k)))) := by
            simpa only [show (0 : ℕ) + 1 + 1 = 2 by omega] using
              mul_le_mul_of_nonneg_left hQTQ (by norm_num)
        _ = 2 * tameC0 d α₀ ^ 2 * ((sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ (Q k)) *
              sobolevNorm B α₀ (smoothPiece T θ₀ Θ k)) := by ring
        _ ≤ 2 * tameC0 d α₀ ^ 2 *
              (scaleTheta θ₀ Θ (k - 1) ^ (2 * δ) * scaleTheta θ₀ Θ k ^ (α₀ - α - 3 * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hQprod hTk_le (sobolevNorm_nonneg _ _)
              (Real.rpow_nonneg hθm_pos.le _)) (by positivity)
        _ ≤ 2 * tameC0 d α₀ ^ 2 * (θ₀ ^ (-δ) * scaleTheta θ₀ Θ k ^ (α₀ - α)) :=
            mul_le_mul_of_nonneg_left hθ_comb (by positivity)
        _ = (2 * tameC0 d α₀ ^ 2 * θ₀ ^ (-δ)) * scaleTheta θ₀ Θ k ^ (α₀ - α) := by ring
        _ ≤ 1 * scaleTheta θ₀ Θ k ^ (α₀ - α) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hθk_pos.le _)
        _ = _ := one_mul _
    linarith
  · exact sobolevNorm_of_diag_homological hα₀ hQk hQik hTk_mem hRk hQk_sm hQik_sm hD'd hD'eq α₀

end StepLemmas

section QDTUniform

variable {d : ℕ}

/-- Conjugated smoothing-piece and diagonal Sobolev estimates. -/
theorem nashMoser_QDT_bounds {α₀ α₁ α τ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ)
    (hκ₁ : α₀ - α + τ + 7 * δ < 0) (hα₁ : α₀ ≤ α₁) (hΘ1 : 1 < Θ) :
    ∃ C > 0, ∀ {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
      [NormOneClass B] [TransInvSeqBanachAlgebra d B] {θ₀ : ℝ}, C ≤ θ₀ →
      Θ ^ (α + 4 * δ - α₀) ≤ θ₀ ^ δ →
      ∀ {T Dk Rk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {k : ℕ}
        {Q Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        1 ≤ k → MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ 1 →
        MemDiagInf B Dk → sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s Rk ∧ sobolevNorm B s Rk ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
        (∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
          sobolevNorm B s (Qinv l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ)) →
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)) ∧
          MemSobolev B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ∧
          sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)) ≤
            scaleTheta θ₀ Θ k ^ (s - α) ∧
          (s < α - τ - 4 * δ →
            sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ≤
              scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ)) ∧
          (α - τ - 4 * δ ≤ s →
            sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ≤
              scaleTheta θ₀ Θ k ^ (s - α)) ∧
          sobolevNorm B s
            (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k + Dk)) (Q k) + Rk) ≤
            3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  obtain ⟨M₁, hM₁_pos, hK₁⟩ := exists_tameK1_le_on_Icc (d := d) hα₀ hα₀_pos hα₁
  let C : ℝ := max 2 ((27 * tameC0 d α₀ ^ 3 * M₁) ^ (1 / δ))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro B _ _ _ _ _ θ₀ hθ₀_ge hθ₀_scale T Dk Rk k Q Qinv hk1 hT hT_le hDk_d hDk_le hRk hQl s hs
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hC27 : 27 * tameC0 d α₀ ^ 3 * M₁ ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ 27 * tameC0 d α₀ ^ 3 * M₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (tameC0_pos hα₀).le 3)) hM₁_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) ((le_max_right _ _).trans hθ₀_ge) hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have h27C := rpow_cancel_le hθ₀_pos hC27
  have hθm_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (k - 1)
  have hθk_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) k
  have hθk_ge1 := one_le_scaleTheta hθ₀.le hΘ1.le k
  have hθm_le := scaleTheta_mono hθ₀_pos.le hΘ1.le (Nat.sub_le k 1)
  obtain ⟨hQk, hQik, hQik_bd, hQk_bd⟩ := hQl k hk1 le_rfl s hs
  obtain ⟨_, _, hQikα_bd, hQkα_bd⟩ := hQl k hk1 le_rfl α₀ hα₀_mem
  rw [max_eq_right (by linarith), zero_add] at hQikα_bd hQkα_bd
  have hQikα' := hQikα_bd.trans (Real.rpow_le_rpow hθm_pos.le hθm_le hδ.le)
  have hQkα' := hQkα_bd.trans (Real.rpow_le_rpow hθm_pos.le hθm_le hδ.le)
  have hQik' := hQik_bd.trans (Real.rpow_le_rpow hθm_pos.le hθm_le (by positivity))
  have hQk' := hQk_bd.trans (Real.rpow_le_rpow hθm_pos.le hθm_le (by positivity))
  have hTk_s_mem := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz (hα₀_pos.le.trans hs.1) k
  have hTk_α_mem := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k
  have hDk_s : MemSobolev B s Dk := hDk_d.1 s (hα₀_pos.le.trans hs.1)
  have hDk_α : MemSobolev B α₀ Dk := hDk_d.1 α₀ hα₀_pos.le
  have hQTQ_mem := memSobolev_mulMatrix hα₀ hs.1 (memSobolev_mulMatrix hα₀ hs.1 hQik hTk_s_mem) hQk
  have hQDQ_mem := memSobolev_mulMatrix hα₀ hs.1 (memSobolev_mulMatrix hα₀ hs.1 hQik hDk_s) hQk
  have hθ_neg := scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith : -δ ≤ 0) k
  have hC0_nn : 0 ≤ tameC0 d α₀ := (tameC0_pos hα₀).le
  have hconj : ∀ {M : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} {A₁ eα es e_out : ℝ}, 0 ≤ A₁ →
      MemSobolev B s M →
      sobolevNorm B α₀ M ≤ A₁ * scaleTheta θ₀ Θ k ^ eα →
      sobolevNorm B s M ≤ A₁ * scaleTheta θ₀ Θ k ^ es →
      es + 2 * δ ≤ e_out - δ →
      eα + δ + (max (s - α + τ + 4 * δ) 0 + δ) ≤ e_out - δ →
      sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) M) (Q k)) ≤
        A₁ / 3 * scaleTheta θ₀ Θ k ^ e_out := by
    intro M A₁ eα es e_out hA₁ hMs hMα hMs' h1_exp h2_exp
    have hthree := sobolevNorm_mulMatrix_three_le hα₀ hs.1 hQik hMs hQk
    have hp1 : sobolevNorm B α₀ M * sobolevNorm B α₀ (Q k) * sobolevNorm B s (Qinv k) ≤
        A₁ * scaleTheta θ₀ Θ k ^ (e_out - δ) := by
      calc _ ≤ (A₁ * scaleTheta θ₀ Θ k ^ eα) * scaleTheta θ₀ Θ k ^ δ *
              scaleTheta θ₀ Θ k ^ (max (s - α + τ + 4 * δ) 0 + δ) :=
            mul_le_mul (mul_le_mul hMα hQkα' (sobolevNorm_nonneg _ _) (by positivity))
              hQik' (sobolevNorm_nonneg _ _) (by positivity)
        _ = A₁ * scaleTheta θ₀ Θ k ^ (eα + δ + (max (s - α + τ + 4 * δ) 0 + δ)) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]
            congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hθk_ge1 h2_exp) hA₁
    have hp2 : sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ (Q k) * sobolevNorm B s M ≤
        A₁ * scaleTheta θ₀ Θ k ^ (e_out - δ) := by
      have heq : scaleTheta θ₀ Θ k ^ δ * scaleTheta θ₀ Θ k ^ δ * (A₁ * scaleTheta θ₀ Θ k ^ es) =
          A₁ * scaleTheta θ₀ Θ k ^ (es + 2 * δ) := by
        rw [show es + 2 * δ = δ + (δ + es) by ring, Real.rpow_add hθk_pos,
          Real.rpow_add hθk_pos]; ring
      calc _ ≤ scaleTheta θ₀ Θ k ^ δ * scaleTheta θ₀ Θ k ^ δ * (A₁ * scaleTheta θ₀ Θ k ^ es) :=
            mul_le_mul (mul_le_mul hQikα' hQkα' (sobolevNorm_nonneg _ _) (by positivity))
              hMs' (sobolevNorm_nonneg _ _) (by positivity)
        _ = A₁ * scaleTheta θ₀ Θ k ^ (es + 2 * δ) := heq
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hθk_ge1 h1_exp) hA₁
    have hp3 : sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ M * sobolevNorm B s (Q k) ≤
        A₁ * scaleTheta θ₀ Θ k ^ (e_out - δ) := by
      rw [mul_comm (sobolevNorm B α₀ (Qinv k)) (sobolevNorm B α₀ M)]
      calc _ ≤ (A₁ * scaleTheta θ₀ Θ k ^ eα) * scaleTheta θ₀ Θ k ^ δ *
              scaleTheta θ₀ Θ k ^ (max (s - α + τ + 4 * δ) 0 + δ) :=
            mul_le_mul (mul_le_mul hMα hQikα' (sobolevNorm_nonneg _ _) (by positivity))
              hQk' (sobolevNorm_nonneg _ _) (by positivity)
        _ = A₁ * scaleTheta θ₀ Θ k ^ (eα + δ + (max (s - α + τ + 4 * δ) 0 + δ)) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]
            congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hθk_ge1 h2_exp) hA₁
    have hcoef : 3 * tameC0 d α₀ ^ 3 * tameK1 d α₀ s ≤ 3 * tameC0 d α₀ ^ 3 * M₁ := by
      have := hK₁ s hs; gcongr
    have hsum : sobolevNorm B α₀ M * sobolevNorm B α₀ (Q k) * sobolevNorm B s (Qinv k) +
          sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ (Q k) * sobolevNorm B s M +
          sobolevNorm B α₀ (Qinv k) * sobolevNorm B α₀ M * sobolevNorm B s (Q k) ≤
        3 * A₁ * scaleTheta θ₀ Θ k ^ (e_out - δ) := by linarith
    have hsplit : scaleTheta θ₀ Θ k ^ (e_out - δ) =
        scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ e_out := by
      rw [← Real.rpow_add hθk_pos]; congr 1; ring
    have h1 := hthree.trans (mul_le_mul hcoef hsum
      (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _))
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _)))
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _)))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC0_nn 3)) hM₁_pos.le))
    calc _ ≤ (3 * tameC0 d α₀ ^ 3 * M₁) * (3 * A₁ * (θ₀ ^ (-δ) * scaleTheta θ₀ Θ k ^ e_out)) := by
          rw [hsplit] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hθ_neg (Real.rpow_nonneg hθk_pos.le _))
            (mul_nonneg (by norm_num) hA₁))
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC0_nn 3)) hM₁_pos.le))
      _ = (A₁ / 3) * (27 * tameC0 d α₀ ^ 3 * M₁ * θ₀ ^ (-δ)) * scaleTheta θ₀ Θ k ^ e_out := by ring
      _ ≤ (A₁ / 3) * 1 * scaleTheta θ₀ Θ k ^ e_out :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h27C (div_nonneg hA₁ (by norm_num)))
            (Real.rpow_nonneg hθk_pos.le _)
      _ = _ := by ring
  have hTk_α := sobolevNorm_smoothPiece_le_of_step hθ₀.le hΘ1.le hα₀_pos.le hδ.le
    hT hT_le hθ₀_scale le_rfl hk1
  have hTk_s := sobolevNorm_smoothPiece_le_of_step hθ₀.le hΘ1.le hα₀_pos.le hδ.le
    hT hT_le hθ₀_scale hs.1 hk1
  have hQTQ_bd : sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)) ≤
      scaleTheta θ₀ Θ k ^ (s - α) := by
    have h2 : (α₀ - α - 3 * δ) + δ + (max (s - α + τ + 4 * δ) 0 + δ) ≤ s - α - δ := by
      rcases le_total (s - α + τ + 4 * δ) 0 with hle | hge
      · rw [max_eq_right hle]; linarith [hs.1]
      · rw [max_eq_left hge]; linarith
    have h := hconj (M := smoothPiece T θ₀ Θ k) (A₁ := 3) (eα := α₀ - α - 3 * δ)
      (es := s - α - 3 * δ) (e_out := s - α) (by norm_num) hTk_s_mem
      (hTk_α.trans (le_mul_of_one_le_left (Real.rpow_nonneg hθk_pos.le _) (by norm_num)))
      (hTk_s.trans (le_mul_of_one_le_left (Real.rpow_nonneg hθk_pos.le _) (by norm_num)))
      (by linarith) h2
    linarith
  have hDk_α' : sobolevNorm B α₀ Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
    rw [sobolevNorm_eq_of_memDiagInf hDk_d α₀]; exact hDk_le
  have hDk_s' : sobolevNorm B s Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) := by
    rw [sobolevNorm_eq_of_memDiagInf hDk_d s]; exact hDk_le
  have hQDQ_small : s < α - τ - 4 * δ →
      sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ≤
        scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ) := by
    intro hlt
    have hmax_z : max (s - α + τ + 4 * δ) 0 = 0 := max_eq_right (by linarith)
    have h := hconj (M := Dk) (A₁ := 3) (eα := α₀ - α) (es := α₀ - α)
      (e_out := α₀ - α + 3 * δ) (by norm_num) hDk_s hDk_α' hDk_s' (by linarith)
      (by rw [hmax_z]; linarith)
    linarith
  have hQDQ_large : α - τ - 4 * δ ≤ s →
      sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ≤
        scaleTheta θ₀ Θ k ^ (s - α) := by
    intro hge
    have hmax_l : max (s - α + τ + 4 * δ) 0 = s - α + τ + 4 * δ := max_eq_left (by linarith)
    have h := hconj (M := Dk) (A₁ := 3) (eα := α₀ - α) (es := α₀ - α)
      (e_out := s - α) (by norm_num) hDk_s hDk_α' hDk_s' (by linarith)
      (by rw [hmax_l]; linarith)
    linarith
  refine ⟨hQTQ_mem, hQDQ_mem, hQTQ_bd, hQDQ_small, hQDQ_large, ?_⟩
  obtain ⟨hRk_mem, hRk_bd⟩ := hRk s hs
  have hQkα_m : MemSobolev B α₀ (Q k) := (hQl k hk1 le_rfl α₀ hα₀_mem).1
  have hQikα_m : MemSobolev B α₀ (Qinv k) := (hQl k hk1 le_rfl α₀ hα₀_mem).2.1
  have hsplit_eq' : mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k + Dk)) (Q k) + Rk =
      (mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k) +
        mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) + Rk := by
    rw [mulMatrix_add_right hα₀ hQikα_m hTk_α_mem hDk_α,
      mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hQikα_m hTk_α_mem)
        (memSobolev_mulMatrix hα₀ le_rfl hQikα_m hDk_α) hQkα_m]
  rw [hsplit_eq']
  have htri := (sobolevNorm_add_le (hQTQ_mem.add hQDQ_mem) hRk_mem).trans
    (add_le_add (sobolevNorm_add_le hQTQ_mem hQDQ_mem) le_rfl)
  have hT_up : scaleTheta θ₀ Θ k ^ (s - α) ≤ scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)
  have hD_up : sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) Dk) (Q k)) ≤
      scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := by
    by_cases hlt : s < α - τ - 4 * δ
    · exact (hQDQ_small hlt).trans (Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith [hs.1]))
    · exact (hQDQ_large (not_lt.mp hlt)).trans hT_up
  linarith
end QDTUniform
section StepLemmas
variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]
/-- Off-diagonal homological step and Neumann inversion. -/
theorem nashMoser_Wk1_Vk1_bounds {α₀ α₁ α τ γ δ θ₀ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hα₁ : α₀ ≤ α₁) (hκ₁ : α₀ - α + τ + 7 * δ < 0)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) (k : ℕ)
    (hθk_step : 3 * γ⁻¹ * Θ ^ τ ≤ scaleTheta θ₀ Θ k ^ δ)
    (hθ₀_neu : 8 * tameC0 d α₀ ^ 2 ≤ θ₀ ^ (3 * δ))
    {p' : (Fin d → ℤ) → ℂ} (hp' : IsDistalSeq B τ γ p')
    {G : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hG0 : mainDiag G = 0)
    (hG : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s G ∧ sobolevNorm B s G ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) :
    let W := solveCommDiag d p' (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
    let Vinv := neumannInv d W
    MemSobolevInf B W ∧ mainDiag W = 0 ∧
      commMatrix (diagMatrix p') W + smoothOp (scaleTheta θ₀ Θ (k + 1)) G = 0 ∧
      mulMatrix (idMatrix d + W) Vinv = idMatrix d ∧
      mulMatrix Vinv (idMatrix d + W) = idMatrix d ∧
      ∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev B s W ∧
        sobolevNorm B s W ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
        MemSobolev B s Vinv ∧
        sobolevNorm B s Vinv ≤
          1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
        sobolevNorm B s (Vinv - idMatrix d) ≤
          2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
  intro W Vinv
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  have hG_α₀ := (hG α₀ hα₀_mem).1
  have hSG0 : mainDiag (smoothOp (scaleTheta θ₀ Θ (k + 1)) G) = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h0 : G i i = 0 := by
        simpa only [mainDiag_apply, ↓reduceIte, Pi.zero_apply] using congrFun (congrFun hG0 i) i
      simp [smoothOp_apply, h0]
    · simp [hij]
  have hW_inf : MemSobolevInf B W := memSobolevInf_solveCommDiag_smoothOp hp' _ hG_α₀.memToeplitz
  have hθk_ge1 := one_le_scaleTheta hθ₀ hΘ k
  have hθk1_ge1 := one_le_scaleTheta hθ₀ hΘ (k + 1)
  have hθk_pos : 0 < scaleTheta θ₀ Θ k := zero_lt_one.trans_le hθk_ge1
  have hθk1_pos : 0 < scaleTheta θ₀ Θ (k + 1) := zero_lt_one.trans_le hθk1_ge1
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have h3γ_le : 3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ) ≤ 1 := rpow_cancel_le hθk_pos hθk_step
  have hW_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s W ∧ sobolevNorm B s W ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
    intro s hs
    have hs0 : 0 ≤ s := hα₀_pos.le.trans hs.1
    have h1 := sobolevNorm_solveCommDiag_smoothOp_le hp' (scaleTheta θ₀ Θ (k + 1)) hs0
      hG_α₀.memToeplitz
    refine ⟨hW_inf s hs0, h1.trans ?_⟩
    by_cases hhi : s + τ ≤ α₁
    · have hS_le : sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G) ≤
          sobolevNorm B (s + τ) G := by
        simpa only [sub_self, Real.rpow_zero, one_mul] using
          sobolevNorm_smoothOp_le hθk1_ge1 le_rfl (hG (s + τ) ⟨by linarith [hs.1], hhi⟩).1
      have hG_st := hS_le.trans (hG (s + τ) ⟨by linarith [hs.1], hhi⟩).2
      have hΘ_ge1 : 1 ≤ Θ ^ τ := Real.one_le_rpow hΘ hτ.le
      have hsplit : scaleTheta θ₀ Θ k ^ (s + τ - α + 3 * δ) =
          scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
        rw [← Real.rpow_add hθk_pos]; congr 1; ring
      calc γ⁻¹ * sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
          ≤ γ⁻¹ * (3 * (scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ))) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hG_st (inv_pos.mpr hp'.gamma_pos).le
        _ = (3 * γ⁻¹ * 1 * scaleTheta θ₀ Θ k ^ (-δ)) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
            ring
        _ ≤ (3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ)) *
              scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
            have hγ1 : 0 ≤ 3 * γ⁻¹ := mul_nonneg (by norm_num) (inv_pos.mpr hp'.gamma_pos).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ_ge1 hγ1)
                (Real.rpow_nonneg hθk_pos.le _))
              (Real.rpow_nonneg hθk_pos.le _)
        _ ≤ 1 * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) :=
            mul_le_mul_of_nonneg_right h3γ_le (Real.rpow_nonneg hθk_pos.le _)
        _ = _ := one_mul _
    · have hS_le := sobolevNorm_smoothOp_le hθk1_ge1 (by linarith : s ≤ s + τ) (hG s hs).1
      rw [show s + τ - s = τ by ring] at hS_le
      have hG_s := hS_le.trans
        (mul_le_mul_of_nonneg_left (hG s hs).2 (Real.rpow_nonneg hθk1_pos.le _))
      have hθk1_pow : scaleTheta θ₀ Θ (k + 1) ^ τ = Θ ^ τ * scaleTheta θ₀ Θ k ^ τ := by
        rw [scaleTheta_succ, mul_comm (scaleTheta θ₀ Θ k) Θ,
          Real.mul_rpow (zero_le_one.trans hΘ) hθk_pos.le]
      have hsplit : scaleTheta θ₀ Θ k ^ τ * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) =
          scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
        rw [← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]; congr 1; ring
      calc γ⁻¹ * sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
          ≤ γ⁻¹ * (Θ ^ τ * scaleTheta θ₀ Θ k ^ τ *
              (3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ))) := by
            rw [← hθk1_pow]; exact mul_le_mul_of_nonneg_left hG_s (inv_pos.mpr hp'.gamma_pos).le
        _ = (3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ)) *
              scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
            rw [mul_assoc (Θ ^ τ), mul_left_comm (scaleTheta θ₀ Θ k ^ τ) 3, hsplit]; ring
        _ ≤ 1 * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) :=
            mul_le_mul_of_nonneg_right h3γ_le (Real.rpow_nonneg hθk_pos.le _)
        _ = _ := one_mul _
  have h8C0_neg : 8 * tameC0 d α₀ ^ 2 * θ₀ ^ (-(3 * δ)) ≤ 1 :=
    rpow_cancel_le hθ₀_pos hθ₀_neu
  have hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W ≤ 1 / 2 := by
    have hθ_neg : scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ θ₀ ^ (-(3 * δ)) :=
      (scaleTheta_rpow_le_theta0 hθ₀ hΘ (by linarith) k).trans
        (Real.rpow_le_rpow_of_exponent_le hθ₀ (by linarith))
    have h4C0 : 4 * tameC0 d α₀ ^ 2 * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hθ_neg (by positivity : 0 ≤ 4 * tameC0 d α₀ ^ 2)
      linarith
    exact (mul_le_mul_of_nonneg_left (hW_bd α₀ hα₀_mem).2 (by positivity)).trans h4C0
  have hW_α₀_mem := (hW_bd α₀ hα₀_mem).1
  refine ⟨hW_inf, mainDiag_solveCommDiag p' _, commMatrix_diagMatrix_solveCommDiag hp' hSG0,
    mulMatrix_idMatrix_add_neumannInv hα₀ hW_α₀_mem hsmall,
    mulMatrix_neumannInv_idMatrix_add hα₀ hW_α₀_mem hsmall, fun s hs ↦ ?_⟩
  obtain ⟨hWm, hWle⟩ := hW_bd s hs
  have hK1_pos := tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)
  have hmul := mul_le_mul_of_nonneg_left hWle (by positivity : 0 ≤ 2 * tameK1 d α₀ s)
  exact ⟨hWm, hWle, memSobolev_neumannInv hα₀ hs.1 hWm hsmall,
    (sobolevNorm_neumannInv_le hα₀ hs.1 hWm hsmall).trans (by linarith),
    (sobolevNorm_neumannInv_sub_idMatrix_le hα₀ hs.1 hWm hsmall).trans hmul⟩

/-- Substitution remainder Sobolev estimate. -/
theorem nashMoser_Rk1_prime_bounds {α₀ α₁ α τ δ θ₀ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) (hΘ_α₀ : 10 ≤ Θ ^ α₀) (hΘ_δ : 10 ≤ Θ ^ δ)
    {A B₁ C₁ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (k : ℕ)
    (hA : ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s A ∧ sobolevNorm B s A ≤ scaleTheta θ₀ Θ k ^ (s - α))
    (hB₁ : ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s B₁ ∧
      (s < α - τ - 4 * δ → sobolevNorm B s B₁ ≤ scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ)) ∧
      (α - τ - 4 * δ ≤ s → sobolevNorm B s B₁ ≤ scaleTheta θ₀ Θ k ^ (s - α)))
    (hC₁ : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s C₁ ∧ sobolevNorm B s C₁ ≤ scaleTheta θ₀ Θ k ^ (s - α)) :
    ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s ((A + B₁ + C₁) - smoothOp (scaleTheta θ₀ Θ (k + 1)) (A + B₁ + C₁)) ∧
      sobolevNorm B s ((A + B₁ + C₁) - smoothOp (scaleTheta θ₀ Θ (k + 1)) (A + B₁ + C₁)) ≤
        (1 / 2 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα_pos : 0 < α := by linarith
  have hθk1_pos :=
    scaleTheta_pos (zero_lt_one.trans_le hθ₀) (zero_lt_one.trans_le hΘ) (k + 1)
  have hΘ_pos : 0 < Θ := zero_lt_one.trans_le hΘ
  have hΘ_neg_α₀ : Θ ^ (-α₀) ≤ 1 / 10 := by
    rw [Real.rpow_neg hΘ_pos.le]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hΘ_neg_δ : Θ ^ (-δ) ≤ 1 / 10 := by
    rw [Real.rpow_neg hΘ_pos.le]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hpiece : ∀ X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      (∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s X ∧
        (α - τ - 4 * δ ≤ s → sobolevNorm B s X ≤ scaleTheta θ₀ Θ k ^ (s - α))) →
      ∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev B s (X - smoothOp (scaleTheta θ₀ Θ (k + 1)) X) ∧
        sobolevNorm B s (X - smoothOp (scaleTheta θ₀ Θ (k + 1)) X) ≤
          (1 / 10 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
    intro X hX s hs
    have hXs := (hX s hs).1
    refine ⟨memSobolev_sub_smoothOp (scaleTheta θ₀ Θ (k + 1)) (hα₀_pos.le.trans hs.1)
      le_rfl hXs, ?_⟩
    by_cases hhi : α + δ ≤ s
    · have hsub_le : sobolevNorm B s (X - smoothOp (scaleTheta θ₀ Θ (k + 1)) X) ≤
          sobolevNorm B s X := by
        simpa only [sub_self, Real.rpow_zero, one_mul] using
          sobolevNorm_sub_smoothOp_le hθk1_pos le_rfl hXs
      have hsplit : scaleTheta θ₀ Θ k ^ (s - α) =
          Θ ^ (α - s) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
        rw [scaleTheta_rpow_eq_mul_succ (zero_lt_one.trans_le hθ₀) hΘ_pos k (a := s - α),
          show -(s - α) = α - s by ring]
      calc _ ≤ scaleTheta θ₀ Θ k ^ (s - α) := hsub_le.trans ((hX s hs).2 (by linarith))
        _ = Θ ^ (α - s) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := hsplit
        _ ≤ Θ ^ (-δ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΘ (by linarith))
              (Real.rpow_nonneg hθk1_pos.le _)
        _ ≤ (1 / 10 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
            mul_le_mul_of_nonneg_right hΘ_neg_δ (Real.rpow_nonneg hθk1_pos.le _)
    · push Not at hhi
      have hsa_mem : s + α ∈ Set.Icc α₀ α₁ := ⟨by linarith [hs.1], by linarith⟩
      have h1 := sobolevNorm_sub_smoothOp_le hθk1_pos (by linarith : s ≤ s + α)
        (hX (s + α) hsa_mem).1
      rw [show s - (s + α) = -α by ring] at h1
      have hX_le := (hX (s + α) hsa_mem).2 (by linarith [hs.1])
      rw [show s + α - α = s by ring] at hX_le
      have hsplit : scaleTheta θ₀ Θ (k + 1) ^ (-α) * scaleTheta θ₀ Θ k ^ s =
          Θ ^ (-s) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
        rw [scaleTheta_rpow_eq_mul_succ (zero_lt_one.trans_le hθ₀) hΘ_pos k (a := s),
          ← mul_assoc, mul_comm (scaleTheta θ₀ Θ (k + 1) ^ (-α)), mul_assoc,
          ← Real.rpow_add hθk1_pos, show -α + s = s - α by ring]
      calc _ ≤ scaleTheta θ₀ Θ (k + 1) ^ (-α) * scaleTheta θ₀ Θ k ^ s :=
            h1.trans (mul_le_mul_of_nonneg_left hX_le (Real.rpow_nonneg hθk1_pos.le _))
        _ = Θ ^ (-s) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := hsplit
        _ ≤ Θ ^ (-α₀) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hΘ (by linarith [hs.1]))
              (Real.rpow_nonneg hθk1_pos.le _)
        _ ≤ (1 / 10 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
            mul_le_mul_of_nonneg_right hΘ_neg_α₀ (Real.rpow_nonneg hθk1_pos.le _)
  intro s hs
  have hA' := hpiece A (fun r hr ↦ ⟨(hA r hr).1, fun _ ↦ (hA r hr).2⟩) s hs
  have hB' := hpiece B₁ (fun r hr ↦ ⟨(hB₁ r hr).1, (hB₁ r hr).2.2⟩) s hs
  have hC' := hpiece C₁ (fun r hr ↦ ⟨(hC₁ r hr).1, fun _ ↦ (hC₁ r hr).2⟩) s hs
  have hS_add : (A + B₁ + C₁) - smoothOp (scaleTheta θ₀ Θ (k + 1)) (A + B₁ + C₁) =
      (A - smoothOp (scaleTheta θ₀ Θ (k + 1)) A) +
      (B₁ - smoothOp (scaleTheta θ₀ Θ (k + 1)) B₁) +
      (C₁ - smoothOp (scaleTheta θ₀ Θ (k + 1)) C₁) := by
    ext i j; simp only [Pi.sub_apply, Pi.add_apply, smoothOp_apply]; split_ifs <;> ring
  rw [hS_add]
  refine ⟨(hA'.1.add hB'.1).add hC'.1, ?_⟩
  have htri := (sobolevNorm_add_le (hA'.1.add hB'.1) hC'.1).trans
    (add_le_add (sobolevNorm_add_le hA'.1 hB'.1) le_rfl)
  linarith [Real.rpow_nonneg hθk1_pos.le (s - α)]

private lemma newton_error_quad_bound {α₀ α₁ α τ δ θ₀ Θ M₁ : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ) (hκ₁ : α₀ - α + τ + 7 * δ < 0) (hα₁ : α₀ ≤ α₁)
    (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) (hM₁ : 1 ≤ M₁)
    (hK₁ : ∀ s ∈ Set.Icc α₀ α₁, tameK1 d α₀ s ≤ M₁)
    (hC_quad : 320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 * Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) ≤
      θ₀ ^ (-(α₀ - α + τ + 7 * δ)))
    {Vinv W X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (k : ℕ)
    (hW : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s W ∧ sobolevNorm B s W ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ))
    (hVi : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s Vinv ∧
      sobolevNorm B s (Vinv - idMatrix d) ≤
        2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ))
    (hX : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s X ∧ sobolevNorm B s X ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ))
    (hY : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s Y ∧ sobolevNorm B s Y ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) :
    let E := (mulMatrix (Vinv - idMatrix d) X + mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W) +
      (mulMatrix (Vinv - idMatrix d) Y + mulMatrix Y W)
    ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s E ∧ sobolevNorm B s E ≤ (1 / 4 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
  intro E s hs
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  have hI := memSobolev_idMatrix (B := B) (hα₀_pos.le.trans hs.1)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hΘ_pos : 0 < Θ := zero_lt_one.trans_le hΘ
  have hθk_pos := scaleTheta_pos hθ₀_pos hΘ_pos k
  have hθk_ge1 := one_le_scaleTheta hθ₀ hΘ k
  have hθk1_pos := scaleTheta_pos hθ₀_pos hΘ_pos (k + 1)
  have hWs := (hW s hs).1; have hVis := (hVi s hs).1.sub hI
  have hXs := (hX s hs).1; have hYs := (hY s hs).1
  have h1m := memSobolev_mulMatrix hα₀ hs.1 hVis hXs
  have h2m := memSobolev_mulMatrix hα₀ hs.1 (memSobolev_mulMatrix hα₀ hs.1 hVis hYs) hWs
  have h3m := memSobolev_mulMatrix hα₀ hs.1 hVis hYs
  have h4m := memSobolev_mulMatrix hα₀ hs.1 hYs hWs
  refine ⟨(h1m.add h2m).add (h3m.add h4m), ?_⟩
  have htri := (sobolevNorm_add_le (h1m.add h2m) (h3m.add h4m)).trans
    (add_le_add (sobolevNorm_add_le h1m h2m) (sobolevNorm_add_le h3m h4m))
  have hVi_bd_α : sobolevNorm B α₀ (Vinv - idMatrix d) ≤
      2 * M₁ * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) :=
    (hVi α₀ hα₀_mem).2.trans (mul_le_mul_of_nonneg_right (by linarith [hK₁ α₀ hα₀_mem])
      (Real.rpow_nonneg hθk_pos.le _))
  have hVi_bd_s : sobolevNorm B s (Vinv - idMatrix d) ≤
      2 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) :=
    (hVi s hs).2.trans (mul_le_mul_of_nonneg_right (by linarith [hK₁ s hs])
      (Real.rpow_nonneg hθk_pos.le _))
  have hbd1 : sobolevNorm B s (mulMatrix (Vinv - idMatrix d) X) ≤
      12 * (tameC0 d α₀ + M₁) * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
    have hXs_bd : sobolevNorm B s X ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + 3 * δ)) := by
      simpa only [show s - α₀ + (α₀ - α + 3 * δ) = s - α + 3 * δ by ring] using (hX s hs).2
    have hVis_bd : sobolevNorm B s (Vinv - idMatrix d) ≤
        2 * M₁ * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + τ + 4 * δ)) := by
      simpa only [show s - α₀ + (α₀ - α + τ + 4 * δ) = s - α + τ + 4 * δ by ring] using hVi_bd_s
    have h := tame_two_rpow_le hα₀ hs hθk_pos (zero_le_one.trans hM₁) (hK₁ s hs)
      (mul_nonneg (by norm_num) (zero_le_one.trans hM₁)) (by norm_num) hVis hXs
      hVi_bd_α hVis_bd (hX α₀ hα₀_mem).2 hXs_bd
    rw [show s - α₀ + (α₀ - α + τ + 4 * δ) + (α₀ - α + 3 * δ) =
        s - α + (α₀ - α + τ + 7 * δ) by ring,
      show 2 * (tameC0 d α₀ + M₁) * (2 * M₁) * 3 = 12 * (tameC0 d α₀ + M₁) * M₁ by ring] at h
    exact h
  have hbd3 : sobolevNorm B s (mulMatrix (Vinv - idMatrix d) Y) ≤
      8 * (tameC0 d α₀ + M₁) * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
    have hYs_bd : sobolevNorm B s Y ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + 3 * δ)) := by
      simpa only [show s - α₀ + (α₀ - α + 3 * δ) = s - α + 3 * δ by ring] using (hY s hs).2
    have hVis_bd : sobolevNorm B s (Vinv - idMatrix d) ≤
        2 * M₁ * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + τ + 4 * δ)) := by
      simpa only [show s - α₀ + (α₀ - α + τ + 4 * δ) = s - α + τ + 4 * δ by ring] using hVi_bd_s
    have h := tame_two_rpow_le hα₀ hs hθk_pos (zero_le_one.trans hM₁) (hK₁ s hs)
      (mul_nonneg (by norm_num) (zero_le_one.trans hM₁)) (by norm_num) hVis hYs
      hVi_bd_α hVis_bd (hY α₀ hα₀_mem).2 hYs_bd
    rw [show s - α₀ + (α₀ - α + τ + 4 * δ) + (α₀ - α + 3 * δ) =
        s - α + (α₀ - α + τ + 7 * δ) by ring,
      show 2 * (tameC0 d α₀ + M₁) * (2 * M₁) * 2 = 8 * (tameC0 d α₀ + M₁) * M₁ by ring] at h
    exact h
  have hbd4 : sobolevNorm B s (mulMatrix Y W) ≤
      4 * (tameC0 d α₀ + M₁) * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
    have hYs_bd : sobolevNorm B s Y ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + 3 * δ)) := by
      simpa only [show s - α₀ + (α₀ - α + 3 * δ) = s - α + 3 * δ by ring] using (hY s hs).2
    have hWs_bd : sobolevNorm B s W ≤ 1 * scaleTheta θ₀ Θ k ^ (s - α₀ + (α₀ - α + τ + 4 * δ)) := by
      simpa only [one_mul, show s - α₀ + (α₀ - α + τ + 4 * δ) = s - α + τ + 4 * δ by ring]
        using (hW s hs).2
    have h := tame_two_rpow_le hα₀ hs hθk_pos (zero_le_one.trans hM₁) (hK₁ s hs)
      (by norm_num) (by norm_num) hYs hWs (hY α₀ hα₀_mem).2 hYs_bd
      (by simpa only [one_mul] using (hW α₀ hα₀_mem).2) hWs_bd
    rw [show s - α₀ + (α₀ - α + 3 * δ) + (α₀ - α + τ + 4 * δ) =
        s - α + (α₀ - α + τ + 7 * δ) by ring,
      show 2 * (tameC0 d α₀ + M₁) * 2 * 1 = 4 * (tameC0 d α₀ + M₁) by ring] at h
    exact h
  have hbd2 : sobolevNorm B s (mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W) ≤
      36 * tameC0 d α₀ ^ 3 * M₁ ^ 2 * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
    have hthree := sobolevNorm_mulMatrix_three_le hα₀ hs.1 hVis hYs hWs
    have hW_dec := Real.rpow_le_one_of_one_le_of_nonpos hθk_ge1
      (by linarith [hκ₁, hδ] : α₀ - α + τ + 4 * δ ≤ 0)
    have hW1 : sobolevNorm B α₀ W ≤ 1 := (hW α₀ hα₀_mem).2.trans hW_dec
    have hVi1 : sobolevNorm B α₀ (Vinv - idMatrix d) ≤ 2 * M₁ :=
      hVi_bd_α.trans (mul_le_of_le_one_right (by positivity) hW_dec)
    have ht1 : sobolevNorm B α₀ Y * sobolevNorm B α₀ W * sobolevNorm B s (Vinv - idMatrix d) ≤
        4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
      calc _ ≤ (2 * scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ)) * 1 *
              (2 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) :=
            mul_le_mul (mul_le_mul (hY α₀ hα₀_mem).2 hW1 (sobolevNorm_nonneg _ _) (by positivity))
              hVi_bd_s (sobolevNorm_nonneg _ _) (by positivity)
        _ = 4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
            rw [mul_one, show 2 * scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ) *
              (2 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) =
              4 * M₁ * (scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ) *
                scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) by ring, ← Real.rpow_add hθk_pos]
            congr 2; ring
    have ht2 : sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ W * sobolevNorm B s Y ≤
        4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
      calc _ ≤ (2 * M₁ * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ)) * 1 *
              (2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) :=
            mul_le_mul (mul_le_mul hVi_bd_α hW1 (sobolevNorm_nonneg _ _) (by positivity))
              (hY s hs).2 (sobolevNorm_nonneg _ _) (by positivity)
        _ = 4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
            rw [mul_one, show 2 * M₁ * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) *
              (2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) =
              4 * M₁ * (scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) *
                scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) by ring, ← Real.rpow_add hθk_pos]
            congr 2; ring
    have ht3 : sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ Y * sobolevNorm B s W ≤
        4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
      calc _ ≤ (2 * M₁) * (2 * scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ)) *
              scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) :=
            mul_le_mul (mul_le_mul hVi1 (hY α₀ hα₀_mem).2 (sobolevNorm_nonneg _ _) (by positivity))
              (hW s hs).2 (sobolevNorm_nonneg _ _) (by positivity)
        _ = 4 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
            rw [show 2 * M₁ * (2 * scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ)) *
              scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) =
              4 * M₁ * (scaleTheta θ₀ Θ k ^ (α₀ - α + 3 * δ) *
                scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) by ring, ← Real.rpow_add hθk_pos]
            congr 2; ring
    have hsum : sobolevNorm B α₀ Y * sobolevNorm B α₀ W * sobolevNorm B s (Vinv - idMatrix d) +
          sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ W * sobolevNorm B s Y +
          sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ Y * sobolevNorm B s W ≤
        12 * M₁ * scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by linarith
    have hC0_nn : 0 ≤ tameC0 d α₀ := (tameC0_pos hα₀).le
    have h3 : 3 * tameC0 d α₀ ^ 3 * tameK1 d α₀ s ≤ 3 * tameC0 d α₀ ^ 3 * M₁ := by
      have := hK₁ s hs; gcongr
    have hsum_nn : 0 ≤
        sobolevNorm B α₀ Y * sobolevNorm B α₀ W * sobolevNorm B s (Vinv - idMatrix d) +
        sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ W * sobolevNorm B s Y +
        sobolevNorm B α₀ (Vinv - idMatrix d) * sobolevNorm B α₀ Y * sobolevNorm B s W :=
      add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _))
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _)))
        (mul_nonneg (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
          (sobolevNorm_nonneg _ _))
    have hprod := mul_le_mul h3 hsum hsum_nn
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC0_nn 3)) (zero_le_one.trans hM₁))
    exact hthree.trans (hprod.trans_eq (by ring))
  have hC0_gt1 := one_lt_tameC0 hα₀
  have hC0_sq : tameC0 d α₀ ≤ tameC0 d α₀ ^ 3 := by
    have h1 : 1 ≤ tameC0 d α₀ ^ 2 := by nlinarith
    nlinarith
  have hM1_sq : M₁ ≤ M₁ ^ 2 := by nlinarith
  have hC0M : tameC0 d α₀ * M₁ ≤ tameC0 d α₀ ^ 3 * M₁ ^ 2 :=
    mul_le_mul hC0_sq hM1_sq (zero_le_one.trans hM₁) (by positivity)
  have hC0M1 : tameC0 d α₀ ≤ tameC0 d α₀ ^ 3 * M₁ ^ 2 :=
    by nlinarith [mul_le_mul hC0_sq (by nlinarith : (1 : ℝ) ≤ M₁ ^ 2) zero_le_one (by positivity)]
  have hsum_coef :
      12 * (tameC0 d α₀ + M₁) * M₁ + 36 * tameC0 d α₀ ^ 3 * M₁ ^ 2 +
        8 * (tameC0 d α₀ + M₁) * M₁ + 4 * (tameC0 d α₀ + M₁) ≤
      (1 / 4 : ℝ) * (320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2) := by nlinarith
  have hsum_all : sobolevNorm B s E ≤
      (1 / 4 : ℝ) * (320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2) *
        scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) := by
    have hnn := Real.rpow_nonneg hθk_pos.le (s - α + (α₀ - α + τ + 7 * δ))
    exact htri.trans ((by linarith : sobolevNorm B s (mulMatrix (Vinv - idMatrix d) X) +
        sobolevNorm B s (mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W) +
        (sobolevNorm B s (mulMatrix (Vinv - idMatrix d) Y) + sobolevNorm B s (mulMatrix Y W)) ≤
        (12 * (tameC0 d α₀ + M₁) * M₁ + 36 * tameC0 d α₀ ^ 3 * M₁ ^ 2 +
          8 * (tameC0 d α₀ + M₁) * M₁ + 4 * (tameC0 d α₀ + M₁)) *
          scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ))).trans
      (mul_le_mul_of_nonneg_right hsum_coef hnn))
  have hθ_shift : scaleTheta θ₀ Θ k ^ (s - α + (α₀ - α + τ + 7 * δ)) ≤
      Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) * θ₀ ^ (α₀ - α + τ + 7 * δ) *
        scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
    have hrhs : Θ ^ (-(s - α + (α₀ - α + τ + 7 * δ))) *
          (scaleTheta θ₀ Θ (k + 1) ^ (s - α) * scaleTheta θ₀ Θ (k + 1) ^ (α₀ - α + τ + 7 * δ)) =
        Θ ^ (-(s - α + (α₀ - α + τ + 7 * δ))) *
          scaleTheta θ₀ Θ (k + 1) ^ (α₀ - α + τ + 7 * δ) *
          scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by ring
    rw [scaleTheta_rpow_eq_mul_succ hθ₀_pos hΘ_pos k (a := s - α + (α₀ - α + τ + 7 * δ)),
      Real.rpow_add hθk1_pos, hrhs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hΘ (by linarith [hs.1]))
      (scaleTheta_rpow_le_theta0 hθ₀ hΘ (by linarith) (k + 1))
      (Real.rpow_nonneg hθk1_pos.le _) (Real.rpow_nonneg hΘ_pos.le _))
      (Real.rpow_nonneg hθk1_pos.le _)
  have hquad' : 320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 * Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) *
      θ₀ ^ (α₀ - α + τ + 7 * δ) ≤ 1 := by
    have h1 := rpow_cancel_le hθ₀_pos hC_quad
    simpa only [neg_neg] using h1
  calc sobolevNorm B s E ≤ (1 / 4 : ℝ) * (320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2) *
          (Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) * θ₀ ^ (α₀ - α + τ + 7 * δ) *
            scaleTheta θ₀ Θ (k + 1) ^ (s - α)) :=
        hsum_all.trans (mul_le_mul_of_nonneg_left hθ_shift (by positivity))
    _ = (1 / 4 : ℝ) * (320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 *
          Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) * θ₀ ^ (α₀ - α + τ + 7 * δ)) *
          scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by ring
    _ ≤ (1 / 4 : ℝ) * 1 * scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad' (by norm_num))
          (Real.rpow_nonneg hθk1_pos.le _)
    _ = _ := by ring

end StepLemmas

section Rk1Uniform

variable {d : ℕ}

/-- Quadratic Newton remainder Sobolev estimate. -/
theorem nashMoser_Rk1_double_prime_bounds {α₀ α₁ α τ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hδ : 0 < δ) (hκ₁ : α₀ - α + τ + 7 * δ < 0) (hα₁ : α₀ ≤ α₁) (hΘ : 1 ≤ Θ) :
    ∃ C > 0, ∀ {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
      [NormOneClass B] [TransInvSeqBanachAlgebra d B] {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p' : (Fin d → ℤ) → ℂ} {Vinv W G X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (k : ℕ),
        commMatrix (diagMatrix p') W + smoothOp (scaleTheta θ₀ Θ (k + 1)) G = 0 →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s W ∧ sobolevNorm B s W ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s Vinv ∧
          sobolevNorm B s (Vinv - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s G ∧ sobolevNorm B s G ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s X ∧ sobolevNorm B s X ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s Y ∧ sobolevNorm B s Y ≤ 2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) →
        let R1 := mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p') W) +
          mulMatrix (mulMatrix (Vinv - idMatrix d) X) W +
          mulMatrix (Vinv - idMatrix d) X + mulMatrix X W
        let R2 := mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W +
          mulMatrix (Vinv - idMatrix d) Y + mulMatrix Y W
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (R1 + R2) ∧
          sobolevNorm B s (R1 + R2) ≤ (1 / 2 : ℝ) * scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  obtain ⟨M₁, _, hK₁⟩ := exists_tameK1_le_on_Icc (d := d) hα₀ hα₀_pos hα₁
  have hM₁ : 1 ≤ M₁ := (one_lt_tameK1 hα₀ hα₀_pos).le.trans (hK₁ α₀ (Set.left_mem_Icc.mpr hα₁))
  let C : ℝ := max 1 ((320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 *
    Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ))) ^ (-(α₀ - α + τ + 7 * δ))⁻¹)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro B _ _ _ _ _ θ₀ hθ₀_ge p' Vinv W G X Y k hcomm hW hVi hG hX hY R1 R2 s hs
  have hθ₀ : 1 ≤ θ₀ := (le_max_left _ _).trans hθ₀_ge
  have hC_quad : 320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 *
      Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) ≤ θ₀ ^ (-(α₀ - α + τ + 7 * δ)) := by
    have hexp : 0 < -(α₀ - α + τ + 7 * δ) := by linarith
    have hpos : 0 ≤ 320 * (tameC0 d α₀ ^ 3 + 1) * M₁ ^ 2 *
        Θ ^ (α - α₀ - (α₀ - α + τ + 7 * δ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (pow_nonneg (tameC0_pos hα₀).le 3) zero_le_one))
        (sq_nonneg M₁)) (Real.rpow_nonneg (zero_le_one.trans hΘ) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _)
      ((le_max_right _ _).trans hθ₀_ge) hexp.le
    rwa [← Real.rpow_mul hpos, inv_mul_cancel₀ hexp.ne', Real.rpow_one] at hpow
  have hθk1_ge1 := one_le_scaleTheta hθ₀ hΘ (k + 1)
  have hcomm_bd : ∀ r ∈ Set.Icc α₀ α₁, MemSobolev B r (commMatrix (diagMatrix p') W) ∧
      sobolevNorm B r (commMatrix (diagMatrix p') W) ≤ 3 * scaleTheta θ₀ Θ k ^ (r - α + 3 * δ) := by
    intro r hr
    rw [eq_neg_of_add_eq_zero_left hcomm]
    refine ⟨((memSobolevInf_smoothOp (scaleTheta θ₀ Θ (k + 1)) (hG r hr).1.memToeplitz) r
      (hα₀_pos.le.trans hr.1)).neg, ?_⟩
    rw [sobolevNorm_neg]
    have hsm : sobolevNorm B r (smoothOp (scaleTheta θ₀ Θ (k + 1)) G) ≤ sobolevNorm B r G := by
      simpa only [sub_self, Real.rpow_zero, one_mul] using
        sobolevNorm_smoothOp_le hθk1_ge1 le_rfl (hG r hr).1
    exact hsm.trans (hG r hr).2
  have hE1 := newton_error_quad_bound hα₀ hδ hκ₁ hα₁ hθ₀ hΘ hM₁ hK₁ hC_quad k hW hVi
    hcomm_bd hX s hs
  have hE2 := newton_error_quad_bound hα₀ hδ hκ₁ hα₁ hθ₀ hΘ hM₁ hK₁ hC_quad k hW hVi
    (fun r hr ↦ ⟨MemSobolev.zero (hα₀_pos.le.trans hr.1), by
      rw [sobolevNorm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg
        (zero_le_one.trans (one_le_scaleTheta hθ₀ hΘ k)) _)⟩) hY s hs
  have hR1_eq : R1 = (mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p') W) +
      mulMatrix (mulMatrix (Vinv - idMatrix d) X) W) +
      (mulMatrix (Vinv - idMatrix d) X + mulMatrix X W) := by dsimp only [R1]; abel
  have hR2_eq : R2 = (mulMatrix (Vinv - idMatrix d) 0 +
      mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W) +
      (mulMatrix (Vinv - idMatrix d) Y + mulMatrix Y W) := by
    dsimp only [R2]; rw [mulMatrix_zero_right, zero_add]; abel
  rw [hR1_eq, hR2_eq]
  exact ⟨hE1.1.add hE2.1, (sobolevNorm_add_le hE1.1 hE2.1).trans (by linarith [hE1.2, hE2.2])⟩

end Rk1Uniform

/-! ### 2. Initial step (`prop0`), inductive step (`itprop`), and iteration (`itthm`) -/

section InverseScheme

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma mulMatrix_diagMatrix_comm_right {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {W X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hW : MemSobolev B α₀ W) (hX : MemSobolev B α₀ X)
    (hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W)) :
    ∀ i j : Fin d → ℤ,
      mulMatrix (mulMatrix X (diagMatrix p)) (idMatrix d + W) i j - mulMatrix X (diagMatrix p) i j =
        mulMatrix X (commMatrix (diagMatrix p) W) i j +
          mulMatrix (mulMatrix X W) (diagMatrix p) i j := by
  intro i j
  rw [mulMatrix_apply, mulMatrix_apply, mulMatrix_apply]
  have hsXDW := summable_mulMatrix_entry hα₀ hX hDW i j
  have hsXW := summable_mulMatrix_entry hα₀ hX hW i j
  have h1 : (fun m : Fin d → ℤ ↦ (mulMatrix X (diagMatrix p) i m) * (idMatrix d + W) m j) =
      fun m : Fin d → ℤ ↦ (X i m * p m * idMatrix d m j) +
        (X i m * commMatrix (diagMatrix p) W m j + X i m * W m j * p j) := by
    ext m
    simp only [Pi.add_apply]
    rw [mulMatrix_diagMatrix_right, commMatrix_diagMatrix_left]
    ring
  have hsA : Summable fun m : Fin d → ℤ ↦ X i m * p m * idMatrix d m j := by
    refine summable_of_ne_finset_zero (s := {j}) fun m hm ↦ ?_
    simp [Finset.mem_singleton.not.mp hm]
  have hsB : Summable fun m : Fin d → ℤ ↦
      X i m * commMatrix (diagMatrix p) W m j + X i m * W m j * p j :=
    hsXDW.add (hsXW.mul_right (p j))
  rw [h1, hsA.tsum_add hsB, hsXDW.tsum_add (hsXW.mul_right (p j)),
    tsum_eq_single j (fun m hm ↦ by simp [hm]), idMatrix_apply]
  have hL : (∑' m, X i m * diagMatrix p m j) = X i j * p j := by
    simpa only [mulMatrix_apply] using
      congrFun (congrFun (mulMatrix_diagMatrix_right X p) i) j
  have hR : mulMatrix (mulMatrix X W) (diagMatrix p) i j =
      (∑' x, X i x * W x j) * p j := by
    rw [mulMatrix_diagMatrix_right]; rfl
  simp only [↓reduceIte, mul_one, tsum_mul_right, hL, hR]
  ring

private lemma newton_diag_conj_eq {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {Vinv W : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hW : MemSobolev B α₀ W) (hVi : MemSobolev B α₀ Vinv)
    (hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W))
    (hV_l : mulMatrix Vinv (idMatrix d + W) = idMatrix d) :
    mulMatrix (mulMatrix Vinv (diagMatrix p)) (idMatrix d + W) - diagMatrix p =
      commMatrix (diagMatrix p) W +
        mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p) W) := by
  have hI := memSobolev_idMatrix (B := B) (lt_of_le_of_lt (by positivity) hα₀).le
  ext i j
  have h1 := mulMatrix_diagMatrix_comm_right hα₀ hW hVi hDW i j
  have hV_l_ij : mulMatrix Vinv (idMatrix d + W) i j = idMatrix d i j :=
    congrFun (congrFun hV_l i) j
  have hV_l_split : mulMatrix Vinv (idMatrix d + W) i j =
      Vinv i j + mulMatrix Vinv W i j := by
    have h := congrFun (congrFun (mulMatrix_add_right hα₀ hVi hI hW) i) j
    simpa only [mulMatrix_idMatrix_right, Pi.add_apply] using h
  have h2 : mulMatrix (mulMatrix Vinv W) (diagMatrix p) i j +
      mulMatrix Vinv (diagMatrix p) i j = diagMatrix p i j := by
    rw [mulMatrix_diagMatrix_right, mulMatrix_diagMatrix_right]
    have hV_l_ij' : (Vinv i j + mulMatrix Vinv W i j) * p j = idMatrix d i j * p j := by
      rw [← hV_l_split, hV_l_ij]
    have hdp : diagMatrix p i j = idMatrix d i j * p j := by
      by_cases hij : i = j <;> simp [hij]
    rw [hdp]
    linear_combination hV_l_ij'
  have h3 : mulMatrix Vinv (commMatrix (diagMatrix p) W) i j =
      commMatrix (diagMatrix p) W i j +
        mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p) W) i j := by
    have h := congrFun (congrFun (mulMatrix_sub_left hα₀ hVi hI hDW) i) j
    simp only [mulMatrix_idMatrix_left, Pi.sub_apply] at h
    linear_combination -h
  simp only [Pi.sub_apply, Pi.add_apply] at h1 ⊢
  linear_combination h1 + h2 + h3

private lemma mulMatrix_add_left_diag {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {Vinv W Rk Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hW : MemSobolev B α₀ W) (hVi : MemSobolev B α₀ Vinv) (hRk : MemSobolev B α₀ Rk)
    (hY : MemSobolev B α₀ Y) (hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W)) :
    mulMatrix (mulMatrix Vinv (diagMatrix p + Rk + Y)) (idMatrix d + W) =
      mulMatrix (mulMatrix Vinv (diagMatrix p)) (idMatrix d + W) +
      mulMatrix (mulMatrix Vinv Rk) (idMatrix d + W) +
      mulMatrix (mulMatrix Vinv Y) (idMatrix d + W) := by
  have hI := memSobolev_idMatrix (B := B) (lt_of_le_of_lt (by positivity) hα₀).le
  have hIW : MemSobolev B α₀ (idMatrix d + W) := hI.add hW
  have hViRk := memSobolev_mulMatrix hα₀ le_rfl hVi hRk
  have hViY := memSobolev_mulMatrix hα₀ le_rfl hVi hY
  have hlin : mulMatrix Vinv (diagMatrix p + Rk + Y) =
      mulMatrix Vinv (diagMatrix p) + (mulMatrix Vinv Rk + mulMatrix Vinv Y) := by
    ext a b
    simp only [Pi.add_apply, mulMatrix_apply]
    have hsub1 : (fun m ↦ Vinv a m * (diagMatrix p m b + Rk m b + Y m b)) =
        fun m ↦ Vinv a m * diagMatrix p m b + (Vinv a m * Rk m b + Vinv a m * Y m b) := by
      ext m; ring
    have hsD : Summable fun m ↦ Vinv a m * diagMatrix p m b := by
      refine summable_of_ne_finset_zero (s := {b}) fun m hm ↦ ?_
      simp [Finset.mem_singleton.not.mp hm]
    have hsRY := (summable_mulMatrix_entry hα₀ hVi hRk a b).add
      (summable_mulMatrix_entry hα₀ hVi hY a b)
    rw [hsub1, hsD.tsum_add hsRY,
      (summable_mulMatrix_entry hα₀ hVi hRk a b).tsum_add
        (summable_mulMatrix_entry hα₀ hVi hY a b)]
  rw [hlin]
  ext i j
  have hsD_summ : Summable fun m : Fin d → ℤ ↦
      mulMatrix Vinv (diagMatrix p) i m * (idMatrix d + W) m j := by
    have hrewrite : (fun m ↦ mulMatrix Vinv (diagMatrix p) i m * (idMatrix d + W) m j) =
        fun m ↦ (Vinv i m * p m * idMatrix d m j) +
          (Vinv i m * commMatrix (diagMatrix p) W m j + Vinv i m * W m j * p j) := by
      ext m; simp only [Pi.add_apply, mulMatrix_diagMatrix_right, commMatrix_diagMatrix_left]
      ring
    rw [hrewrite]
    refine Summable.add (summable_of_ne_finset_zero (s := {j}) fun m hm ↦ by
      simp [Finset.mem_singleton.not.mp hm])
      ((summable_mulMatrix_entry hα₀ hVi hDW i j).add
        ((summable_mulMatrix_entry hα₀ hVi hW i j).mul_right (p j)))
  have hsRY_summ := summable_mulMatrix_entry hα₀ (hViRk.add hViY) hIW i j
  have h2 := congrFun (congrFun (mulMatrix_add_left hα₀ hViRk hViY hIW) i) j
  simp only [mulMatrix_apply, Pi.add_apply] at h2 ⊢
  rw [show (fun m ↦ (∑' k, Vinv i k * diagMatrix p k m +
      (∑' k, Vinv i k * Rk k m + ∑' k, Vinv i k * Y k m)) * (idMatrix d m j + W m j)) =
      fun m ↦ mulMatrix Vinv (diagMatrix p) i m * (idMatrix d + W) m j +
        (mulMatrix Vinv Rk + mulMatrix Vinv Y) i m * (idMatrix d + W) m j by
      ext m; simp only [mulMatrix_apply, Pi.add_apply]; ring,
    hsD_summ.tsum_add hsRY_summ]
  simp only [mulMatrix_apply, Pi.add_apply] at h2 ⊢
  rw [h2]; ring

private lemma newton_step_conj_eq {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {Vinv W Rk Y S : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hW : MemSobolev B α₀ W) (hVi : MemSobolev B α₀ Vinv) (hRk : MemSobolev B α₀ Rk)
    (hY : MemSobolev B α₀ Y) (hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W))
    (hV_l : mulMatrix Vinv (idMatrix d + W) = idMatrix d)
    (hcomm : commMatrix (diagMatrix p) W + S = 0) :
    let G := Y + Rk
    let R1 := mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p) W) +
      mulMatrix (mulMatrix (Vinv - idMatrix d) Rk) W +
      mulMatrix (Vinv - idMatrix d) Rk + mulMatrix Rk W
    let R2 := mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W +
      mulMatrix (Vinv - idMatrix d) Y + mulMatrix Y W
    mulMatrix (mulMatrix Vinv (diagMatrix p + Rk + Y)) (idMatrix d + W) - diagMatrix p =
      (G - S) + (R1 + R2) := by
  intro G R1 R2
  have hI := memSobolev_idMatrix (B := B) (lt_of_le_of_lt (by positivity) hα₀).le
  have hVi_sub := hVi.sub hI
  have hV_conj : ∀ Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ, MemSobolev B α₀ Z →
      mulMatrix (mulMatrix Vinv Z) (idMatrix d + W) =
        Z + mulMatrix (mulMatrix (Vinv - idMatrix d) Z) W +
          mulMatrix (Vinv - idMatrix d) Z + mulMatrix Z W := by
    intro Z hZ
    have hV_eq : Vinv = idMatrix d + (Vinv - idMatrix d) := by abel
    rw [mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hVi hZ) hI hW,
      mulMatrix_idMatrix_right]
    conv_lhs =>
      arg 1
      rw [hV_eq, mulMatrix_add_left hα₀ hI hVi_sub hZ, mulMatrix_idMatrix_left]
    conv_lhs =>
      arg 2
      rw [hV_eq, mulMatrix_add_left hα₀ hI hVi_sub hZ, mulMatrix_idMatrix_left,
        mulMatrix_add_left hα₀ hZ (memSobolev_mulMatrix hα₀ le_rfl hVi_sub hZ) hW]
    abel
  rw [mulMatrix_add_left_diag hα₀ hW hVi hRk hY hDW]
  have hD := newton_diag_conj_eq hα₀ hW hVi hDW hV_l
  have hRk_c := hV_conj Rk hRk
  have hY_c := hV_conj Y hY
  have hS_eq : commMatrix (diagMatrix p) W = -S := eq_neg_of_add_eq_zero_left hcomm
  calc mulMatrix (mulMatrix Vinv (diagMatrix p)) (idMatrix d + W) +
          mulMatrix (mulMatrix Vinv Rk) (idMatrix d + W) +
          mulMatrix (mulMatrix Vinv Y) (idMatrix d + W) - diagMatrix p
      = (mulMatrix (mulMatrix Vinv (diagMatrix p)) (idMatrix d + W) - diagMatrix p) +
          mulMatrix (mulMatrix Vinv Rk) (idMatrix d + W) +
          mulMatrix (mulMatrix Vinv Y) (idMatrix d + W) := by abel
    _ = (commMatrix (diagMatrix p) W +
          mulMatrix (Vinv - idMatrix d) (commMatrix (diagMatrix p) W)) +
          (Rk + mulMatrix (mulMatrix (Vinv - idMatrix d) Rk) W +
            mulMatrix (Vinv - idMatrix d) Rk + mulMatrix Rk W) +
          (Y + mulMatrix (mulMatrix (Vinv - idMatrix d) Y) W +
            mulMatrix (Vinv - idMatrix d) Y + mulMatrix Y W) := by
        rw [hD, hRk_c, hY_c]
    _ = (G - S) + (R1 + R2) := by
        dsimp only [G, R1, R2]; rw [hS_eq]; abel

/-- Initial Nash-Moser conjugation step: for `‖T‖_{α+3δ} ≤ θ₀^{α₀-α} ≤ 1`,
`D₀ = -mainDiag (S_{θ₀} T)` (`= 0` when `mainDiag T = 0`) and `W₁ = solveCommDiag d p (T₀ + D₀)`
yield `V₁⁻¹ (D₀ + T₀ + diag(p)) V₁ = diag(p) + R₁` with `‖R₁‖_s ≤ θ₁^{s - α}`. -/
theorem nashMoser_init_inverse {α₀ α₁ α τ γ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hκ₀ : α₀ - α + τ + 3 * δ < 0) (hα₁ : α₀ ≤ α₁) (hΘ : 1 ≤ Θ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        IsDistalSeq B τ γ p →
        MemSobolev B (α + 3 * δ) T → sobolevNorm B (α + 3 * δ) T ≤ θ₀ ^ (α₀ - α) →
        let T₀ := smoothPiece T θ₀ Θ 0
        let D₀ := -mainDiag T₀
        let W₁ := solveCommDiag d p (T₀ + D₀)
        let V₁inv := neumannInv d W₁
        let R₁ := mulMatrix (mulMatrix V₁inv (T₀ + D₀)) W₁
        MemDiagInf B D₀ ∧ sobolevNorm B 0 D₀ ≤ θ₀ ^ (α₀ - α) ∧
          MemSobolevInf B W₁ ∧ mainDiag W₁ = 0 ∧
          commMatrix (diagMatrix p) W₁ + (T₀ + D₀) = 0 ∧
          mulMatrix (idMatrix d + W₁) V₁inv = idMatrix d ∧
          mulMatrix V₁inv (idMatrix d + W₁) = idMatrix d ∧
          mulMatrix (mulMatrix V₁inv (T₀ + D₀ + diagMatrix p)) (idMatrix d + W₁) =
            diagMatrix p + R₁ ∧
          ((∀ i, (p i).im = 0) → IsRealMatrix T →
            IsRealMatrix D₀ ∧ IsRealMatrix W₁ ∧ IsRealMatrix V₁inv ∧ IsRealMatrix R₁) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B s W₁ ∧ sobolevNorm B s W₁ ≤ θ₀ ^ (s - α + τ + δ) ∧
            MemSobolev B s V₁inv ∧
            sobolevNorm B s V₁inv ≤ 1 + 2 * tameK1 d α₀ s * θ₀ ^ (s - α + τ + δ) ∧
            sobolevNorm B s (V₁inv - idMatrix d) ≤ 2 * tameK1 d α₀ s * θ₀ ^ (s - α + τ + δ) ∧
            MemSobolev B s R₁ ∧ sobolevNorm B s R₁ ≤ scaleTheta θ₀ Θ 1 ^ (s - α) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  obtain ⟨M₁, _, hK₁⟩ := exists_tameK1_le_on_Icc (d := d) hα₀ hα₀_pos hα₁
  have hM₁ : 1 ≤ M₁ := (one_lt_tameK1 hα₀ hα₀_pos).le.trans (hK₁ α₀ hα₀_mem)
  let C : ℝ := max 2 (max ((max γ⁻¹ 1) ^ (1 / δ))
    (max ((8 * tameC0 d α₀ ^ 2) ^ (1 / (2 * δ)))
      ((8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ)) ^ (1 / δ))))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro θ₀ hθ₀_ge p T hp hT hT_le T₀ D₀ W₁ V₁inv R₁
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hγ_le : γ⁻¹ ≤ θ₀ ^ δ := by
    have h1 : (max γ⁻¹ 1) ^ (1 / δ) ≤ θ₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      h1 hδ.le
    rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right _ _)),
      one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    exact (le_max_left _ _).trans hpow
  have h8C0 : 8 * tameC0 d α₀ ^ 2 ≤ θ₀ ^ (2 * δ) := by
    have hpos : 0 ≤ 8 * tameC0 d α₀ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h1 : (8 * tameC0 d α₀ ^ 2) ^ (1 / (2 * δ)) ≤ θ₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 (by positivity : 0 ≤ 2 * δ)
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
  have h8M1 : 8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ) ≤ θ₀ ^ δ := by
    have hC0p := tameC0_pos hα₀
    have hpos : 0 ≤ 8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.rpow_nonneg (zero_le_one.trans hΘ) _)
    have h1 : (8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ)) ^ (1 / δ) ≤ θ₀ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hα_pos : 0 < α := by linarith
  have hT3 : MemSobolev B (α + 3 * δ) T := hT
  have hT3_le : sobolevNorm B (α + 3 * δ) T ≤ θ₀ ^ (α₀ - α) := hT_le
  have hT₀_inf : MemSobolevInf B T₀ := memSobolevInf_smoothPiece θ₀ Θ hT.memToeplitz 0
  have hD₀_inf : MemDiagInf B D₀ :=
    ⟨(memSobolevInf_mainDiag (hT₀_inf 0 le_rfl).memToeplitz).neg, by
      ext i j; by_cases hij : i = j <;> simp [D₀, mainDiag_apply, hij]⟩
  have hD₀_0 : sobolevNorm B 0 D₀ ≤ θ₀ ^ (α₀ - α) := by
    have h1 : sobolevNorm B 0 D₀ ≤ sobolevNorm B α₀ T₀ := by
      rw [show D₀ = -mainDiag T₀ from rfl, sobolevNorm_neg]
      exact (sobolevNorm_mainDiag_le (hT₀_inf 0 le_rfl)).trans
        (sobolevNorm_mono hα₀_pos.le (hT₀_inf α₀ hα₀_pos.le))
    have h2 : sobolevNorm B α₀ T₀ ≤ sobolevNorm B (α + 3 * δ) T := by
      have hsm := sobolevNorm_smoothOp_le (B := B) hθ₀.le le_rfl (hT3.mono hα₀_pos.le (by linarith))
      have hsm' : sobolevNorm B α₀ T₀ ≤ sobolevNorm B α₀ T := by
        simpa only [T₀, smoothPiece_zero, sub_self, Real.rpow_zero, one_mul] using hsm
      exact hsm'.trans (sobolevNorm_mono (by linarith : α₀ ≤ α + 3 * δ) hT3)
    exact h1.trans (h2.trans hT3_le)
  have hT₀_bd : ∀ s, α₀ ≤ s → sobolevNorm B s T₀ ≤ θ₀ ^ (s - α) := by
    intro s hs
    by_cases hle : α + 3 * δ ≤ s
    · have h1 := sobolevNorm_smoothPiece_le_of_le hθ₀.le hΘ hle hT3 0
      rw [scaleTheta_zero, show s - (α + 3 * δ) = s - α - 3 * δ by ring] at h1
      have h2 := mul_le_mul_of_nonneg_left hT3_le (Real.rpow_nonneg hθ₀_pos.le (s - α - 3 * δ))
      rw [← Real.rpow_add hθ₀_pos] at h2
      have h2' : sobolevNorm B s T₀ ≤ θ₀ ^ (s - α - 3 * δ + (α₀ - α)) := h1.trans h2
      exact h2'.trans (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
    · have h1 : sobolevNorm B s T₀ ≤ sobolevNorm B (α + 3 * δ) T := by
        have hT' : MemSobolev B s T := hT.mono (hα₀_pos.le.trans hs) (by linarith)
        have hsm := sobolevNorm_smoothOp_le (B := B) hθ₀.le le_rfl hT'
        have hsm' : sobolevNorm B s T₀ ≤ sobolevNorm B s T := by
          simpa only [T₀, smoothPiece_zero, sub_self, Real.rpow_zero, one_mul] using hsm
        exact hsm'.trans (sobolevNorm_mono (by linarith : s ≤ α + 3 * δ) hT3)
      exact (h1.trans hT3_le).trans (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
  have hT₀D₀_bd : ∀ s, α₀ ≤ s → sobolevNorm B s (T₀ + D₀) ≤ θ₀ ^ (s - α) := fun s hs ↦ by
    have heq : T₀ + D₀ = T₀ - mainDiag T₀ := by simp [D₀, sub_eq_add_neg]
    rw [heq]
    exact (sobolevNorm_sub_mainDiag_le (hT₀_inf s (hα₀_pos.le.trans hs))).trans (hT₀_bd s hs)
  have hT₀D₀_diag : mainDiag (T₀ + D₀) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [D₀, hij]
  have hT₀D₀_smooth : T₀ + D₀ = smoothOp θ₀ (T₀ + D₀) := by
    ext i j
    simp only [T₀, smoothPiece_zero, D₀, Pi.add_apply, Pi.neg_apply, mainDiag_apply,
      smoothOp_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_self, norm_zero, add_neg_cancel]
      split_ifs <;> simp
    · simp only [hij, ↓reduceIte, neg_zero, add_zero]
      split_ifs <;> simp
  have hW₁_inf : MemSobolevInf B W₁ := by
    have hW₁_eq : W₁ = solveCommDiag d p (smoothOp θ₀ (T₀ + D₀)) := by
      dsimp only [W₁]; rw [← hT₀D₀_smooth]
    rw [hW₁_eq]
    exact memSobolevInf_solveCommDiag_smoothOp hp θ₀
      ((hT₀_inf 0 le_rfl).add (hD₀_inf.1 0 le_rfl)).memToeplitz
  have hW₁_comm : commMatrix (diagMatrix p) W₁ + (T₀ + D₀) = 0 :=
    commMatrix_diagMatrix_solveCommDiag hp hT₀D₀_diag
  have hγ_neg : γ⁻¹ * θ₀ ^ (-δ) ≤ 1 := rpow_cancel_le hθ₀_pos hγ_le
  have hW₁_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s W₁ ∧ sobolevNorm B s W₁ ≤ θ₀ ^ (s - α + τ + δ) := by
    intro s hs
    have hs0 : 0 ≤ s := hα₀_pos.le.trans hs.1
    have h1 := sobolevNorm_solveCommDiag_le hp hs0 ((hT₀_inf (s + τ) (by linarith)).add
      (hD₀_inf.1 (s + τ) (by linarith)))
    have h2 : sobolevNorm B (s + τ) (T₀ + D₀) ≤ θ₀ ^ (s + τ - α) := by
      by_cases hhi : s + τ ≤ α₁
      · exact hT₀D₀_bd (s + τ) (by linarith [hs.1])
      · have hsm := sobolevNorm_smoothOp_le hθ₀.le (by linarith : s ≤ s + τ)
          ((hT₀_inf s hs0).add (hD₀_inf.1 s hs0))
        rw [show s + τ - s = τ by ring, ← hT₀D₀_smooth] at hsm
        calc sobolevNorm B (s + τ) (T₀ + D₀)
            ≤ θ₀ ^ τ * θ₀ ^ (s - α) :=
              hsm.trans (mul_le_mul_of_nonneg_left (hT₀D₀_bd s hs.1)
                (Real.rpow_nonneg hθ₀_pos.le _))
          _ = θ₀ ^ (s + τ - α) := by rw [← Real.rpow_add hθ₀_pos]; congr 1; ring
    have hsplit : θ₀ ^ (s + τ - α) = θ₀ ^ (-δ) * θ₀ ^ (s - α + τ + δ) := by
      rw [← Real.rpow_add hθ₀_pos]; congr 1; ring
    refine ⟨hW₁_inf s hs0, h1.trans ?_⟩
    calc γ⁻¹ * sobolevNorm B (s + τ) (T₀ + D₀) ≤ γ⁻¹ * (θ₀ ^ (-δ) * θ₀ ^ (s - α + τ + δ)) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hp.gamma_pos).le
      _ = (γ⁻¹ * θ₀ ^ (-δ)) * θ₀ ^ (s - α + τ + δ) := by ring
      _ ≤ 1 * θ₀ ^ (s - α + τ + δ) :=
          mul_le_mul_of_nonneg_right hγ_neg (Real.rpow_nonneg hθ₀_pos.le _)
      _ = _ := one_mul _
  have h8C0_neg : 8 * tameC0 d α₀ ^ 2 * θ₀ ^ (-(2 * δ)) ≤ 1 := rpow_cancel_le hθ₀_pos h8C0
  have hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W₁ ≤ 1 / 2 := by
    have hθ_neg : θ₀ ^ (α₀ - α + τ + δ) ≤ θ₀ ^ (-(2 * δ)) :=
      Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ((hW₁_bd α₀ hα₀_mem).2.trans hθ_neg)
      (by positivity : 0 ≤ 4 * tameC0 d α₀ ^ 2)
    linarith
  have hW₁_α₀ := (hW₁_bd α₀ hα₀_mem).1
  have hV_r := mulMatrix_idMatrix_add_neumannInv hα₀ hW₁_α₀ hsmall
  have hV_l := mulMatrix_neumannInv_idMatrix_add hα₀ hW₁_α₀ hsmall
  have hconj_id :
      mulMatrix (mulMatrix V₁inv (T₀ + D₀ + diagMatrix p)) (idMatrix d + W₁) =
        diagMatrix p + R₁ := by
    have hV_eq : V₁inv = idMatrix d + (V₁inv - idMatrix d) := by abel
    have hTDα := (hT₀_inf α₀ hα₀_pos.le).add (hD₀_inf.1 α₀ hα₀_pos.le)
    have hV₁_α := memSobolev_neumannInv hα₀ le_rfl hW₁_α₀ hsmall
    have hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W₁) := by
      rw [eq_neg_of_add_eq_zero_left hW₁_comm]; exact hTDα.neg
    have hneq := newton_step_conj_eq hα₀ hW₁_α₀ hV₁_α (MemSobolev.zero hα₀_pos.le) hTDα
      hDW hV_l hW₁_comm
    have h1 : (T₀ + D₀ + 0 - (T₀ + D₀)) +
        ((mulMatrix (V₁inv - idMatrix d) (commMatrix (diagMatrix p) W₁) +
          mulMatrix (mulMatrix (V₁inv - idMatrix d) 0) W₁ +
          mulMatrix (V₁inv - idMatrix d) 0 + mulMatrix 0 W₁) +
         (mulMatrix (mulMatrix (V₁inv - idMatrix d) (T₀ + D₀)) W₁ +
          mulMatrix (V₁inv - idMatrix d) (T₀ + D₀) + mulMatrix (T₀ + D₀) W₁)) =
        R₁ := by
      dsimp only [R₁]
      simp only [add_zero, sub_self, zero_add, mulMatrix_zero_right, mulMatrix_zero_left]
      rw [eq_neg_of_add_eq_zero_left hW₁_comm, mulMatrix_neg_right]
      have hV_sub_T : mulMatrix (V₁inv - idMatrix d) (T₀ + D₀) + (T₀ + D₀) =
          mulMatrix V₁inv (T₀ + D₀) := by
        conv_rhs =>
          rw [hV_eq, mulMatrix_add_left hα₀ (memSobolev_idMatrix hα₀_pos.le)
            (hV₁_α.sub (memSobolev_idMatrix hα₀_pos.le)) hTDα, mulMatrix_idMatrix_left]
        abel
      have hassoc : mulMatrix (mulMatrix (V₁inv - idMatrix d) (T₀ + D₀)) W₁ +
          mulMatrix (T₀ + D₀) W₁ =
          mulMatrix (mulMatrix V₁inv (T₀ + D₀)) W₁ := by
        have hV_sub_T' : mulMatrix (V₁inv - idMatrix d) (T₀ + D₀) + (T₀ + D₀) =
            mulMatrix V₁inv (T₀ + D₀) := hV_sub_T
        rw [← mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl
          (hV₁_α.sub (memSobolev_idMatrix hα₀_pos.le)) hTDα) hTDα hW₁_α₀]
        exact congrArg (mulMatrix · W₁) hV_sub_T'
      calc -mulMatrix (V₁inv - idMatrix d) (T₀ + D₀) +
              (mulMatrix (mulMatrix (V₁inv - idMatrix d) (T₀ + D₀)) W₁ +
                mulMatrix (V₁inv - idMatrix d) (T₀ + D₀) + mulMatrix (T₀ + D₀) W₁)
          = mulMatrix (mulMatrix (V₁inv - idMatrix d) (T₀ + D₀)) W₁ +
              mulMatrix (T₀ + D₀) W₁ := by abel
        _ = mulMatrix (mulMatrix V₁inv (T₀ + D₀)) W₁ := hassoc
    have h0 : T₀ + D₀ + diagMatrix p = diagMatrix p + 0 + (T₀ + D₀) := by abel
    rw [h0]
    have hsub := congrArg (· + diagMatrix p) hneq
    rw [sub_add_cancel] at hsub
    rw [hsub, h1]; abel
  refine ⟨hD₀_inf, hD₀_0, hW₁_inf, mainDiag_solveCommDiag p _, hW₁_comm, hV_r, hV_l,
    hconj_id, ?_, fun s hs ↦ ?_⟩
  · intro hpr hTr
    have hT₀r : IsRealMatrix T₀ := hTr.smoothPiece θ₀ Θ 0
    have hD₀r : IsRealMatrix D₀ := isRealMatrix_neg_iff.mpr hT₀r.mainDiag
    have hW₁r : IsRealMatrix W₁ := isRealMatrix_solveCommDiag hpr (hT₀r.add hD₀r)
    have hV₁r : IsRealMatrix V₁inv := isRealMatrix_neumannInv hα₀ hW₁_α₀ hsmall hW₁r
    have hR₁r : IsRealMatrix R₁ :=
      (hV₁r.mulMatrix hα₀ (memSobolev_neumannInv hα₀ le_rfl hW₁_α₀ hsmall)
        ((hT₀_inf α₀ hα₀_pos.le).add (hD₀_inf.1 α₀ hα₀_pos.le))
        (hT₀r.add hD₀r)).mulMatrix hα₀
        (memSobolev_mulMatrix hα₀ le_rfl
          (memSobolev_neumannInv hα₀ le_rfl hW₁_α₀ hsmall)
          ((hT₀_inf α₀ hα₀_pos.le).add (hD₀_inf.1 α₀ hα₀_pos.le))) hW₁_α₀ hW₁r
    exact ⟨hD₀r, hW₁r, hV₁r, hR₁r⟩
  · obtain ⟨hW₁s, hW₁_le⟩ := hW₁_bd s hs
    have hV₁s := memSobolev_neumannInv hα₀ hs.1 hW₁s hsmall
    have hK1_nn : 0 ≤ 2 * tameK1 d α₀ s :=
      mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le
    have hmul_W := mul_le_mul_of_nonneg_left hW₁_le hK1_nn
    have hV₁_le : sobolevNorm B s V₁inv ≤ 1 + 2 * tameK1 d α₀ s * θ₀ ^ (s - α + τ + δ) :=
      (sobolevNorm_neumannInv_le hα₀ hs.1 hW₁s hsmall).trans (by linarith)
    have hV₁i_le := (sobolevNorm_neumannInv_sub_idMatrix_le hα₀ hs.1 hW₁s hsmall).trans hmul_W
    have hTDs := (hT₀_inf s (hα₀_pos.le.trans hs.1)).add (hD₀_inf.1 s (hα₀_pos.le.trans hs.1))
    have hTDα := (hT₀_inf α₀ hα₀_pos.le).add (hD₀_inf.1 α₀ hα₀_pos.le)
    have hV₁s_2 : sobolevNorm B s V₁inv ≤ 2 * θ₀ ^ (max (s - α + τ + δ) 0 + δ) := by
      have hK1s := hK₁ s hs
      have hpow1 : 1 ≤ θ₀ ^ max (s - α + τ + δ) 0 :=
        Real.one_le_rpow hθ₀.le (le_max_right _ 0)
      have hup : θ₀ ^ (s - α + τ + δ) ≤ θ₀ ^ max (s - α + τ + δ) 0 :=
        Real.rpow_le_rpow_of_exponent_le hθ₀.le (le_max_left _ 0)
      have h1 : 1 + 2 * tameK1 d α₀ s * θ₀ ^ (s - α + τ + δ) ≤
          (1 + 2 * M₁) * θ₀ ^ max (s - α + τ + δ) 0 := by
        nlinarith [tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)]
      have hC0p := tameC0_pos hα₀
      have h8_base : 8 * (tameC0 d α₀ + M₁) ^ 2 ≤ θ₀ ^ δ :=
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg _))
          (Real.one_le_rpow hΘ (by linarith))).trans h8M1
      have h2 : 1 + 2 * M₁ ≤ 2 * θ₀ ^ δ := by
        have hsq : M₁ ≤ (tameC0 d α₀ + M₁) ^ 2 := by nlinarith
        linarith
      calc _ ≤ (1 + 2 * M₁) * θ₀ ^ max (s - α + τ + δ) 0 := hV₁_le.trans h1
        _ ≤ (2 * θ₀ ^ δ) * θ₀ ^ max (s - α + τ + δ) 0 :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hθ₀_pos.le _)
        _ = 2 * θ₀ ^ (max (s - α + τ + δ) 0 + δ) := by
            rw [mul_assoc, ← Real.rpow_add hθ₀_pos]; congr 2; ring
    have hV₁α_2 : sobolevNorm B α₀ V₁inv ≤ 2 * θ₀ ^ δ :=
      (sobolevNorm_neumannInv_base_le hα₀ hW₁_α₀ hsmall).trans
        (le_mul_of_one_le_right zero_le_two (Real.one_le_rpow hθ₀.le hδ.le))
    have hVTD_mem := memSobolev_mulMatrix hα₀ hs.1 hV₁s hTDs
    have hR₁_mem := memSobolev_mulMatrix hα₀ hs.1 hVTD_mem hW₁s
    have hM₁_nn : 0 ≤ M₁ := zero_le_one.trans hM₁
    have hVTD_α : sobolevNorm B α₀ (mulMatrix V₁inv (T₀ + D₀)) ≤
        4 * (tameC0 d α₀ + M₁) * θ₀ ^ (α₀ - α + δ) := by
      have h := tame_two_rpow_le hα₀ hα₀_mem hθ₀_pos hM₁_nn (hK₁ α₀ hα₀_mem) zero_le_two zero_le_one
        (memSobolev_neumannInv hα₀ le_rfl hW₁_α₀ hsmall) hTDα hV₁α_2
        (by simpa only [sub_self, zero_add] using hV₁α_2)
        (by simpa only [one_mul] using hT₀D₀_bd α₀ le_rfl)
        (by simpa only [sub_self, zero_add, one_mul] using hT₀D₀_bd α₀ le_rfl)
      simpa only [show α₀ - α₀ + δ + (α₀ - α) = α₀ - α + δ by ring,
        show 2 * (tameC0 d α₀ + M₁) * 2 * 1 = 4 * (tameC0 d α₀ + M₁) by ring] using h
    have hVTD_s' : sobolevNorm B s (mulMatrix V₁inv (T₀ + D₀)) ≤
        4 * (tameC0 d α₀ + M₁) * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
      have htm := sobolevNorm_mulMatrix_le hα₀ hs.1 hV₁s hTDs
      have hK0_lt := tameK0_lt_tameC0 hα₀
      have hC0p := tameC0_pos hα₀
      have hV₁s_up : sobolevNorm B s V₁inv ≤ 2 * θ₀ ^ (s - α₀ + δ) := by
        have hexp : max (s - α + τ + δ) 0 + δ ≤ s - α₀ + δ := by
          rcases le_total (s - α + τ + δ) 0 with hle | hge
          · rw [max_eq_right hle]; linarith [hs.1]
          · rw [max_eq_left hge]; linarith
        exact hV₁s_2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hθ₀.le hexp) zero_le_two)
      have hp1 : sobolevNorm B α₀ V₁inv * sobolevNorm B s (T₀ + D₀) ≤
          2 * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
        calc _ ≤ (2 * θ₀ ^ δ) * θ₀ ^ (s - α) :=
              mul_le_mul hV₁α_2 (hT₀D₀_bd s hs.1) (sobolevNorm_nonneg _ _) (by positivity)
          _ = 2 * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
              rw [mul_assoc, ← Real.rpow_add hθ₀_pos]; congr 2; ring
      have hp2 : sobolevNorm B s V₁inv * sobolevNorm B α₀ (T₀ + D₀) ≤
          2 * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
        calc _ ≤ (2 * θ₀ ^ (s - α₀ + δ)) * θ₀ ^ (α₀ - α) :=
              mul_le_mul hV₁s_up (hT₀D₀_bd α₀ le_rfl) (sobolevNorm_nonneg _ _) (by positivity)
          _ = 2 * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
              rw [mul_assoc, ← Real.rpow_add hθ₀_pos]; congr 2; ring
      have h1 : tameK0 d α₀ * sobolevNorm B α₀ V₁inv * sobolevNorm B s (T₀ + D₀) ≤
          tameC0 d α₀ * (2 * θ₀ ^ (s - α₀ + (α₀ - α + δ))) := by
        rw [mul_assoc (tameK0 d α₀)]
        exact mul_le_mul hK0_lt.le hp1
          (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _)) hC0p.le
      have h2 : tameK1 d α₀ s * sobolevNorm B s V₁inv * sobolevNorm B α₀ (T₀ + D₀) ≤
          M₁ * (2 * θ₀ ^ (s - α₀ + (α₀ - α + δ))) := by
        rw [mul_assoc (tameK1 d α₀ s)]
        exact mul_le_mul (hK₁ s hs) hp2
          (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _)) hM₁_nn
      calc sobolevNorm B s (mulMatrix V₁inv (T₀ + D₀))
          ≤ tameC0 d α₀ * (2 * θ₀ ^ (s - α₀ + (α₀ - α + δ))) +
              M₁ * (2 * θ₀ ^ (s - α₀ + (α₀ - α + δ))) := htm.trans (add_le_add h1 h2)
        _ ≤ 4 * (tameC0 d α₀ + M₁) * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
            have hnn := Real.rpow_nonneg hθ₀_pos.le (s - α₀ + (α₀ - α + δ))
            have hsum_nn := add_nonneg hC0p.le hM₁_nn
            calc _ = 2 * (tameC0 d α₀ + M₁) * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by ring
              _ ≤ 4 * (tameC0 d α₀ + M₁) * θ₀ ^ (s - α₀ + (α₀ - α + δ)) := by
                  nlinarith
    have hW₁_s' : sobolevNorm B s W₁ ≤ 1 * θ₀ ^ (s - α₀ + (α₀ - α + τ + δ)) := by
      simpa only [one_mul, show s - α₀ + (α₀ - α + τ + δ) = s - α + τ + δ by ring] using hW₁_le
    have hR₁_tame := tame_two_rpow_le hα₀ hs hθ₀_pos hM₁_nn (hK₁ s hs)
      (mul_nonneg (by norm_num) (add_nonneg (tameC0_pos hα₀).le hM₁_nn)) zero_le_one
      hVTD_mem hW₁s hVTD_α hVTD_s' (by simpa only [one_mul] using (hW₁_bd α₀ hα₀_mem).2) hW₁_s'
    have hexp_R1 : s - α₀ + (α₀ - α + δ) + (α₀ - α + τ + δ) ≤ s - α - δ := by
      linarith [hs.1]
    have hC0p := tameC0_pos hα₀
    have h8_neg : 8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ) * θ₀ ^ (-δ) ≤ 1 :=
      rpow_cancel_le hθ₀_pos h8M1
    have hΘ_pos : 0 < Θ := zero_lt_one.trans_le hΘ
    have hθ₁_pos : 0 < scaleTheta θ₀ Θ 1 := scaleTheta_pos hθ₀_pos hΘ_pos 1
    have hshift : θ₀ ^ (s - α - δ) ≤
        Θ ^ (α - α₀ + δ) * θ₀ ^ (-δ) * scaleTheta θ₀ Θ 1 ^ (s - α) := by
      have hexp_split : scaleTheta θ₀ Θ 1 ^ (s - α - δ) =
          scaleTheta θ₀ Θ 1 ^ (-δ) * scaleTheta θ₀ Θ 1 ^ (s - α) := by
        rw [← Real.rpow_add hθ₁_pos]; congr 1; ring
      have h0 : θ₀ ^ (s - α - δ) = Θ ^ (-(s - α - δ)) * scaleTheta θ₀ Θ 1 ^ (s - α - δ) := by
        simpa only [scaleTheta_zero] using
          scaleTheta_rpow_eq_mul_succ hθ₀_pos hΘ_pos 0 (a := s - α - δ)
      rw [h0, hexp_split, ← mul_assoc (Θ ^ (-(s - α - δ)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hΘ (by linarith [hs.1]))
        (scaleTheta_rpow_le_theta0 hθ₀.le hΘ (by linarith) 1)
        (Real.rpow_nonneg hθ₁_pos.le _) (Real.rpow_nonneg hΘ_pos.le _))
        (Real.rpow_nonneg hθ₁_pos.le _)
    have hR₁_bd : sobolevNorm B s R₁ ≤ scaleTheta θ₀ Θ 1 ^ (s - α) := by
      calc sobolevNorm B s R₁
          ≤ 8 * (tameC0 d α₀ + M₁) ^ 2 * θ₀ ^ (s - α₀ + (α₀ - α + δ) + (α₀ - α + τ + δ)) :=
            hR₁_tame.trans_eq (by ring)
        _ ≤ 8 * (tameC0 d α₀ + M₁) ^ 2 * θ₀ ^ (s - α - δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hθ₀.le hexp_R1)
              (mul_nonneg (by norm_num) (sq_nonneg _))
        _ ≤ 8 * (tameC0 d α₀ + M₁) ^ 2 *
              (Θ ^ (α - α₀ + δ) * θ₀ ^ (-δ) * scaleTheta θ₀ Θ 1 ^ (s - α)) :=
            mul_le_mul_of_nonneg_left hshift (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = (8 * (tameC0 d α₀ + M₁) ^ 2 * Θ ^ (α - α₀ + δ) * θ₀ ^ (-δ)) *
              scaleTheta θ₀ Θ 1 ^ (s - α) := by ring
        _ ≤ 1 * scaleTheta θ₀ Θ 1 ^ (s - α) :=
            mul_le_mul_of_nonneg_right h8_neg (Real.rpow_nonneg hθ₁_pos.le _)
        _ = _ := one_mul _
    exact ⟨hW₁s, hW₁_le, hV₁s, hV₁_le, hV₁i_le, hR₁_mem, hR₁_bd⟩

/-- When `mainDiag T = 0`, `-mainDiag (S_{θ₀} T) = 0`, matching `D₀ = 0` in `prop0` / `itthm`. -/
theorem nashMoser_init_inverse_of_diag_zero {θ₀ Θ : ℝ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT0 : mainDiag T = 0) : -mainDiag (smoothPiece T θ₀ Θ 0) = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij
    have h0 : T i i = 0 := by
      simpa only [mainDiag_apply, ↓reduceIte, Pi.zero_apply] using congrFun (congrFun hT0 i) i
    simp [smoothPiece_zero, smoothOp_apply, h0]
  · simp [hij]

end InverseScheme
end Papers.arxiv_2201_07405
end
