module

public import Papers.arxiv_2201_07405.Iteration

/-!
# Nash-Moser Inductive Step, Full Iteration Theorem, and Source Discrepancy Witnesses

Inductive step (Proposition 4.1, `\label{itprop}`), full inverse-spectral Nash-Moser iteration
theorem (Theorem 5.1, `\label{itthm}`), and explicit witnesses documenting the source erratum in
Proposition 4.13 (`\label{prop0}`, `\overline{T} = 0` omitted from hypotheses).

## Main declarations

- **Inductive step (Proposition 4.1, `\label{itprop}`)**:
  `Papers.arxiv_2201_07405.nashMoser_step_inverse`.
- **Full inverse-spectral iteration (Theorem 5.1, `\label{itthm}`)**:
  `Papers.arxiv_2201_07405.nashMoser_iteration_inverse`.
- **Source-erratum counterexamples (Proposition 4.13, `\label{prop0}`)**:
  `Papers.arxiv_2201_07405.not_init_comm_solvable_of_nonzero_diag_fin1`,
  `Papers.arxiv_2201_07405.not_prop0_of_nonzero_diag_fin1`.

## Source correspondence

- `main.tex`:
  - Section 4.1, Proposition 4.1 (`\label{itprop}`, lines 793–904, 1546–1616):
    `nashMoser_step_inverse`.
  - Section 5, Theorem 5.1 (`\label{itthm}`, lines 1774–1806): `nashMoser_iteration_inverse`.

## Implementation notes

- In Proposition 4.13 (`\label{prop0}`, lines 1622–1658), the proof asserts `\overline{T} = 0`
  (line 1646), which is absent from the hypotheses of Proposition 4.13, Theorem 5.1
  (`\label{itthm}`), and Theorem 2.1 (`\label{mthm1}`). Without `\overline{T} = 0`, neither the
  initial homological equation `[D, W_1] + S_{\theta_0} T = 0`
  (`not_init_comm_solvable_of_nonzero_diag_fin1`) nor the stated conjugation inequality
  `V_1^{-1} (T_0 + D) V_1 = D + R_1` with `\|R_1\|_{\alpha_0} \le \theta_1^{\alpha_0 - \alpha}`
  (`not_prop0_of_nonzero_diag_fin1`) holds for `T = \theta_0^{\alpha_0 - \alpha} I`. Setting
  `D_0 = -\overline{S_{\theta_0} T}` (`= 0` when `\overline{T} = 0`) repairs the initial step and
  preserves every estimate in Proposition 4.13 verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

section StepAndIteration

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma inv_one_sub_rpow_pos' {r : ℝ} (hr : r < 0) {Θ : ℝ} (hΘ : 1 < Θ) :
    0 < 1 - Θ ^ r := by
  have hlt : Θ ^ r < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hΘ hr
  linarith

private lemma Qk_sub_idMatrix_norm_le' {α₀ α₁ α τ δ θ₀ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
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

private lemma mulMatrix_conj_diag_eq {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {P Q Qinv : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hP : MemSobolev B α₀ P) (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q))
    (hQiQ : mulMatrix Qinv Q = idMatrix d) :
    mulMatrix Qinv (mulMatrix (P + diagMatrix p) Q) =
      (mulMatrix (mulMatrix Qinv P) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q)) +
        diagMatrix p ∧
    mulMatrix (mulMatrix Qinv (P + diagMatrix p)) Q =
      (mulMatrix (mulMatrix Qinv P) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q)) +
        diagMatrix p := by
  have hQiP := memSobolev_mulMatrix hα₀ le_rfl hQi hP
  have hPQ := memSobolev_mulMatrix hα₀ le_rfl hP hQ
  have h_mid : ∀ m j : Fin d → ℤ,
      mulMatrix (P + diagMatrix p) Q m j =
        mulMatrix P Q m j + commMatrix (diagMatrix p) Q m j + Q m j * p j := by
    intro m j
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ (P + diagMatrix p) m r * Q r j) =
        fun r ↦ P m r * Q r j + diagMatrix p m r * Q r j := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hP hQ m j
    have hs2 : Summable fun r ↦ diagMatrix p m r * Q r j := by
      refine summable_of_ne_finset_zero (s := {m}) fun r hr ↦ ?_
      have hne : m ≠ r := Ne.symm (Finset.mem_singleton.not.mp hr)
      rw [diagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    have hts2 : (∑' r, diagMatrix p m r * Q r j) = p m * Q m j := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr.symm]),
        diagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hsplit, hs1.tsum_add hs2, hts2, commMatrix_diagMatrix_left, mulMatrix_apply]
    ring
  have h_left : ∀ i m : Fin d → ℤ,
      mulMatrix Qinv (P + diagMatrix p) i m = mulMatrix Qinv P i m + Qinv i m * p m := by
    intro i m
    rw [mulMatrix_apply]
    have hsplit : (fun r ↦ Qinv i r * (P + diagMatrix p) r m) =
        fun r ↦ Qinv i r * P r m + Qinv i r * diagMatrix p r m := by
      ext r; simp only [Pi.add_apply]; ring
    have hs1 := summable_mulMatrix_entry hα₀ hQi hP i m
    have hs2 : Summable fun r ↦ Qinv i r * diagMatrix p r m := by
      refine summable_of_ne_finset_zero (s := {m}) fun r hr ↦ ?_
      have hne : r ≠ m := Finset.mem_singleton.not.mp hr
      rw [diagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    have hts2 : (∑' r, Qinv i r * diagMatrix p r m) = Qinv i m * p m := by
      rw [tsum_eq_single m (fun r hr ↦ by simp [diagMatrix_apply, hr]),
        diagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hsplit, hs1.tsum_add hs2, hts2, mulMatrix_apply]
  have hQiQ_ij : ∀ i j, (∑' m, Qinv i m * Q m j) * p j = diagMatrix p i j := fun i j ↦ by
    have h := congrFun (congrFun hQiQ i) j
    rw [mulMatrix_apply] at h
    rw [h]; by_cases hij : i = j <;> simp [hij]
  have hassoc_PQ := mulMatrix_assoc hα₀ hQi hP hQ
  constructor <;>
  · ext i j
    have hsA := summable_mulMatrix_entry hα₀ hQi hPQ i j
    have hsA' := summable_mulMatrix_entry hα₀ hQiP hQ i j
    have hsB := summable_mulMatrix_entry hα₀ hQi hDQ i j
    have hsC := (summable_mulMatrix_entry hα₀ hQi hQ i j).mul_right (p j)
    rw [mulMatrix_apply]
    have hpt1 : (fun m ↦ Qinv i m * mulMatrix (P + diagMatrix p) Q m j) =
        fun m ↦ Qinv i m * mulMatrix P Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_mid m j]; ring
    have hpt2 : (fun m ↦ mulMatrix Qinv (P + diagMatrix p) i m * Q m j) =
        fun m ↦ mulMatrix Qinv P i m * Q m j +
          (Qinv i m * commMatrix (diagMatrix p) Q m j + Qinv i m * Q m j * p j) := by
      ext m; rw [h_left i m, commMatrix_diagMatrix_left]; ring
    first
    | rw [hpt1, hsA.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply, ← hassoc_PQ]
    | rw [hpt2, hsA'.tsum_add (hsB.add hsC), hsB.tsum_add hsC, tsum_mul_right, hQiQ_ij i j,
        ← mulMatrix_apply, ← mulMatrix_apply]
    simp only [Pi.add_apply]; ring

private lemma mulMatrix_inv_step_assoc' {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {A B₁ C D₁ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hA : MemSobolev B α₀ A) (hB : MemSobolev B α₀ B₁)
    (hC : MemSobolev B α₀ C) (hD : MemSobolev B α₀ D₁)
    (hBA : mulMatrix B₁ A = idMatrix d) (hDC : mulMatrix D₁ C = idMatrix d) :
    mulMatrix (mulMatrix D₁ B₁) (mulMatrix A C) = idMatrix d := by
  rw [mulMatrix_assoc hα₀ hD hB (memSobolev_mulMatrix hα₀ le_rfl hA hC),
    ← mulMatrix_assoc hα₀ hB hA hC, hBA, mulMatrix_idMatrix_left, hDC]

private lemma step_conj_alg_id {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {p : (Fin d → ℤ) → ℂ} {Q Qinv V1inv W1 Pk TDk Rk S : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hQ : MemSobolev B α₀ Q) (hQi : MemSobolev B α₀ Qinv)
    (hV : MemSobolev B α₀ V1inv) (hW : MemSobolev B α₀ W1)
    (hPk : MemSobolev B α₀ Pk) (hTDk : MemSobolev B α₀ TDk) (hRk : MemSobolev B α₀ Rk)
    (hS : MemSobolev B α₀ S) (hDQ : MemSobolev B α₀ (commMatrix (diagMatrix p) Q))
    (hQiQ : mulMatrix Qinv Q = idMatrix d)
    (hcomm : commMatrix (diagMatrix p) W1 + S = 0)
    (hRk_eq : mulMatrix (mulMatrix Qinv Pk) Q + mulMatrix Qinv (commMatrix (diagMatrix p) Q) = Rk) :
    let Q1 := mulMatrix Q (idMatrix d + W1)
    let Q1inv := mulMatrix V1inv Qinv
    let G := mulMatrix (mulMatrix Qinv TDk) Q + Rk
    let R1_sub := mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1) +
      mulMatrix (mulMatrix (V1inv - idMatrix d) Rk) W1 +
      mulMatrix (V1inv - idMatrix d) Rk + mulMatrix Rk W1
    let R2_sub := mulMatrix (mulMatrix (V1inv - idMatrix d) (mulMatrix (mulMatrix Qinv TDk) Q)) W1 +
      mulMatrix (V1inv - idMatrix d) (mulMatrix (mulMatrix Qinv TDk) Q) +
      mulMatrix (mulMatrix (mulMatrix Qinv TDk) Q) W1
    mulMatrix (mulMatrix Q1inv (Pk + TDk)) Q1 +
        mulMatrix Q1inv (commMatrix (diagMatrix p) Q1) =
      (G - S) + (R1_sub + R2_sub) := by
  intro Q1 Q1inv G R1_sub R2_sub
  have hI := memSobolev_idMatrix (B := B) (lt_of_le_of_lt (by positivity) hα₀).le
  have hIW : MemSobolev B α₀ (idMatrix d + W1) := hI.add hW
  have hDW : MemSobolev B α₀ (commMatrix (diagMatrix p) W1) := by
    rw [eq_neg_of_add_eq_zero_left hcomm]; exact hS.neg
  have hDIW : commMatrix (diagMatrix p) (idMatrix d + W1) = commMatrix (diagMatrix p) W1 := by
    ext i j; simp only [commMatrix_diagMatrix_left, Pi.add_apply, idMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hDQ1 : commMatrix (diagMatrix p) Q1 =
      mulMatrix (commMatrix (diagMatrix p) Q) (idMatrix d + W1) +
      mulMatrix Q (commMatrix (diagMatrix p) W1) := by
    dsimp only [Q1]
    rw [commMatrix_diagMatrix_mulMatrix hα₀ hQ hIW hDQ (by rwa [hDIW]), hDIW]
  have hQTDQ := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQi hTDk) hQ
  have hQiPkQ := memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hQi hPk) hQ
  have hQiDQ := memSobolev_mulMatrix hα₀ le_rfl hQi hDQ
  have h1 : mulMatrix (mulMatrix Q1inv (Pk + TDk)) Q1 =
      mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
        mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) := by
    dsimp only [Q1, Q1inv]
    rw [mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hPk hTDk,
      mulMatrix_add_left hα₀
        (memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hPk)
        (memSobolev_mulMatrix hα₀ le_rfl (memSobolev_mulMatrix hα₀ le_rfl hV hQi) hTDk)
        (memSobolev_mulMatrix hα₀ le_rfl hQ hIW),
      mulMatrix_add_right hα₀ hV hQiPkQ hQTDQ,
      mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQiPkQ)
        (memSobolev_mulMatrix hα₀ le_rfl hV hQTDQ) hIW]
    congr 1
    · have hQiPk := memSobolev_mulMatrix hα₀ le_rfl hQi hPk
      have hQIW := memSobolev_mulMatrix hα₀ le_rfl hQ hIW
      rw [mulMatrix_assoc hα₀ hV hQi hPk, mulMatrix_assoc hα₀ hV hQiPk hQIW,
        ← mulMatrix_assoc hα₀ hQiPk hQ hIW, ← mulMatrix_assoc hα₀ hV hQiPkQ hIW]
    · have hQiTD := memSobolev_mulMatrix hα₀ le_rfl hQi hTDk
      have hQIW := memSobolev_mulMatrix hα₀ le_rfl hQ hIW
      rw [mulMatrix_assoc hα₀ hV hQi hTDk, mulMatrix_assoc hα₀ hV hQiTD hQIW,
        ← mulMatrix_assoc hα₀ hQiTD hQ hIW, ← mulMatrix_assoc hα₀ hV hQTDQ hIW]
  have h2 : mulMatrix Q1inv (commMatrix (diagMatrix p) Q1) =
      mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q))) (idMatrix d + W1) +
        (commMatrix (diagMatrix p) W1 +
          mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by
    dsimp only [Q1inv]
    rw [hDQ1, mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hQi)
      (memSobolev_mulMatrix hα₀ le_rfl hDQ hIW) (memSobolev_mulMatrix hα₀ le_rfl hQ hDW)]
    congr 1
    · rw [mulMatrix_assoc hα₀ hV hQi (memSobolev_mulMatrix hα₀ le_rfl hDQ hIW),
        ← mulMatrix_assoc hα₀ hQi hDQ hIW, mulMatrix_assoc hα₀ hV hQiDQ hIW]
    · rw [mulMatrix_assoc hα₀ hV hQi (memSobolev_mulMatrix hα₀ le_rfl hQ hDW),
        ← mulMatrix_assoc hα₀ hQi hQ hDW, hQiQ, mulMatrix_idMatrix_left]
      have hVi_eq : V1inv = idMatrix d + (V1inv - idMatrix d) := by abel
      conv_lhs =>
        rw [hVi_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hDW, mulMatrix_idMatrix_left]
  have hV_conj : ∀ Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ, MemSobolev B α₀ Z →
      mulMatrix (mulMatrix V1inv Z) (idMatrix d + W1) =
        Z + mulMatrix (mulMatrix (V1inv - idMatrix d) Z) W1 +
          mulMatrix (V1inv - idMatrix d) Z + mulMatrix Z W1 := by
    intro Z hZ
    have hV_eq : V1inv = idMatrix d + (V1inv - idMatrix d) := by abel
    rw [mulMatrix_add_right hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hZ) hI hW,
      mulMatrix_idMatrix_right]
    conv_lhs =>
      arg 1; rw [hV_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hZ, mulMatrix_idMatrix_left]
    conv_lhs =>
      arg 2
      rw [hV_eq, mulMatrix_add_left hα₀ hI (hV.sub hI) hZ, mulMatrix_idMatrix_left,
        mulMatrix_add_left hα₀ hZ (memSobolev_mulMatrix hα₀ le_rfl (hV.sub hI) hZ) hW]
    abel
  have hsum : mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
        mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) +
      mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q))) (idMatrix d + W1) =
      mulMatrix (mulMatrix V1inv Rk) (idMatrix d + W1) +
        mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) := by
    rw [← mulMatrix_add_left hα₀
      (memSobolev_mulMatrix hα₀ le_rfl hV (hQiPkQ.add hQTDQ))
      (memSobolev_mulMatrix hα₀ le_rfl hV hQiDQ) hIW,
      ← mulMatrix_add_right hα₀ hV (hQiPkQ.add hQTDQ) hQiDQ,
      show (mulMatrix (mulMatrix Qinv Pk) Q + mulMatrix (mulMatrix Qinv TDk) Q) +
          mulMatrix Qinv (commMatrix (diagMatrix p) Q) =
        Rk + mulMatrix (mulMatrix Qinv TDk) Q by rw [← hRk_eq]; abel,
      mulMatrix_add_right hα₀ hV hRk hQTDQ,
      mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hV hRk)
        (memSobolev_mulMatrix hα₀ le_rfl hV hQTDQ) hIW]
  rw [h1, h2]
  calc mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
            mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) +
          (mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q)))
            (idMatrix d + W1) +
            (commMatrix (diagMatrix p) W1 +
              mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)))
      = (mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv Pk) Q +
              mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) +
            mulMatrix (mulMatrix V1inv (mulMatrix Qinv (commMatrix (diagMatrix p) Q)))
              (idMatrix d + W1)) +
          (commMatrix (diagMatrix p) W1 +
            mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by abel
    _ = mulMatrix (mulMatrix V1inv Rk) (idMatrix d + W1) +
          mulMatrix (mulMatrix V1inv (mulMatrix (mulMatrix Qinv TDk) Q)) (idMatrix d + W1) +
          (-S + mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1)) := by
        rw [hsum, eq_neg_of_add_eq_zero_left hcomm]
    _ = (G - S) + (R1_sub + R2_sub) := by
        rw [hV_conj Rk hRk, hV_conj (mulMatrix (mulMatrix Qinv TDk) Q) hQTDQ]
        dsimp only [G, R1_sub, R2_sub]; abel

/-- Inverse-spectral Nash-Moser inductive step: given step `k ≥ 1` with `W_l, V_l^{-1}` for
`1 ≤ l ≤ k` and `Q_k^{-1} (P_k + diag(p)) Q_k = diag(p) + R_k`, produces `D_k, W_{k+1},
V_{k+1}^{-1}, Q_{k+1}, Q_{k+1}^{-1}, R_{k+1}` satisfying all conjugation, reality, and Sobolev
estimates at both scales `θ_k` and `θ_{k+1}`. -/
theorem nashMoser_step_inverse {α₀ α₁ α τ γ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁)
    (hΘ0 : 0 ≤ Θ) (hΘ_c0 : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2))
    (hΘ_α₀ : 10 ≤ Θ ^ α₀) (hΘ_δ : 10 ≤ Θ ^ δ) :
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
        {k : ℕ} {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
        {Pk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        1 ≤ k →
        IsDistalSeq B τ γ p →
        MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ 1 →
        Q 0 = idMatrix d → Qinv 0 = idMatrix d →
        (∀ l, 1 ≤ l → l ≤ k →
          Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
          Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B s (W l) ∧
            sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B s (Vinv l) ∧
            sobolevNorm B s (Vinv l - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
        (∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (R k) ∧ sobolevNorm B s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
        mulMatrix (Qinv k) (Q k) = idMatrix d →
        mulMatrix (Q k) (Qinv k) = idMatrix d →
        MemSobolev B α₀ (commMatrix (diagMatrix p) (Q k)) →
        MemSobolev B α₀ Pk →
        mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) = diagMatrix p + R k →
        ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
          Q1inv = mulMatrix V1inv (Qinv k) ∧
          V1inv = neumannInv d W1 ∧
          mulMatrix Q1inv Q1 = idMatrix d ∧
          mulMatrix Q1 Q1inv = idMatrix d ∧
          MemDiagInf B Dk ∧ sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
          MemSobolevInf B W1 ∧ mainDiag W1 = 0 ∧
          MemSobolev B α₀ (commMatrix (diagMatrix p) Q1) ∧
          mulMatrix Q1inv (mulMatrix ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p) Q1) =
            diagMatrix p + R1 ∧
          mulMatrix (mulMatrix Q1inv ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p)) Q1 =
            diagMatrix p + R1 ∧
          (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
            (∀ i, (p i).im = 0) → IsRealMatrix T →
            IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
              IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B s W1 ∧
            sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B s V1inv ∧
            sobolevNorm B s (V1inv - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B s R1 ∧
            sobolevNorm B s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α) ∧
            sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) ∧
            sobolevNorm B s (V1inv - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα_pos : 0 < α := by linarith
  have hα₀_α₁ : α₀ ≤ α₁ := by linarith
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₀_α₁
  have hΘ1 : 1 < Θ := one_lt_theta_of_eight_tameC0 hα₀ hδ hΘ0 hΘ_c0
  have hκ : α₀ - α + τ + 6 * δ < 0 := by linarith
  have hκ₁ : α₀ - α + τ + 7 * δ < 0 := by linarith
  have hα5 : α₀ + τ + 5 * δ < α := by linarith
  obtain ⟨C_ql, _, hQl_thm⟩ :=
    nashMoser_Ql_bounds (d := d) hα₀ hδ hα5 hα₀_α₁ hΘ_c0 hΘ0
  obtain ⟨C_dk, _, hDk_thm⟩ :=
    nashMoser_Dk_solve (B := B) hα₀ hδ hκ hα₀_α₁ hΘ1
  obtain ⟨C_qdt, _, hQDT_thm⟩ :=
    nashMoser_QDT_bounds (d := d) hα₀ hδ hκ₁ hα₀_α₁ hΘ1
  obtain ⟨C_rk2, _, hRk2_thm⟩ :=
    nashMoser_Rk1_double_prime_bounds (d := d) hα₀ hδ hκ₁ hα₀_α₁ hΘ1.le
  let C_sum : ℝ := (1 - Θ ^ (α₀ - α + τ + 6 * δ))⁻¹
  have h1sub : 0 < 1 - Θ ^ (α₀ - α + τ + 6 * δ) := inv_one_sub_rpow_pos' hκ hΘ1
  let C : ℝ := max 2 (max (max C_ql C_dk) (max (max C_qdt C_rk2)
    (max (max (Θ ^ ((α + 4 * δ - α₀) / δ)) ((3 * γ⁻¹ * Θ ^ (τ + α - α₀)) ^ (1 / δ)))
      (max ((8 * tameC0 d α₀ ^ 2) ^ (1 / (3 * δ)))
        ((10 * tameC0 d α₀ * C_sum) ^ (-(α₀ - α + τ + 6 * δ))⁻¹)))))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro θ₀ hθ₀_ge p T k W R Q Qinv Vinv Pk hk1 hp hT hT_le hQ0 hQinv0 hstep hRk
    hQiQ hQQi hDQk hPk hHk_conj
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hC_ql : C_ql ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hC_dk : C_dk ≤ θ₀ :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hC_qdt : C_qdt ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hθ₀_ge
  have hC_rk2 : C_rk2 ≤ θ₀ :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hθ₀_ge
  have hθ₀_scale : Θ ^ (α + 4 * δ - α₀) ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ Θ ^ ((α + 4 * δ - α₀) / δ) := Real.rpow_nonneg hΘ0 _
    have h1 : Θ ^ ((α + 4 * δ - α₀) / δ) ≤ θ₀ :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow hpos h1 hδ.le
    rwa [← Real.rpow_mul hΘ0, div_mul_cancel₀ _ hδ.ne'] at hpow
  have hθ₀_step_hi : 3 * γ⁻¹ * Θ ^ (τ + α - α₀) ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ 3 * γ⁻¹ * Θ ^ (τ + α - α₀) :=
      mul_nonneg (mul_nonneg (by norm_num) (inv_pos.mpr (by linarith [hp.gamma_pos])).le)
        (Real.rpow_nonneg hΘ0 _)
    have h1 : (3 * γ⁻¹ * Θ ^ (τ + α - α₀)) ^ (1 / δ) ≤ θ₀ :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hθ₀_step : 3 * γ⁻¹ * Θ ^ τ ≤ θ₀ ^ δ :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hΘ1.le (by linarith))
      (mul_nonneg (by norm_num) (inv_pos.mpr hp.gamma_pos).le)).trans hθ₀_step_hi
  have hθ₀_neu : 8 * tameC0 d α₀ ^ 2 ≤ θ₀ ^ (3 * δ) := by
    have hpos : 0 ≤ 8 * tameC0 d α₀ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h1 : (8 * tameC0 d α₀ ^ 2) ^ (1 / (3 * δ)) ≤ θ₀ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 (by positivity : 0 ≤ 3 * δ)
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
  have hC_sum_le : C_sum ≤ θ₀ ^ (-(α₀ - α + τ + 6 * δ)) * (10 * tameC0 d α₀)⁻¹ := by
    have hpos : 0 < 10 * tameC0 d α₀ * C_sum :=
      mul_pos (mul_pos (by norm_num) (tameC0_pos hα₀)) (inv_pos.mpr h1sub)
    have hexp : 0 < -(α₀ - α + τ + 6 * δ) := by linarith
    have h1 : (10 * tameC0 d α₀ * C_sum) ^ (-(α₀ - α + τ + 6 * δ))⁻¹ ≤ θ₀ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hθ₀_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1 hexp.le
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hexp.ne', Real.rpow_one] at hpow
    have h10pos : 0 < 10 * tameC0 d α₀ := mul_pos (by norm_num) (tameC0_pos hα₀)
    have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr h10pos.le)
    calc C_sum = (10 * tameC0 d α₀ * C_sum) * (10 * tameC0 d α₀)⁻¹ := by
          rw [mul_comm (10 * tameC0 d α₀) C_sum, mul_assoc, mul_inv_cancel₀ h10pos.ne', mul_one]
      _ ≤ _ := hmul
  have hQl_bds := hQl_thm hC_ql hQ0 hQinv0 hstep
  have hQl_short : ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
      sobolevNorm B s (Qinv l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
      sobolevNorm B s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) :=
    fun l hl1 hlk s hs ↦
      ⟨(hQl_bds l hl1 hlk s hs).1, (hQl_bds l hl1 hlk s hs).2.1,
       (hQl_bds l hl1 hlk s hs).2.2.1, (hQl_bds l hl1 hlk s hs).2.2.2.1⟩
  obtain ⟨Dk, ⟨hDk_diag, hDk_eq, hDk_bd⟩, _⟩ :=
    hDk_thm hC_dk hθ₀_scale hk1 hT hT_le (hRk α₀ hα₀_mem).1 (hRk α₀ hα₀_mem).2
      hQ0 hQinv0 hQl_bds
  have hQDT := hQDT_thm hC_qdt hθ₀_scale hk1 hT hT_le hDk_diag hDk_bd hRk hQl_short
  let TDk := smoothPiece T θ₀ Θ k + Dk
  let G := mulMatrix (mulMatrix (Qinv k) TDk) (Q k) + R k
  let W1 := solveCommDiag d p (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
  let V1inv := neumannInv d W1
  let Q1 := mulMatrix (Q k) (idMatrix d + W1)
  let Q1inv := mulMatrix V1inv (Qinv k)
  let A := mulMatrix (mulMatrix (Qinv k) (smoothPiece T θ₀ Θ k)) (Q k)
  let B₁ := mulMatrix (mulMatrix (Qinv k) Dk) (Q k)
  let C₁ := R k
  let R1_p := (A + B₁ + C₁) - smoothOp (scaleTheta θ₀ Θ (k + 1)) (A + B₁ + C₁)
  let R1_s := mulMatrix (V1inv - idMatrix d) (commMatrix (diagMatrix p) W1) +
    mulMatrix (mulMatrix (V1inv - idMatrix d) (R k)) W1 +
    mulMatrix (V1inv - idMatrix d) (R k) + mulMatrix (R k) W1
  let R2_s := mulMatrix (mulMatrix (V1inv - idMatrix d)
      (mulMatrix (mulMatrix (Qinv k) TDk) (Q k))) W1 +
    mulMatrix (V1inv - idMatrix d) (mulMatrix (mulMatrix (Qinv k) TDk) (Q k)) +
    mulMatrix (mulMatrix (mulMatrix (Qinv k) TDk) (Q k)) W1
  let R1 := R1_p + (R1_s + R2_s)
  have hG0 : mainDiag G = 0 := by simpa only [G, TDk, add_comm] using hDk_eq
  have hG_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s G ∧ sobolevNorm B s G ≤ 3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := by
    intro s hs
    obtain ⟨hQkm, hQikm, _, _⟩ := hQl_short k hk1 le_rfl s hs
    have hTk_m := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz (hα₀_pos.le.trans hs.1) k
    have hDk_m := hDk_diag.1 s (hα₀_pos.le.trans hs.1)
    have hGm := (memSobolev_mulMatrix hα₀ hs.1
      (memSobolev_mulMatrix hα₀ hs.1 hQikm (hTk_m.add hDk_m)) hQkm).add (hRk s hs).1
    exact ⟨hGm, (hQDT s hs).2.2.2.2.2⟩
  obtain ⟨hW1_inf, hW1_diag, hW1_comm, hV_r, hV_l, hW1_V1⟩ :=
    nashMoser_Wk1_Vk1_bounds (B := B) hα₀ hτ hδ hα₀_α₁ hκ₁ hθ₀.le hΘ1.le k
      (hθ₀_step.trans
        (Real.rpow_le_rpow hθ₀_pos.le (theta0_le_scaleTheta hθ₀_pos.le hΘ1.le k) hδ.le))
      hθ₀_neu hp hG0 hG_bd
  have hRk1_p := nashMoser_Rk1_prime_bounds (B := B) hα₀ hτ hδ hα hα₁ hθ₀.le hΘ1.le
    hΘ_α₀ hΘ_δ k
    (fun s hs ↦ ⟨(hQDT s hs).1, (hQDT s hs).2.2.1⟩)
    (fun s hs ↦ ⟨(hQDT s hs).2.1, (hQDT s hs).2.2.2.1, (hQDT s hs).2.2.2.2.1⟩) hRk
  have hQTDQ_bd : ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (mulMatrix (mulMatrix (Qinv k) TDk) (Q k)) ∧
      sobolevNorm B s (mulMatrix (mulMatrix (Qinv k) TDk) (Q k)) ≤
        2 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := by
    intro s hs
    obtain ⟨hQTQ_m, hQDQ_m, hQTQ_b, hQDQ_s, hQDQ_l, _⟩ := hQDT s hs
    obtain ⟨hQkα_m, hQikα_m, _, _⟩ := hQl_short k hk1 le_rfl α₀ hα₀_mem
    have hTk_α := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k
    have hDk_α := hDk_diag.1 α₀ hα₀_pos.le
    have hsplit : mulMatrix (mulMatrix (Qinv k) TDk) (Q k) = A + B₁ := by
      dsimp only [TDk, A, B₁]
      rw [mulMatrix_add_right hα₀ hQikα_m hTk_α hDk_α,
        mulMatrix_add_left hα₀ (memSobolev_mulMatrix hα₀ le_rfl hQikα_m hTk_α)
          (memSobolev_mulMatrix hα₀ le_rfl hQikα_m hDk_α) hQkα_m]
    rw [hsplit]
    have hθk_ge1 := one_le_scaleTheta hθ₀.le hΘ1.le k
    have hT_up : scaleTheta θ₀ Θ k ^ (s - α) ≤ scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith)
    have hD_up : sobolevNorm B s B₁ ≤ scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) := by
      by_cases hlt : s < α - τ - 4 * δ
      · exact (hQDQ_s hlt).trans (Real.rpow_le_rpow_of_exponent_le hθk_ge1 (by linarith [hs.1]))
      · exact (hQDQ_l (not_lt.mp hlt)).trans hT_up
    exact ⟨hQTQ_m.add hQDQ_m, (sobolevNorm_add_le hQTQ_m hQDQ_m).trans (by linarith)⟩
  have hRk1_s := hRk2_thm hC_rk2 k hW1_comm
    (fun s hs ↦ ⟨(hW1_V1 s hs).1, (hW1_V1 s hs).2.1⟩)
    (fun s hs ↦ ⟨(hW1_V1 s hs).2.2.1, (hW1_V1 s hs).2.2.2.2⟩)
    hG_bd
    (fun s hs ↦ ⟨(hRk s hs).1, (hRk s hs).2.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) k).le _)
      (by norm_num) |>.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_scaleTheta hθ₀.le hΘ1.le k) (by linarith))
        (by norm_num)))⟩)
    hQTDQ_bd
  obtain ⟨hQkα, hQikα, _, _⟩ := hQl_short k hk1 le_rfl α₀ hα₀_mem
  have hW1α := (hW1_V1 α₀ hα₀_mem).1
  have hV1α := (hW1_V1 α₀ hα₀_mem).2.2.1
  have hIα := memSobolev_idMatrix (B := B) hα₀_pos.le
  have hIWα := hIα.add hW1α
  have hQ1_inv_l : mulMatrix Q1inv Q1 = idMatrix d :=
    mulMatrix_inv_step_assoc' hα₀ hQkα hQikα hIWα hV1α hQiQ hV_l
  have hQ1_inv_r : mulMatrix Q1 Q1inv = idMatrix d :=
    mulMatrix_inv_step_assoc' hα₀ hV1α hIWα hQikα hQkα hV_r hQQi
  have hDW1α : MemSobolev B α₀ (commMatrix (diagMatrix p) W1) := by
    rw [eq_neg_of_add_eq_zero_left hW1_comm]
    exact ((memSobolevInf_smoothOp (scaleTheta θ₀ Θ (k + 1)) (hG_bd α₀ hα₀_mem).1.memToeplitz)
      α₀ hα₀_pos.le).neg
  have hDIWα : commMatrix (diagMatrix p) (idMatrix d + W1) = commMatrix (diagMatrix p) W1 := by
    ext i j; simp only [commMatrix_diagMatrix_left, Pi.add_apply, idMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hDQ1α : MemSobolev B α₀ (commMatrix (diagMatrix p) Q1) := by
    dsimp only [Q1]
    rw [commMatrix_diagMatrix_mulMatrix hα₀ hQkα hIWα hDQk (by rwa [hDIWα]), hDIWα]
    exact (memSobolev_mulMatrix hα₀ le_rfl hDQk hIWα).add
      (memSobolev_mulMatrix hα₀ le_rfl hQkα hDW1α)
  have hTDkα : MemSobolev B α₀ TDk :=
    (memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k).add (hDk_diag.1 α₀ hα₀_pos.le)
  have hRk_eq : mulMatrix (mulMatrix (Qinv k) Pk) (Q k) +
      mulMatrix (Qinv k) (commMatrix (diagMatrix p) (Q k)) = R k := by
    have hleft := (mulMatrix_conj_diag_eq hα₀ hPk hQkα hQikα hDQk hQiQ).1
    rw [hHk_conj] at hleft
    have := congrArg (· - diagMatrix p) hleft
    rw [add_sub_cancel_left, add_sub_cancel_right] at this
    exact this.symm
  have hstep_alg := step_conj_alg_id hα₀ hQkα hQikα hV1α hW1α hPk hTDkα (hRk α₀ hα₀_mem).1
    ((memSobolevInf_smoothOp (scaleTheta θ₀ Θ (k + 1)) (hG_bd α₀ hα₀_mem).1.memToeplitz)
      α₀ hα₀_pos.le)
    hDQk hQiQ hW1_comm hRk_eq
  have hQ1α : MemSobolev B α₀ Q1 := memSobolev_mulMatrix hα₀ le_rfl hQkα hIWα
  have hQ1iα : MemSobolev B α₀ Q1inv := memSobolev_mulMatrix hα₀ le_rfl hV1α hQikα
  have hPk1α : MemSobolev B α₀ (Pk + TDk) := hPk.add hTDkα
  have hconj_both := mulMatrix_conj_diag_eq hα₀ hPk1α hQ1α hQ1iα hDQ1α hQ1_inv_l
  have hABG_eq : A + B₁ + C₁ = G := by
    dsimp only [A, B₁, C₁, G, TDk]
    rw [mulMatrix_add_right hα₀ hQikα (memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k)
      (hDk_diag.1 α₀ hα₀_pos.le),
      mulMatrix_add_left hα₀
        (memSobolev_mulMatrix hα₀ le_rfl hQikα
          (memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k))
        (memSobolev_mulMatrix hα₀ le_rfl hQikα (hDk_diag.1 α₀ hα₀_pos.le)) hQkα]
  have hR1_eq_alg :
      (G - smoothOp (scaleTheta θ₀ Θ (k + 1)) G) + (R1_s + R2_s) = R1 := by
    dsimp only [R1, R1_p]; rw [hABG_eq]
  have hconj1 :
      mulMatrix Q1inv (mulMatrix ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p) Q1) =
        diagMatrix p + R1 := by
    change mulMatrix Q1inv (mulMatrix ((Pk + TDk) + diagMatrix p) Q1) = diagMatrix p + R1
    rw [hconj_both.1, hstep_alg, hR1_eq_alg]; abel
  have hconj2 :
      mulMatrix (mulMatrix Q1inv ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p)) Q1 =
        diagMatrix p + R1 := by
    change mulMatrix (mulMatrix Q1inv ((Pk + TDk) + diagMatrix p)) Q1 = diagMatrix p + R1
    rw [hconj_both.2, hstep_alg, hR1_eq_alg]; abel
  refine ⟨Dk, W1, V1inv, Q1, Q1inv, R1, rfl, rfl, rfl, hQ1_inv_l, hQ1_inv_r, hDk_diag, hDk_bd,
    hW1_inf, hW1_diag, hDQ1α, hconj1, hconj2, ?_, fun s hs ↦ ?_⟩
  · intro hQkr hQikr hRkr hpr hTr
    obtain ⟨_, _, hQk_sm, hQik_sm⟩ :=
      Qk_sub_idMatrix_norm_le' hα₀ hκ hα₀_α₁ hΘ1 hθ₀ hC_sum_le hQ0 hQinv0 hQl_bds
    have hTk_m := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le k
    have hTk_r := hTr.smoothPiece θ₀ Θ k
    have hDkr : IsRealMatrix Dk :=
      isRealMatrix_of_diag_homological hα₀ hQkα hQikα hTk_m (hRk α₀ hα₀_mem).1 hQk_sm hQik_sm
        hQkr hQikr hTk_r hRkr hDk_diag hDk_eq
    have hTDkr : IsRealMatrix TDk := hTk_r.add hDkr
    have hGr : IsRealMatrix G :=
      ((hQikr.mulMatrix hα₀ hQikα hTDkα hTDkr).mulMatrix hα₀
        (memSobolev_mulMatrix hα₀ le_rfl hQikα hTDkα) hQkα hQkr).add hRkr
    have hW1r : IsRealMatrix W1 :=
      isRealMatrix_solveCommDiag hpr (hGr.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have h8_neg : 8 * tameC0 d α₀ ^ 2 * θ₀ ^ (-(3 * δ)) ≤ 1 := rpow_cancel_le hθ₀_pos hθ₀_neu
    have hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W1 ≤ 1 / 2 := by
      have hθ_neg : scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ θ₀ ^ (-(3 * δ)) :=
        (scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith) k).trans
          (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
      have h4C0 : 4 * tameC0 d α₀ ^ 2 * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hθ_neg (by positivity : 0 ≤ 4 * tameC0 d α₀ ^ 2)
        linarith
      exact (mul_le_mul_of_nonneg_left (hW1_V1 α₀ hα₀_mem).2.1 (by positivity)).trans h4C0
    have hV1r : IsRealMatrix V1inv := isRealMatrix_neumannInv hα₀ hW1α hsmall hW1r
    have hQ1r : IsRealMatrix Q1 :=
      hQkr.mulMatrix hα₀ hQkα hIWα (isRealMatrix_idMatrix.add hW1r)
    have hQ1ir : IsRealMatrix Q1inv := hV1r.mulMatrix hα₀ hV1α hQikα hQikr
    have hV1i_r : IsRealMatrix (V1inv - idMatrix d) := hV1r.sub isRealMatrix_idMatrix
    have hDWr : IsRealMatrix (commMatrix (diagMatrix p) W1) := by
      rw [eq_neg_of_add_eq_zero_left hW1_comm]
      exact isRealMatrix_neg_iff.mpr (hGr.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have hV1iα := hV1α.sub hIα
    have hRkr_α := (hRk α₀ hα₀_mem).1
    have hQTDQ_α := memSobolev_mulMatrix hα₀ le_rfl
      (memSobolev_mulMatrix hα₀ le_rfl hQikα hTDkα) hQkα
    have hQTDQ_r : IsRealMatrix (mulMatrix (mulMatrix (Qinv k) TDk) (Q k)) :=
      (hQikr.mulMatrix hα₀ hQikα hTDkα hTDkr).mulMatrix hα₀
        (memSobolev_mulMatrix hα₀ le_rfl hQikα hTDkα) hQkα hQkr
    have hR1pr : IsRealMatrix R1_p := by
      dsimp only [R1_p]; rw [hABG_eq]; exact hGr.sub (hGr.smoothOp (scaleTheta θ₀ Θ (k + 1)))
    have hR1sr : IsRealMatrix R1_s :=
      (((hV1i_r.mulMatrix hα₀ hV1iα hDW1α hDWr).add
        ((hV1i_r.mulMatrix hα₀ hV1iα hRkr_α hRkr).mulMatrix hα₀
          (memSobolev_mulMatrix hα₀ le_rfl hV1iα hRkr_α) hW1α hW1r)).add
        (hV1i_r.mulMatrix hα₀ hV1iα hRkr_α hRkr)).add
        (hRkr.mulMatrix hα₀ hRkr_α hW1α hW1r)
    have hR2sr : IsRealMatrix R2_s :=
      (((hV1i_r.mulMatrix hα₀ hV1iα hQTDQ_α hQTDQ_r).mulMatrix hα₀
          (memSobolev_mulMatrix hα₀ le_rfl hV1iα hQTDQ_α) hW1α hW1r).add
        (hV1i_r.mulMatrix hα₀ hV1iα hQTDQ_α hQTDQ_r)).add
        (hQTDQ_r.mulMatrix hα₀ hQTDQ_α hW1α hW1r)
    exact ⟨hDkr, hW1r, hV1r, hQ1r, hQ1ir, hR1pr.add (hR1sr.add hR2sr)⟩
  · obtain ⟨hW1m, hW1b, hV1m, _, hV1ib⟩ := hW1_V1 s hs
    obtain ⟨hRp_m, hRp_b⟩ := hRk1_p s hs
    obtain ⟨hRs_m, hRs_b⟩ := hRk1_s s hs
    have hR1_m : MemSobolev B s R1 := hRp_m.add hRs_m
    have hR1_b : sobolevNorm B s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α) :=
      (sobolevNorm_add_le hRp_m hRs_m).trans (by linarith)
    have hθk_ge1 := one_le_scaleTheta hθ₀.le hΘ1.le k
    have hθk1_ge1 := one_le_scaleTheta hθ₀.le hΘ1.le (k + 1)
    have hθk_pos : 0 < scaleTheta θ₀ Θ k := zero_lt_one.trans_le hθk_ge1
    have hθk1_pos : 0 < scaleTheta θ₀ Θ (k + 1) := zero_lt_one.trans_le hθk1_ge1
    have hW1_succ : sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by
      by_cases hpos_exp : 0 ≤ s - α + τ + 4 * δ
      · exact hW1b.trans (Real.rpow_le_rpow hθk_pos.le
          (by rw [scaleTheta_succ]; exact le_mul_of_one_le_right hθk_pos.le hΘ1.le) hpos_exp)
      · have hs0 : 0 ≤ s := hα₀_pos.le.trans hs.1
        have h1 := sobolevNorm_solveCommDiag_smoothOp_le hp (scaleTheta θ₀ Θ (k + 1)) hs0
          (hG_bd α₀ hα₀_mem).1.memToeplitz
        have hstep_hi_k : 3 * γ⁻¹ * Θ ^ (τ + α - α₀) ≤ scaleTheta θ₀ Θ k ^ δ :=
          hθ₀_step_hi.trans
            (Real.rpow_le_rpow hθ₀_pos.le (theta0_le_scaleTheta hθ₀_pos.le hΘ1.le k) hδ.le)
        have hcancel_hi : 3 * γ⁻¹ * Θ ^ (τ + α - α₀) * scaleTheta θ₀ Θ k ^ (-δ) ≤ 1 :=
          rpow_cancel_le hθk_pos hstep_hi_k
        have hW_raw : sobolevNorm B s W1 ≤
            3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ) *
              scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
          refine h1.trans ?_
          by_cases hhi : s + τ ≤ α₁
          · have hS_le : sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G) ≤
                sobolevNorm B (s + τ) G := by
              simpa only [sub_self, Real.rpow_zero, one_mul] using
                sobolevNorm_smoothOp_le hθk1_ge1 le_rfl (hG_bd (s + τ) ⟨by linarith [hs.1], hhi⟩).1
            have hG_st := hS_le.trans (hG_bd (s + τ) ⟨by linarith [hs.1], hhi⟩).2
            have hsplit : scaleTheta θ₀ Θ k ^ (s + τ - α + 3 * δ) =
                scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
              rw [← Real.rpow_add hθk_pos]; congr 1; ring
            have hΘ_ge1 : 1 ≤ Θ ^ τ := Real.one_le_rpow hΘ1.le hτ.le
            calc γ⁻¹ * sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
                ≤ γ⁻¹ * (3 * (scaleTheta θ₀ Θ k ^ (-δ) *
                    scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ))) := by
                  rw [← hsplit]; exact mul_le_mul_of_nonneg_left hG_st (inv_pos.mpr hp.gamma_pos).le
              _ = 3 * γ⁻¹ * 1 * scaleTheta θ₀ Θ k ^ (-δ) *
                    scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by ring
              _ ≤ 3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ) *
                    scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
                  have hγ1 : 0 ≤ 3 * γ⁻¹ := mul_nonneg (by norm_num) (inv_pos.mpr hp.gamma_pos).le
                  gcongr
          · have hS_le := sobolevNorm_smoothOp_le hθk1_ge1 (by linarith : s ≤ s + τ) (hG_bd s hs).1
            rw [show s + τ - s = τ by ring] at hS_le
            have hG_s := hS_le.trans
              (mul_le_mul_of_nonneg_left (hG_bd s hs).2 (Real.rpow_nonneg hθk1_pos.le _))
            have hθk1_pow : scaleTheta θ₀ Θ (k + 1) ^ τ = Θ ^ τ * scaleTheta θ₀ Θ k ^ τ := by
              rw [scaleTheta_succ, mul_comm (scaleTheta θ₀ Θ k) Θ,
                Real.mul_rpow (zero_le_one.trans hΘ1.le) hθk_pos.le]
            have hsplit : scaleTheta θ₀ Θ k ^ τ * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ) =
                scaleTheta θ₀ Θ k ^ (-δ) * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) := by
              rw [← Real.rpow_add hθk_pos, ← Real.rpow_add hθk_pos]; congr 1; ring
            calc γ⁻¹ * sobolevNorm B (s + τ) (smoothOp (scaleTheta θ₀ Θ (k + 1)) G)
                ≤ γ⁻¹ * (Θ ^ τ * scaleTheta θ₀ Θ k ^ τ *
                    (3 * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ))) := by
                  rw [← hθk1_pow]
                  exact mul_le_mul_of_nonneg_left hG_s (inv_pos.mpr hp.gamma_pos).le
              _ = 3 * γ⁻¹ * Θ ^ τ *
                    (scaleTheta θ₀ Θ k ^ τ * scaleTheta θ₀ Θ k ^ (s - α + 3 * δ)) := by ring
              _ = _ := by rw [hsplit]; ring
        have hshift : scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ≤
            Θ ^ (α - α₀) * scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by
          rw [scaleTheta_rpow_eq_mul_succ hθ₀_pos (zero_lt_one.trans hΘ1) k]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hΘ1.le (by linarith [hs.1]))
            (Real.rpow_nonneg hθk1_pos.le _)
        have hΘ_add : Θ ^ τ * Θ ^ (α - α₀) = Θ ^ (τ + α - α₀) := by
          rw [← Real.rpow_add (zero_lt_one.trans hΘ1)]; congr 1; ring
        have hγinv : 0 < γ⁻¹ := inv_pos.mpr hp.gamma_pos
        calc sobolevNorm B s W1
            ≤ 3 * γ⁻¹ * Θ ^ τ * scaleTheta θ₀ Θ k ^ (-δ) *
                (Θ ^ (α - α₀) * scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ)) :=
              hW_raw.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
          _ = (3 * γ⁻¹ * (Θ ^ τ * Θ ^ (α - α₀)) * scaleTheta θ₀ Θ k ^ (-δ)) *
                scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by ring
          _ = (3 * γ⁻¹ * Θ ^ (τ + α - α₀) * scaleTheta θ₀ Θ k ^ (-δ)) *
                scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by rw [hΘ_add]
          _ ≤ 1 * scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) :=
              mul_le_mul_of_nonneg_right hcancel_hi (Real.rpow_nonneg hθk1_pos.le _)
          _ = _ := one_mul _
    have hV1_succ : sobolevNorm B s (V1inv - idMatrix d) ≤
        2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (k + 1) ^ (s - α + τ + 4 * δ) := by
      have h8_neg : 8 * tameC0 d α₀ ^ 2 * θ₀ ^ (-(3 * δ)) ≤ 1 := rpow_cancel_le hθ₀_pos hθ₀_neu
      have hsmall : 4 * tameC0 d α₀ ^ 2 * sobolevNorm B α₀ W1 ≤ 1 / 2 := by
        have hθ_neg : scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ θ₀ ^ (-(3 * δ)) :=
          (scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith) k).trans
            (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
        have h4C0 : 4 * tameC0 d α₀ ^ 2 * scaleTheta θ₀ Θ k ^ (α₀ - α + τ + 4 * δ) ≤ 1 / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hθ_neg (by positivity : 0 ≤ 4 * tameC0 d α₀ ^ 2)
          linarith
        exact (mul_le_mul_of_nonneg_left (hW1_V1 α₀ hα₀_mem).2.1 (by positivity)).trans h4C0
      exact (sobolevNorm_neumannInv_sub_idMatrix_le hα₀ hs.1 hW1m hsmall).trans
        (mul_le_mul_of_nonneg_left hW1_succ
          (mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le))
    exact ⟨hW1m, hW1b, hV1m, hV1ib, hR1_m, hR1_b, hW1_succ, hV1_succ⟩

end StepAndIteration

private structure IterStepData (d : ℕ) (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (α₀ α₁ α τ δ θ₀ Θ : ℝ) (p : (Fin d → ℤ) → ℂ) (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (n : ℕ) where
  W : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  R : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  Q : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  hQ0 : Q 0 = idMatrix d
  hQi0 : Qinv 0 = idMatrix d
  hD0 : Dstep 0 = -mainDiag (smoothPiece T θ₀ Θ 0)
  hstep : ∀ l, 1 ≤ l → l ≤ n + 1 →
    Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
    Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
    Vinv l = neumannInv d (W l) ∧
    mulMatrix (Qinv l) (Q l) = idMatrix d ∧
    mulMatrix (Q l) (Qinv l) = idMatrix d ∧
    MemDiagInf B (Dstep (l - 1)) ∧
    sobolevNorm B 0 (Dstep (l - 1)) ≤ 3 * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α) ∧
    MemSobolevInf B (W l) ∧ mainDiag (W l) = 0 ∧
    MemSobolev B α₀ (commMatrix (diagMatrix p) (Q l)) ∧
    mulMatrix (Qinv l)
      (mulMatrix ((∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + Dstep i)) +
        diagMatrix p) (Q l)) = diagMatrix p + R l ∧
    mulMatrix (mulMatrix (Qinv l)
      ((∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + Dstep i)) +
        diagMatrix p)) (Q l) = diagMatrix p + R l ∧
    ((∀ i, (p i).im = 0) → IsRealMatrix T →
      IsRealMatrix (Dstep (l - 1)) ∧ IsRealMatrix (W l) ∧ IsRealMatrix (Vinv l) ∧
      IsRealMatrix (Q l) ∧ IsRealMatrix (Qinv l) ∧ IsRealMatrix (R l)) ∧
    ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (W l) ∧
      sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
      MemSobolev B s (Vinv l) ∧
      sobolevNorm B s (Vinv l - idMatrix d) ≤
        2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
      MemSobolev B s (R l) ∧
      sobolevNorm B s (R l) ≤ scaleTheta θ₀ Θ l ^ (s - α)

private noncomputable def iterExtend {d : ℕ} {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ α₁ α τ γ δ θ₀ Θ : ℝ} (hα₀_pos : 0 < α₀)
    {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hp : IsDistalSeq B τ γ p) (hT : MemSobolev B (α + 4 * δ) T)
    (hT_le1 : sobolevNorm B (α + 4 * δ) T ≤ 1)
    (hstep_fn : ∀ {k : ℕ} {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
      {Pk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
      1 ≤ k → IsDistalSeq B τ γ p → MemSobolev B (α + 4 * δ) T →
      sobolevNorm B (α + 4 * δ) T ≤ 1 →
      Q 0 = idMatrix d → Qinv 0 = idMatrix d →
      (∀ l, 1 ≤ l → l ≤ k →
        Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
        Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (W l) ∧
          sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s (Vinv l) ∧
          sobolevNorm B s (Vinv l - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
      (∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev B s (R k) ∧ sobolevNorm B s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
      mulMatrix (Qinv k) (Q k) = idMatrix d →
      mulMatrix (Q k) (Qinv k) = idMatrix d →
      MemSobolev B α₀ (commMatrix (diagMatrix p) (Q k)) →
      MemSobolev B α₀ Pk →
      mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) = diagMatrix p + R k →
      ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
        Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
        Q1inv = mulMatrix V1inv (Qinv k) ∧
        V1inv = neumannInv d W1 ∧
        mulMatrix Q1inv Q1 = idMatrix d ∧
        mulMatrix Q1 Q1inv = idMatrix d ∧
        MemDiagInf B Dk ∧ sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
        MemSobolevInf B W1 ∧ mainDiag W1 = 0 ∧
        MemSobolev B α₀ (commMatrix (diagMatrix p) Q1) ∧
        mulMatrix Q1inv (mulMatrix ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p) Q1) =
          diagMatrix p + R1 ∧
        mulMatrix (mulMatrix Q1inv ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p)) Q1 =
          diagMatrix p + R1 ∧
        (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
          (∀ i, (p i).im = 0) → IsRealMatrix T →
          IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
            IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s W1 ∧
          sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s V1inv ∧
          sobolevNorm B s (V1inv - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s R1 ∧
          sobolevNorm B s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α))
    (n : ℕ) (st : IterStepData d B α₀ α₁ α τ δ θ₀ Θ p T n) :
    IterStepData d B α₀ α₁ α τ δ θ₀ Θ p T (n + 1) := by
  classical
  have hP_m : MemSobolev B α₀
      (∑ i ∈ Finset.range (n + 1), (smoothPiece T θ₀ Θ i + st.Dstep i)) := by
    refine (memSobolev_finset_sum (Finset.range (n + 1)) hα₀_pos.le _ fun i hi ↦ ?_).1
    have hTi := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le i
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [st.hD0]
      have hT0m := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le 0
      exact hTi.add ((memSobolevInf_mainDiag hT0m.memToeplitz α₀ hα₀_pos.le).neg)
    · have hsi := st.hstep (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
      simp only [Nat.add_sub_cancel] at hsi
      exact hTi.add (hsi.2.2.2.2.2.1.1 α₀ hα₀_pos.le)
  have hstep_n := st.hstep (n + 1) (Nat.succ_pos n) le_rfl
  have hex := hstep_fn (k := n + 1) (Nat.succ_pos n) hp hT hT_le1 st.hQ0 st.hQi0
    (fun l hl1 hln ↦
      ⟨(st.hstep l hl1 hln).1, (st.hstep l hl1 hln).2.1,
        fun s hs ↦
          ⟨(st.hstep l hl1 hln).2.2.2.2.2.2.2.2.2.2.2.2.2 s hs |>.1,
           (st.hstep l hl1 hln).2.2.2.2.2.2.2.2.2.2.2.2.2 s hs |>.2.1,
           (st.hstep l hl1 hln).2.2.2.2.2.2.2.2.2.2.2.2.2 s hs |>.2.2.1,
           (st.hstep l hl1 hln).2.2.2.2.2.2.2.2.2.2.2.2.2 s hs |>.2.2.2.1⟩⟩)
    (fun s hs ↦ ⟨(hstep_n.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.1,
      (hstep_n.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.2⟩)
    hstep_n.2.2.2.1 hstep_n.2.2.2.2.1 hstep_n.2.2.2.2.2.2.2.2.2.1
    hP_m hstep_n.2.2.2.2.2.2.2.2.2.2.1
  let Dk := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let W1 := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let V1inv := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let Q1 := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let Q1inv := Classical.choose h4
  let h5 := Classical.choose_spec h4
  let R1 := Classical.choose h5
  have hspec := Classical.choose_spec h5
  refine
    { W := fun l ↦ if l ≤ n + 1 then st.W l else W1
      R := fun l ↦ if l ≤ n + 1 then st.R l else R1
      Q := fun l ↦ if l ≤ n + 1 then st.Q l else Q1
      Qinv := fun l ↦ if l ≤ n + 1 then st.Qinv l else Q1inv
      Vinv := fun l ↦ if l ≤ n + 1 then st.Vinv l else V1inv
      Dstep := fun l ↦ if l ≤ n then st.Dstep l else Dk
      hQ0 := by simp [st.hQ0]
      hQi0 := by simp [st.hQi0]
      hD0 := by simp [st.hD0]
      hstep := fun l hl1 hln2 ↦ ?_ }
  by_cases hle : l ≤ n + 1
  · have hln : l - 1 ≤ n := by omega
    have hs1 := st.hstep l hl1 hle
    have hsum_eq : ∑ i ∈ Finset.range l,
          (smoothPiece T θ₀ Θ i + if i ≤ n then st.Dstep i else Dk) =
        ∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + st.Dstep i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      simp [hin]
    simpa [hle, hln, (by omega : l - 1 ≤ n + 1), hsum_eq] using hs1
  · have hl_eq : l = n + 2 := by omega
    subst hl_eq
    have hsum_eq : ∑ i ∈ Finset.range (n + 2),
          (smoothPiece T θ₀ Θ i + if i ≤ n then st.Dstep i else Dk) =
        (∑ i ∈ Finset.range (n + 1), (smoothPiece T θ₀ Θ i + st.Dstep i)) +
          (smoothPiece T θ₀ Θ (n + 1) + Dk) := by
      rw [Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range (n + 1),
          (smoothPiece T θ₀ Θ i + if i ≤ n then st.Dstep i else Dk) =
          ∑ i ∈ Finset.range (n + 1), (smoothPiece T θ₀ Θ i + st.Dstep i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hin]
      rw [hpre, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hn2 : ¬(n + 2 ≤ n + 1) := by omega
    have hn1 : ¬(n + 1 ≤ n) := by omega
    have hsub : n + 2 - 1 = n + 1 := by omega
    simp only [hn2, ↓reduceIte, hsub, le_refl, hn1, hsum_eq]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    intro hpr hTr
    have hr_prev := hstep_n.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr hTr
    exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 hr_prev.2.2.2.1 hr_prev.2.2.2.2.1
      hr_prev.2.2.2.2.2 hpr hTr

private lemma iterExtend_agree {d : ℕ} {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {α₀ α₁ α τ γ δ θ₀ Θ : ℝ} (hα₀_pos : 0 < α₀)
    {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hp : IsDistalSeq B τ γ p) (hT : MemSobolev B (α + 4 * δ) T)
    (hT_le1 : sobolevNorm B (α + 4 * δ) T ≤ 1)
    (hstep_fn : ∀ {k : ℕ} {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
      {Pk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
      1 ≤ k → IsDistalSeq B τ γ p → MemSobolev B (α + 4 * δ) T →
      sobolevNorm B (α + 4 * δ) T ≤ 1 →
      Q 0 = idMatrix d → Qinv 0 = idMatrix d →
      (∀ l, 1 ≤ l → l ≤ k →
        Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
        Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (W l) ∧
          sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s (Vinv l) ∧
          sobolevNorm B s (Vinv l - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
      (∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev B s (R k) ∧ sobolevNorm B s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
      mulMatrix (Qinv k) (Q k) = idMatrix d →
      mulMatrix (Q k) (Qinv k) = idMatrix d →
      MemSobolev B α₀ (commMatrix (diagMatrix p) (Q k)) →
      MemSobolev B α₀ Pk →
      mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) = diagMatrix p + R k →
      ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
        Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
        Q1inv = mulMatrix V1inv (Qinv k) ∧
        V1inv = neumannInv d W1 ∧
        mulMatrix Q1inv Q1 = idMatrix d ∧
        mulMatrix Q1 Q1inv = idMatrix d ∧
        MemDiagInf B Dk ∧ sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
        MemSobolevInf B W1 ∧ mainDiag W1 = 0 ∧
        MemSobolev B α₀ (commMatrix (diagMatrix p) Q1) ∧
        mulMatrix Q1inv (mulMatrix ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p) Q1) =
          diagMatrix p + R1 ∧
        mulMatrix (mulMatrix Q1inv ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p)) Q1 =
          diagMatrix p + R1 ∧
        (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
          (∀ i, (p i).im = 0) → IsRealMatrix T →
          IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
            IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s W1 ∧
          sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s V1inv ∧
          sobolevNorm B s (V1inv - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s R1 ∧
          sobolevNorm B s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α))
    (n : ℕ) (st : IterStepData d B α₀ α₁ α τ δ θ₀ Θ p T n) :
    (∀ l ≤ n + 1,
      (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).W l = st.W l ∧
      (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).R l = st.R l ∧
      (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).Q l = st.Q l ∧
      (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).Qinv l = st.Qinv l ∧
      (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).Vinv l = st.Vinv l) ∧
    (∀ l ≤ n, (iterExtend hα₀_pos hp hT hT_le1 hstep_fn n st).Dstep l = st.Dstep l) := by
  refine ⟨fun l hl ↦
    ⟨by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h],
     by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]⟩,
    fun l hl ↦ by dsimp only [iterExtend]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]⟩

attribute [local irreducible] iterExtend

section FullIteration

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Full inverse-spectral Nash-Moser iteration: constructs sequences `W, R, Q, Qinv, Vinv, Dstep`
for all `l ≥ 1` satisfying `Q_l^{-1} H_l Q_l = diag(p) + R_l`, with `Q_l = Q_{l-1} (I + W_l)`,
`Q_l^{-1} Q_l = I`, `Q_l Q_l^{-1} = I`, `D_{l-1} ∈ ℳ_0^∞`, `IsRealMatrix` preservation, and all
Sobolev norm bounds (both `W_l, V_l^{-1}, R_l, D_{l-1}` and
`Q_l, Q_l^{-1}, Q_l - Q_{l-1}, Q_l^{-1} - Q_{l-1}^{-1}`). -/
theorem nashMoser_iteration_inverse {α₀ α₁ α τ γ δ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hα : α₀ + τ + 7 * δ < α) (hα₁ : 2 * α + δ ≤ α₁) :
    let Θ := nashMoserTheta d α₀ δ
    ∃ C > 0, ∀ {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {p : (Fin d → ℤ) → ℂ} {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        IsDistalSeq B τ γ p →
        MemSobolev B (α + 4 * δ) T → sobolevNorm B (α + 4 * δ) T ≤ θ₀ ^ (α₀ - α) →
        ∃ W R Q Qinv Vinv Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
          Q 0 = idMatrix d ∧ Qinv 0 = idMatrix d ∧
          Dstep 0 = -mainDiag (smoothPiece T θ₀ Θ 0) ∧
          (mainDiag T = 0 → Dstep 0 = 0) ∧
          (∀ l, 1 ≤ l →
            Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
            Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
            Vinv l = neumannInv d (W l) ∧
            mulMatrix (Qinv l) (Q l) = idMatrix d ∧
            mulMatrix (Q l) (Qinv l) = idMatrix d ∧
            MemDiagInf B (Dstep (l - 1)) ∧
            sobolevNorm B 0 (Dstep (l - 1)) ≤ 3 * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α) ∧
            MemSobolevInf B (W l) ∧ mainDiag (W l) = 0 ∧
            MemSobolev B α₀ (commMatrix (diagMatrix p) (Q l)) ∧
            mulMatrix (Qinv l)
              (mulMatrix ((∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + Dstep i)) +
                diagMatrix p) (Q l)) = diagMatrix p + R l ∧
            mulMatrix (mulMatrix (Qinv l)
              ((∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + Dstep i)) +
                diagMatrix p)) (Q l) = diagMatrix p + R l ∧
            ((∀ i, (p i).im = 0) → IsRealMatrix T →
              IsRealMatrix (Dstep (l - 1)) ∧ IsRealMatrix (W l) ∧ IsRealMatrix (Vinv l) ∧
              IsRealMatrix (Q l) ∧ IsRealMatrix (Qinv l) ∧ IsRealMatrix (R l)) ∧
            ∀ s ∈ Set.Icc α₀ α₁,
              MemSobolev B s (W l) ∧
              sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev B s (Vinv l) ∧
              sobolevNorm B s (Vinv l - idMatrix d) ≤
                2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
              MemSobolev B s (R l) ∧
              sobolevNorm B s (R l) ≤ scaleTheta θ₀ Θ l ^ (s - α) ∧
              MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
              sobolevNorm B s (Qinv l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm B s (Q l) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
              sobolevNorm B s (Qinv l - Qinv (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
              sobolevNorm B s (Q l - Q (l - 1)) ≤
                scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) := by
  intro Θ
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hα_pos : 0 < α := by linarith
  have hα₀_α₁ : α₀ ≤ α₁ := by linarith
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₀_α₁
  have hΘ1 : 1 < Θ := one_lt_nashMoserTheta α₀ hδ
  have hΘ0 : 0 ≤ Θ := (zero_lt_one.trans hΘ1).le
  have hΘ_c0 : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2) := eight_mul_tameC0_sq_le_rpow hα₀ hδ le_rfl
  have hΘ_α₀ : 10 ≤ Θ ^ α₀ := ten_le_theta_rpow_alpha0 hα₀_pos le_rfl
  have hΘ_δ : 10 ≤ Θ ^ δ := ten_le_theta_rpow_delta hδ le_rfl
  have hκ₀ : α₀ - α + τ + 3 * δ < 0 := by linarith
  have hα5 : α₀ + τ + 5 * δ < α := by linarith
  obtain ⟨C₀, _, hinit⟩ :=
    nashMoser_init_inverse (B := B) hα₀ hτ hδ hκ₀ hα₀_α₁ hΘ1.le
  obtain ⟨C_step, _, hstep_thm⟩ :=
    nashMoser_step_inverse (B := B) hα₀ hτ hδ hα hα₁ hΘ0 hΘ_c0 hΘ_α₀ hΘ_δ
  obtain ⟨C_ql, _, hQl_thm⟩ :=
    nashMoser_Ql_bounds (d := d) hα₀ hδ hα5 hα₀_α₁ hΘ_c0 hΘ0
  refine ⟨max 1 (max C₀ (max C_step C_ql)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro θ₀ hθ₀_ge p T hp hT hT_le
  have hθ₀_ge1 : 1 ≤ θ₀ := (le_max_left _ _).trans hθ₀_ge
  have hθ₀_C₀ : C₀ ≤ θ₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge
  have hθ₀_Cs : C_step ≤ θ₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hθ₀_Cql : C_ql ≤ θ₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ₀_ge
  have hT_le1 : sobolevNorm B (α + 4 * δ) T ≤ 1 :=
    hT_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hθ₀_ge1 (by linarith))
  have hT3 : MemSobolev B (α + 3 * δ) T := hT.mono (by linarith) (by linarith)
  have hT3_le : sobolevNorm B (α + 3 * δ) T ≤ θ₀ ^ (α₀ - α) :=
    (sobolevNorm_mono (by linarith : α + 3 * δ ≤ α + 4 * δ) hT).trans hT_le
  have hInit := hinit hθ₀_C₀ hp hT3 hT3_le
  obtain ⟨hD₀_inf, hD₀_0, hW₁_inf, hW₁_diag, hW₁_comm, hV₁_r, hV₁_l, hconj1, hreal1, hbd1⟩ := hInit
  let T₀ := smoothPiece T θ₀ Θ 0
  let D₀ := -mainDiag T₀
  let W₁ := solveCommDiag d p (T₀ + D₀)
  let V₁inv := neumannInv d W₁
  let R₁ := mulMatrix (mulMatrix V₁inv (T₀ + D₀)) W₁
  let Q₁ := idMatrix d + W₁
  let base : IterStepData d B α₀ α₁ α τ δ θ₀ Θ p T 0 := by
    refine
      { W := fun _ ↦ W₁
        R := fun _ ↦ R₁
        Q := fun l ↦ if l = 0 then idMatrix d else Q₁
        Qinv := fun l ↦ if l = 0 then idMatrix d else V₁inv
        Vinv := fun _ ↦ V₁inv
        Dstep := fun _ ↦ D₀
        hQ0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        hQi0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        hD0 := rfl
        hstep := fun l hl1 hl_le ↦ ?_ }
    have hl_eq : l = 1 := by omega
    subst hl_eq
    have hT₀D₀_α : MemSobolev B α₀ (T₀ + D₀) :=
      (memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hα₀_pos.le 0).add (hD₀_inf.1 α₀ hα₀_pos.le)
    have hQ₁_α : MemSobolev B α₀ Q₁ :=
      (memSobolev_idMatrix hα₀_pos.le).add (hbd1 α₀ hα₀_mem).1
    have hV₁_α : MemSobolev B α₀ V₁inv := (hbd1 α₀ hα₀_mem).2.2.1
    have hDQ₁_α : MemSobolev B α₀ (commMatrix (diagMatrix p) Q₁) := by
      have heq : commMatrix (diagMatrix p) Q₁ = commMatrix (diagMatrix p) W₁ := by
        ext i j; simp only [Q₁, commMatrix_diagMatrix_left, Pi.add_apply, idMatrix_apply]
        by_cases hij : i = j <;> simp [hij]
      rw [heq, eq_neg_of_add_eq_zero_left hW₁_comm]; exact hT₀D₀_α.neg
    have hsum1 : ∑ i ∈ Finset.range 1, (smoothPiece T θ₀ Θ i + D₀) = T₀ + D₀ := by
      simp [T₀]
    have hconj_l :
        mulMatrix V₁inv (mulMatrix ((T₀ + D₀) + diagMatrix p) Q₁) = diagMatrix p + R₁ := by
      have hboth := mulMatrix_conj_diag_eq hα₀ hT₀D₀_α hQ₁_α hV₁_α hDQ₁_α hV₁_l
      rw [hboth.1, ← hboth.2]
      simpa only [show (T₀ + D₀) + diagMatrix p = T₀ + D₀ + diagMatrix p by abel] using hconj1
    have hQ₁_real : (∀ i, (p i).im = 0) → IsRealMatrix T →
        IsRealMatrix D₀ ∧ IsRealMatrix W₁ ∧ IsRealMatrix V₁inv ∧
        IsRealMatrix Q₁ ∧ IsRealMatrix V₁inv ∧ IsRealMatrix R₁ := by
      intro hpr hTr
      obtain ⟨hD₀r, hW₁r, hV₁r, hR₁r⟩ := hreal1 hpr hTr
      exact ⟨hD₀r, hW₁r, hV₁r, isRealMatrix_idMatrix.add hW₁r, hV₁r, hR₁r⟩
    have h1ne0 : ¬((1 : ℕ) = 0) := Nat.one_ne_zero
    simp only [h1ne0, ↓reduceIte, Nat.sub_self]
    refine ⟨by simp [Q₁, mulMatrix_idMatrix_left], by simp [mulMatrix_idMatrix_right], rfl,
      hV₁_l, hV₁_r, hD₀_inf, ?_, hW₁_inf, hW₁_diag, hDQ₁_α,
      ?_, ?_, hQ₁_real, fun s hs ↦ ?_⟩
    · rw [scaleTheta_zero]
      exact hD₀_0.trans (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hθ₀_ge1) _)
        (by norm_num))
    · rw [hsum1]; exact hconj_l
    · rw [hsum1, show (T₀ + D₀) + diagMatrix p = T₀ + D₀ + diagMatrix p by abel]; exact hconj1
    · obtain ⟨hW1m, hW1b, hV1m, _, hV1ib, hR1m, hR1b⟩ := hbd1 s hs
      have hW_up : θ₀ ^ (s - α + τ + δ) ≤ scaleTheta θ₀ Θ 0 ^ (s - α + τ + 4 * δ) := by
        rw [scaleTheta_zero]
        exact Real.rpow_le_rpow_of_exponent_le hθ₀_ge1 (by linarith)
      exact ⟨hW1m, hW1b.trans hW_up, hV1m,
        hV1ib.trans (mul_le_mul_of_nonneg_left hW_up
          (mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le)),
        hR1m, hR1b⟩
  have hstep_fn : ∀ {k : ℕ} {W R Q Qinv Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
      {Pk : (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
      1 ≤ k → IsDistalSeq B τ γ p → MemSobolev B (α + 4 * δ) T →
      sobolevNorm B (α + 4 * δ) T ≤ 1 →
      Q 0 = idMatrix d → Qinv 0 = idMatrix d →
      (∀ l, 1 ≤ l → l ≤ k →
        Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
        Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (W l) ∧
          sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s (Vinv l) ∧
          sobolevNorm B s (Vinv l - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
      (∀ s ∈ Set.Icc α₀ α₁,
        MemSobolev B s (R k) ∧ sobolevNorm B s (R k) ≤ scaleTheta θ₀ Θ k ^ (s - α)) →
      mulMatrix (Qinv k) (Q k) = idMatrix d →
      mulMatrix (Q k) (Qinv k) = idMatrix d →
      MemSobolev B α₀ (commMatrix (diagMatrix p) (Q k)) →
      MemSobolev B α₀ Pk →
      mulMatrix (Qinv k) (mulMatrix (Pk + diagMatrix p) (Q k)) = diagMatrix p + R k →
      ∃ Dk W1 V1inv Q1 Q1inv R1 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
        Q1 = mulMatrix (Q k) (idMatrix d + W1) ∧
        Q1inv = mulMatrix V1inv (Qinv k) ∧
        V1inv = neumannInv d W1 ∧
        mulMatrix Q1inv Q1 = idMatrix d ∧
        mulMatrix Q1 Q1inv = idMatrix d ∧
        MemDiagInf B Dk ∧ sobolevNorm B 0 Dk ≤ 3 * scaleTheta θ₀ Θ k ^ (α₀ - α) ∧
        MemSobolevInf B W1 ∧ mainDiag W1 = 0 ∧
        MemSobolev B α₀ (commMatrix (diagMatrix p) Q1) ∧
        mulMatrix Q1inv (mulMatrix ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p) Q1) =
          diagMatrix p + R1 ∧
        mulMatrix (mulMatrix Q1inv ((Pk + (smoothPiece T θ₀ Θ k + Dk)) + diagMatrix p)) Q1 =
          diagMatrix p + R1 ∧
        (IsRealMatrix (Q k) → IsRealMatrix (Qinv k) → IsRealMatrix (R k) →
          (∀ i, (p i).im = 0) → IsRealMatrix T →
          IsRealMatrix Dk ∧ IsRealMatrix W1 ∧ IsRealMatrix V1inv ∧
            IsRealMatrix Q1 ∧ IsRealMatrix Q1inv ∧ IsRealMatrix R1) ∧
        ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s W1 ∧
          sobolevNorm B s W1 ≤ scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s V1inv ∧
          sobolevNorm B s (V1inv - idMatrix d) ≤
            2 * tameK1 d α₀ s * scaleTheta θ₀ Θ k ^ (s - α + τ + 4 * δ) ∧
          MemSobolev B s R1 ∧
          sobolevNorm B s R1 ≤ scaleTheta θ₀ Θ (k + 1) ^ (s - α) := by
    intro k W R Q Qinv Vinv Pk hk1 hp' hT' hT1' hQ0' hQi0' hst hRk' hQiQ' hQQi' hDQ' hPk' hconj'
    obtain ⟨Dk, W1, V1inv, Q1, Q1inv, R1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hbds⟩ := hstep_thm hθ₀_Cs hk1 hp' hT' hT1' hQ0' hQi0' hst hRk' hQiQ' hQQi' hDQ' hPk' hconj'
    exact ⟨Dk, W1, V1inv, Q1, Q1inv, R1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      fun s hs ↦ let b := hbds s hs; ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1⟩⟩
  obtain ⟨seq, hseq0, hseq_succ⟩ :
      ∃ seq : ∀ n : ℕ, IterStepData d B α₀ α₁ α τ δ θ₀ Θ p T n,
        seq 0 = base ∧
        ∀ n, seq (n + 1) = iterExtend hα₀_pos hp hT hT_le1 hstep_fn n (seq n) :=
    ⟨Nat.rec base (iterExtend hα₀_pos hp hT hT_le1 hstep_fn), rfl, fun _ ↦ rfl⟩
  have hagree : ∀ m n, m ≤ n →
      (∀ l ≤ m + 1, (seq n).W l = (seq m).W l ∧ (seq n).R l = (seq m).R l ∧
        (seq n).Q l = (seq m).Q l ∧ (seq n).Qinv l = (seq m).Qinv l ∧
        (seq n).Vinv l = (seq m).Vinv l) ∧
      (∀ l ≤ m, (seq n).Dstep l = (seq m).Dstep l) := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨fun l _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun l _ ↦ rfl⟩
    | @step k hmk ih =>
      have hk := iterExtend_agree hα₀_pos hp hT hT_le1 hstep_fn k (seq k)
      rw [← hseq_succ k] at hk
      have hmk' : m ≤ k := hmk
      exact ⟨fun l hl ↦ by
          have ha := hk.1 l (by omega)
          have hb := ih.1 l hl
          exact ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.1.trans hb.2.2.1,
            ha.2.2.2.1.trans hb.2.2.2.1, ha.2.2.2.2.trans hb.2.2.2.2⟩,
        fun l hl ↦ (hk.2 l (by omega)).trans (ih.2 l hl)⟩
  let W : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).W l
  let R : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).R l
  let Q : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Q l
  let Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Qinv l
  let Vinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Vinv l
  let Dstep : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun l ↦ (seq l).Dstep l
  have hQ0_seq : Q 0 = idMatrix d := by dsimp only [Q]; rw [hseq0]; exact base.hQ0
  have hQi0_seq : Qinv 0 = idMatrix d := by dsimp only [Qinv]; rw [hseq0]; exact base.hQi0
  refine ⟨W, R, Q, Qinv, Vinv, Dstep, hQ0_seq, hQi0_seq,
    by dsimp only [Dstep]; rw [hseq0], ?_, ?_⟩
  · intro hT0; dsimp only [Dstep]; rw [hseq0]
    exact nashMoser_init_inverse_of_diag_zero hT0
  · intro l hl1
    have hstep_l := (seq l).hstep l hl1 (by omega)
    have hQ_prev : (seq l).Q (l - 1) = Q (l - 1) :=
      ((hagree (l - 1) l (Nat.sub_le l 1)).1 (l - 1) (by omega)).2.2.1
    have hQi_prev : (seq l).Qinv (l - 1) = Qinv (l - 1) :=
      ((hagree (l - 1) l (Nat.sub_le l 1)).1 (l - 1) (by omega)).2.2.2.1
    have hD_prev : (seq l).Dstep (l - 1) = Dstep (l - 1) :=
      (hagree (l - 1) l (Nat.sub_le l 1)).2 (l - 1) le_rfl
    have hsum_eq : ∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + (seq l).Dstep i) =
        ∑ i ∈ Finset.range l, (smoothPiece T θ₀ Θ i + Dstep i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil : i ≤ l := (Finset.mem_range.mp hi).le
      rw [(hagree i l hil).2 i le_rfl]
    have hQl_bds := hQl_thm hθ₀_Cql (k := l) (W := W) (Vinv := Vinv) (Q := Q) (Qinv := Qinv)
      hQ0_seq hQi0_seq (fun m hm1 hml ↦ by
      have hm_step := (seq l).hstep m hm1 (by omega)
      have hQm : (seq l).Q m = Q m := ((hagree m l hml).1 m (by omega)).2.2.1
      have hQim : (seq l).Qinv m = Qinv m := ((hagree m l hml).1 m (by omega)).2.2.2.1
      have hWm : (seq l).W m = W m := ((hagree m l hml).1 m (by omega)).1
      have hVim : (seq l).Vinv m = Vinv m := ((hagree m l hml).1 m (by omega)).2.2.2.2
      have hm_sub : m - 1 ≤ l := (Nat.sub_le m 1).trans hml
      have hm_le : m - 1 ≤ (m - 1) + 1 := Nat.le_succ _
      have hQmp : (seq l).Q (m - 1) = Q (m - 1) :=
        ((hagree (m - 1) l hm_sub).1 (m - 1) hm_le).2.2.1
      have hQimp : (seq l).Qinv (m - 1) = Qinv (m - 1) :=
        ((hagree (m - 1) l hm_sub).1 (m - 1) hm_le).2.2.2.1
      refine ⟨by rw [← hQm, ← hQmp, ← hWm]; exact hm_step.1,
        by rw [← hQim, ← hQimp, ← hVim]; exact hm_step.2.1, fun s hs ↦ ?_⟩
      have hbs := hm_step.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs
      exact ⟨by rw [← hWm]; exact hbs.1, by rw [← hWm]; exact hbs.2.1,
        by rw [← hVim]; exact hbs.2.2.1, by rw [← hVim]; exact hbs.2.2.2.1⟩) l hl1 le_rfl
    rw [hQ_prev, hQi_prev, hD_prev, hsum_eq] at hstep_l
    refine ⟨hstep_l.1, hstep_l.2.1, hstep_l.2.2.1, hstep_l.2.2.2.1, hstep_l.2.2.2.2.1,
      hstep_l.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.1,
      hstep_l.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.2.1,
      hstep_l.2.2.2.2.2.2.2.2.2.2.2.1, hstep_l.2.2.2.2.2.2.2.2.2.2.2.2.1, fun s hs ↦ ?_⟩
    have hbs := hstep_l.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs
    have hq := hQl_bds s hs
    exact ⟨hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1, hbs.2.2.2.2.1, hbs.2.2.2.2.2,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩

end FullIteration

/-! ### 2. Source-erratum counterexamples (Proposition 4.13, `\label{prop0}`) -/

section ErrataWitnesses

/-- Non-solvability of the unshifted initial homological equation when `mainDiag T ≠ 0`:
for `T = idMatrix 1` in dimension `d = 1` and `θ₀ ≥ 0`, no matrix `W` solves
`[diag(p), W] + S_{θ₀} T = 0`, because `mainDiag ([diag(p), W]) = 0` while
`mainDiag (S_{θ₀} T) ≠ 0`. Setting `D₀ = -mainDiag (S_{θ₀} T)` restores solvability. -/
theorem not_init_comm_solvable_of_nonzero_diag_fin1 (p : (Fin 1 → ℤ) → ℂ)
    {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    ¬ ∃ W : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      commMatrix (diagMatrix p) W + smoothOp θ₀ (idMatrix 1) = 0 := by
  rintro ⟨W, hW⟩
  have h0 := congrArg (fun M ↦ M 0 0) hW
  simp only [Pi.add_apply, Pi.zero_apply, commMatrix_diagMatrix_left, sub_self, zero_mul, zero_add,
    smoothOp_apply, sub_self, norm_zero, hθ₀, ↓reduceIte, idMatrix_apply] at h0
  exact one_ne_zero h0

/-- Counterexample to the unshifted initial Nash-Moser conjugation step when `mainDiag T ≠ 0`:
on `B = BoundedContinuousFunction (Fin 1 → ℤ) ℂ` with distal linear potential `p(i) = i 0` and
canonical scale ratio `Θ = nashMoserTheta 1 α₀ δ`, taking `T = θ₀^{α₀ - α} • idMatrix 1` satisfies
`‖T‖_{α + 3δ} = θ₀^{α₀ - α} ≤ 1`, yet for any `W₁, R₁ ∈ ℳ^{α₀}` with `‖W₁‖_{α₀} ≤ 1 / 2` and
`‖R₁‖_{α₀} ≤ θ₁^{α₀ - α}`, the unshifted conjugation `V₁ (diag(p) + R₁) = (S_{θ₀} T + diag(p)) V₁`
(`V₁ = I + W₁`) is impossible. -/
theorem not_prop0_of_nonzero_diag_fin1 {α₀ α τ δ θ₀ : ℝ} (hα₀ : (1 : ℝ) / 2 < α₀)
    (hτ : 0 < τ) (hδ : 0 < δ) (hκ₀ : α₀ - α + τ + 3 * δ < 0) (hθ₀ : 1 ≤ θ₀) :
    let B := BoundedContinuousFunction (Fin 1 → ℤ) ℂ
    let Θ := nashMoserTheta 1 α₀ δ
    let p : (Fin 1 → ℤ) → ℂ := fun i ↦ (i 0 : ℂ)
    let T : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := ((θ₀ ^ (α₀ - α) : ℝ) : ℂ) • idMatrix 1
    IsDistalSeq B 1 1 p ∧
      MemSobolev B (α + 3 * δ) T ∧
      sobolevNorm B (α + 3 * δ) T = θ₀ ^ (α₀ - α) ∧
      θ₀ ^ (α₀ - α) ≤ 1 ∧
      ¬ ∃ W₁ R₁ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
        MemSobolev B α₀ W₁ ∧ MemSobolev B α₀ R₁ ∧
        sobolevNorm B α₀ W₁ ≤ 1 / 2 ∧
        sobolevNorm B α₀ R₁ ≤ scaleTheta θ₀ Θ 1 ^ (α₀ - α) ∧
        mulMatrix (idMatrix 1 + W₁) (diagMatrix p + R₁) =
          mulMatrix (smoothOp θ₀ T + diagMatrix p) (idMatrix 1 + W₁) := by
  intro B Θ p T
  have hα₀' : ((1 : ℕ) : ℝ) / 2 < α₀ := by simpa using hα₀
  have hα₀_pos : 0 < α₀ := by linarith
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
  have hα_neg : α₀ - α < 0 := by linarith
  have hα3 : 0 ≤ α + 3 * δ := by linarith
  have hT_mem : MemSobolev B (α + 3 * δ) T :=
    (memSobolev_idMatrix hα3).smul ((θ₀ ^ (α₀ - α) : ℝ) : ℂ)
  have hT_norm : sobolevNorm B (α + 3 * δ) T = θ₀ ^ (α₀ - α) := by
    simp only [T, sobolevNorm_smul, sobolevNorm_idMatrix, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hθ₀_pos.le _)]
  have hT_le1 : θ₀ ^ (α₀ - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hθ₀ hα_neg.le
  refine ⟨isDistalSeq_linear_fin1, hT_mem, hT_norm, hT_le1, ?_⟩
  rintro ⟨W₁, R₁, hW₁, hR₁, hW₁_bd, hR₁_bd, hconj⟩
  have hV₁_mem : MemSobolev B α₀ (idMatrix 1 + W₁) := (memSobolev_idMatrix hα₀_pos.le).add hW₁
  have hS_T : smoothOp θ₀ T = T := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [smoothOp_apply, hθ₀_pos.le]
    · simp [T, smoothOp_apply, idMatrix_apply, hij]
  have h00 := congrFun (congrFun hconj 0) 0
  rw [hS_T] at h00
  have hT_mul : mulMatrix (T + diagMatrix p) (idMatrix 1 + W₁) 0 0 =
      ((θ₀ ^ (α₀ - α) : ℝ) : ℂ) * (idMatrix 1 + W₁) 0 0 + p 0 * (idMatrix 1 + W₁) 0 0 := by
    have hdiag_eq : T + diagMatrix p = diagMatrix (fun i ↦ ((θ₀ ^ (α₀ - α) : ℝ) : ℂ) + p i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [T]
      · simp [T, hij]
    rw [hdiag_eq, mulMatrix_diagMatrix_left]; ring
  have hR_mul : mulMatrix (idMatrix 1 + W₁) (diagMatrix p + R₁) 0 0 =
      (idMatrix 1 + W₁) 0 0 * p 0 + mulMatrix (idMatrix 1 + W₁) R₁ 0 0 := by
    have hsum_R : Summable fun m : Fin 1 → ℤ ↦ (idMatrix 1 + W₁) 0 m * R₁ m 0 :=
      summable_mulMatrix_entry hα₀' hV₁_mem hR₁ 0 0
    have hsum_D : Summable fun m : Fin 1 → ℤ ↦ (idMatrix 1 + W₁) 0 m * diagMatrix p m 0 := by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hne : m ≠ 0 := Finset.notMem_singleton.mp hm
      simp [diagMatrix_apply, hne]
    rw [mulMatrix_apply]
    have hfun : (fun m : Fin 1 → ℤ ↦ (idMatrix 1 + W₁) 0 m * (diagMatrix p + R₁) m 0) =
        fun m ↦ (idMatrix 1 + W₁) 0 m * diagMatrix p m 0 + (idMatrix 1 + W₁) 0 m * R₁ m 0 :=
      funext fun m ↦ mul_add _ _ _
    rw [hfun, hsum_D.tsum_add hsum_R, tsum_eq_single (0 : Fin 1 → ℤ)]
    · simp [mulMatrix_apply]
    · intro m hm; simp [diagMatrix_apply, hm]
  rw [hR_mul, hT_mul] at h00
  have heq : ((θ₀ ^ (α₀ - α) : ℝ) : ℂ) * (idMatrix 1 + W₁) 0 0 =
      mulMatrix (idMatrix 1 + W₁) R₁ 0 0 := by linear_combination -h00
  have hW₁_00 : ‖W₁ 0 0‖ ≤ 1 / 2 := by
    have h := norm_entry_le_sobolevNorm hW₁ 0 0
    simp only [sub_self, japaneseBracket_zero, Real.one_rpow, mul_one] at h
    exact h.trans hW₁_bd
  have hV₁_00 : 1 / 2 ≤ ‖(idMatrix 1 + W₁) 0 0‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-W₁ 0 0)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at h
    change 1 / 2 ≤ ‖(1 : ℂ) + W₁ 0 0‖
    linarith
  have hLHS : (1 / 2 : ℝ) * θ₀ ^ (α₀ - α) ≤ ‖mulMatrix (idMatrix 1 + W₁) R₁ 0 0‖ := by
    rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hθ₀_pos.le _), mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hV₁_00 (Real.rpow_nonneg hθ₀_pos.le _)
  have hVR_mem : MemSobolev B α₀ (mulMatrix (idMatrix 1 + W₁) R₁) :=
    memSobolev_mulMatrix hα₀' le_rfl hV₁_mem hR₁
  have hV₁_norm : sobolevNorm B α₀ (idMatrix 1 + W₁) ≤ 3 / 2 := by
    have htri := sobolevNorm_add_le (memSobolev_idMatrix (B := B) hα₀_pos.le) hW₁
    rw [sobolevNorm_idMatrix] at htri; linarith
  have hC0_pos : 0 < tameC0 1 α₀ := tameC0_pos hα₀'
  have hRHS1 : ‖mulMatrix (idMatrix 1 + W₁) R₁ 0 0‖ ≤
      tameC0 1 α₀ * (3 / 2) * scaleTheta θ₀ Θ 1 ^ (α₀ - α) := by
    have h1 := norm_entry_le_sobolevNorm hVR_mem 0 0
    simp only [sub_self, japaneseBracket_zero, Real.one_rpow, mul_one] at h1
    have h2 := sobolevNorm_mulMatrix_base_le hα₀' hV₁_mem hR₁
    calc ‖mulMatrix (idMatrix 1 + W₁) R₁ 0 0‖
        ≤ sobolevNorm B α₀ (mulMatrix (idMatrix 1 + W₁) R₁) := h1
      _ ≤ tameC0 1 α₀ * sobolevNorm B α₀ (idMatrix 1 + W₁) * sobolevNorm B α₀ R₁ := h2
      _ ≤ tameC0 1 α₀ * (3 / 2) * scaleTheta θ₀ Θ 1 ^ (α₀ - α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV₁_norm hC0_pos.le) hR₁_bd
            (sobolevNorm_nonneg _ _) (by positivity)
  have hΘ1 : 1 < Θ := one_lt_nashMoserTheta α₀ hδ
  have hΘ_pos : 0 < Θ := zero_lt_one.trans hΘ1
  have hΘ_c0 : 8 * tameC0 1 α₀ ^ 2 ≤ Θ ^ (δ / 2) := eight_mul_tameC0_sq_le_rpow hα₀' hδ le_rfl
  have hΘ_pow : Θ ^ (α₀ - α) ≤ (8 * tameC0 1 α₀ ^ 2)⁻¹ := by
    have hle1 : Θ ^ (α₀ - α) ≤ Θ ^ (-(δ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hΘ1.le (by linarith)
    rw [Real.rpow_neg hΘ_pos.le] at hle1
    exact hle1.trans (inv_anti₀ (by positivity) hΘ_c0)
  have hscale : scaleTheta θ₀ Θ 1 ^ (α₀ - α) = θ₀ ^ (α₀ - α) * Θ ^ (α₀ - α) := by
    rw [scaleTheta_def, pow_one, Real.mul_rpow hθ₀_pos.le hΘ_pos.le]
  have hC0_gt1 : 1 < tameC0 1 α₀ := one_lt_tameC0 hα₀'
  have hcoef : tameC0 1 α₀ * (3 / 2) * (8 * tameC0 1 α₀ ^ 2)⁻¹ < 1 / 2 := by
    have hpos : 0 < 8 * tameC0 1 α₀ ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    nlinarith
  have hRHS2 : tameC0 1 α₀ * (3 / 2) * scaleTheta θ₀ Θ 1 ^ (α₀ - α) <
      (1 / 2 : ℝ) * θ₀ ^ (α₀ - α) := by
    rw [hscale]
    calc tameC0 1 α₀ * (3 / 2) * (θ₀ ^ (α₀ - α) * Θ ^ (α₀ - α))
        = (tameC0 1 α₀ * (3 / 2) * Θ ^ (α₀ - α)) * θ₀ ^ (α₀ - α) := by ring
      _ ≤ (tameC0 1 α₀ * (3 / 2) * (8 * tameC0 1 α₀ ^ 2)⁻¹) * θ₀ ^ (α₀ - α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ_pow (by positivity))
            (Real.rpow_nonneg hθ₀_pos.le _)
      _ < (1 / 2 : ℝ) * θ₀ ^ (α₀ - α) :=
          mul_lt_mul_of_pos_right hcoef (Real.rpow_pos_of_pos hθ₀_pos _)
  linarith

end ErrataWitnesses

end Papers.arxiv_2201_07405
end
