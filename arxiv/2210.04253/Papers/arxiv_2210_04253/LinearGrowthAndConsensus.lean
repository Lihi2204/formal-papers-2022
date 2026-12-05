module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04253.AlgorithmAndPrelims
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# One-Block Linear Growth and Consensus Error Contraction

Formalizes the one-block linear growth estimate (`Allerton-paper.tex`, Section 4, lines 338–367)
via the row-wise Euclidean supremum norm `rowSupNorm`, the tail squared step-size sum
`b(n) = tailStepSqSum a n`, and multi-step consensus error contraction across blocks.

## Main declarations

* `rowSupNorm`, `rowSupNorm_stochastic_mul_le`, `frobenius_le_sqrt_card_mul_rowSupNorm`
* `rowSupNorm_iterate_le_on_block`, `frobenius_interpolatedPath_le_on_block`
* `tailStepSqSum`, `step_le_sqrt_tailStepSqSum`, `sum_step_mul_pow_le`
* `one_sub_stationaryProj_mul_pow`, `consensus_error_next_block_le`
* `matHNorm_distributedDrift_sub_le`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Sections 3–4:
  - Section 4, fifth numbered result (lines 338–367): `frobenius_interpolatedPath_le_on_block`.
  - Section 3 Cauchy–Schwarz step-decay bound (lines 232–236): `sum_step_mul_pow_le`.
  - Section 3 consensus contraction: `consensus_error_next_block_le`.

## Formalization Notes

* Row-stochastic matrices need not satisfy `‖P‖_2 ≤ 1` in spectral or Frobenius norm (see
  `README.md#formalization-notes`, Discrepancy 4a); `rowSupNorm_iterate_le_on_block` and
  `frobenius_interpolatedPath_le_on_block` carry out the discrete iteration in `rowSupNorm`
  (under which every row-stochastic matrix is non-expansive) and convert to Frobenius norm at the
  end.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

section RowSupAndLinearGrowth

open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]

/-- Row-wise Euclidean supremum norm `max_i ‖agentRow G i‖` on `Matrix ι κ ℝ`, which is
non-expansive under left multiplication by any row-stochastic matrix `P`. -/
def rowSupNorm (G : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ‖agentRow G i‖

theorem rowSupNorm_def (G : Matrix ι κ ℝ) :
    rowSupNorm G = Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ‖agentRow G i‖ := rfl

theorem norm_agentRow_le_rowSupNorm (G : Matrix ι κ ℝ) (i : ι) :
    ‖agentRow G i‖ ≤ rowSupNorm G :=
  Finset.le_sup' (fun r : ι ↦ ‖agentRow G r‖) (Finset.mem_univ i)

theorem rowSupNorm_nonneg (G : Matrix ι κ ℝ) : 0 ≤ rowSupNorm G :=
  (norm_nonneg (agentRow G (Classical.arbitrary ι))).trans (norm_agentRow_le_rowSupNorm G _)

theorem rowSupNorm_le_iff {G : Matrix ι κ ℝ} {B : ℝ} :
    rowSupNorm G ≤ B ↔ ∀ i : ι, ‖agentRow G i‖ ≤ B := by
  simp [rowSupNorm]

theorem rowSupNorm_add_le (G₁ G₂ : Matrix ι κ ℝ) :
    rowSupNorm (G₁ + G₂) ≤ rowSupNorm G₁ + rowSupNorm G₂ := by
  rw [rowSupNorm_le_iff]
  intro i
  have hrow : agentRow (G₁ + G₂) i = agentRow G₁ i + agentRow G₂ i := by ext j; simp
  rw [hrow]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_agentRow_le_rowSupNorm G₁ i) (norm_agentRow_le_rowSupNorm G₂ i))

theorem rowSupNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (G : Matrix ι κ ℝ) :
    rowSupNorm (c • G) = c * rowSupNorm G := by
  apply le_antisymm
  · rw [rowSupNorm_le_iff]
    intro i
    have hrow : agentRow (c • G) i = c • agentRow G i := by ext j; simp
    rw [hrow, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_agentRow_le_rowSupNorm G i) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [rowSupNorm]
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : ι ↦ ‖agentRow G i‖)
      have hrow : agentRow (c • G) i₀ = c • agentRow G i₀ := by ext j; simp
      have hle := norm_agentRow_le_rowSupNorm (c • G) i₀
      rw [hrow, norm_smul, Real.norm_of_nonneg hc] at hle
      rwa [rowSupNorm, hi₀]

/-- Row-stochastic matrices are non-expansive in `rowSupNorm`:
`rowSupNorm (P * G) ≤ rowSupNorm G`. -/
theorem rowSupNorm_stochastic_mul_le {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (G : Matrix ι κ ℝ) : rowSupNorm (P * G) ≤ rowSupNorm G := by
  rw [rowSupNorm_le_iff]
  intro i
  have hrow : agentRow (P * G) i = ∑ r : ι, P i r • agentRow G r := by
    ext j; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  calc
    ‖∑ r : ι, P i r • agentRow G r‖
        ≤ ∑ r : ι, ‖P i r • agentRow G r‖ := norm_sum_le _ _
    _ = ∑ r : ι, P i r * ‖agentRow G r‖ := Finset.sum_congr rfl fun r _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hStoch.nonneg i r)]
    _ ≤ ∑ r : ι, P i r * rowSupNorm G := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (norm_agentRow_le_rowSupNorm G r) (hStoch.nonneg i r)
    _ = rowSupNorm G := by rw [← Finset.sum_mul, hStoch.row_sum i, one_mul]

/-- Equivalence between `rowSupNorm` and Frobenius norm `‖G‖`:
`rowSupNorm G ≤ ‖G‖` and `‖G‖ ≤ √(Fintype.card ι) * rowSupNorm G`. -/
theorem rowSupNorm_le_frobenius (G : Matrix ι κ ℝ) : rowSupNorm G ≤ ‖G‖ := by
  rw [rowSupNorm_le_iff]
  intro i
  apply le_of_sq_le_sq _ (norm_nonneg G)
  rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [agentRow_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem frobenius_le_sqrt_card_mul_rowSupNorm (G : Matrix ι κ ℝ) :
    ‖G‖ ≤ √(Fintype.card ι : ℝ) * rowSupNorm G := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (rowSupNorm_nonneg G))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  calc
    ∑ i : ι, ∑ j : κ, ‖G i j‖ ^ (2 : ℝ)
        = ∑ i : ι, ‖agentRow G i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [PiLp.norm_sq_eq_of_L2]; simp
    _ ≤ ∑ _i : ι, rowSupNorm G ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_agentRow_le_rowSupNorm G i) 2
    _ = (Fintype.card ι : ℝ) * rowSupNorm G ^ 2 := by simp [nsmul_eq_mul]

/-- Linear growth of `distributedDrift` in `rowSupNorm` when each `h i` is `L`-Lipschitz:
`rowSupNorm (distributedDrift h X) ≤ rowSupNorm (distributedDrift h 0) + L * rowSupNorm X`. -/
theorem rowSupNorm_distributedDrift_le {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    (X : Matrix ι κ ℝ) :
    rowSupNorm (distributedDrift h X) ≤
      rowSupNorm (distributedDrift h 0) + L * rowSupNorm X := by
  rw [rowSupNorm_le_iff]
  intro i
  have hrowX : agentRow (distributedDrift h X) i = h i (agentRow X i) := by ext j; simp
  have hrow0 : agentRow (distributedDrift h 0) i = h i 0 := by
    have hz : agentRow (0 : Matrix ι κ ℝ) i = 0 := by ext j; simp
    ext j; simp [hz]
  have htri : ‖h i (agentRow X i)‖ ≤ ‖h i 0‖ + ‖h i (agentRow X i) - h i 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (h i 0) (h i (agentRow X i) - h i 0)
  have hlip0 : ‖h i (agentRow X i) - h i 0‖ ≤ L * ‖agentRow X i‖ := by
    simpa only [sub_zero] using hLip i (agentRow X i) 0
  rw [hrowX]
  calc
    ‖h i (agentRow X i)‖ ≤ ‖h i 0‖ + L * ‖agentRow X i‖ := htri.trans (add_le_add_right hlip0 _)
    _ = ‖agentRow (distributedDrift h 0) i‖ + L * ‖agentRow X i‖ := by rw [hrow0]
    _ ≤ rowSupNorm (distributedDrift h 0) + L * rowSupNorm X :=
      add_le_add (norm_agentRow_le_rowSupNorm _ i)
        (mul_le_mul_of_nonneg_left (norm_agentRow_le_rowSupNorm X i) hL)

/-- Discrete one-block growth bound in `rowSupNorm`: if `X` satisfies `IsDistributedSA P a h X M`
with row-stochastic `P`, `L`-Lipschitz `h i`, and linear noise bound
`rowSupNorm (M (n + 1)) ≤ K_M * (1 + rowSupNorm (X n))` on `[n₀, n₁)`, then for all
`n ∈ [n₀, n₁]`, `1 + rowSupNorm (X n) ≤ exp(C_g * (stepClock a n - stepClock a n₀)) *
(1 + rowSupNorm (X n₀))` where `C_g = max (rowSupNorm (distributedDrift h 0)) L + K_M`. -/
theorem rowSupNorm_iterate_le_on_block {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n₀ n₁ : ℕ} {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM : ∀ j ∈ Finset.Ico n₀ n₁, rowSupNorm (M (j + 1)) ≤ K_M * (1 + rowSupNorm (X j))) :
    let C_g := max (rowSupNorm (distributedDrift h 0)) L + K_M
    ∀ n, n₀ ≤ n → n ≤ n₁ →
      1 + rowSupNorm (X n) ≤
        Real.exp (C_g * (stepClock a n - stepClock a n₀)) * (1 + rowSupNorm (X n₀)) := by
  intro C_g n hn₀ hn₁
  have hCg_nn : 0 ≤ C_g := add_nonneg (le_max_of_le_right hL) hKM
  have hind : ∀ m : ℕ, n₀ + m ≤ n₁ →
      1 + rowSupNorm (X (n₀ + m)) ≤
        (∏ j ∈ Finset.Ico n₀ (n₀ + m), (1 + C_g * a j)) * (1 + rowSupNorm (X n₀)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : n₀ + m ≤ n₁ := by omega
      have hj_mem : n₀ + m ∈ Finset.Ico n₀ n₁ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hstep : rowSupNorm (X (n₀ + m + 1)) ≤
          rowSupNorm (X (n₀ + m)) + a (n₀ + m) * C_g * (1 + rowSupNorm (X (n₀ + m))) := by
        rw [hSA (n₀ + m)]
        have hdr := rowSupNorm_distributedDrift_le hL hLip (X (n₀ + m))
        have hns := hM (n₀ + m) hj_mem
        calc
          rowSupNorm (P * X (n₀ + m) + a (n₀ + m) • (distributedDrift h (X (n₀ + m)) +
              M (n₀ + m + 1)))
              ≤ rowSupNorm (P * X (n₀ + m)) +
                  rowSupNorm (a (n₀ + m) • (distributedDrift h (X (n₀ + m)) +
                    M (n₀ + m + 1))) := rowSupNorm_add_le _ _
          _ ≤ rowSupNorm (X (n₀ + m)) + a (n₀ + m) *
                (rowSupNorm (distributedDrift h (X (n₀ + m))) + rowSupNorm (M (n₀ + m + 1))) := by
                rw [rowSupNorm_smul_of_nonneg (ha_nn _)]
                exact add_le_add (rowSupNorm_stochastic_mul_le hStoch _)
                  (mul_le_mul_of_nonneg_left (rowSupNorm_add_le _ _) (ha_nn _))
          _ ≤ rowSupNorm (X (n₀ + m)) + a (n₀ + m) *
                ((rowSupNorm (distributedDrift h 0) + L * rowSupNorm (X (n₀ + m))) +
                  K_M * (1 + rowSupNorm (X (n₀ + m)))) :=
                add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hdr hns) (ha_nn _)) _
          _ ≤ rowSupNorm (X (n₀ + m)) + a (n₀ + m) * C_g * (1 + rowSupNorm (X (n₀ + m))) := by
                have h1 : rowSupNorm (distributedDrift h 0) + L * rowSupNorm (X (n₀ + m)) ≤
                    max (rowSupNorm (distributedDrift h 0)) L * (1 + rowSupNorm (X (n₀ + m))) := by
                  have hm1 : rowSupNorm (distributedDrift h 0) ≤
                      max (rowSupNorm (distributedDrift h 0)) L := le_max_left _ _
                  have hm2 : L ≤ max (rowSupNorm (distributedDrift h 0)) L := le_max_right _ _
                  have hrx : 0 ≤ rowSupNorm (X (n₀ + m)) := rowSupNorm_nonneg _
                  nlinarith
                have h2 : (rowSupNorm (distributedDrift h 0) + L * rowSupNorm (X (n₀ + m))) +
                      K_M * (1 + rowSupNorm (X (n₀ + m))) ≤
                    C_g * (1 + rowSupNorm (X (n₀ + m))) := by
                  dsimp [C_g]; linarith
                have h3 := mul_le_mul_of_nonneg_left h2 (ha_nn (n₀ + m))
                linarith
      have h1step : 1 + rowSupNorm (X (n₀ + (m + 1))) ≤
          (1 + C_g * a (n₀ + m)) * (1 + rowSupNorm (X (n₀ + m))) := by
        rw [← Nat.add_assoc]; linarith
      have hprod_eq : ∏ j ∈ Finset.Ico n₀ (n₀ + (m + 1)), (1 + C_g * a j) =
          (∏ j ∈ Finset.Ico n₀ (n₀ + m), (1 + C_g * a j)) * (1 + C_g * a (n₀ + m)) := by
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)]
      have hfac_nn : 0 ≤ 1 + C_g * a (n₀ + m) :=
        add_nonneg zero_le_one (mul_nonneg hCg_nn (ha_nn _))
      calc
        1 + rowSupNorm (X (n₀ + (m + 1)))
            ≤ (1 + C_g * a (n₀ + m)) * (1 + rowSupNorm (X (n₀ + m))) := h1step
        _ ≤ (1 + C_g * a (n₀ + m)) *
              ((∏ j ∈ Finset.Ico n₀ (n₀ + m), (1 + C_g * a j)) * (1 + rowSupNorm (X n₀))) :=
              mul_le_mul_of_nonneg_left (ih hm_le) hfac_nn
        _ = (∏ j ∈ Finset.Ico n₀ (n₀ + (m + 1)), (1 + C_g * a j)) * (1 + rowSupNorm (X n₀)) := by
              rw [hprod_eq]; ring
  have hprod_exp : ∏ j ∈ Finset.Ico n₀ n, (1 + C_g * a j) ≤
      Real.exp (C_g * (stepClock a n - stepClock a n₀)) := by
    rw [stepClock_sub_of_le hn₀, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ ↦ add_nonneg zero_le_one (mul_nonneg hCg_nn (ha_nn j)))
      fun j _ ↦ by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (C_g * a j)
  have hm := hind (n - n₀) (by omega)
  rw [Nat.add_sub_of_le hn₀] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hprod_exp (by linarith [rowSupNorm_nonneg (X n₀)]))

/-- **One-block linear growth bound**: for `X` satisfying `IsDistributedSA P a h X M` with
row-stochastic `P`, positive steps `a n > 0`, `L`-Lipschitz `h i`, and linear noise bound
`rowSupNorm (M (j + 1)) ≤ K_M * (1 + rowSupNorm (X j))` on `[n₀, n₁)`, if
`stepClock a n₁ - stepClock a n₀ ≤ T_max` and `‖X n₀‖ ≤ R₀`, then the piecewise-linear interpolated
trajectory `interpolatedPath a X t` satisfies a uniform Frobenius norm bound on
`[stepClock a n₀, stepClock a n₁]`. -/
theorem frobenius_interpolatedPath_le_on_block {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n₀ n₁ : ℕ} (hn₀₁ : n₀ ≤ n₁) {K_M T_max R₀ : ℝ} (hKM : 0 ≤ K_M) (_hT : 0 ≤ T_max)
    (hclock : stepClock a n₁ - stepClock a n₀ ≤ T_max)
    (hR₀ : ‖X n₀‖ ≤ R₀)
    (hM : ∀ j ∈ Finset.Ico n₀ n₁, rowSupNorm (M (j + 1)) ≤ K_M * (1 + rowSupNorm (X j))) :
    let C_g := max (rowSupNorm (distributedDrift h 0)) L + K_M
    ∀ t ∈ Icc (stepClock a n₀) (stepClock a n₁),
      ‖interpolatedPath a X t‖ ≤
        √(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R₀)) := by
  intro C_g t ht
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  have hCg_nn : 0 ≤ C_g := add_nonneg (le_max_of_le_right hL) hKM
  have hgrid : ∀ n, n₀ ≤ n → n ≤ n₁ →
      ‖X n‖ ≤ √(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R₀)) := fun n hn0 hn1 ↦ by
    have hrow := rowSupNorm_iterate_le_on_block hStoch ha_nn hL hLip hSA hKM hM n hn0 hn1
    have hsub_le : stepClock a n - stepClock a n₀ ≤ T_max := by
      have hmono := stepClock_mono ha_nn hn1; linarith
    have hexp_le : Real.exp (C_g * (stepClock a n - stepClock a n₀)) ≤ Real.exp (C_g * T_max) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub_le hCg_nn)
    have hinit : 1 + rowSupNorm (X n₀) ≤ 1 + R₀ :=
      add_le_add_right ((rowSupNorm_le_frobenius (X n₀)).trans hR₀) 1
    have hrow_n : rowSupNorm (X n) ≤ Real.exp (C_g * T_max) * (1 + R₀) := by
      have h1 : 1 + rowSupNorm (X n) ≤ Real.exp (C_g * T_max) * (1 + R₀) :=
        hrow.trans (mul_le_mul hexp_le hinit
          (by linarith [rowSupNorm_nonneg (X n₀)]) (Real.exp_nonneg _))
      linarith
    exact (frobenius_le_sqrt_card_mul_rowSupNorm (X n)).trans
      (mul_le_mul_of_nonneg_left hrow_n (Real.sqrt_nonneg _))
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_top
  · rw [interpolatedPath_stepClock ha_pos]
    exact hgrid n₁ hn₀₁ le_rfl
  · have hex : ∃ m : ℕ, n₀ ≤ m ∧ m < n₁ ∧ t ∈ Icc (stepClock a m) (stepClock a (m + 1)) := by
      classical
      have hexP : ∃ m, t < stepClock a (m + 1) :=
        ⟨n₁, hlt_top.trans (stepClock_strictMono ha_pos (Nat.lt_succ_self n₁))⟩
      set m := Nat.find hexP with hm_def
      have hm_spec : t < stepClock a (m + 1) := Nat.find_spec hexP
      have hm_ge_n₀ : n₀ ≤ m := by
        by_contra! hlt_n₀
        have hle := stepClock_mono ha_nn (Nat.succ_le_of_lt hlt_n₀)
        linarith [ht.1]
      have hm_lt_n₁ : m < n₁ := by
        by_contra! hge
        have hm_pos : 0 < m := by
          rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hpos
          · exfalso
            have hn1_zero : n₁ = 0 := by omega
            subst hn1_zero
            have hn0_zero : n₀ = 0 := by omega
            subst hn0_zero
            linarith [ht.1]
          · exact hpos
        have hlt_sub : m - 1 < Nat.find hexP := hm_def ▸ Nat.sub_lt hm_pos zero_lt_one
        have hmin : ¬ t < stepClock a (m - 1 + 1) := Nat.find_min hexP hlt_sub
        rw [Nat.sub_add_cancel hm_pos] at hmin
        have hle := stepClock_mono ha_nn hge
        linarith
      have ht_ge : stepClock a m ≤ t := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
        · rw [← hm0]; exact (stepClock_mono ha_nn (Nat.zero_le n₀)).trans ht.1
        · have hlt_sub : m - 1 < Nat.find hexP := hm_def ▸ Nat.sub_lt hm_pos zero_lt_one
          have hmin : ¬ t < stepClock a (m - 1 + 1) := Nat.find_min hexP hlt_sub
          rw [Nat.sub_add_cancel hm_pos] at hmin
          exact not_lt.mp hmin
      exact ⟨m, hm_ge_n₀, hm_lt_n₁, ht_ge, hm_spec.le⟩
    obtain ⟨m, hm0, hm1, htm⟩ := hex
    rw [interpolatedPath_eq_on_Icc ha_pos X htm]
    set θ := (t - stepClock a m) / a m
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr htm.1) (ha_pos m).le
    have hθ1 : θ ≤ 1 := (div_le_one (ha_pos m)).mpr (by
      have := stepClock_succ a m; linarith [htm.2])
    have hconv : X m + θ • (X (m + 1) - X m) = (1 - θ) • X m + θ • X (m + 1) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hconv]
    calc
      ‖(1 - θ) • X m + θ • X (m + 1)‖
          ≤ ‖(1 - θ) • X m‖ + ‖θ • X (m + 1)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖X m‖ + θ * ‖X (m + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
              Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * (√(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R₀))) +
            θ * (√(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R₀))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hgrid m hm0 hm1.le) (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left (hgrid (m + 1) (by omega) hm1) hθ0)
      _ = √(Fintype.card ι : ℝ) * (Real.exp (C_g * T_max) * (1 + R₀)) := by ring

end RowSupAndLinearGrowth

section TailStepSumAndConsensus

/-- Tail squared step-size sum `b(n) = ∑' i : ℕ, a (n + i) ^ 2`. -/
def tailStepSqSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, a (n + i) ^ 2

theorem tailStepSqSum_def (a : ℕ → ℝ) (n : ℕ) :
    tailStepSqSum a n = ∑' i : ℕ, a (n + i) ^ 2 := rfl

theorem tailStepSqSum_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ tailStepSqSum a n :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- As `n → ∞`, `√(tailStepSqSum a n) → 0` for any sequence `a : ℕ → ℝ`. -/
theorem tendsto_sqrt_tailStepSqSum (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ √(tailStepSqSum a n)) atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ ↦ tailStepSqSum a n) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun k ↦ a k ^ 2).congr fun n ↦
      tsum_congr fun m ↦ by rw [add_comm]
  have hs := (Real.continuous_sqrt.tendsto 0).comp htail
  rwa [Real.sqrt_zero] at hs

theorem sum_range_sq_le_tailStepSqSum {a : ℕ → ℝ} (ha2 : Summable (fun k ↦ a k ^ 2))
    (n m : ℕ) :
    ∑ i ∈ Finset.range m, a (n + i) ^ 2 ≤ tailStepSqSum a n := by
  have hshift : Summable (fun i : ℕ ↦ a (n + i) ^ 2) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr ha2
  exact hshift.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _)

theorem step_le_sqrt_tailStepSqSum {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha2 : Summable (fun k ↦ a k ^ 2)) {n j : ℕ} (hnj : n ≤ j) :
    a j ≤ √(tailStepSqSum a n) := by
  have hj_eq : j = n + (j - n) := (Nat.add_sub_of_le hnj).symm
  have hsq : a j ^ 2 ≤ tailStepSqSum a n := by
    rw [hj_eq]
    have h1 : a (n + (j - n)) ^ 2 ≤ ∑ i ∈ Finset.range (j - n + 1), a (n + i) ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ a (n + i) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact h1.trans (sum_range_sq_le_tailStepSqSum ha2 n (j - n + 1))
  exact (Real.sqrt_sq (ha_nn j)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Cauchy–Schwarz geometric convolution bound: for `α ∈ (0, 1)`,
`∑_{i=0}^{m-1} a(n + i) * α^{m - 1 - i} ≤ √(tailStepSqSum a n) / √(1 - α^2)`. -/
theorem sum_step_mul_pow_le {a : ℕ → ℝ} (ha2 : Summable (fun k ↦ a k ^ 2))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n m : ℕ) :
    ∑ i ∈ Finset.range m, a (n + i) * α ^ (m - 1 - i) ≤
      √(tailStepSqSum a n) / √(1 - α ^ 2) := by
  have h1sub : 0 < 1 - α ^ 2 := by nlinarith
  have hgeom : ∑ i ∈ Finset.range m, (α ^ (m - 1 - i)) ^ 2 ≤ 1 / (1 - α ^ 2) := by
    have hrev : ∑ i ∈ Finset.range m, (α ^ (m - 1 - i)) ^ 2 =
        ∑ r ∈ Finset.range m, (α ^ 2) ^ r := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hidx : m - 1 - (m - 1 - i) = i := by omega
      rw [hidx, ← pow_mul, ← pow_mul, mul_comm 2]
    rw [hrev]
    have hsum : Summable (fun r : ℕ ↦ (α ^ 2) ^ r) :=
      summable_geometric_of_lt_one (sq_nonneg α) (by nlinarith)
    exact (hsum.sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity)).trans_eq
      ((tsum_geometric_of_lt_one (sq_nonneg α) (by nlinarith)).trans (one_div _).symm)
  have hcs_sq : (∑ i ∈ Finset.range m, a (n + i) * α ^ (m - 1 - i)) ^ 2 ≤
      tailStepSqSum a n * (1 / (1 - α ^ 2)) := by
    calc
      (∑ i ∈ Finset.range m, a (n + i) * α ^ (m - 1 - i)) ^ 2
          ≤ (∑ i ∈ Finset.range m, a (n + i) ^ 2) *
              (∑ i ∈ Finset.range m, (α ^ (m - 1 - i)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun i ↦ a (n + i))
              (fun i ↦ α ^ (m - 1 - i))
      _ ≤ tailStepSqSum a n * (1 / (1 - α ^ 2)) :=
            mul_le_mul (sum_range_sq_le_tailStepSqSum ha2 n m) hgeom
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tailStepSqSum_nonneg a n)
  have hrhs_nn : 0 ≤ √(tailStepSqSum a n) / √(1 - α ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hrhs_nn
  rw [div_pow, Real.sq_sqrt (tailStepSqSum_nonneg a n), Real.sq_sqrt h1sub.le, ← mul_one_div]
  exact hcs_sq

/-- `matHNorm H ((1 - Π) * G) ≤ (1 + matHOpNorm H Π) * matHNorm H G`. -/
theorem matHNorm_one_sub_stationaryProj_mul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (G : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * G) ≤
      (1 + matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)) *
        matHNorm (lyapunovH hStoch hPrim) G := by
  let H := lyapunovH hStoch hPrim
  have hH := lyapunovH_posDef hStoch hPrim
  rw [Matrix.sub_mul, Matrix.one_mul]
  calc
    matHNorm H (G - stationaryProj hStoch hPrim * G)
        ≤ matHNorm H G + matHNorm H (stationaryProj hStoch hPrim * G) :=
          matHNorm_sub_le hH.posSemidef _ _
    _ ≤ matHNorm H G + matHOpNorm H (stationaryProj hStoch hPrim) * matHNorm H G :=
          add_le_add_right (matHNorm_mul_le hH _ _) _
    _ = (1 + matHOpNorm H (stationaryProj hStoch hPrim)) * matHNorm H G := by ring

/-- `(1 - Π) * P^r = Q^r` for `r ≥ 1`, and `1 - Π` for `r = 0`. -/
theorem one_sub_stationaryProj_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    ∀ r : ℕ, (1 - stationaryProj hStoch hPrim) * P ^ r =
      if r = 0 then 1 - stationaryProj hStoch hPrim
      else gossipResidual P hStoch hPrim ^ r
  | 0 => by simp
  | r + 1 => by
    have hUni := hPrim.isIrreducible.isUnichain hStoch
    have hProjP : stationaryProj hStoch hPrim * P ^ (r + 1) = stationaryProj hStoch hPrim := by
      simpa only [stationaryProj_def] using hUni.stationaryMatrix_mul_pow (r + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Matrix.sub_mul, Matrix.one_mul, hProjP, gossipResidual_pow_succ]

/-- Triangle inequality for `matHNorm H` over finite sums. -/
theorem matHNorm_sum_le {ι κ α : Type*} [Fintype ι] [Fintype κ] {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) (s : Finset α) (F : α → Matrix ι κ ℝ) :
    matHNorm H (∑ i ∈ s, F i) ≤ ∑ i ∈ s, matHNorm H (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matHNorm_def]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    exact (matHNorm_add_le hH _ _).trans (add_le_add_right ih _)

/-- Iterated contraction bound `matHNorm H (Q ^ r * G) ≤ α ^ r * matHNorm H G`. -/
theorem matHNorm_gossipResidual_pow_mul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α)
    (r : ℕ) (G : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim ^ r * G) ≤
      α ^ r * matHNorm (lyapunovH hStoch hPrim) G := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ']
    exact (matHNorm_gossipResidual_mul_le hStoch hPrim hα _).trans
      ((mul_le_mul_of_nonneg_left ih hα0).trans_eq (mul_assoc _ _ _).symm)

private lemma consensus_error_next_block_le_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {P P_stat Q : Matrix ι ι ℝ}
    (normN : Matrix ι κ ℝ → ℝ)
    (hN_add : ∀ G₁ G₂, normN (G₁ + G₂) ≤ normN G₁ + normN G₂)
    (hN_smul : ∀ (c : ℝ) G, 0 ≤ c → normN (c • G) = c * normN G)
    (hN_sum : ∀ (s : Finset ℕ) (F : ℕ → Matrix ι κ ℝ), normN (∑ i ∈ s, F i) ≤ ∑ i ∈ s, normN (F i))
    (hQP : Q * P_stat = 0)
    (h1P_pow : ∀ r : ℕ, (1 - P_stat) * P ^ r = if r = 0 then 1 - P_stat else Q ^ r)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hQ_pow : ∀ r : ℕ, ∀ G : Matrix ι κ ℝ, normN (Q ^ r * G) ≤ α ^ r * normN G)
    {C_stat : ℝ} (hC_ge1 : 1 ≤ C_stat)
    (h1P_norm : ∀ G : Matrix ι κ ℝ, normN ((1 - P_stat) * G) ≤ C_stat * normN G)
    {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha2 : Summable (fun k ↦ a k ^ 2))
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n m : ℕ} (hm : 1 ≤ m) {B_h : ℝ} (hBh_nn : 0 ≤ B_h)
    (hBh : ∀ i < m, normN (distributedDrift h (X (n + i))) ≤ B_h) :
    normN ((1 - P_stat) * X (n + m)) ≤
      α ^ m * normN ((1 - P_stat) * X n) +
        C_stat * B_h * (√(tailStepSqSum a n) / √(1 - α ^ 2)) +
        C_stat * normN (noiseConv P a M n m) := by
  have hm_ne : m ≠ 0 := by omega
  have hC_nn : 0 ≤ C_stat := zero_le_one.trans hC_ge1
  have hQm_eq : (1 - P_stat) * (P ^ m * X n) = Q ^ m * ((1 - P_stat) * X n) := by
    rw [← Matrix.mul_assoc, h1P_pow m]
    simp only [hm_ne, ↓reduceIte]
    symm
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    rw [pow_succ, Matrix.mul_assoc, hQP, Matrix.mul_zero, sub_zero]
  have hunroll := congrArg ((1 - P_stat) * ·) (hSA.unroll n m)
  rw [Matrix.mul_add, Matrix.mul_add, hQm_eq, Matrix.mul_sum] at hunroll
  have hterm_bound : ∀ i ∈ Finset.range m,
      normN ((1 - P_stat) *
          (a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i))))) ≤
        a (n + i) * α ^ (m - 1 - i) * (C_stat * B_h) := fun i hi ↦ by
    have him : i < m := Finset.mem_range.mp hi
    rw [Matrix.mul_smul, hN_smul _ _ (ha_nn _), ← Matrix.mul_assoc, h1P_pow (m - 1 - i)]
    split_ifs with hr0
    · rw [hr0, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left
        ((h1P_norm _).trans (mul_le_mul_of_nonneg_left (hBh i him) hC_nn)) (ha_nn _)
    · have h1 : normN (Q ^ (m - 1 - i) * distributedDrift h (X (n + i))) ≤
          α ^ (m - 1 - i) * (C_stat * B_h) :=
        (hQ_pow (m - 1 - i) _).trans (mul_le_mul_of_nonneg_left
          ((hBh i him).trans (le_mul_of_one_le_left hBh_nn hC_ge1)) (pow_nonneg hα0 _))
      exact (mul_le_mul_of_nonneg_left h1 (ha_nn _)).trans_eq (by ring)
  rw [hunroll]
  have htri : normN (Q ^ m * ((1 - P_stat) * X n) +
        (∑ i ∈ Finset.range m,
          (1 - P_stat) * (a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i))))) +
        (1 - P_stat) * noiseConv P a M n m) ≤
      normN (Q ^ m * ((1 - P_stat) * X n)) +
        normN (∑ i ∈ Finset.range m,
          (1 - P_stat) * (a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i))))) +
        normN ((1 - P_stat) * noiseConv P a M n m) :=
    (hN_add _ _).trans (add_le_add_left (hN_add _ _) _)
  have hb2 : normN (∑ i ∈ Finset.range m,
        (1 - P_stat) * (a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i))))) ≤
      C_stat * B_h * (√(tailStepSqSum a n) / √(1 - α ^ 2)) := by
    have hs1 := (hN_sum _ _).trans (Finset.sum_le_sum hterm_bound)
    rw [← Finset.sum_mul] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_right (sum_step_mul_pow_le ha2 hα0 hα1 n m)
      (mul_nonneg hC_nn hBh_nn)).trans_eq (mul_comm _ _))
  exact htri.trans (add_le_add (add_le_add (hQ_pow m _) hb2) (h1P_norm _))

/-- Stationary-projection `H`-norm amplification constant `1 + matHOpNorm H Π`. -/
def stationaryAmplification {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) : ℝ :=
  1 + matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)

theorem stationaryAmplification_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    stationaryAmplification hStoch hPrim =
      1 + matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim) := rfl

theorem one_le_stationaryAmplification {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    1 ≤ stationaryAmplification hStoch hPrim := by
  unfold stationaryAmplification
  linarith [matHOpNorm_nonneg (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)]

/-- **Consensus error contraction across `m ≥ 1` steps** (`Allerton-paper.tex`, lines 189–200 and
245–249): if `X` satisfies `IsDistributedSA P a h X M`, `matHOpNorm H Q ≤ α < 1`, and
`matHNorm H (distributedDrift h (X (n + i))) ≤ B_h` on `0 ≤ i < m`, then at step `n + m`:
`matHNorm H ((1 - Π) * X (n + m)) ≤ α^m * matHNorm H ((1 - Π) * X n) + C_Π * B_h *
(√(tailStepSqSum a n) / √(1 - α^2)) + C_Π * matHNorm H (noiseConv P a M n m)`, where
`C_Π = stationaryAmplification hStoch hPrim = 1 + matHOpNorm H Π`. -/
theorem consensus_error_next_block_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α)
    {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha2 : Summable (fun k ↦ a k ^ 2))
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n m : ℕ} (hm : 1 ≤ m) {B_h : ℝ} (hBh_nn : 0 ≤ B_h)
    (hBh : ∀ i < m, matHNorm (lyapunovH hStoch hPrim) (distributedDrift h (X (n + i))) ≤ B_h) :
    matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X (n + m)) ≤
      α ^ m * matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X n) +
        stationaryAmplification hStoch hPrim * B_h * (√(tailStepSqSum a n) / √(1 - α ^ 2)) +
        stationaryAmplification hStoch hPrim *
          matHNorm (lyapunovH hStoch hPrim) (noiseConv P a M n m) :=
  consensus_error_next_block_le_aux (matHNorm (lyapunovH hStoch hPrim))
    (matHNorm_add_le (lyapunovH_posDef hStoch hPrim).posSemidef)
    (fun c G hc ↦ by
      rw [matHNorm_smul (lyapunovH_posDef hStoch hPrim).posSemidef, abs_of_nonneg hc])
    (matHNorm_sum_le (lyapunovH_posDef hStoch hPrim).posSemidef)
    (gossipResidual_mul_stationaryProj hStoch hPrim)
    (one_sub_stationaryProj_mul_pow hStoch hPrim) hα0 hα1
    (matHNorm_gossipResidual_pow_mul_le hStoch hPrim hα0 hα)
    (one_le_stationaryAmplification hStoch hPrim)
    (matHNorm_one_sub_stationaryProj_mul_le hStoch hPrim)
    ha_nn ha2 hSA hm hBh_nn hBh

end TailStepSumAndConsensus

section DriftLipschitzHNorm

open scoped Matrix.Norms.Frobenius

/-- Lipschitz property of `distributedDrift` in `matHNorm`:
`matHNorm H (distributedDrift h X - distributedDrift h Y) ≤
  √(lyapunovCondRatio) * L * matHNorm H (X - Y)`. -/
theorem matHNorm_distributedDrift_sub_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖) (X Y : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) (distributedDrift h X - distributedDrift h Y) ≤
      √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L *
        matHNorm (lyapunovH hStoch hPrim) (X - Y) := by
  have hF : ‖distributedDrift h X - distributedDrift h Y‖ ≤ L * ‖X - Y‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hL (norm_nonneg _))
    rw [mul_pow, frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ∑ j : κ, ‖(distributedDrift h X - distributedDrift h Y) i j‖ ^ (2 : ℝ) =
        ‖h i (agentRow X i) - h i (agentRow Y i)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp
    have hrowXY : ∑ j : κ, ‖(X - Y) i j‖ ^ (2 : ℝ) = ‖agentRow X i - agentRow Y i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp
    rw [hrow, hrowXY, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLip i _ _) 2
  calc
    matHNorm (lyapunovH hStoch hPrim) (distributedDrift h X - distributedDrift h Y)
        ≤ √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) *
            ‖distributedDrift h X - distributedDrift h Y‖ :=
          matHNorm_le_sqrt_condRatio_mul_frobenius hStoch hPrim _
    _ ≤ √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * (L * ‖X - Y‖) :=
          mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
    _ ≤ √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) *
          (L * matHNorm (lyapunovH hStoch hPrim) (X - Y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (frobenius_norm_le_matHNorm hStoch hPrim _) hL)
            (Real.sqrt_nonneg _)
    _ = √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L *
          matHNorm (lyapunovH hStoch hPrim) (X - Y) := by ring

end DriftLipschitzHNorm

end Papers.arxiv_2210_04253
end
