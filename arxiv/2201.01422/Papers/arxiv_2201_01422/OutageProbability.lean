module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.OutageProbabilitySeries

/-!
# High-SNR Outage Probability Asymptotics, Diversity Orders, and Erratum Counterexample

Formalization in Lean 4 under standard Lean axioms of the high-SNR outage probability asymptotics,
NOMA and OMA diversity orders, and intended-domain source discrepancy counterexample from Section
III-B (Theorem 1, Remarks 1–2) and Section III-C (Remark 5) of Chongjun Ouyang, Yuanwei Liu, and
Hongwen Yang, "On the Performance of Uplink ISAC Systems" (`arXiv:2201.01422v2`). Re-exports all
definitions, closed-form identities, OMA specializations, and Moschopoulos series results from
`Papers.arxiv-2201.01422.OutageProbabilitySeries`.

## Main declarations

- **High-SNR outage floor & user diversity orders**: `outageProbAsymFloor`,
  `outageProbAsymFloor_eq_pow`, `outageProbAsymFloor_pos`, `tendsto_outageProbNear_atTop_pc`,
  `tendsto_outageProbEdge_atTop_pc`, `diversityOrderNear_eq_zero`, `diversityOrderEdge_eq_zero`,
  `diversityOrderNear_of_alphaEdge_eq_zero`.
- **Group high-SNR asymptotics & diversity order**: `outageProbGroupAsymCoeff`,
  `tendsto_pc_pow_mul_outageProbGroup_atTop`, `tendsto_outageProbGroup_atTop_zero`,
  `tendsto_outageProbGroup_div_asym_atTop`, `diversityOrderGroup_eq`,
  `diversityOrderGroup_strictMono_antenna`.
- **Source erratum counterexample**: `unrepairedOutageProbNearFormula`,
  `unrepairedOutageProbAsymFloor`, `counterexample_unrepaired_eq_5a_and_6a`.

## Source correspondence

- Section III-B, Theorem 1 (`\label{OP_Asym}`), eq. (6a)–(6b): `outageProbAsymFloor` /
  `tendsto_outageProbNear_atTop_pc` / `tendsto_outageProbEdge_atTop_pc` (repaired),
  `outageProbGroupAsymCoeff` / `tendsto_pc_pow_mul_outageProbGroup_atTop` /
  `tendsto_outageProbGroup_atTop_zero` / `tendsto_outageProbGroup_div_asym_atTop`.
- Section III-B, Remarks 1–2 & Section III-C, Remark 5: `diversityOrderNear_eq_zero`,
  `diversityOrderEdge_eq_zero`, `diversityOrderNear_of_alphaEdge_eq_zero`,
  `diversityOrderGroup_eq`, `diversityOrderGroup_strictMono_antenna`.

## Formalization notes

- **Section III-B, Theorem 1, eq. (5a) and eq. (6a) (`arXiv:2201.01422v2`)**: The `n!` factor from
  integrating `y^n exp(-(ε_k γ̄_{k,i} + 1) y)` cancels the `n!` in `1 / ((l - n)! n!)`, leaving
  `(l - n)!` rather than `(l - n)! n!` in eq. (5a) and removing the extra `/ l!` factor in
  eq. (6a). `counterexample_unrepaired_eq_5a_and_6a` exhibits an explicit instance (`N = 3, M = 1,
  L = 3, K = 1, α = α' = 1, R_T = I_1, S = 0, rNear = rEdge = 1`) refuting the un-repaired
  expressions.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. High-SNR Asymptotics and Diversity Orders -/

section HighSNRAsymptotics

open TauCeti

private lemma lowerIncompleteGamma_nat_ge_exp_mul_pow_div {n : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) * (w ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤
      TauCeti.lowerIncompleteGamma ((n + 1 : ℕ) : ℝ) w := by
  have hp : (-1 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_succ, add_sub_cancel_right]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [TauCeti.lowerIncompleteGamma_eq_integral hw]
  have hmono : ∫ t in (0 : ℝ)..w, Real.exp (-w) * t ^ n ≤
      ∫ t in (0 : ℝ)..w, t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hw
      ((intervalIntegral.intervalIntegrable_pow n).const_mul _)
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg hp 0 w) fun t ht ↦ ?_
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (pow_nonneg ht.1 n)
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero] at hmono
  simpa only [Nat.cast_succ] using hmono

private lemma tendsto_lowerIncompleteGamma_div_pow_nhds_zero {n : ℕ} {A : ℝ} (hA : 0 < A) :
    Tendsto (fun pc : ℝ ↦
        TauCeti.lowerIncompleteGamma ((n + 1 : ℕ) : ℝ) (A / pc) / (A / pc) ^ (n + 1))
      atTop (𝓝 (1 / ((n + 1 : ℕ) : ℝ))) := by
  have hexp_tend : Tendsto (fun pc : ℝ ↦ Real.exp (-(A / pc)) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / ((n + 1 : ℕ) : ℝ))) := by
    simpa only [Function.comp_apply, Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp
      (neg_zero (G := ℝ) ▸ (tendsto_const_nhds.div_atTop tendsto_id).neg)).div_const
      ((n + 1 : ℕ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    have hw : 0 < A / pc := div_pos hA hpc; have hpow : 0 < (A / pc) ^ (n + 1) := pow_pos hw (n + 1)
    calc _ = (Real.exp (-(A / pc)) * ((A / pc) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) /
            (A / pc) ^ (n + 1) := by field_simp [hpow.ne']
      _ ≤ _ :=
          div_le_div_of_nonneg_right (lowerIncompleteGamma_nat_ge_exp_mul_pow_div hw.le) hpow.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    have hw : 0 < A / pc := div_pos hA hpc; have hpow : 0 < (A / pc) ^ (n + 1) := pow_pos hw (n + 1)
    calc _ ≤ ((A / pc) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (A / pc) ^ (n + 1) :=
          div_le_div_of_nonneg_right (lowerIncompleteGamma_nat_le_pow_div hw.le) hpow.le
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by field_simp [hpow.ne']

private lemma tendsto_finset_sum {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_double_sum_diag (m : ℕ) {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (a : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ l ∈ Finset.range (m + 1), ∀ n ∈ Finset.range (l + 1), Tendsto (f l n) atTop (𝓝 1)) :
    Tendsto (fun pc ↦ ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
      a l n * (ρ pc) ^ ((n : ℤ) - (l : ℤ)) * f l n pc)
      atTop (𝓝 (∑ l ∈ Finset.range (m + 1), a l l)) := by
  refine tendsto_finset_sum _ fun l hl ↦ ?_
  have hinner : Tendsto (fun pc ↦ ∑ n ∈ Finset.range (l + 1),
      a l n * (ρ pc) ^ ((n : ℤ) - (l : ℤ)) * f l n pc)
      atTop (𝓝 (∑ n ∈ Finset.range (l + 1), if n = l then a l l else 0)) := by
    refine tendsto_finset_sum _ fun n hn ↦ ?_
    have hnl : n ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    by_cases h_eq : n = l
    · subst h_eq; simp only [↓reduceIte, sub_self, zpow_zero, mul_one]
      simpa only [mul_one] using (hf n hl n hn).const_mul (a n n)
    · simp only [h_eq, ↓reduceIte]
      have hpos : 0 < l - n := Nat.sub_pos_of_lt (lt_of_le_of_ne hnl h_eq)
      have hinv : Tendsto (fun pc ↦ (ρ pc)⁻¹ ^ (l - n)) atTop (𝓝 0) :=
        (zero_pow hpos.ne' : (0 : ℝ) ^ (l - n) = 0) ▸ (tendsto_inv_atTop_zero.comp hρ).pow (l - n)
      rw [show (fun pc ↦ a l n * (ρ pc) ^ ((n : ℤ) - (l : ℤ)) * f l n pc) =
          fun pc ↦ a l n * ((ρ pc)⁻¹ ^ (l - n) * f l n pc) by
        ext pc
        rw [show (n : ℤ) - (l : ℤ) = -((l - n : ℕ) : ℤ) by rw [Nat.cast_sub hnl]; ring,
          zpow_neg, zpow_natCast, inv_pow]
        ring]
      simpa only [zero_mul, mul_zero] using (hinv.mul (hf l hl n hn)).const_mul (a l n)
  rwa [show ∑ n ∈ Finset.range (l + 1), (if n = l then a l l else 0) = a l l by
    simp [Finset.mem_range.mpr (Nat.lt_succ_self l)]] at hinner

/-- High-SNR outage probability floor for the near and cell-edge users:
`1 - ∑_{l=0}^{N_K} (ε_k^l γ̄^l) / (ε_k γ̄ + 1)^{l + 1}`. -/
def outageProbAsymFloor (N K : ℕ) (ε_k γBar : ℝ) : ℝ :=
  1 - ∑ l ∈ Finset.range (antennaExcess N K + 1),
    (ε_k ^ l * γBar ^ l) / (ε_k * γBar + 1) ^ (l + 1)

/-- Definitional unfolding of `outageProbAsymFloor`. -/
theorem outageProbAsymFloor_def (N K : ℕ) (ε_k γBar : ℝ) :
    outageProbAsymFloor N K ε_k γBar = 1 - ∑ l ∈ Finset.range (antennaExcess N K + 1),
      (ε_k ^ l * γBar ^ l) / (ε_k * γBar + 1) ^ (l + 1) := by rfl

/-- Closed-form geometric-series collapse of the high-SNR outage floor:
`outageProbAsymFloor N K ε_k γBar = (ε_k γ̄ / (ε_k γ̄ + 1))^{N_K + 1}`. -/
theorem outageProbAsymFloor_eq_pow (N K : ℕ) {ε_k γBar : ℝ} (hden : ε_k * γBar + 1 ≠ 0) :
    outageProbAsymFloor N K ε_k γBar =
      (ε_k * γBar / (ε_k * γBar + 1)) ^ (antennaExcess N K + 1) := by
  rw [outageProbAsymFloor_def]
  have hsum : ∀ n : ℕ, 1 - ∑ l ∈ Finset.range n,
      (ε_k * γBar) ^ l / (ε_k * γBar + 1) ^ (l + 1) =
      (ε_k * γBar / (ε_k * γBar + 1)) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, pow_succ, pow_succ, div_pow]
        have hpow : (ε_k * γBar + 1) ^ n ≠ 0 := pow_ne_zero n hden
        field_simp [hden, hpow]; ring
  simpa only [mul_pow] using hsum (antennaExcess N K + 1)

/-- Strict positivity of the high-SNR outage floor when `0 < ε_k` and `0 < γBar`. -/
theorem outageProbAsymFloor_pos (N K : ℕ) {ε_k γBar : ℝ} (hε : 0 < ε_k) (hγ : 0 < γBar) :
    0 < outageProbAsymFloor N K ε_k γBar := by
  have hden : 0 < ε_k * γBar + 1 := by positivity
  rw [outageProbAsymFloor_eq_pow N K hden.ne']
  exact pow_pos (div_pos (mul_pos hε hγ) hden) _

private lemma tendsto_effSNR_atTop {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (i : Fin L) :
    Tendsto (fun pc : ℝ ↦ effSNR R_T S pc i) atTop atTop := by
  simp_rw [effSNR_def]; exact tendsto_id.atTop_div_const (sigmaSq_pos R_T S i)

/-- High-SNR asymptotic limit of the near-user outage probability `P_{k,i}` as `p_c → ∞`. -/
theorem tendsto_outageProbNear_atTop_pc {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rNear : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 ≤ α' k) (hr : 0 ≤ rNear) :
    Tendsto (fun pc ↦ outageProbNear N α α' R_T S pc rNear k i) atTop
      (𝓝 (outageProbAsymFloor N K (α' k / α k) (targetSINR rNear))) := by
  let m := antennaExcess N K; let γBar := targetSINR rNear
  let ε := α' k / α k; let c := ε * γBar + 1
  have hρ_tend := tendsto_effSNR_atTop R_T S i
  have hexp_tend : Tendsto (fun pc : ℝ ↦ Real.exp (-γBar / (α k * effSNR R_T S pc i)))
      atTop (𝓝 1) := Real.exp_zero ▸ (Real.continuous_exp.tendsto 0).comp
    (tendsto_const_nhds.div_atTop (hρ_tend.const_mul_atTop hα))
  let a : ℕ → ℕ → ℝ := fun l n ↦
    ((α k)⁻¹ ^ l * (α' k) ^ n * γBar ^ l) / (((l - n).factorial : ℝ) * c ^ (n + 1))
  have hsum_tend := tendsto_double_sum_diag m hρ_tend a (fun _ _ _ ↦ 1)
    (fun _ _ _ _ ↦ tendsto_const_nhds)
  rw [show ∑ l ∈ Finset.range (m + 1), a l l =
      ∑ l ∈ Finset.range (m + 1), (ε ^ l * γBar ^ l) / c ^ (l + 1) by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [a, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, ε, div_eq_mul_inv]; ring]
    at hsum_tend
  have hform_tend : Tendsto (fun pc : ℝ ↦
      outageProbNearFormula N K (α k) (α' k) (effSNR R_T S pc i) γBar)
      atTop (𝓝 (outageProbAsymFloor N K ε γBar)) := by
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      (hexp_tend.mul hsum_tend)
    rw [one_mul, ← outageProbAsymFloor_def] at h1
    refine h1.congr fun pc ↦ ?_
    rw [outageProbNearFormula_def]; dsimp only [m]; congr 2
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [a, γBar, c, ε]; ring
  refine hform_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
  exact (outageProbNear_eq hK hN α α' R_T S pc rNear k i hα hα' hpc hr).symm

/-- High-SNR asymptotic limit of the cell-edge outage probability `P_{k',i}` as `p_c → ∞`. -/
theorem tendsto_outageProbEdge_atTop_pc {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rNear rEdge : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 ≤ rNear)
    (hr' : 0 ≤ rEdge) :
    Tendsto (fun pc ↦ outageProbEdge N α α' R_T S pc rNear rEdge k i) atTop
      (𝓝 (outageProbAsymFloor N K (α' k / α k) (targetSINR rNear))) := by
  let m := antennaExcess N K; let γBar := targetSINR rNear; let γBar' := targetSINR rEdge
  let ε := α' k / α k; let c := ε * γBar + 1
  have hc : 0 < c := by linarith [mul_nonneg (div_nonneg hα'.le hα.le) (targetSINR_nonneg hr)]
  have hρ_tend := tendsto_effSNR_atTop R_T S i
  have hexp_tend : Tendsto (fun pc : ℝ ↦ Real.exp (γBar / (α k * effSNR R_T S pc i)))
      atTop (𝓝 1) := Real.exp_zero ▸ (Real.continuous_exp.tendsto 0).comp
    (tendsto_const_nhds.div_atTop (hρ_tend.const_mul_atTop hα))
  let a : ℕ → ℕ → ℝ := fun l n ↦
    (γBar ^ l * (α' k) ^ n) / ((α k) ^ l * ((l - n).factorial : ℝ) * c ^ (n + 1))
  let f : ℕ → ℕ → ℝ → ℝ := fun _ n pc ↦
    (Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ)
      (γBar' * c / (α' k * effSNR R_T S pc i)) / (n.factorial : ℝ)) /
      Real.exp (γBar / (α k * effSNR R_T S pc i))
  have hf_tend : ∀ l ∈ Finset.range (m + 1), ∀ n ∈ Finset.range (l + 1),
      Tendsto (f l n) atTop (𝓝 1) := fun _ _ n _ ↦ by
    have hs : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcont : Tendsto (fun pc : ℝ ↦
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ)
          (γBar' * c / (α' k * effSNR R_T S pc i)))
        atTop (𝓝 (Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) 0)) :=
      (Real.continuous_upperIncompleteGamma hs).continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop (hρ_tend.const_mul_atTop hα'))
    have hgam_eq : Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) 0 = (n.factorial : ℝ) := by
      rw [Real.upperIncompleteGamma_zero_right hs, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    rw [hgam_eq] at hcont
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1 : Tendsto (fun pc : ℝ ↦
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ)
          (γBar' * c / (α' k * effSNR R_T S pc i)) / (n.factorial : ℝ)) atTop (𝓝 1) := by
      simpa only [div_self hfn] using hcont.div_const (n.factorial : ℝ)
    simpa only [div_one, Pi.div_def, f] using h1.div hexp_tend one_ne_zero
  have hsum_tend := tendsto_double_sum_diag m hρ_tend a f hf_tend
  rw [show ∑ l ∈ Finset.range (m + 1), a l l =
      ∑ l ∈ Finset.range (m + 1), (ε ^ l * γBar ^ l) / c ^ (l + 1) by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [a, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, ε, div_pow]
    have hαl : (α k) ^ l ≠ 0 := pow_ne_zero l hα.ne'
    have hcl : c ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) hc.ne'; field_simp [hαl, hcl]] at hsum_tend
  have hform_tend : Tendsto (fun pc : ℝ ↦
      outageProbEdgeFormula N K (α k) (α' k) (effSNR R_T S pc i) γBar γBar')
      atTop (𝓝 (outageProbAsymFloor N K ε γBar)) := by
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hsum_tend
    rw [← outageProbAsymFloor_def] at h1
    refine h1.congr fun pc ↦ ?_
    rw [outageProbEdgeFormula_def]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hαl : (α k) ^ l ≠ 0 := pow_ne_zero l hα.ne'
    have hexp_ne : Real.exp (γBar / (α k * effSNR R_T S pc i)) ≠ 0 := (Real.exp_pos _).ne'
    have hfln : ((l - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - n))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcn : ((α' k / α k) * γBar + 1) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc.ne'
    dsimp only [a, f, γBar, γBar', c, ε]; field_simp [hαl, hexp_ne, hfln, hfn, hcn]
  refine hform_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
  exact (outageProbEdge_eq hK hN α α' R_T S pc rNear rEdge k i hα hα' hpc hr hr').symm

private lemma tendsto_neg_logb_div_logb_of_tendsto_pos {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun pc : ℝ ↦ -Real.logb 2 (f pc) / Real.logb 2 pc) atTop (𝓝 0) := by
  have hlog_f : Tendsto (fun pc : ℝ ↦ -Real.log (f pc)) atTop (𝓝 (-Real.log c)) :=
    ((Real.continuousAt_log hc.ne').tendsto.comp hf).neg
  have hinv_log : Tendsto (fun pc : ℝ ↦ (Real.log pc)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hmul : Tendsto (fun pc : ℝ ↦ -Real.log (f pc) * (Real.log pc)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlog_f.mul hinv_log
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with pc hpc
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogpc : Real.log pc ≠ 0 := (Real.log_pos hpc).ne'
  simp only [Real.logb]; field_simp [hlog2, hlogpc]

private lemma tendsto_neg_logb_div_logb_of_pow_mul_tendsto_pos {f : ℝ → ℝ} {d : ℕ} {C : ℝ}
    (hC : 0 < C) (hg_tend : Tendsto (fun pc : ℝ ↦ pc ^ d * f pc) atTop (𝓝 C)) :
    Tendsto (fun pc : ℝ ↦ -Real.logb 2 (f pc) / Real.logb 2 pc) atTop (𝓝 (d : ℝ)) := by
  have hlog_g : Tendsto (fun pc : ℝ ↦ Real.log (pc ^ d * f pc) / Real.log pc) atTop (𝓝 0) :=
    mul_zero (Real.log C) ▸ ((Real.continuousAt_log hC.ne').tendsto.comp hg_tend).mul
      Real.tendsto_log_atTop.inv_tendsto_atTop
  have hsub : Tendsto (fun pc : ℝ ↦ (d : ℝ) - Real.log (pc ^ d * f pc) / Real.log pc)
      atTop (𝓝 (d : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (d : ℝ))).sub hlog_g
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hg_tend.eventually (Ioi_mem_nhds hC)] with
    pc hpc1 hprod_pos
  have hpc_pos : 0 < pc := zero_lt_one.trans hpc1
  have hf_pos : 0 < f pc := pos_of_mul_pos_right hprod_pos (pow_pos hpc_pos d).le
  have hlog_pc : Real.log pc ≠ 0 := (Real.log_pos hpc1).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.logb]
  rw [Real.log_mul (pow_pos hpc_pos d).ne' hf_pos.ne', Real.log_pow]
  field_simp [hlog_pc, hlog2]; ring

/-- Zero diversity order of the `k`-th near user (`lim_{p_c → ∞} -log₂ P_{k,i} / log₂ p_c = 0`). -/
theorem diversityOrderNear_eq_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rNear : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 < rNear) :
    Tendsto (fun pc : ℝ ↦
        -Real.logb 2 (outageProbNear N α α' R_T S pc rNear k i) / Real.logb 2 pc)
      atTop (𝓝 0) :=
  tendsto_neg_logb_div_logb_of_tendsto_pos
    (outageProbAsymFloor_pos N K (div_pos hα' hα) (targetSINR_pos hr))
    (tendsto_outageProbNear_atTop_pc hK hN α α' R_T S rNear k i hα hα'.le hr.le)

/-- Zero diversity order of the `k`-th cell-edge user
(`lim_{p_c → ∞} -log₂ P_{k',i} / log₂ p_c = 0`). -/
theorem diversityOrderEdge_eq_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rNear rEdge : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 < rNear)
    (hr' : 0 ≤ rEdge) :
    Tendsto (fun pc : ℝ ↦
        -Real.logb 2 (outageProbEdge N α α' R_T S pc rNear rEdge k i) / Real.logb 2 pc)
      atTop (𝓝 0) :=
  tendsto_neg_logb_div_logb_of_tendsto_pos
    (outageProbAsymFloor_pos N K (div_pos hα' hα) (targetSINR_pos hr))
    (tendsto_outageProbEdge_atTop_pc hK hN α α' R_T S rNear rEdge k i hα hα' hr.le hr')

/-- Diversity order `N - 2K + 2` of the `k`-th near user under orthogonal multiple access
(`α' k = 0`), where intra-group interference vanishes. -/
theorem diversityOrderNear_of_alphaEdge_eq_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rNear : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : α' k = 0) (hr : 0 < rNear) :
    Tendsto (fun pc : ℝ ↦
        -Real.logb 2 (outageProbNear N α α' R_T S pc rNear k i) / Real.logb 2 pc)
      atTop (𝓝 ((N - 2 * K + 2 : ℕ) : ℝ)) := by
  let m := antennaExcess N K; let d := N - 2 * K + 2
  let σSq := sigmaSq R_T S i; let A := (targetSINR rNear * σSq) / α k
  have hσ : 0 < σSq := sigmaSq_pos R_T S i
  have hA : 0 < A := div_pos (mul_pos (targetSINR_pos hr) hσ) hα
  have hm_succ : m + 1 = d := by dsimp [m, d]; rw [antennaExcess_def]
  let C := (A ^ d / (m.factorial : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hscale : Tendsto (fun pc : ℝ ↦
      pc ^ d * outageProbNear N α α' R_T S pc rNear k i) atTop (𝓝 C) := by
    have hconst_tend := (tendsto_lowerIncompleteGamma_div_pow_nhds_zero (n := m) hA).const_mul
      (A ^ d / (m.factorial : ℝ))
    refine hconst_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    rw [outageProbNear_of_alphaEdge_eq_zero hK hN α α' R_T S pc rNear k i hα hα' hpc hr.le,
      show (antennaExcessSucc N K : ℝ) = ((m + 1 : ℕ) : ℝ) by
        rw [antennaExcessSucc_eq_antennaExcess_add_one],
      show targetSINR rNear / (α k * effSNR R_T S pc i) = A / pc by
        rw [effSNR_def]; dsimp only [A, σSq]; field_simp [hα.ne', hσ.ne', hpc.ne'],
      TauCeti.regularizedGamma_eq_div,
      show Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) by
        rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]]
    have hpow_d : pc ^ d * (A / pc) ^ (m + 1) = A ^ d := by
      rw [hm_succ, div_pow]; have hpc_d : pc ^ d ≠ 0 := pow_ne_zero d hpc.ne'
      field_simp [hpc_d]
    have hAp : (A / pc) ^ (m + 1) ≠ 0 := pow_ne_zero _ (div_pos hA hpc).ne'
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    change (A ^ d / (m.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) (A / pc) / (A / pc) ^ (m + 1)) =
      pc ^ d * (TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) (A / pc) / (m.factorial : ℝ))
    rw [← hpow_d]; field_simp [hAp, hfm]
  exact tendsto_neg_logb_div_logb_of_pow_mul_tendsto_pos hC hscale

/-- High-SNR asymptotic coefficient of the group outage probability `P_{g,k,i}`:
`((γ̄_g σ_i^2) / α_{k'})^{N - 2K + 3} * (ε_k^{N - 2K + 2} / (N - 2K + 3)!)`. -/
def outageProbGroupAsymCoeff (N K : ℕ) (α_k α'_k σSq γBar_g : ℝ) : ℝ :=
  ((γBar_g * σSq) / α'_k) ^ (N - 2 * K + 3) *
    ((α'_k / α_k) ^ (N - 2 * K + 2) / ((N - 2 * K + 3).factorial : ℝ))

/-- Definitional unfolding of `outageProbGroupAsymCoeff`. -/
theorem outageProbGroupAsymCoeff_def (N K : ℕ) (α_k α'_k σSq γBar_g : ℝ) :
    outageProbGroupAsymCoeff N K α_k α'_k σSq γBar_g = ((γBar_g * σSq) / α'_k) ^ (N - 2 * K + 3) *
      ((α'_k / α_k) ^ (N - 2 * K + 2) / ((N - 2 * K + 3).factorial : ℝ)) := by rfl

/-- High-SNR scaling limit of the group outage probability:
`lim_{p_c → ∞} p_c^{N - 2K + 3} P_{g,k,i} = outageProbGroupAsymCoeff ...`. -/
theorem tendsto_pc_pow_mul_outageProbGroup_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 ≤ rGroup) :
    Tendsto (fun pc : ℝ ↦
        pc ^ (N - 2 * K + 3) * outageProbGroup N α α' R_T S pc rGroup k i)
      atTop
      (𝓝 (outageProbGroupAsymCoeff N K (α k) (α' k) (sigmaSq R_T S i) (targetSINR rGroup))) := by
  let m := antennaExcess N K; let d := N - 2 * K + 3
  let σSq := sigmaSq R_T S i; let γBar_g := targetSINR rGroup
  let ε := α' k / α k; let A := (γBar_g * σSq) / α' k
  have hσ : 0 < σSq := sigmaSq_pos R_T S i
  have hm_succ : m + 1 = N - 2 * K + 2 := by dsimp [m]; rw [antennaExcess_def]
  have hm_two : m + 2 = d := by dsimp [m, d]; rw [antennaExcess_def]
  rcases eq_or_lt_of_le (targetSINR_nonneg hr) with hγ0 | hγ_pos
  · have hA0 : A = 0 := by dsimp only [A, γBar_g]; rw [← hγ0, zero_mul, zero_div]
    rw [outageProbGroupAsymCoeff_def, show ((γBar_g * σSq) / α' k) ^ (N - 2 * K + 3) * _ = 0 by
      change A ^ (N - 2 * K + 3) * _ = 0; rw [hA0, zero_pow (by omega), zero_mul]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    have hrem := abs_outageProbGroup_sub_approx_le hK hN α α' R_T S pc rGroup k i hα hα' hpc hr 0
    have hγBar_eq : targetSINR rGroup = 0 := hγ0.symm
    rw [outageProbGroupApprox_def, Finset.sum_range_one, outageProbGroupSeriesTerm_def,
      outageProbGroupTailBound_def, hγBar_eq, zero_div,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl,
      zero_pow (by positivity)] at hrem
    simp only [mul_zero, zero_mul, zero_div, sub_zero, abs_nonpos_iff] at hrem
    rw [hrem, mul_zero]
  · have hA : 0 < A := div_pos (mul_pos hγ_pos hσ) hα'
    have hw_eq : ∀ pc : ℝ, 0 < pc →
        targetSINR rGroup / (α' k * effSNR R_T S pc i) = A / pc := fun pc hpc ↦ by
      rw [effSNR_def]; dsimp only [A, γBar_g, σSq]; field_simp [hα'.ne', hσ.ne', hpc.ne']
    have ha0_tend : Tendsto (fun pc : ℝ ↦
        pc ^ d * outageProbGroupSeriesTerm N K (α k) (α' k) (effSNR R_T S pc i)
          (targetSINR rGroup) 0)
        atTop (𝓝 (outageProbGroupAsymCoeff N K (α k) (α' k) σSq γBar_g)) := by
      have hconst_tend := (tendsto_lowerIncompleteGamma_div_pow_nhds_zero (n := m + 1) hA).const_mul
        (A ^ d * (ε ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))))
      have hlim_eq : A ^ d * (ε ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) *
          (1 / (((m + 1) + 1 : ℕ) : ℝ)) =
          outageProbGroupAsymCoeff N K (α k) (α' k) σSq γBar_g := by
        rw [outageProbGroupAsymCoeff_def, ← hm_succ]
        have hd_eq : N - 2 * K + 3 = m + 2 := hm_two.symm
        have hd_fac : ((N - 2 * K + 3).factorial : ℝ) =
            (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1) + 1 : ℕ) : ℝ) := by
          rw [hd_eq]; exact_mod_cast (show (m + 2).factorial = m.factorial * (m + 1) * (m + 2) by
            rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring)
        change A ^ d * (ε ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) *
          (1 / (((m + 1) + 1 : ℕ) : ℝ)) =
          A ^ (N - 2 * K + 3) * (ε ^ (m + 1) / ((N - 2 * K + 3).factorial : ℝ))
        rw [hd_fac, hd_eq, ← hm_two]; ring
      rw [hlim_eq] at hconst_tend; refine hconst_tend.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
      rw [outageProbGroupSeriesTerm_def, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
        pow_zero, one_mul, hw_eq pc hpc]
      have hpow_d : pc ^ d * (A / pc) ^ ((m + 1) + 1) = A ^ d := by
        rw [hm_two, div_pow]; have hpc_pow : pc ^ d ≠ 0 := pow_ne_zero d hpc.ne'
        field_simp [hpc_pow]
      have hAp : (A / pc) ^ ((m + 1) + 1) ≠ 0 := pow_ne_zero _ (div_pos hA hpc).ne'
      change A ^ d * (ε ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ))) *
          (TauCeti.lowerIncompleteGamma (((m + 1) + 1 : ℕ) : ℝ) (A / pc) /
            (A / pc) ^ ((m + 1) + 1)) =
        pc ^ d * (ε ^ (m + 1) *
          TauCeti.lowerIncompleteGamma (((m + 1) + 1 : ℕ) : ℝ) (A / pc) /
          ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ)))
      rw [← hpow_d]; field_simp [hAp]
    have hrem_tend : Tendsto (fun pc : ℝ ↦
        pc ^ d * (outageProbGroup N α α' R_T S pc rGroup k i -
          outageProbGroupSeriesTerm N K (α k) (α' k) (effSNR R_T S pc i)
            (targetSINR rGroup) 0)) atTop (𝓝 0) := by
      let B : ℝ := (ε ^ (m + 1) * A ^ (d + 1) * |1 - ε| * Real.exp (|1 - ε| * A)) /
        ((m.factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))
      refine squeeze_zero_norm' ?_
        (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul B)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with pc hpc
      have hpc_pos : 0 < pc := lt_of_lt_of_le zero_lt_one hpc
      have hbound :=
        abs_outageProbGroup_sub_approx_le hK hN α α' R_T S pc rGroup k i hα hα' hpc_pos hr 0
      rw [outageProbGroupApprox_def, Finset.sum_range_one] at hbound
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hpc_pos d)]
      refine (mul_le_mul_of_nonneg_left hbound (pow_pos hpc_pos d).le).trans ?_
      rw [outageProbGroupTailBound_def, hw_eq pc hpc_pos]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      have hexp_le : Real.exp (|1 - ε| * (A / pc)) ≤ Real.exp (|1 - ε| * A) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (div_le_self hA.le hpc) (abs_nonneg _))
      have hpow_alg : pc ^ d * ((A / pc) ^ (m + 2) * (|1 - ε| * (A / pc))) =
          (A ^ (d + 1) * |1 - ε|) * pc⁻¹ := by
        rw [hm_two, div_pow, pow_succ A d]
        have hpc_d : pc ^ d ≠ 0 := pow_ne_zero d hpc_pos.ne'
        field_simp [hpc_d, hpc_pos.ne']
      calc _ = (ε ^ (m + 1) * (pc ^ d * ((A / pc) ^ (m + 2) * (|1 - ε| * (A / pc)))) *
              Real.exp (|1 - ε| * (A / pc))) /
              ((m.factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by ring
        _ ≤ (ε ^ (m + 1) * (pc ^ d * ((A / pc) ^ (m + 2) * (|1 - ε| * (A / pc)))) *
              Real.exp (|1 - ε| * A)) /
              ((m.factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by gcongr
        _ = B * pc⁻¹ := by rw [hpow_alg]; dsimp only [B]; ring
    simpa only [add_zero, mul_add, mul_sub, add_sub_cancel] using ha0_tend.add hrem_tend

/-- High-SNR vanishing of the group outage probability `P_{g,k,i}` as `p_c → ∞`. -/
theorem tendsto_outageProbGroup_atTop_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 ≤ rGroup) :
    Tendsto (fun pc : ℝ ↦ outageProbGroup N α α' R_T S pc rGroup k i) atTop (𝓝 0) := by
  let d := N - 2 * K + 3
  have hd_ne : d ≠ 0 := by omega
  have hinv : Tendsto (fun pc : ℝ ↦ (pc ^ d)⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero (𝕜 := ℝ) |>.pow d
    rw [zero_pow hd_ne] at h1
    exact h1.congr fun pc ↦ inv_pow pc d
  have hmul : Tendsto (fun pc : ℝ ↦
      (pc ^ d)⁻¹ * (pc ^ d * outageProbGroup N α α' R_T S pc rGroup k i)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul
      (tendsto_pc_pow_mul_outageProbGroup_atTop hK hN α α' R_T S rGroup k i hα hα' hr)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hpc.ne'), one_mul]

/-- Asymptotic equivalence of the group outage probability `P_{g,k,i}` with its leading high-SNR
power-law approximation as `p_c → ∞`. -/
theorem tendsto_outageProbGroup_div_asym_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 < rGroup) :
    Tendsto (fun pc : ℝ ↦
        outageProbGroup N α α' R_T S pc rGroup k i /
          (((targetSINR rGroup * sigmaSq R_T S i) / (α' k * pc)) ^ (N - 2 * K + 3) *
            ((α' k / α k) ^ (N - 2 * K + 2) / ((N - 2 * K + 3).factorial : ℝ))))
      atTop (𝓝 1) := by
  let d := N - 2 * K + 3
  let C := outageProbGroupAsymCoeff N K (α k) (α' k) (sigmaSq R_T S i) (targetSINR rGroup)
  have hσ := sigmaSq_pos R_T S i; have hγ := targetSINR_pos hr
  have hC : 0 < C := by dsimp only [C]; rw [outageProbGroupAsymCoeff_def]; positivity
  have hdiv : Tendsto (fun pc : ℝ ↦
      (pc ^ d * outageProbGroup N α α' R_T S pc rGroup k i) / C) atTop (𝓝 1) := by
    simpa only [C, div_self hC.ne'] using
      (tendsto_pc_pow_mul_outageProbGroup_atTop hK hN α α' R_T S rGroup k i hα hα' hr.le).div_const
        C
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
  have hden : (((targetSINR rGroup * sigmaSq R_T S i) / (α' k * pc)) ^ d *
      ((α' k / α k) ^ (N - 2 * K + 2) / (d.factorial : ℝ))) = C / pc ^ d := by
    dsimp only [C, d]; rw [outageProbGroupAsymCoeff_def, ← div_div, div_pow]; ring
  have hpc_d : pc ^ d ≠ 0 := pow_ne_zero d hpc.ne'
  change (pc ^ d * outageProbGroup N α α' R_T S pc rGroup k i) / C =
    outageProbGroup N α α' R_T S pc rGroup k i /
      (((targetSINR rGroup * sigmaSq R_T S i) / (α' k * pc)) ^ d *
        ((α' k / α k) ^ (N - 2 * K + 2) / (d.factorial : ℝ)))
  rw [hden]; field_simp [hC.ne', hpc_d]

/-- Diversity order `N - 2K + 3` of the `k`-th NOMA user group
(`lim_{p_c → ∞} -log₂ P_{g,k,i} / log₂ p_c = N - 2K + 3`). -/
theorem diversityOrderGroup_eq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hr : 0 < rGroup) :
    Tendsto (fun pc : ℝ ↦
        -Real.logb 2 (outageProbGroup N α α' R_T S pc rGroup k i) / Real.logb 2 pc)
      atTop (𝓝 ((N - 2 * K + 3 : ℕ) : ℝ)) := by
  have hσ := sigmaSq_pos R_T S i; have hγ := targetSINR_pos hr
  have hC : 0 < outageProbGroupAsymCoeff N K (α k) (α' k) (sigmaSq R_T S i)
      (targetSINR rGroup) := by rw [outageProbGroupAsymCoeff_def]; positivity
  exact tendsto_neg_logb_div_logb_of_pow_mul_tendsto_pos hC
    (tendsto_pc_pow_mul_outageProbGroup_atTop hK hN α α' R_T S rGroup k i hα hα' hr.le)

/-- The group diversity order `N - 2K + 3` increases strictly with the number of BS receive
antennas `N` in the multi-user regime `2K ≤ N`. -/
theorem diversityOrderGroup_strictMono_antenna {K N₁ N₂ : ℕ} (hN₁ : 2 * K ≤ N₁) (hlt : N₁ < N₂) :
    ((N₁ - 2 * K + 3 : ℕ) : ℝ) < ((N₂ - 2 * K + 3 : ℕ) : ℝ) := by
  exact_mod_cast (by omega : N₁ - 2 * K + 3 < N₂ - 2 * K + 3)

end HighSNRAsymptotics

/-! ### 2. Source Erratum Counterexample (Un-repaired eq. (5a) and eq. (6a)) -/

section ErratumCounterexample

/-- Un-repaired near-user outage expression retaining the extra `n!` factor in each summand
denominator. -/
def unrepairedOutageProbNearFormula (N K : ℕ) (α_k α'_k ρ γBar : ℝ) : ℝ :=
  1 - Real.exp (-γBar / (α_k * ρ)) *
    ∑ l ∈ Finset.range (antennaExcess N K + 1),
      ∑ n ∈ Finset.range (l + 1),
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l) /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ) * ((α'_k / α_k) * γBar + 1) ^ (n + 1))

/-- Definitional unfolding of `unrepairedOutageProbNearFormula`. -/
theorem unrepairedOutageProbNearFormula_def (N K : ℕ) (α_k α'_k ρ γBar : ℝ) :
    unrepairedOutageProbNearFormula N K α_k α'_k ρ γBar = 1 - Real.exp (-γBar / (α_k * ρ)) *
      ∑ l ∈ Finset.range (antennaExcess N K + 1), ∑ n ∈ Finset.range (l + 1),
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l) /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ) *
            ((α'_k / α_k) * γBar + 1) ^ (n + 1)) := by rfl

/-- Un-repaired high-SNR outage floor expression retaining the extra `l!` divisor in each
summand. -/
def unrepairedOutageProbAsymFloor (N K : ℕ) (ε_k γBar : ℝ) : ℝ :=
  1 - ∑ l ∈ Finset.range (antennaExcess N K + 1),
    (ε_k ^ l * γBar ^ l / (l.factorial : ℝ)) / (ε_k * γBar + 1) ^ (l + 1)

/-- Definitional unfolding of `unrepairedOutageProbAsymFloor`. -/
theorem unrepairedOutageProbAsymFloor_def (N K : ℕ) (ε_k γBar : ℝ) :
    unrepairedOutageProbAsymFloor N K ε_k γBar = 1 - ∑ l ∈ Finset.range (antennaExcess N K + 1),
      (ε_k ^ l * γBar ^ l / (l.factorial : ℝ)) / (ε_k * γBar + 1) ^ (l + 1) := by rfl

/-- Concrete intended-domain counterexample (`N = 3, M = 1, L = 3, K = 1`, `α = α' = 1`,
`R_T = I_1`, `S = 0`, `rNear = rEdge = 1`) showing that `unrepairedOutageProbNearFormula` and
`unrepairedOutageProbAsymFloor` disagree with `outageProbNear`, `outageProbEdge`, and
`outageProbAsymFloor`. -/
theorem counterexample_unrepaired_eq_5a_and_6a :
    let N := 3; let M := 1; let L := 3; let K := 1
    let α : Fin K → ℝ := fun _ ↦ 1; let α' : Fin K → ℝ := fun _ ↦ 1
    let R_T : Matrix (Fin M) (Fin M) ℂ := 1; let S : Matrix (Fin M) (Fin L) ℂ := 0
    let k : Fin K := ⟨0, by omega⟩; let i : Fin L := ⟨0, by omega⟩
    0 < K ∧ 2 * K ≤ N ∧ M ≤ L ∧ N ≤ L ∧ R_T.PosDef ∧
      outageProbAsymFloor N K (α' k / α k) (targetSINR 1) = 1 / 8 ∧
      unrepairedOutageProbAsymFloor N K (α' k / α k) (targetSINR 1) = 3 / 16 ∧
      outageProbAsymFloor N K (α' k / α k) (targetSINR 1) ≠
        unrepairedOutageProbAsymFloor N K (α' k / α k) (targetSINR 1) ∧
      ¬ Tendsto (fun pc ↦ outageProbNear N α α' R_T S pc 1 k i) atTop
          (𝓝 (unrepairedOutageProbAsymFloor N K (α' k / α k) (targetSINR 1))) ∧
      ¬ Tendsto (fun pc ↦ outageProbEdge N α α' R_T S pc 1 1 k i) atTop
          (𝓝 (unrepairedOutageProbAsymFloor N K (α' k / α k) (targetSINR 1))) ∧
      outageProbNear N α α' R_T S 1 1 k i = 1 - Real.exp (-1) * (15 / 8) ∧
      unrepairedOutageProbNearFormula N K (α k) (α' k) (effSNR R_T S 1 i) (targetSINR 1) =
        1 - Real.exp (-1) * (29 / 16) ∧
      outageProbNear N α α' R_T S 1 1 k i ≠
        unrepairedOutageProbNearFormula N K (α k) (α' k) (effSNR R_T S 1 i) (targetSINR 1) := by
  dsimp only
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let α' : Fin 1 → ℝ := fun _ ↦ 1
  let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S : Matrix (Fin 1) (Fin 3) ℂ := 0
  let k₀ : Fin 1 := ⟨0, by omega⟩
  let i₀ : Fin 3 := ⟨0, by omega⟩
  have hγ : targetSINR 1 = 1 := by rw [targetSINR_def]; norm_num
  have hρ : effSNR R_T S 1 i₀ = 1 := by
    rw [effSNR_def, show sigmaSq R_T S i₀ = 1 by rw [sigmaSq_def]; simp [S, dotProduct], div_one]
  have hm : antennaExcess 3 1 = 2 := by rw [antennaExcess_def]
  have hfloor : outageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1) = 1 / 8 := by
    rw [outageProbAsymFloor_def, hm, hγ]; simp [α, α', Finset.sum_range_succ]; norm_num
  have hunrep_floor : unrepairedOutageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1) = 3 / 16 := by
    rw [unrepairedOutageProbAsymFloor_def, hm, hγ]
    simp [α, α', Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have hfloor_ne : outageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1) ≠
      unrepairedOutageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1) := by
    rw [hfloor, hunrep_floor]; norm_num
  have ht_near := tendsto_outageProbNear_atTop_pc (N := 3) (by omega) (by omega) α α' R_T S 1 k₀ i₀
    zero_lt_one zero_le_one zero_le_one
  have hnot_near : ¬ Tendsto (fun pc ↦ outageProbNear 3 α α' R_T S pc 1 k₀ i₀) atTop
      (𝓝 (unrepairedOutageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1))) :=
    fun ht ↦ hfloor_ne (tendsto_nhds_unique ht_near ht)
  have ht_edge := tendsto_outageProbEdge_atTop_pc (N := 3) (by omega) (by omega) α α' R_T S 1 1 k₀
    i₀ zero_lt_one zero_lt_one zero_le_one zero_le_one
  have hnot_edge : ¬ Tendsto (fun pc ↦ outageProbEdge 3 α α' R_T S pc 1 1 k₀ i₀) atTop
      (𝓝 (unrepairedOutageProbAsymFloor 3 1 (α' k₀ / α k₀) (targetSINR 1))) :=
    fun ht ↦ hfloor_ne (tendsto_nhds_unique ht_edge ht)
  have hnear : outageProbNear 3 α α' R_T S 1 1 k₀ i₀ = 1 - Real.exp (-1) * (15 / 8) := by
    rw [outageProbNear_eq (by omega) (by omega) α α' R_T S 1 1 k₀ i₀
      zero_lt_one zero_le_one zero_lt_one zero_le_one, outageProbNearFormula_def, hm, hρ, hγ]
    simp [α, α', Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have hunrep_near : unrepairedOutageProbNearFormula 3 1 (α k₀) (α' k₀) (effSNR R_T S 1 i₀)
      (targetSINR 1) = 1 - Real.exp (-1) * (29 / 16) := by
    rw [unrepairedOutageProbNearFormula_def, hm, hρ, hγ]
    simp [α, α', Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  exact ⟨by omega, by omega, by omega, by omega, Matrix.PosDef.one, hfloor, hunrep_floor,
    hfloor_ne, hnot_near, hnot_edge, hnear, hunrep_near,
    fun heq ↦ by rw [hnear, hunrep_near] at heq; nlinarith⟩

end ErratumCounterexample

end Papers.arxiv_2201_01422
