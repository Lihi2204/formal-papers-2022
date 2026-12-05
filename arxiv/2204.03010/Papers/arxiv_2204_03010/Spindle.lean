module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Winter, "Poset Ramsey number
   $R(P,Q_n)$. I. Complete multipartite posets", arXiv:2204.03010,
   https://arxiv.org/abs/2204.03010. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03010.SpindleCombinatorial

/-!
# Off-Diagonal Poset Ramsey Bounds for Spindles, Diamonds, and Co-Fans

Asymptotic upper bounds for $(r, s, t)$-spindles $S_{r, s, t}$, $s$-diamonds $D_s$, and
$s$-forks $V_s$ (`Order.CoFanPoset`) versus $Q_n$, boundary sharpness counterexamples, and
non-vacuity witnesses for Christian Winter, *Poset Ramsey number $R(P, Q_n)$. I. Complete
multipartite posets* (`arXiv:2204.03010v1`, Section 1 Theorem 2 / Corollary 3 and Section 3).

## Main declarations

- `Papers.arxiv_2204_03010.spindlePoset_zero_two_zero_counterexample`: boundary counterexample at
  $(r, s, t) = (0, 2, 0)$ showing $R(S_{0, 2, 0}, Q_n) = n + 2 > n$.
- `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_eventually_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_general`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_of_rpow`: asymptotic spindle bounds.
- `Papers.arxiv_2204_03010.posetRamsey₂_diamondPoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_coFanPoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_diamondPoset_and_coFanPoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_diamondPoset_eventually_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_coFanPoset_eventually_le`: diamond and fork corollaries.
- `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_two_five_three_le`,
  `Papers.arxiv_2204_03010.spindlePoset_growing_family_nonvacuous`: non-vacuity witnesses.

## Formalization notes

In `arXiv:2204.03010v1`, Theorem 2 states
$R(S_{r, s, t}, Q_n) \le n + \frac{(1 + o(1))(r + t) n}{\log_2 n}$ for $r, s, t \ge 0$ with
$r + t = o(\sqrt{\log_2 n})$ and $1 \le s = n^{o(1)}$. When $r = t = 0$, the bound reduces to $n$,
whereas $R(S_{0, 2, 0}, Q_n) = n + 2 > n$ (`spindlePoset_zero_two_zero_counterexample`). Requiring
$1 \le r + t$ gives `posetRamsey₂_spindlePoset_le`, while allowing $r + t = 0$ adds an
$o(n / \log_2 n)$ term (`posetRamsey₂_spindlePoset_le_general`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### 1. Asymptotic Spindle, Diamond, and Fork Bounds and Boundary Counterexample -/

section AsymptoticSpindleAndCorollaries

private lemma logb_two_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.logb 2 (n : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
private lemma logb_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 (n : ℝ) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
private lemma tendsto_zero_add {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ f n + g n) Filter.atTop (nhds 0) := by simpa using hf.add hg
private lemma tendsto_zero_mul {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ f n * g n) Filter.atTop (nhds 0) := by simpa using hf.mul hg
private lemma tendsto_const_mul_zero (c : ℝ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ c * f n) Filter.atTop (nhds 0) := by simpa using hf.const_mul c

/-- Divergence of `√(log₂ n)` to `atTop`. -/
theorem tendsto_sqrt_logb_two_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_logb_two_nat_atTop (max 0 b ^ 2)
    ⟨N, fun n hn ↦ (le_max_right 0 b).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
/-- Every constant sequence is `o(√(log₂ n))`. -/
theorem isLittleO_const_sqrt_logb_two (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))) :=
  Asymptotics.isLittleO_const_left.mpr (Or.inr <| Filter.tendsto_atTop_mono
    (fun _ ↦ le_abs_self _) tendsto_sqrt_logb_two_nat_atTop)
/-- Every constant sequence is `o(log₂ n)`. -/
theorem isLittleO_const_logb_two (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) :=
  Asymptotics.isLittleO_const_left.mpr (Or.inr <| Filter.tendsto_atTop_mono
    (fun _ ↦ le_abs_self _) tendsto_logb_two_nat_atTop)
private lemma tendsto_logb_logb_div_sqrt_logb_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.sqrt (Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦
      Real.logb 2 (Real.sqrt (Real.logb 2 (n : ℝ))) / Real.sqrt (Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1
      one_ne_zero).comp tendsto_sqrt_logb_two_nat_atTop
  refine (tendsto_const_mul_zero 2 hbase).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hsq := Real.sq_sqrt (logb_two_nonneg_of_one_le (by omega : 1 ≤ n))
  rw [← hsq, Real.logb_pow, Nat.cast_two, mul_div_assoc, hsq]
private lemma tendsto_spindleDeltaAux_zero {r t : ℕ → ℕ}
    (hrt : (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ)))) :
    Filter.Tendsto (fun n : ℕ ↦ spindleDeltaAux (r n) (t n) n) Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        4 * (Real.logb 2 (Real.logb 2 (n : ℝ)) + ((r n + t n : ℕ) : ℝ) + 4) ≤
          Real.logb 2 (n : ℝ) := by
  have hrt_div := hrt.tendsto_div_nhds_zero
  have hone_div := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_logb_two_nat_atTop
  have hfac1 := (tendsto_zero_add hrt_div hone_div).congr fun _ ↦ (add_div _ _ _).symm
  have hfac2 := (tendsto_zero_add (tendsto_zero_add tendsto_logb_logb_div_sqrt_logb_zero hrt_div)
    ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_sqrt_logb_two_nat_atTop)).congr
    fun _ ↦ by rw [← add_div, ← add_div]
  have hsmall_lim : Filter.Tendsto (fun n : ℕ ↦
      (Real.logb 2 (Real.logb 2 (n : ℝ)) + ((r n + t n : ℕ) : ℝ) + 4) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 0) := (tendsto_zero_mul hfac2 hone_div).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (logb_two_nonneg_of_one_le (by omega))])
  refine ⟨(tendsto_zero_mul (tendsto_const_mul_zero 4 hfac1) hfac2).congr' ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [spindleDeltaAux_def,
      show ((r n + t n + 1 : ℕ) : ℝ) = ((r n + t n : ℕ) : ℝ) + 1 by push_cast; ring,
      mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (logb_two_nonneg_of_one_le (by omega))]
    ring
  · filter_upwards [Filter.eventually_ge_atTop 2,
        hsmall_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hq
    rw [div_le_iff₀ (logb_two_pos_of_two_le hn)] at hq; linarith

/-- Boundary counterexample at $(r_n, s_n, t_n) = (0, 2, 0)$: all non-negativity and growth
hypotheses hold, yet $R(S_{0, 2, 0}, Q_n) = n + 2 > n$ for every $\varepsilon_n$ and $n$. -/
theorem spindlePoset_zero_two_zero_counterexample :
    let r : ℕ → ℕ := fun _ ↦ 0; let s : ℕ → ℕ := fun _ ↦ 2; let t : ℕ → ℕ := fun _ ↦ 0
    (∀ n, 1 ≤ s n) ∧
      ((fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ)))) ∧
      ((fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) ∧
      (∀ (ε : ℕ → ℝ) (n : ℕ),
        ¬ ((posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
            (n : ℝ) + (1 + ε n) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ))) ∧
      ¬ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ᶠ n in Filter.atTop,
          (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
            (n : ℝ) + (1 + ε n) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  dsimp only
  have hpt : ∀ (ε : ℕ → ℝ) (n : ℕ), ¬ ((posetRamsey₂ (SpindlePoset 0 2 0) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) + (1 + ε n) * ((0 + 0 : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ)) := fun ε n hle ↦ by
    rw [posetRamsey₂_spindlePoset_zero_two_zero] at hle; push_cast at hle
    simp only [add_zero, mul_zero, zero_mul, zero_div] at hle; linarith
  refine ⟨fun _ ↦ by decide, by simp, isLittleO_const_logb_two _, hpt, ?_⟩
  rintro ⟨ε, -, hev⟩; obtain ⟨n, hn⟩ := hev.exists; exact hpt ε n hn

/-- Asymptotic spindle Ramsey upper bound under $1 \le r_n + t_n$: if $1 \le s_n$,
$1 \le r_n + t_n$, $r_n + t_n = o(\sqrt{\log_2 n})$, and $\log_2 s_n = o(\log_2 n)$, then
$R(S_{r_n, s_n, t_n}, Q_n) \le n + \frac{(1 + \varepsilon_n)(r_n + t_n) n}{\log_2 n}$ for some
$\varepsilon_n \to 0$ and all $n \ge 2$. -/
theorem posetRamsey₂_spindlePoset_le {r s t : ℕ → ℕ}
    (hs_pos : ∀ n, 1 ≤ s n) (hrt_pos : ∀ n, 1 ≤ r n + t n)
    (hrt : (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))))
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε n) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  let rawExcess (n : ℕ) : ℝ :=
    ((posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ)) *
      Real.logb 2 (n : ℝ) / (((r n + t n : ℕ) : ℝ) * (n : ℝ)) - 1
  let ε (n : ℕ) : ℝ := max 0 (rawExcess n)
  refine ⟨ε, ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hδ_zero, hev_small⟩ := tendsto_spindleDeltaAux_zero hrt
    have hη_zero := hs.tendsto_div_nhds_zero
    have hlog_div_n : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by simpa using tendsto_pow_logb_div_nat_zero 1
    let upper (n : ℕ) : ℝ := (1 + spindleDeltaAux (r n) (t n) n) /
        (1 - Real.logb 2 (s n : ℝ) / Real.logb 2 (n : ℝ)) - 1 + Real.logb 2 (n : ℝ) / (n : ℝ)
    have hupper_zero : Filter.Tendsto upper Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 + spindleDeltaAux (r n) (t n) n)
          Filter.atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hδ_zero
      have hden : Filter.Tendsto (fun n ↦ 1 - Real.logb 2 (s n : ℝ) / Real.logb 2 (n : ℝ))
          Filter.atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hη_zero
      have hfrac := (div_one (1 : ℝ) ▸ hnum.div hden one_ne_zero).congr fun _ ↦ rfl
      simpa [upper] using (hfrac.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hlog_div_n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
      (Filter.Eventually.of_forall fun _ ↦ le_max_left 0 _) ?_
    filter_upwards [Filter.eventually_ge_atTop 64,
        hη_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hev_small] with
      n hn64 hη hsmall
    have hL6 := six_le_logb_two_of_sixty_four_le hn64
    have hL_pos : 0 < Real.logb 2 (n : ℝ) := (by linarith); have hn_pos : (0 : ℝ) < n :=
      (by positivity)
    have hM_ge : (1 : ℝ) ≤ ((r n + t n : ℕ) : ℝ) := (by exact_mod_cast hrt_pos n)
    have hM_pos : (0 : ℝ) < ((r n + t n : ℕ) : ℝ) := (by linarith)
    have hδ_nn : 0 ≤ spindleDeltaAux (r n) (t n) n := by
      have : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
      rw [spindleDeltaAux_def]; positivity
    have h1η_pos : 0 < 1 - Real.logb 2 (s n : ℝ) / Real.logb 2 (n : ℝ) := (by linarith)
    refine max_le (by
      have h1η_le := sub_le_self 1 (div_nonneg (logb_two_nonneg_of_one_le (hs_pos n)) hL_pos.le)
      have hge1 := (one_le_div h1η_pos).mpr (by linarith :
        1 - Real.logb 2 (s n : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 + spindleDeltaAux (r n) (t n) n)
      have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) / (n : ℝ) := by positivity
      dsimp only [upper]; linarith) ?_
    have hR_sub : (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ) ≤
        spindleCoeffAux (r n) (s n) (t n) n * (n : ℝ) / Real.logb 2 (n : ℝ) + 1 := by
      linarith [posetRamsey₂_spindlePoset_le_coeffAux_add_one (hrt_pos n) (hs_pos n) hn64 hη hsmall]
    have hdiv_MN :
        ((posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ)) *
          Real.logb 2 (n : ℝ) / (((r n + t n : ℕ) : ℝ) * (n : ℝ)) ≤
        spindleCoeffAux (r n) (s n) (t n) n / ((r n + t n : ℕ) : ℝ) +
          Real.logb 2 (n : ℝ) / (((r n + t n : ℕ) : ℝ) * (n : ℝ)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR_sub hL_pos.le)
        (mul_pos hM_pos hn_pos).le).trans_eq (by field_simp [hL_pos.ne', hn_pos.ne', hM_pos.ne'])
    have hcoeff_div : spindleCoeffAux (r n) (s n) (t n) n / ((r n + t n : ℕ) : ℝ) ≤
        (1 + spindleDeltaAux (r n) (t n) n) /
          (1 - Real.logb 2 (s n : ℝ) / Real.logb 2 (n : ℝ)) := by
      rw [spindleCoeffAux_def, div_right_comm]
      refine div_le_div_of_nonneg_right ?_ h1η_pos.le
      rw [add_div, div_self hM_pos.ne']; exact add_le_add_right (div_le_self hδ_nn hM_ge) 1
    have htail_div := div_le_div_of_nonneg_left hL_pos.le hn_pos
      (by nlinarith : (n : ℝ) ≤ ((r n + t n : ℕ) : ℝ) * (n : ℝ))
    dsimp only [rawExcess, upper]
    exact (sub_le_sub_right hdiv_MN 1).trans
      ((by ring : _ = spindleCoeffAux (r n) (s n) (t n) n / ((r n + t n : ℕ) : ℝ) - 1 +
        Real.logb 2 (n : ℝ) / (((r n + t n : ℕ) : ℝ) * (n : ℝ))).trans_le
        (add_le_add (sub_le_sub_right hcoeff_div 1) htail_div))
  · have hL_pos : 0 < Real.logb 2 (n : ℝ) := logb_two_pos_of_two_le hn
    have hMN_pos : 0 < ((r n + t n : ℕ) : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hrt_pos n))) (by positivity)
    have hle_ε : rawExcess n ≤ ε n := le_max_right 0 _; dsimp only [rawExcess] at hle_ε
    have hstep1 :
        ((posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) - (n : ℝ)) *
          Real.logb 2 (n : ℝ) ≤ (1 + ε n) * (((r n + t n : ℕ) : ℝ) * (n : ℝ)) :=
      (div_le_iff₀ hMN_pos).mp (by linarith)
    rw [← mul_assoc] at hstep1; linarith [(le_div_iff₀ hL_pos).mpr hstep1]
/-- Eventual fixed-$\varepsilon$ spindle Ramsey upper bound when $1 \le r_n + t_n$ eventually. -/
theorem posetRamsey₂_spindlePoset_eventually_le {r s t : ℕ → ℕ}
    (hs_pos : ∀ n, 1 ≤ s n) (hrt_pos : ∀ᶠ n in Filter.atTop, 1 ≤ r n + t n)
    (hrt : (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))))
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  let r' (n : ℕ) : ℕ := if 1 ≤ r n + t n then r n else 1
  let t' (n : ℕ) : ℕ := if 1 ≤ r n + t n then t n else 0
  have hrt'_eq : (fun n : ℕ ↦ ((r' n + t' n : ℕ) : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) := by
    filter_upwards [hrt_pos] with n hn; simp [r', t', hn]
  obtain ⟨ε_seq, hε_tendsto, hbound⟩ :=
    posetRamsey₂_spindlePoset_le hs_pos (fun n ↦ by dsimp only [r', t']; split_ifs <;> omega)
      (hrt.congr' hrt'_eq.symm Filter.EventuallyEq.rfl) hs
  filter_upwards [Filter.eventually_ge_atTop 2, hrt_pos,
      hε_tendsto.eventually (ge_mem_nhds hε)] with n hn2 hn_pos hεn
  have hb := hbound n hn2
  rw [show r' n = r n by simp [r', hn_pos], show t' n = t n by simp [t', hn_pos]] at hb
  have hL_nn : 0 ≤ Real.logb 2 (n : ℝ) := logb_two_nonneg_of_one_le (by omega)
  exact hb.trans (by gcongr)
/-- Unrestricted asymptotic spindle Ramsey upper bound valid for all non-negative sequences
$r_n, t_n \in \mathbb{N}$ (including $r_n + t_n = 0$). -/
theorem posetRamsey₂_spindlePoset_le_general {r s t : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hrt : (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))))
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε₁ ε₂ : ℕ → ℝ, Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + ((1 + ε₁ n) * ((r n + t n : ℕ) : ℝ) + ε₂ n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  let r' (n : ℕ) : ℕ := if 1 ≤ r n + t n then r n else 1
  let t' (n : ℕ) : ℕ := if 1 ≤ r n + t n then t n else 0
  have hrt'_littleO : (fun n : ℕ ↦ ((r' n + t' n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))) := by
    refine (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ ?_).trans_isLittleO
      (hrt.add (isLittleO_const_sqrt_logb_two 1))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (show r' n + t' n ≤ r n + t n + 1 by dsimp only [r', t']; split_ifs <;> omega)
  obtain ⟨ε₁, hε₁_tendsto, hbound₁⟩ := posetRamsey₂_spindlePoset_le hs_pos
    (fun n ↦ by dsimp only [r', t']; split_ifs <;> omega) hrt'_littleO hs
  let ε₂ (n : ℕ) : ℝ := 2 * (Real.logb 2 (s n : ℝ) + 1) * Real.logb 2 (n : ℝ) / (n : ℝ)
  have hε₂_tendsto : Filter.Tendsto ε₂ Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by simpa using tendsto_pow_logb_div_nat_zero 1
    refine (tendsto_zero_add
      (tendsto_zero_mul (tendsto_const_mul_zero 2 hs.tendsto_div_nhds_zero)
        (tendsto_pow_logb_div_nat_zero 2))
      (tendsto_const_mul_zero 2 h3)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    dsimp only [ε₂]; field_simp [(logb_two_pos_of_two_le hn).ne']
  refine ⟨ε₁, ε₂, hε₁_tendsto, hε₂_tendsto, fun n hn ↦ ?_⟩
  have hL_pos := logb_two_pos_of_two_le hn; have hn_pos : (0 : ℝ) < n := (by positivity)
  have hlogs_nn := logb_two_nonneg_of_one_le (hs_pos n)
  by_cases hpos : 1 ≤ r n + t n
  · have hb := hbound₁ n hn
    rw [show r' n = r n by simp [r', hpos], show t' n = t n by simp [t', hpos]] at hb
    have hε₂_nn : 0 ≤ ε₂ n := (by dsimp only [ε₂]; positivity); exact hb.trans (by gcongr; linarith)
  · rw [show r n = 0 by omega, show t n = 0 by omega]
    have hclog_bound : (posetRamsey₂ (SpindlePoset 0 (s n) 0) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + 2 * (Nat.clog 2 (s n) : ℝ) := by
      exact_mod_cast posetRamsey₂_spindlePoset_zero_le_add_two_mul_clog (s n) n
    have hclog_le : (Nat.clog 2 (s n) : ℝ) ≤ Real.logb 2 (s n : ℝ) + 1 := by
      rw [← Real.natCeil_logb_natCast 2 (s n)]; exact (Nat.ceil_lt_add_one hlogs_nn).le
    have hε₂_cancel :
        ε₂ n * (n : ℝ) / Real.logb 2 (n : ℝ) = 2 * (Real.logb 2 (s n : ℝ) + 1) := by
      dsimp only [ε₂]; field_simp [hL_pos.ne', hn_pos.ne']
    push_cast; simp only [mul_zero, zero_add]; linarith

/-- Subpolynomial $1 \le s_n \le n^{\eta_n}$ ($\eta_n \to 0$) form of Theorem 2: if
$1 \le s_n$, $1 \le r_n + t_n$, $r_n + t_n = o(\sqrt{\log_2 n})$, and $(s_n : \mathbb{R}) \le
n^{\eta_n}$ eventually for some $\eta_n \to 0$, then
$R(S_{r_n, s_n, t_n}, Q_n) \le n + \frac{(1 + \varepsilon_n)(r_n + t_n) n}{\log_2 n}$ for some
$\varepsilon_n \to 0$ and all $n \ge 2$. -/
theorem posetRamsey₂_spindlePoset_le_of_rpow {r s t : ℕ → ℕ}
    (hs_pos : ∀ n, 1 ≤ s n) (hrt_pos : ∀ n, 1 ≤ r n + t n)
    (hrt : (fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))))
    (hs : ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, (s n : ℝ) ≤ (n : ℝ) ^ (η n)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε n) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨η, hη_lim, hη_le⟩ := hs
  have hlog_littleO : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hη_lim ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
      exact ((logb_two_pos_of_two_le hn).ne' hzero).elim
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact div_nonneg (logb_two_nonneg_of_one_le (hs_pos n)) (logb_two_pos_of_two_le hn).le
    · filter_upwards [Filter.eventually_ge_atTop 2, hη_le] with n hn hsrpow
      have hL_pos := logb_two_pos_of_two_le hn
      have hs_pos' : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast hs_pos n
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs_pos' hsrpow
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog_le
      exact (div_le_iff₀ hL_pos).mpr hlog_le
  exact posetRamsey₂_spindlePoset_le hs_pos hrt_pos hrt hlog_littleO
/-- Asymptotic upper bound $R(D_{s_n}, Q_n) \le n + \frac{(2 + \varepsilon_n) n}{\log_2 n}$ when
$1 \le s_n$ and $\log_2 s_n = o(\log_2 n)$. -/
theorem posetRamsey₂_diamondPoset_le {s : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (DiamondPoset (s n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (2 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨ε', hε'_tendsto, hbound⟩ :=
    posetRamsey₂_spindlePoset_le (r := fun _ ↦ 1) (t := fun _ ↦ 1) hs_pos (fun _ ↦ by omega)
      (isLittleO_const_sqrt_logb_two _) hs
  refine ⟨fun n ↦ 2 * ε' n, tendsto_const_mul_zero 2 hε'_tendsto, fun n hn ↦ ?_⟩
  rw [← posetRamsey₂_congr (SpindlePoset.orderIsoDiamondPoset (s n)) (OrderIso.refl _)]
  exact (hbound n hn).trans_eq (by push_cast; ring)
/-- Asymptotic upper bound $R(V_{s_n}, Q_n) \le n + \frac{(1 + \varepsilon_n) n}{\log_2 n}$ when
$1 \le s_n$ and $\log_2 s_n = o(\log_2 n)$ (modeling $V_{s_n}$ via `Order.CoFanPoset`). -/
theorem posetRamsey₂_coFanPoset_le {s : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (CoFanPoset (s n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨ε, hε_tendsto, hbound⟩ :=
    posetRamsey₂_spindlePoset_le (r := fun _ ↦ 1) (t := fun _ ↦ 0) hs_pos (fun _ ↦ by omega)
      (isLittleO_const_sqrt_logb_two _) hs
  refine ⟨ε, hε_tendsto, fun n hn ↦ ?_⟩
  rw [← posetRamsey₂_congr (SpindlePoset.orderIsoCoFanPoset (s n)) (OrderIso.refl _)]
  exact (hbound n hn).trans_eq (by push_cast; ring)
/-- Combined asymptotic upper bounds for $D_{s_n}$ and $V_{s_n}$ (`Order.CoFanPoset`) versus
$Q_n$ when $1 \le s_n$ and $\log_2 s_n = o(\log_2 n)$. -/
theorem posetRamsey₂_diamondPoset_and_coFanPoset_le {s : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (DiamondPoset (s n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (2 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ)) ∧
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (CoFanPoset (s n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε n) * (n : ℝ) / Real.logb 2 (n : ℝ)) :=
  ⟨posetRamsey₂_diamondPoset_le hs_pos hs, posetRamsey₂_coFanPoset_le hs_pos hs⟩
/-- Eventual fixed-$\varepsilon$ upper bound for $R(D_{s_n}, Q_n)$ when $1 \le s_n$ and
$\log_2 s_n = o(\log_2 n)$. -/
theorem posetRamsey₂_diamondPoset_eventually_le {s : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (posetRamsey₂ (DiamondPoset (s n)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) + (2 + ε) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  filter_upwards [posetRamsey₂_spindlePoset_eventually_le (r := fun _ ↦ 1) (t := fun _ ↦ 1) hs_pos
      (Filter.Eventually.of_forall fun _ ↦ by omega) (isLittleO_const_sqrt_logb_two _) hs
      (half_pos hε)] with n hb
  rw [← posetRamsey₂_congr (SpindlePoset.orderIsoDiamondPoset (s n)) (OrderIso.refl _)]
  exact hb.trans_eq (by push_cast; ring)
/-- Eventual fixed-$\varepsilon$ upper bound for $R(V_{s_n}, Q_n)$ (`Order.CoFanPoset`) when
$1 \le s_n$ and $\log_2 s_n = o(\log_2 n)$. -/
theorem posetRamsey₂_coFanPoset_eventually_le {s : ℕ → ℕ} (hs_pos : ∀ n, 1 ≤ s n)
    (hs : (fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (posetRamsey₂ (CoFanPoset (s n)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) + (1 + ε) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  filter_upwards [posetRamsey₂_spindlePoset_eventually_le (r := fun _ ↦ 1) (t := fun _ ↦ 0) hs_pos
      (Filter.Eventually.of_forall fun _ ↦ by omega) (isLittleO_const_sqrt_logb_two _) hs hε] with
    n hb
  rw [← posetRamsey₂_congr (SpindlePoset.orderIsoCoFanPoset (s n)) (OrderIso.refl _)]
  exact hb.trans_eq (by push_cast; ring)

/-! ### 2. Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete asymptotic Ramsey bound $R(S_{2, 5, 3}, Q_n) \le n + \frac{5(1 + \varepsilon_n) n}
{\log_2 n}$ for the non-degenerate spindle $S_{2, 5, 3}$. -/
theorem posetRamsey₂_spindlePoset_two_five_three_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n ≥ 2, (posetRamsey₂ (SpindlePoset 2 5 3) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (1 + ε n) * 5 * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨ε, hε, hbound⟩ :=
    posetRamsey₂_spindlePoset_le (r := fun _ ↦ 2) (s := fun _ ↦ 5) (t := fun _ ↦ 3)
      (fun _ ↦ by decide) (fun _ ↦ by decide)
      (isLittleO_const_sqrt_logb_two _) (isLittleO_const_logb_two _)
  exact ⟨ε, hε, fun n hn ↦ by simpa using hbound n hn⟩
/-- Joint intended-domain non-vacuity witness on $(r_n, s_n, t_n) = (1, \lfloor \log_2 n \rfloor +
2, 1)$: $s_n \to \infty$ and all hypotheses of `posetRamsey₂_spindlePoset_le` hold. -/
theorem spindlePoset_growing_family_nonvacuous :
    let r : ℕ → ℕ := fun _ ↦ 1; let s : ℕ → ℕ := fun n ↦ Nat.log 2 n + 2; let t : ℕ → ℕ := fun _ ↦ 1
    Filter.Tendsto s Filter.atTop Filter.atTop ∧ (∀ n, 1 ≤ s n) ∧ (∀ n, 1 ≤ r n + t n) ∧
      ((fun n : ℕ ↦ ((r n + t n : ℕ) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ)))) ∧
      ((fun n : ℕ ↦ Real.logb 2 (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) ∧
      ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n ≥ 2, (posetRamsey₂ (SpindlePoset (r n) (s n) (t n)) (Finset (Fin n)) : ℝ) ≤
          (n : ℝ) + (1 + ε n) * ((r n + t n : ℕ) : ℝ) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  dsimp only
  have hs_atTop : Filter.Tendsto (fun n : ℕ ↦ Nat.log 2 n + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 ^ b, fun n hn ↦ by have := Nat.le_log_of_pow_le (by decide) hn; omega⟩
  have hs_pos : ∀ n : ℕ, 1 ≤ Nat.log 2 n + 2 := fun _ ↦ by omega
  have hrt_pos : ∀ _ : ℕ, 1 ≤ 1 + 1 := fun _ ↦ by decide
  have hrt_littleO := isLittleO_const_sqrt_logb_two ((1 + 1 : ℕ) : ℝ)
  have hs_littleO : (fun n : ℕ ↦ Real.logb 2 ((Nat.log 2 n + 2 : ℕ) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_logb_two_nat_atTop
    refine Asymptotics.isLittleO_of_tendsto' ?_ (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_zero_add h1 tendsto_logb_logb_div_logb_zero) ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn hzero
      exact ((logb_two_pos_of_two_le hn).ne' hzero).elim
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact div_nonneg (logb_two_nonneg_of_one_le (by omega)) (logb_two_pos_of_two_le hn).le
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
      have hL2 : 2 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn4
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := (by linarith)
      have hnat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by simpa using Real.natLog_le_logb n 2
      have hstep := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
        (by push_cast; linarith : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ))
      rw [Real.logb_mul (by norm_num) hL_pos.ne', Real.logb_self_eq_one (by norm_num)] at hstep
      exact (div_le_div_of_nonneg_right hstep hL_pos.le).trans_eq (add_div _ _ _)
  exact ⟨hs_atTop, hs_pos, hrt_pos, hrt_littleO, hs_littleO,
    posetRamsey₂_spindlePoset_le hs_pos hrt_pos hrt_littleO hs_littleO⟩

end AsymptoticSpindleAndCorollaries

end Papers.arxiv_2204_03010
