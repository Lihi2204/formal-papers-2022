module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_09680.TheoremOne

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem A, Corollaries 1–2, and Lower Bound for $SX(A, B)$ (Theorem 2)

Formalization of Theorem A (Narkiewicz, 1959), Corollaries 1–2, and Theorem 2 of
Fang–Sándor, *On function $SX$ of additive complements* (`arXiv:2210.09680v1`):

1. **Theorem A (Narkiewicz 1959)**: when $A(x) B(x) / x \to 1$,
   $\log \min(A(x), B(x)) / \log x \to 0$.
2. **Corollaries 1 and 2**: when $\limsup_{x \to \infty} A(x) B(x) / x < 1 + C_0$,
   $\min(A(x), B(x)) / \sqrt{x} \to 0$ and $\max(A(x), B(x)) / \sqrt{x} \to \infty$.
3. **Theorem 2**: every additive complement pair $(A, B)$ satisfies
   $SX(A, B) \ge \sqrt{1 + C_0} > 1.013565$.

## Main declarations

- **Theorem A (Narkiewicz 1959)**:
  - `Papers.arxiv_2210_09680.tendsto_log_min_div_log_zero`
- **Corollaries 1 and 2**:
  - `Papers.arxiv_2210_09680.tendsto_min_div_sqrt_zero`
  - `Papers.arxiv_2210_09680.tendsto_min_div_sqrt_zero_real`
  - `Papers.arxiv_2210_09680.tendsto_max_div_sqrt_atTop`
  - `Papers.arxiv_2210_09680.tendsto_max_div_sqrt_atTop_real`
- **Theorem 2**:
  - `Papers.arxiv_2210_09680.sqrt_one_add_constC0_le_sxValue`
  - `Papers.arxiv_2210_09680.sqrt_one_add_constC0_le_limsup_real`
  - `Papers.arxiv_2210_09680.num_lt_sxValue`

## Source correspondence

- `main.tex` (`arXiv:2210.09680v1`):
  - Theorem A (lines 245–246): `tendsto_log_min_div_log_zero`.
  - Corollary 1 (lines 266–268): `tendsto_min_div_sqrt_zero`, `tendsto_min_div_sqrt_zero_real`.
  - Corollary 2 (, lines 272–274): `tendsto_max_div_sqrt_atTop`,
    `tendsto_max_div_sqrt_atTop_real`.
  - Theorem 2 (, lines 279–281, proof lines 358–396):
    `sqrt_one_add_constC0_le_sxValue`, `sqrt_one_add_constC0_le_limsup_real`, `num_lt_sxValue`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

section Helpers

private lemma prod_div_nonneg (A B : Set ℕ) (x : ℝ) :
    0 ≤ (A.realCount x * B.realCount x : ℝ) / x := by
  by_cases hx : x < 0
  · rw [Set.realCount_of_neg A hx, Set.realCount_of_neg B hx]
    simp
  · exact div_nonneg (by positivity) (not_lt.mp hx)

private lemma prod_div_isCoboundedUnder (A B : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) :=
  Filter.IsCoboundedUnder.of_frequently_ge
    (Filter.Frequently.of_forall (prod_div_nonneg A B))

private lemma realCount_one_le_eventually {A : Set ℕ} (hA : A.Nonempty) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ A.realCount x := by
  obtain ⟨a, ha⟩ := hA
  refine Filter.eventually_atTop.mpr ⟨(a : ℝ), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hx
  rw [Set.realCount_eq_natCount_floor A hx0]
  exact Set.natCount_pos_of_mem_le ha (Nat.le_floor hx)

private lemma log_min_div_log_nonneg_eventually {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x := by
  filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
    realCount_one_le_eventually hAB.nonempty_right, Filter.eventually_ge_atTop (2 : ℝ)]
    with x hAx hBx hx2
  have hmin : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
    le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
  have hlog_min : 0 ≤ Real.log (min (A.realCount x) (B.realCount x) : ℝ) :=
    Real.log_nonneg hmin
  have hlog_x : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact div_nonneg hlog_min hlog_x

private lemma coe_limsup_eq_limsup_coe {g : ℝ → ℝ}
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g)
    (hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g) :
    Filter.limsup (fun x : ℝ ↦ (g x : EReal)) Filter.atTop =
      ((Filter.limsup g Filter.atTop : ℝ) : EReal) := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_of_ge (EReal.bot_lt_coe _).le hy).elim
    | coe r =>
        have hlt : Filter.limsup g Filter.atTop < r := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.eventually_lt_of_limsup_lt hlt hb).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe r =>
        have hlt : r < Filter.limsup g Filter.atTop := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.frequently_lt_of_lt_limsup hcob hlt).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact (not_lt_of_ge (EReal.coe_lt_top _).le hy).elim

private lemma exists_delta_of_limsup_lt {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop < ((1 + constC0 : ℝ) : EReal)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < constC0 ∧
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop ≤ ((1 + δ : ℝ) : EReal) := by
  let L := Filter.limsup
    (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal)) Filter.atTop
  have hL_ge : (1 : EReal) ≤ L :=
    hAB.one_le_liminf_prod_div.trans Filter.liminf_le_limsup
  have hL_ne_bot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hL_ge)
  have hL_ne_top : L ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlim le_top)
  let r : ℝ := L.toReal
  have hL_eq : L = (r : EReal) := (EReal.coe_toReal hL_ne_top hL_ne_bot).symm
  have hr_ge : 1 ≤ r := by
    have : ((1 : ℝ) : EReal) ≤ (r : EReal) := hL_eq ▸ hL_ge
    exact EReal.coe_le_coe_iff.mp this
  have hr_lt : r < 1 + constC0 := by
    have : (r : EReal) < ((1 + constC0 : ℝ) : EReal) := hL_eq ▸ hlim
    exact EReal.coe_lt_coe_iff.mp this
  refine ⟨r - 1, by linarith, by linarith, ?_⟩
  rw [show 1 + (r - 1) = r by ring, ← hL_eq]

end Helpers

section MainTheorems

/-- **Theorem A (Narkiewicz, 1959)**: if `A, B ⊆ ℕ` are additive complements with
`A(x) * B(x) / x → 1` as `x → ∞`, then `log(min(A(x), B(x))) / log x → 0`. -/
theorem tendsto_log_min_div_log_zero {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x)
      Filter.atTop (nhds 0) := by
  have hlim_ereal :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop ≤ ((1 + 0 : ℝ) : EReal) := by
    rw [add_zero, coe_limsup_eq_limsup_coe hlim.isBoundedUnder_le (prod_div_isCoboundedUnder A B),
      hlim.limsup_eq]
  have hup := limsup_log_min_div_log_le_fDelta_of_limsup_le hAB le_rfl constC0_pos hlim_ereal
  rw [fDelta_zero] at hup
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hlt :
      Filter.limsup
        (fun x : ℝ ↦
          ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
        Filter.atTop < (ε : EReal) :=
    lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr hε)
  have hev_lt :
      ∀ᶠ x : ℝ in Filter.atTop,
        Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x < ε :=
    (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.Eventually.and (log_min_div_log_nonneg_eventually hAB) hev_lt)
  refine ⟨N, fun x hx ↦ ?_⟩
  obtain ⟨hnn, hlt_x⟩ := hN x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hlt_x

/-- **Corollary 1 (`EReal` limsup hypothesis)**: if `A, B ⊆ ℕ` are additive complements with
`limsup_{x → ∞} A(x) * B(x) / x < 1 + C₀`, then `min(A(x), B(x)) / √x → 0` as `x → ∞`. -/
theorem tendsto_min_div_sqrt_zero {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop < ((1 + constC0 : ℝ) : EReal)) :
    Filter.Tendsto
      (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop (nhds 0) := by
  obtain ⟨δ, h0, hC, hle⟩ := exists_delta_of_limsup_lt hAB hlim
  have hup := limsup_log_min_div_log_le_fDelta_of_limsup_le hAB h0 hC hle
  have hf_lt : fDelta δ < 1 / 2 := fDelta_lt_half h0 hC
  let α : ℝ := (fDelta δ + 1 / 2) / 2
  have hf_lt_α : fDelta δ < α := by dsimp only [α]; linarith
  have hα_lt_half : α < 1 / 2 := by dsimp only [α]; linarith
  have hlt_α :
      Filter.limsup
        (fun x : ℝ ↦
          ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
        Filter.atTop < (α : EReal) :=
    lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr hf_lt_α)
  have hev_log :
      ∀ᶠ x : ℝ in Filter.atTop,
        Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x < α :=
    (Filter.eventually_lt_of_limsup_lt hlt_α).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
  have hev_le :
      ∀ᶠ x : ℝ in Filter.atTop,
        (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x ≤ x ^ (α - 1 / 2) := by
    filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
      realCount_one_le_eventually hAB.nonempty_right,
      Filter.eventually_ge_atTop (2 : ℝ), hev_log] with x hAx hBx hx2 hlog
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hmin_ge : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
      le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
    have hlog_mul :
        Real.log (min (A.realCount x) (B.realCount x) : ℝ) ≤ α * Real.log x :=
      ((div_lt_iff₀ hlogx_pos).mp hlog).le
    have hexp : min (A.realCount x : ℝ) (B.realCount x : ℝ) ≤ x ^ α := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < min (A.realCount x : ℝ) (B.realCount x : ℝ)),
        Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    calc
      (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x
          ≤ x ^ α / Real.sqrt x := div_le_div_of_nonneg_right hexp hsqrt_pos.le
      _ = x ^ α / x ^ (1 / 2 : ℝ) := by rw [hsqrt_eq]
      _ = x ^ (α - 1 / 2) := (Real.rpow_sub hx_pos α (1 / 2)).symm
  have hev_nn :
      ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x :=
    Filter.Eventually.of_forall fun x ↦
      div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have htend_neg : Filter.Tendsto (fun x : ℝ ↦ x ^ (α - 1 / 2)) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 - α))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    simpa [show -(1 / 2 - α) = α - 1 / 2 by ring] using hneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_neg hev_nn hev_le

/-- **Corollary 1 (real `Filter.limsup` form)**: guarded `ℝ` version under an explicit
upper-boundedness hypothesis on `A(x) * B(x) / x`. -/
theorem tendsto_min_div_sqrt_zero_real {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x))
    (hlim : Filter.limsup (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
      Filter.atTop < 1 + constC0) :
    Filter.Tendsto
      (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop (nhds 0) := by
  have hlim_ereal :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((1 + constC0 : ℝ) : EReal) := by
    rw [coe_limsup_eq_limsup_coe hb (prod_div_isCoboundedUnder A B)]
    exact EReal.coe_lt_coe_iff.mpr hlim
  exact tendsto_min_div_sqrt_zero hAB hlim_ereal

/-- **Corollary 2 (, `EReal` limsup hypothesis)**: if `A, B ⊆ ℕ` are additive
complements with `limsup_{x → ∞} A(x) * B(x) / x < 1 + C₀`, then
`max(A(x), B(x)) / √x → ∞` as `x → ∞`. -/
theorem tendsto_max_div_sqrt_atTop {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop < ((1 + constC0 : ℝ) : EReal)) :
    Filter.Tendsto
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop Filter.atTop := by
  have hmin0 := tendsto_min_div_sqrt_zero hAB hlim
  obtain ⟨c, hc⟩ := hAB.exists_linear_lower_bound
  have hmin_pos :
      ∀ᶠ x : ℝ in Filter.atTop,
        0 < 2 * ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by
    filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
      realCount_one_le_eventually hAB.nonempty_right,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hAx hBx hx1
    have hmin : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
      le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hinv :
      Filter.Tendsto
        (fun x : ℝ ↦ (2 * ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x))⁻¹)
        Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hmin_pos⟩
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hmin0
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hinv
  filter_upwards [hmin_pos, Filter.eventually_ge_atTop (max 1 (2 * (c : ℝ)))] with x hpos hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2c : 2 * (c : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hprod_ge : x / 2 ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) := by
    have := hc x
    linarith
  have hminmax :
      (min (A.realCount x : ℝ) (B.realCount x : ℝ)) *
          (max (A.realCount x : ℝ) (B.realCount x : ℝ)) =
        (A.realCount x : ℝ) * (B.realCount x : ℝ) :=
    min_mul_max _ _
  have hdiv_ge :
      1 / 2 ≤
        ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) *
          ((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have hx_ne : x ≠ 0 := by linarith
    calc
      1 / 2 = (x / 2) / x := by field_simp [hx_ne]
      _ ≤ ((A.realCount x : ℝ) * (B.realCount x : ℝ)) / x :=
          div_le_div_of_nonneg_right hprod_ge hx0
      _ = ((min (A.realCount x : ℝ) (B.realCount x : ℝ)) *
            (max (A.realCount x : ℝ) (B.realCount x : ℝ))) / (Real.sqrt x * Real.sqrt x) := by
          rw [hminmax, hsq]
      _ = ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) *
            ((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by ring
  have hu_pos : 0 < (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x := by linarith
  calc
    (2 * ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x))⁻¹
        = (1 / 2) / ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by
          ring
    _ ≤ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x := by
          rw [div_le_iff₀ hu_pos]
          linarith

/-- **Corollary 2 (real `Filter.limsup` form)**: guarded `ℝ` version under an explicit
upper-boundedness hypothesis on `A(x) * B(x) / x`. -/
theorem tendsto_max_div_sqrt_atTop_real {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x))
    (hlim : Filter.limsup (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
      Filter.atTop < 1 + constC0) :
    Filter.Tendsto
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop Filter.atTop := by
  have hlim_ereal :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((1 + constC0 : ℝ) : EReal) := by
    rw [coe_limsup_eq_limsup_coe hb (prod_div_isCoboundedUnder A B)]
    exact EReal.coe_lt_coe_iff.mpr hlim
  exact tendsto_max_div_sqrt_atTop hAB hlim_ereal

/-- **Theorem 2**: every additive complement pair `(A, B)` satisfies
`√(1 + C₀) ≤ sxValue A B`. -/
theorem sqrt_one_add_constC0_le_sxValue {A B : Set ℕ} (hAB : A.IsAdditiveComplement B) :
    ((Real.sqrt (1 + constC0) : ℝ) : EReal) ≤ sxValue A B := by
  by_cases hlt :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((1 + constC0 : ℝ) : EReal)
  · rw [sxValue_eq_top_of_tendsto_atTop (tendsto_max_div_sqrt_atTop hAB hlt)]
    exact le_top
  · have hge :
        ((1 + constC0 : ℝ) : EReal) ≤
          Filter.limsup
            (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
            Filter.atTop := not_lt.mp hlt
    by_contra hnot
    have hsx_lt : sxValue A B < ((Real.sqrt (1 + constC0) : ℝ) : EReal) := not_le.mp hnot
    have hsx_nn : 0 ≤ sxValue A B := sxValue_nonneg A B
    have hsx_ne_bot : sxValue A B ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hsx_nn)
    have hsx_ne_top : sxValue A B ≠ ⊤ :=
      ne_of_lt (lt_of_lt_of_le hsx_lt le_top)
    let r : ℝ := (sxValue A B).toReal
    have hsx_eq : sxValue A B = (r : EReal) := (EReal.coe_toReal hsx_ne_top hsx_ne_bot).symm
    have hr_nn : 0 ≤ r := by
      have : ((0 : ℝ) : EReal) ≤ (r : EReal) := hsx_eq ▸ hsx_nn
      exact EReal.coe_le_coe_iff.mp this
    let s : ℝ := Real.sqrt (1 + constC0)
    have hr_lt_s : r < s := by
      have : (r : EReal) < (s : EReal) := hsx_eq ▸ hsx_lt
      exact EReal.coe_lt_coe_iff.mp this
    let t : ℝ := (r + s) / 2
    have ht_pos : 0 < t := by dsimp only [t, s]; linarith [Real.sqrt_nonneg (1 + constC0)]
    have ht_lt_s : t < s := by dsimp only [t]; linarith
    have hs_sq : s ^ 2 = 1 + constC0 := Real.sq_sqrt (by linarith [constC0_pos])
    have ht_sq_lt : t ^ 2 < 1 + constC0 := by
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have ht_lt : t < s := ht_lt_s
      nlinarith
    have hsx_lt_t : sxValue A B < (t : EReal) := by
      rw [hsx_eq]
      exact EReal.coe_lt_coe_iff.mpr (by dsimp only [t]; linarith)
    rw [sxValue_def] at hsx_lt_t
    have hev_max :
        ∀ᶠ x : ℝ in Filter.atTop,
          (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x < t :=
      (Filter.eventually_lt_of_limsup_lt hsx_lt_t).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
    have hev_prod :
        ∀ᶠ x : ℝ in Filter.atTop,
          (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal) ≤ ((t ^ 2 : ℝ) : EReal) := by
      filter_upwards [hev_max, Filter.eventually_ge_atTop (1 : ℝ)] with x hx_max hx1
      have hx_pos : 0 < x := by linarith
      have hmax_nn : 0 ≤ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x :=
        div_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      have hsq_le :
          ((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2 ≤ t ^ 2 :=
        sq_le_sq' (by linarith) hx_max.le
      have hprod_le :
          (A.realCount x * B.realCount x : ℝ) / x ≤
            ((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2 := by
        have hA_le : (A.realCount x : ℝ) ≤ max (A.realCount x : ℝ) (B.realCount x : ℝ) :=
          le_max_left _ _
        have hB_le : (B.realCount x : ℝ) ≤ max (A.realCount x : ℝ) (B.realCount x : ℝ) :=
          le_max_right _ _
        have hmul :
            (A.realCount x : ℝ) * (B.realCount x : ℝ) ≤
              (max (A.realCount x : ℝ) (B.realCount x : ℝ)) ^ 2 := by
          rw [sq]
          exact mul_le_mul hA_le hB_le (Nat.cast_nonneg _) (le_max_of_le_left (Nat.cast_nonneg _))
        calc
          (A.realCount x * B.realCount x : ℝ) / x
              ≤ (max (A.realCount x : ℝ) (B.realCount x : ℝ)) ^ 2 / x :=
                div_le_div_of_nonneg_right hmul hx_pos.le
          _ = (max (A.realCount x : ℝ) (B.realCount x : ℝ)) ^ 2 / (Real.sqrt x) ^ 2 := by
              rw [Real.sq_sqrt hx_pos.le]
          _ = ((max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2 := (div_pow _ _ 2).symm
      exact EReal.coe_le_coe_iff.mpr (hprod_le.trans hsq_le)
    have hlimsup_le :
        Filter.limsup
          (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
          Filter.atTop ≤ ((t ^ 2 : ℝ) : EReal) :=
      Filter.limsup_le_of_le (Filter.IsCoboundedUnder.of_frequently_ge
        (Filter.Frequently.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _))) hev_prod
    have hcontr : ((1 + constC0 : ℝ) : EReal) ≤ ((t ^ 2 : ℝ) : EReal) := hge.trans hlimsup_le
    linarith [EReal.coe_le_coe_iff.mp hcontr]

/-- **Theorem 2 (real `Filter.limsup` form)**: guarded `ℝ` version when
`max(A(x), B(x)) / √x` is eventually bounded above. -/
theorem sqrt_one_add_constC0_le_limsup_real {A B : Set ℕ} (hAB : A.IsAdditiveComplement B)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)) :
    Real.sqrt (1 + constC0) ≤
      Filter.limsup
        (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop := by
  have h1 := sqrt_one_add_constC0_le_sxValue hAB
  rw [sxValue_eq_coe_limsup_of_isBoundedUnder hb] at h1
  exact EReal.coe_le_coe_iff.mp h1

/-- **Theorem 2 (explicit numerical lower bound)**: every additive complement pair `(A, B)`
satisfies `1.013565 < sxValue A B`. -/
theorem num_lt_sxValue {A B : Set ℕ} (hAB : A.IsAdditiveComplement B) :
    ((1.013565 : ℝ) : EReal) < sxValue A B :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr sqrt_one_add_constC0_bounds.1)
    (sqrt_one_add_constC0_le_sxValue hAB)

end MainTheorems

end Papers.arxiv_2210_09680
