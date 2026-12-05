module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07754.PlotkinBounds
public import Papers.arxiv_2210_07754.RandomCodingLowerBound
public import Papers.arxiv_2210_07754.ThresholdInversion

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elias–Bassalygo Bounds, Zero-Rate Thresholds, and Hashing Bounds (`arXiv:2210.07754`)

Formalizes the Elias–Bassalygo upper bounds for $q$-ary list-decoding and list-recovery, the
hashing upper-bound specialization at $p = 0$, and the exact zero-rate thresholds
(`arXiv:2210.07754`, under standard Lean axioms):

1. **Elias–Bassalygo bounds for $q$-ary list-decoding**: finite-blocklength bound
   `eb_qary_list_dec` (with `eb_qary_list_dec_of_mul_eq_nat`) and asymptotic capacity bound
   `eb_qary_list_dec_main` (with unique-inversion form `eb_qary_list_dec_main_unique`).
2. **Elias–Bassalygo bounds for list-recovery and hashing**: unconditional concave-envelope
   finite-blocklength bound `eb_list_rec_upper` (with `eb_list_rec_upper_of_mul_eq_nat`),
   asymptotic bound `eb_list_rec_main_upper` (and `eb_list_rec_main_upper_unique`), conditional
   exact bound under convexity on `[0, (q - ℓ)/q]` (`eb_list_rec_main_of_convexOn`,
   `eb_list_rec_main_of_convexOn_unique`, witnessed non-vacuous at `(4, 2, 3)` by
   `eb_list_rec_main_4_3_2`), and unconditional $(q, \ell + 1)$- and $q$-hashing bounds
   (`eb_hashing_bound`, `eb_q_hashing_bound`).
3. **Exact zero-rate thresholds**: `listDecZeroRateThreshold_eq`,
   `listDecZeroRateThreshold_eq_gQL`, `listDecZeroRateThreshold_eq_multinomial`,
   `listRecZeroRateThreshold_eq`, `listRecZeroRateThreshold_eq_gPoly`, and
   `listRecZeroRateThreshold_eq_multinomial`.

## Source correspondence

* `sec-list-dec-qary-ub.tex`:
  * `\label{thm:eb-qary-list-dec}`: `eb_qary_list_dec`,
    `eb_qary_list_dec_of_mul_eq_nat`.
* `list-dec-qary-and-list-rec.tex`:
  * `\label{cor:plotkin-pt-listdec}`:
    `listDecZeroRateThreshold_eq`, `listDecZeroRateThreshold_eq_gQL`,
    `listDecZeroRateThreshold_eq_multinomial`.
  * `\label{thm:eb-qary-list-dec-main}`: `eb_qary_list_dec_main`,
    `eb_qary_list_dec_main_unique`.
  * `\label{cor:plotkin-pt-listrec}`:
    `listRecZeroRateThreshold_eq`, `listRecZeroRateThreshold_eq_gPoly`,
    `listRecZeroRateThreshold_eq_multinomial`.
  * `\label{thm:eb-list-rec-main}`: `eb_list_rec_main_upper`,
    `eb_list_rec_main_upper_unique`, `eb_list_rec_main_of_convexOn`,
    `eb_list_rec_main_of_convexOn_unique`, `eb_list_rec_main_4_3_2`.
  * `\label{eqn:korner-marton-upper}`: `eb_q_hashing_bound`.
* `sec-list-rec-ub.tex`:
  * `\label{thm:eb-list-rec}`: `eb_list_rec_upper`,
    `eb_list_rec_upper_of_mul_eq_nat`.
  * `\label{rk:eb-hashing}`: `eb_hashing_bound`,
    `eb_q_hashing_bound`.

## Formalization Notes

1. `\label{thm:eb-qary-list-dec}` (`sec-list-dec-qary-ub.tex:408–420`) and
   `\label{thm:eb-list-rec}` (`sec-list-rec-ub.tex:177–190`) apply the integer-radius covering
   bounds to $n w_{q,L,\tau}$ and
   $n w_{q,\ell,L,\tau}$ without assuming $n w \in \mathbb{N}$ and $1 \le n w \le n - 1$;
   `eb_qary_list_dec` and `eb_list_rec_upper` record the rounded radius
   $w' = \lfloor n w_\tau \rfloor / n$ for $1 \le \lfloor n w_\tau \rfloor$, while
   `eb_qary_list_dec_of_mul_eq_nat` and `eb_list_rec_upper_of_mul_eq_nat` recover the literal
   formula when $n w_\tau \in \mathbb{N}$.
2. In `\label{thm:eb-list-rec}` (`sec-list-rec-ub.tex:187`), the net-size bound omits the `+ 1`
   term inside `(4 * lipConstG q L ℓ / (L * τ) + 1) ^ 2` and relies on convexity of `gPoly`
   (which fails for `(q, L, ℓ) = (3, 3, 2)` and `(7, 4, 3)`); `eb_list_rec_upper` and
   `eb_list_rec_main_upper` supply the unconditional `+ 1` and `thresholdUpperFun` repair, while
   `eb_list_rec_main_of_convexOn` captures the conditional bound under convexity on
   `[0, (q - ℓ)/q]` (witnessed non-vacuous by `eb_list_rec_main_4_3_2`).
-/

public section

namespace Papers.arxiv_2210_07754

open Filter Finset Function Real Set
open scoped Topology

private lemma threshold_mem_Icc_unit' {q ℓ : ℕ} (hℓq : ℓ < q) :
    ((q - ℓ : ℕ) : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq0.le,
    (div_le_one hq0).mpr (by exact_mod_cast Nat.sub_le q ℓ)⟩

private lemma threshold_lt_one' {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    ((q - ℓ : ℕ) : ℝ) / q < 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [div_lt_one hq0]
  exact_mod_cast (by omega : q - ℓ < q)

/-! ### 1. Elias–Bassalygo Bounds for $q$-ary List-Decoding -/

section ListDecodingEB

private lemma tendsto_logb_div_nat_zero (q : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.logb q (n : ℝ) / n) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    hlog_div.comp tendsto_natCast_atTop_atTop
  have heq : (fun n : ℕ ↦ Real.logb q (n : ℝ) / n) =
      fun n : ℕ ↦ (Real.log (n : ℝ) / n) / Real.log q := by
    ext n; simp only [Real.logb]; ring
  rw [heq, ← zero_div (Real.log (q : ℝ))]
  exact hnat.div_const _

private lemma tendsto_floor_mul_div_nat {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * w⌋₊ : ℝ) / n) atTop (𝓝 w) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ w - 1 / (n : ℝ)) (h := fun _ ↦ w) ?_ tendsto_const_nhds ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦ w - 1 / (n : ℝ)) atTop (𝓝 (w - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hlim
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * w)
    have hdiv : ((⌊(n : ℝ) * w⌋₊ : ℝ) + 1) / n = (⌊(n : ℝ) * w⌋₊ : ℝ) / n + 1 / n := add_div _ _ _
    have hw_lt : w < ((⌊(n : ℝ) * w⌋₊ : ℝ) + 1) / n := by
      rw [lt_div_iff₀ hn0]
      linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn0]
    exact (Nat.floor_le (mul_nonneg hn0.le hw)).trans_eq (mul_comm _ _)

/-- **Finite-blocklength Elias–Bassalygo bound for $q$-ary list-decoding**, using the rounded
covering radius `w' = ⌊n * w_tau⌋₊ / n`
for `1 ≤ ⌊n * w_tau⌋₊`. -/
theorem eb_qary_list_dec {n q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p τ w_tau : ℝ}
    (hτ0 : 0 < τ) (hw_tau : w_tau ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q))
    (hw_eq : thresholdFun q 1 L w_tau = p - τ) (hn : 1 ≤ n) (hm1 : 1 ≤ ⌊(n : ℝ) * w_tau⌋₊)
    (C : Finset (Fin n → Fin q)) (hdec : IsListDecodable p L C) :
    let w' : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
    (C.card : ℝ) ≤
      (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) ^ 2 *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1) := by
  dsimp only
  let w' : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
  have hlip : 0 < lipConstG q L 1 := lipConstG_pos le_rfl (by omega) hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hw_lt1 : w_tau < 1 := hw_tau.2.trans_lt (threshold_lt_one' le_rfl (by omega))
  have hw_Icc : w_tau ∈ Set.Icc (0 : ℝ) 1 := ⟨hw_tau.1, hw_lt1.le⟩
  have hnw_lt : (n : ℝ) * w_tau < n := by nlinarith
  have hm_lt_n : ⌊(n : ℝ) * w_tau⌋₊ < n := by
    have hfl : (⌊(n : ℝ) * w_tau⌋₊ : ℝ) ≤ (n : ℝ) * w_tau :=
      Nat.floor_le (mul_nonneg hn0.le hw_tau.1)
    exact_mod_cast hfl.trans_lt hnw_lt
  have hmn : ⌊(n : ℝ) * w_tau⌋₊ ≤ n - 1 := by omega
  obtain ⟨K, hK_pos, _, _, hK_le_raw, c, hc_cov⟩ :=
    exists_hammingCovering_real hq hn hw_Icc.1 hw_Icc.2
  have hK_le : (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
      (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1 :=
    hK_le_raw hm1 hmn
  let ε₁ : ℝ := (L : ℝ) * τ / (8 * lipConstG q L 1)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  let K₁ : ℕ := ⌊w_tau / (2 * ε₁)⌋₊ + 1
  have hK₁_le : (K₁ : ℝ) ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1 := by
    have hfloor_le : (⌊w_tau / (2 * ε₁)⌋₊ : ℝ) ≤ w_tau / (2 * ε₁) :=
      Nat.floor_le (div_nonneg hw_tau.1 (by positivity))
    have hdiv_le : w_tau / (2 * ε₁) ≤ 1 / (2 * ε₁) :=
      div_le_div_of_nonneg_right hw_Icc.2 (by positivity)
    have hinv_eq : 1 / (2 * ε₁) = 4 * lipConstG q L 1 / ((L : ℝ) * τ) := by
      dsimp only [ε₁]; field_simp [hL0.ne', hτ0.ne', hlip.ne']; ring
    push_cast [K₁]
    linarith
  let w_k : ℕ → ℝ := fun k ↦ min ((2 * (k : ℝ) + 1) * ε₁) w_tau
  have hw_k_mem : ∀ k : ℕ, w_k k ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q) := fun k ↦
    ⟨le_min (by positivity) hw_tau.1, (min_le_right _ _).trans hw_tau.2⟩
  let q_bound : ℝ := ((q - 1 : ℕ) : ℝ) / q
  let Cik : Fin K → Fin K₁ → Finset (Fin n → Fin q) := fun i k ↦
    C.filter fun x ↦
      max 0 ((n : ℝ) * (w_k k.1 - ε₁)) ≤ (hammingDist x (c i) : ℝ) ∧
      (hammingDist x (c i) : ℝ) ≤ min ((n : ℝ) * (w_k k.1 + ε₁)) ((n : ℝ) * q_bound)
  have hC_cov : C ⊆ (Finset.univ : Finset (Fin K × Fin K₁)).biUnion fun a ↦ Cik a.1 a.2 := by
    intro x hxC
    have hx_univ : x ∈ Finset.univ.biUnion fun i ↦ hammingBallReal (c i) ((n : ℝ) * w_tau) := by
      rw [← hc_cov]; exact Finset.mem_univ x
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx_univ
    have hdist_le : (hammingDist x (c i) : ℝ) ≤ (n : ℝ) * w_tau := mem_hammingBallReal.mp hxi
    let d : ℝ := (hammingDist x (c i) : ℝ) / n
    have hd_nn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hd_le : d ≤ w_tau := (div_le_iff₀ hn0).mpr (by simpa [mul_comm] using hdist_le)
    let k : ℕ := ⌊d / (2 * ε₁)⌋₊
    have hk_lt : k < K₁ := by
      have h1 : d / (2 * ε₁) ≤ w_tau / (2 * ε₁) :=
        div_le_div_of_nonneg_right hd_le (by positivity)
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)
    have hfloor_le : (k : ℝ) ≤ d / (2 * ε₁) := Nat.floor_le (div_nonneg hd_nn (by positivity))
    have hlt_floor : d / (2 * ε₁) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo_d : w_k k - ε₁ ≤ d := by
      have h1 : 2 * (k : ℝ) * ε₁ ≤ d := by
        have := mul_le_mul_of_nonneg_right hfloor_le (by positivity : 0 ≤ 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : w_k k ≤ (2 * (k : ℝ) + 1) * ε₁ := min_le_left _ _
      linarith
    have hhi_d : d ≤ w_k k + ε₁ := by
      have h1 : d < (2 * (k : ℝ) + 2) * ε₁ := by
        have := mul_lt_mul_of_pos_right hlt_floor (by positivity : 0 < 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : d ≤ w_tau + ε₁ := by linarith
      dsimp only [w_k]
      rw [min_add]
      exact le_min (by linarith) h2
    have hlo_n : max 0 ((n : ℝ) * (w_k k - ε₁)) ≤ (hammingDist x (c i) : ℝ) := by
      refine max_le (Nat.cast_nonneg _) ?_
      have := mul_le_mul_of_nonneg_left hlo_d hn0.le
      rwa [show (n : ℝ) * d = (hammingDist x (c i) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    have hhi_n : (hammingDist x (c i) : ℝ) ≤
        min ((n : ℝ) * (w_k k + ε₁)) ((n : ℝ) * q_bound) := by
      refine le_min ?_ (hdist_le.trans (mul_le_mul_of_nonneg_left hw_tau.2 hn0.le))
      have := mul_le_mul_of_nonneg_left hhi_d hn0.le
      rwa [show (n : ℝ) * d = (hammingDist x (c i) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    exact Finset.mem_biUnion.mpr
      ⟨(i, ⟨k, hk_lt⟩), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxC, hlo_n, hhi_n⟩⟩
  let M : ℕ := hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ)
  have hslice_lt : ∀ (i : Fin K) (k : Fin K₁), (Cik i k).card < M := by
    intro i k
    obtain ⟨perm, hperm⟩ := exists_coordPerm_hammingWtDistinguished (by omega : 1 ≤ q) (c i)
    let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight perm
    let C' : Finset (Fin n → Fin q) := (Cik i k).image fun x j ↦ perm j (x j)
    have hcard_eq : C'.card = (Cik i k).card :=
      Finset.card_image_of_injective _
        (show Function.Injective (fun (x : Fin n → Fin q) j ↦ perm j (x j)) from e.injective)
    have hw_k_le : w_k k.1 ≤ w_tau := min_le_right _ _
    have hthr_le : thresholdFun q 1 L (w_k k.1) + τ ≤ p := by
      have hm := monotoneOn_thresholdFun q 1 L le_rfl (by omega)
        (hw_k_mem k.1) hw_tau hw_k_le
      linarith [hw_eq]
    have hdec' : IsListDecodable (thresholdFun q 1 L (w_k k.1) + τ) L C' :=
      ((hdec.subset (Finset.filter_subset _ C)).image_coordPerm perm).anti hthr_le
    have hwt' : ∀ y ∈ C',
        max 0 ((n : ℝ) * (w_k k.1 - ε₁)) ≤ (hammingWtDistinguished y : ℝ) ∧
        (hammingWtDistinguished y : ℝ) ≤
          min ((n : ℝ) * (w_k k.1 + ε₁)) ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / q)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hperm x]
      exact (Finset.mem_filter.mp hx).2
    have hlt := plotkin_list_dec_qary hq hL (hw_k_mem k.1) hτ0 hε₁_pos le_rfl C' hdec' hwt'
    have hw_k_Icc : w_k k.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hw_k_mem k.1).1, (hw_k_mem k.1).2.trans (threshold_mem_Icc_unit' (by omega : 1 < q)).2⟩
    have hmono : hypergraphRamseyNum (plotkinColorNum q L τ) L
        (plotkinApproxM0 q 1 L (w_k k.1) τ ε₁) ≤ M :=
      hypergraphRamseyNum_mono
        (plotkinApproxM0_le_plotkinUnconstrM0 le_rfl (by omega) (by omega) hlip hw_k_Icc hτ0)
    rw [← hcard_eq]
    exact hlt.trans_le hmono
  have hsum_le : (C.card : ℝ) ≤ ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ) := by
    have hnat : C.card ≤ ∑ a : Fin K × Fin K₁, (Cik a.1 a.2).card :=
      (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_le_M : ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ) ≤
      (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := by
    calc ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ)
      _ ≤ ∑ _a : Fin K × Fin K₁, (M : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by exact_mod_cast (hslice_lt a.1 a.2).le
      _ = (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  let B₁ : ℝ := 4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1
  have hB₁_ge : 1 ≤ B₁ := by
    have hnn : 0 ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) := by positivity
    dsimp only [B₁]; linarith
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hK₁_sq : (K₁ : ℝ) ≤ (q : ℝ) * B₁ ^ 2 := by
    have h1 : (K₁ : ℝ) ≤ B₁ := hK₁_le
    have h2 : B₁ ≤ B₁ ^ 2 := by nlinarith
    have h3 : B₁ ^ 2 ≤ (q : ℝ) * B₁ ^ 2 := le_mul_of_one_le_left (by positivity) hq_ge
    exact h1.trans (h2.trans h3)
  have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hK_rhs_nn : 0 ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
      (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1 := by
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    positivity
  calc (C.card : ℝ)
    _ ≤ (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := hsum_le.trans hsum_le_M
    _ ≤ ((q : ℝ) * B₁ ^ 2) * (M : ℝ) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁_sq hM_nn) hK_nn
    _ ≤ (q : ℝ) * B₁ ^ 2 * (M : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)

/-- Exact-radius specialization of `eb_qary_list_dec` when `(n : ℝ) * w_tau` is an integer
`m ≥ 1`. -/
theorem eb_qary_list_dec_of_mul_eq_nat {n m q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p τ w_tau : ℝ}
    (hτ0 : 0 < τ) (hw_tau : w_tau ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q))
    (hw_eq : thresholdFun q 1 L w_tau = p - τ) (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm_eq : (n : ℝ) * w_tau = m) (C : Finset (Fin n → Fin q)) (hdec : IsListDecodable p L C) :
    (C.card : ℝ) ≤
      (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) ^ 2 *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w_tau * (1 - w_tau)) *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w_tau)) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hfl : ⌊(n : ℝ) * w_tau⌋₊ = m := by rw [hm_eq, Nat.floor_natCast]
  have hw' : (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n = w_tau := by
    rw [hfl, ← hm_eq, mul_div_cancel_left₀ _ hn0]
  have h := eb_qary_list_dec hq hL hτ0 hw_tau hw_eq hn (hfl ▸ hm1) C hdec
  dsimp only at h
  rwa [hw'] at h

/-- **Elias–Bassalygo upper bound on $q$-ary list-decoding capacity**: for `2 ≤ q`, `2 ≤ L`, `0
≤ p < thresholdVal q 1 L`, and
`w_star ∈ [0, (q - 1)/q]` satisfying `thresholdFun q 1 L w_star = p`,
`listDecCapacity q L p ≤ 1 - Real.qaryEntropyBase q w_star`. -/
theorem eb_qary_list_dec_main {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p w_star : ℝ}
    (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q 1 L)
    (hw : w_star ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q))
    (hw_eq : thresholdFun q 1 L w_star = p) :
    listDecCapacity q L p ≤ 1 - Real.qaryEntropyBase q w_star := by
  have hpos_case : ∀ {p' w' : ℝ}, 0 < p' → p' < thresholdVal q 1 L →
      w' ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q) → thresholdFun q 1 L w' = p' →
      listDecCapacity q L p' ≤ 1 - Real.qaryEntropyBase q w' := by
    intro p' w' hp'0 _ hw' hw'_eq
    have hw'_pos : 0 < w' := by
      rcases hw'.1.eq_or_lt with hw0 | hpos
      · have h0 : thresholdFun q 1 L 0 = 0 := thresholdFun_zero_eq le_rfl (by omega) (by omega)
        rw [hw0, hw'_eq] at h0
        linarith
      · exact hpos
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (Real.qaryEntropyBase q) w' :=
      (Real.qaryEntropyBase_continuous q).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let w_tau : ℝ := max (w' / 2) (w' - δ / 2)
    have hw_tau_pos : 0 < w_tau := lt_of_lt_of_le (half_pos hw'_pos) (le_max_left _ _)
    have hw_tau_lt : w_tau < w' := max_lt (half_lt_self hw'_pos) (by linarith)
    have hw_tau_mem : w_tau ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q) :=
      ⟨hw_tau_pos.le, hw_tau_lt.le.trans hw'.2⟩
    have hw_tau_dist : dist w_tau w' < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw_tau_lt), neg_sub]
      have hge : w' - δ / 2 ≤ w_tau := le_max_right _ _
      linarith
    have hH_ub : 1 - Real.qaryEntropyBase q w_tau < 1 - Real.qaryEntropyBase q w' + ε := by
      have habs := hδ hw_tau_dist
      rw [Real.dist_eq, abs_lt] at habs
      linarith
    let τ : ℝ := p' - thresholdFun q 1 L w_tau
    have hτ_pos : 0 < τ := by
      have hmono := strictMonoOn_thresholdFun (q := q) (ℓ := 1) (L := L) le_rfl (by omega)
        (by omega) hw_tau_mem hw' hw_tau_lt
      dsimp only [τ]
      linarith
    have hw_tau_eq : thresholdFun q 1 L w_tau = p' - τ := by dsimp only [τ]; ring
    let A : ℝ := (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) ^ 2 *
      (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ)
    have hM0_pos : 1 ≤ plotkinUnconstrM0 q 1 L τ := by
      have hthr_nn : 0 ≤ thresholdVal q 1 L := by
        rw [thresholdVal_def]
        exact thresholdFun_nonneg le_rfl (by omega) (by omega)
          (threshold_mem_Icc_unit' (by omega))
      have hrhs : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
          (8 * thresholdVal q 1 L / τ + 2) + 1 := by
        have hnn : 0 ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q 1 L / τ + 2) := by
          positivity
        linarith
      have hceil : (1 : ℝ) ≤ (plotkinUnconstrM0 q 1 L τ : ℝ) := by
        rw [plotkinUnconstrM0_def]
        exact hrhs.trans ((le_max_right _ _).trans (Nat.le_ceil _))
      exact_mod_cast hceil
    have hM_pos : 1 ≤ hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) :=
      hypergraphRamseyNum_pos (one_le_plotkinColorNum q L τ) hM0_pos
    have hA_ge : 1 ≤ A := by
      have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have hlip_nn : 0 ≤ lipConstG q L 1 := lipConstG_nonneg q L 1
      have hB_ge : 1 ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1 := by
        have : 0 ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) := by positivity
        linarith
      have hM_ge : (1 : ℝ) ≤
          (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ) := by
        exact_mod_cast hM_pos
      have h1 : (1 : ℝ) ≤ (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) ^ 2 := by
        nlinarith
      dsimp only [A]
      nlinarith
    let K_const : ℝ := A * (8 * Real.log q + 1)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (0 : ℝ) < q := by positivity
    have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
    have hK_const_ge : 1 ≤ K_const := by
      dsimp only [K_const]
      nlinarith
    let upperSeq : ℕ → ℝ := fun n ↦
      Real.logb q K_const / n + 2 * (Real.logb q (n : ℝ) / n) +
        (1 - Real.qaryEntropyBase q ((⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n))
    have hlim : Tendsto upperSeq atTop (𝓝 (1 - Real.qaryEntropyBase q w_tau)) := by
      have ht1 : Tendsto (fun n : ℕ ↦ Real.logb q K_const / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb q (n : ℝ) / n)) atTop (𝓝 0) := by
        simpa using (tendsto_logb_div_nat_zero q).const_mul 2
      have ht3 : Tendsto (fun n : ℕ ↦ 1 - Real.qaryEntropyBase q ((⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n))
          atTop (𝓝 (1 - Real.qaryEntropyBase q w_tau)) :=
        tendsto_const_nhds.sub
          ((Real.qaryEntropyBase_continuous q).continuousAt.tendsto.comp
            (tendsto_floor_mul_div_nat hw_tau_pos.le))
      have hadd := (ht1.add ht2).add ht3
      simpa [upperSeq] using hadd
    have hev_bound : ∀ᶠ n : ℕ in atTop,
        maxListDecRate q L n p' ≤ upperSeq n := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / w_tau)
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hN₀_le : (N₀ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
      have hnw_ge1 : (1 : ℝ) ≤ (n : ℝ) * w_tau := by
        have h1 : 1 / w_tau < (n : ℝ) := hN₀.trans_le hN₀_le
        rw [div_lt_iff₀ hw_tau_pos] at h1
        linarith
      have hm1 : 1 ≤ ⌊(n : ℝ) * w_tau⌋₊ := Nat.le_floor (by exact_mod_cast hnw_ge1)
      rw [maxListDecRate_le_iff (by omega) hL]
      intro C hC hdec
      have heb := eb_qary_list_dec hq hL hτ_pos hw_tau_mem hw_tau_eq hn1 hm1 C hdec
      dsimp only at heb
      let wn : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
      have hwn0 : 0 ≤ wn := div_nonneg (Nat.cast_nonneg _) hn0.le
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hwn1 : wn ≤ 1 := by
        dsimp only [wn]
        rw [div_le_one hn0]
        exact (Nat.floor_le (by positivity)).trans
          (mul_le_of_le_one_right hn0.le
            (hw_tau_mem.2.trans (threshold_lt_one' le_rfl (by omega : 1 < q)).le))
      have hprod_le : wn * (1 - wn) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.mpr hwn1) hwn1).trans (sub_le_self 1 hwn0)
      have h8n_ge1 : (1 : ℝ) ≤ 8 * (n : ℝ) := by linarith only [hn1_real]
      have hsqrt_le : Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤ 8 * (n : ℝ) := by
        have h1 : 8 * (n : ℝ) * wn * (1 - wn) ≤ 8 * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 8 * (n : ℝ))
          linarith only [this]
        have h2 : Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤ Real.sqrt (8 * (n : ℝ)) :=
          Real.sqrt_le_sqrt h1
        have h3 : Real.sqrt (8 * (n : ℝ)) ≤ 8 * (n : ℝ) := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity,
            (le_mul_of_one_le_left (by positivity : 0 ≤ 8 * (n : ℝ)) h8n_ge1).trans_eq
              (pow_two _).symm⟩
        exact h2.trans h3
      have hH_le1 : Real.qaryEntropyBase q wn ≤ 1 := Real.qaryEntropyBase_le_one hq hwn0 hwn1
      have hrpow_ge1 : 1 ≤ (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) :=
        Real.one_le_rpow hq1.le (mul_nonneg hn0.le (sub_nonneg.mpr hH_le1))
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hn1_real 2
      have h1_le_term : 1 ≤ (n : ℝ) ^ 2 *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) :=
        one_le_mul_of_one_le_of_one_le hn2_ge1 hrpow_ge1
      have hcov_ub :
          (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) + 1 ≤
            (8 * Real.log q + 1) * (n : ℝ) ^ 2 *
              (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by
        have hterm1 : (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤
            8 * Real.log q * (n : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hn0.le hlogq_pos.le)).trans_eq (by ring)
        have hrpow_nn : 0 ≤ (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by positivity
        have hmul1 := mul_le_mul_of_nonneg_right hterm1 hrpow_nn
        calc (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) + 1
          _ ≤ 8 * Real.log q * (n : ℝ) ^ 2 *
                (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) +
              (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) :=
            add_le_add hmul1 h1_le_term
          _ = (8 * Real.log q + 1) * (n : ℝ) ^ 2 *
                (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by ring
      have hA_nn : 0 ≤ A := by linarith only [hA_ge]
      have hC_ub : (C.card : ℝ) ≤
          K_const * (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by
        calc (C.card : ℝ)
          _ ≤ A * ((n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) + 1) := heb
          _ ≤ A * ((8 * Real.log q + 1) * (n : ℝ) ^ 2 *
              (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn))) :=
              mul_le_mul_of_nonneg_left hcov_ub hA_nn
          _ = K_const * (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by
              dsimp only [K_const]; ring
      have hlogC : Real.logb q (C.card : ℝ) ≤
          Real.logb q K_const + 2 * Real.logb q (n : ℝ) +
            (n : ℝ) * (1 - Real.qaryEntropyBase q wn) := by
        have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
        have hK_pos : 0 < K_const := by linarith
        have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have hrpow_pos :
            0 < (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q wn)) := by positivity
        have hlog := Real.logb_le_logb_of_le hq1 hC_pos hC_ub
        rw [Real.logb_mul (mul_pos hK_pos hn2_pos).ne' hrpow_pos.ne',
          Real.logb_mul hK_pos.ne' hn2_pos.ne', Real.logb_pow,
          Real.logb_rpow hq0 hq1.ne'] at hlog
        simpa [Nat.cast_ofNat] using hlog
      rw [codeRate_def, div_le_iff₀ hn0]
      calc Real.logb q (C.card : ℝ)
        _ ≤ Real.logb q K_const + 2 * Real.logb q (n : ℝ) +
            (n : ℝ) * (1 - Real.qaryEntropyBase q wn) := hlogC
        _ = upperSeq n * n := by
            dsimp only [upperSeq, wn]; field_simp [hn0.ne']
    have hcap_le_tau : listDecCapacity q L p' ≤ 1 - Real.qaryEntropyBase q w_tau := by
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hev_eps : ∀ᶠ n : ℕ in atTop,
          maxListDecRate q L n p' ≤ (1 - Real.qaryEntropyBase q w_tau) + ε' := by
        have h1 := hlim.eventually (Iic_mem_nhds (by linarith :
          1 - Real.qaryEntropyBase q w_tau < 1 - Real.qaryEntropyBase q w_tau + ε'))
        filter_upwards [hev_bound, h1] with n hn1 hn2
        exact hn1.trans hn2
      exact listDecCapacity_le_of_eventually_le (by omega) hL hev_eps
    linarith [hcap_le_tau, hH_ub]
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hw0_eq : w_star = 0 := by
      have h0 : thresholdFun q 1 L 0 = 0 := thresholdFun_zero_eq le_rfl (by omega) (by omega)
      exact (strictMonoOn_thresholdFun (q := q) (ℓ := 1) (L := L)
        le_rfl (by omega) (by omega)).injOn
        hw ⟨le_rfl, (threshold_mem_Icc_unit' (by omega : 1 < q)).1⟩ (hw_eq.trans h0.symm)
    rw [hw0_eq, Real.qaryEntropyBase_zero, sub_zero, ← listRecCapacity_one_eq_listDecCapacity]
    exact listRecCapacity_le_one hq hL 1 0
  · exact hpos_case hp_pos hp_lt hw hw_eq

/-- Paper-quantifier existence-and-uniqueness formulation of `\label{thm:eb-qary-list-dec-main}`:
for all `2 ≤ q`, `2 ≤ L`, and `0 ≤ p < thresholdVal q 1 L`, there exists a unique
`w_star ∈ [0, (q - 1)/q]` with `thresholdFun q 1 L w_star = p`, and it satisfies
`listDecCapacity q L p ≤ 1 - Real.qaryEntropyBase q w_star`. -/
theorem eb_qary_list_dec_main_unique {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p : ℝ}
    (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q 1 L) :
    ∃! w_star, w_star ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q) ∧
      thresholdFun q 1 L w_star = p ∧
      listDecCapacity q L p ≤ 1 - Real.qaryEntropyBase q w_star := by
  obtain ⟨w, hw, hw_u⟩ :=
    existsUnique_thresholdFun_eq (q := q) (ℓ := 1) (L := L) le_rfl (by omega) hL ⟨hp0, hp_lt.le⟩
  exact ⟨w, ⟨hw.1, hw.2, eb_qary_list_dec_main hq hL hp0 hp_lt hw.1 hw.2⟩,
    fun w' hw' ↦ hw_u w' ⟨hw'.1, hw'.2.1⟩⟩

end ListDecodingEB

/-! ### 2. Elias–Bassalygo Bounds for List-Recovery and Hashing -/

section ListRecoveryEB

/-- **Unconditional finite-blocklength Elias–Bassalygo bound for list-recovery**
(`\label{thm:eb-list-rec}`, repaired with `+ 1`, `thresholdUpperFun`, and rounded covering radius
`w' = ⌊n * w_tau⌋₊ / n` for `1 ≤ ⌊n * w_tau⌋₊`). -/
theorem eb_list_rec_upper {n q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {p τ w_tau : ℝ} (hτ0 : 0 < τ)
    (hw_tau : w_tau ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q))
    (hw_eq : thresholdUpperFun q ℓ L w_tau = p - τ) (hn : 1 ≤ n) (hm1 : 1 ≤ ⌊(n : ℝ) * w_tau⌋₊)
    (C : Finset (Fin n → Fin q)) (hrec : IsListRecoverable p ℓ L C) :
    let w' : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
    (C.card : ℝ) ≤
      (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) ^ 2 *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w')) + 1) := by
  dsimp only
  let w' : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
  have hL2 : 2 ≤ L := by omega
  have hlip : 0 < lipConstG q L ℓ := lipConstG_pos hℓ1 hℓq hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hw_lt1 : w_tau < 1 := hw_tau.2.trans_lt (threshold_lt_one' hℓ1 hℓq)
  have hw_Icc : w_tau ∈ Set.Icc (0 : ℝ) 1 := ⟨hw_tau.1, hw_lt1.le⟩
  have hnw_lt : (n : ℝ) * w_tau < n := by nlinarith
  have hm_lt_n : ⌊(n : ℝ) * w_tau⌋₊ < n := by
    have hfl : (⌊(n : ℝ) * w_tau⌋₊ : ℝ) ≤ (n : ℝ) * w_tau :=
      Nat.floor_le (mul_nonneg hn0.le hw_tau.1)
    exact_mod_cast hfl.trans_lt hnw_lt
  have hmn : ⌊(n : ℝ) * w_tau⌋₊ ≤ n - 1 := by omega
  obtain ⟨K, hK_pos, _, _, hK_le_raw, Y, hY_cov⟩ :=
    exists_listRecCovering_real hq hℓ1 hℓq hn hw_Icc.1 hw_Icc.2
  have hK_le : (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
      (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w')) + 1 :=
    hK_le_raw hm1 hmn
  let ε₁ : ℝ := (L : ℝ) * τ / (8 * lipConstG q L ℓ)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  let K₁ : ℕ := ⌊w_tau / (2 * ε₁)⌋₊ + 1
  have hK₁_le : (K₁ : ℝ) ≤ 4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1 := by
    have hfloor_le : (⌊w_tau / (2 * ε₁)⌋₊ : ℝ) ≤ w_tau / (2 * ε₁) :=
      Nat.floor_le (div_nonneg hw_tau.1 (by positivity))
    have hdiv_le : w_tau / (2 * ε₁) ≤ 1 / (2 * ε₁) :=
      div_le_div_of_nonneg_right hw_Icc.2 (by positivity)
    have hinv_eq : 1 / (2 * ε₁) = 4 * lipConstG q L ℓ / ((L : ℝ) * τ) := by
      dsimp only [ε₁]; field_simp [hL0.ne', hτ0.ne', hlip.ne']; ring
    push_cast [K₁]
    linarith
  let w_k : ℕ → ℝ := fun k ↦ min ((2 * (k : ℝ) + 1) * ε₁) w_tau
  have hw_k_mem : ∀ k : ℕ, w_k k ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) := fun k ↦
    ⟨le_min (by positivity) hw_tau.1, (min_le_right _ _).trans hw_tau.2⟩
  let Cik : Fin K → Fin K₁ → Finset (Fin n → Fin q) := fun i k ↦
    C.filter fun x ↦
      (n : ℝ) * (w_k k.1 - ε₁) ≤ (listRecDist x (Y i) : ℝ) ∧
      (listRecDist x (Y i) : ℝ) ≤ (n : ℝ) * (w_k k.1 + ε₁)
  have hC_cov : C ⊆ (Finset.univ : Finset (Fin K × Fin K₁)).biUnion fun a ↦ Cik a.1 a.2 := by
    intro x hxC
    have hx_univ : x ∈ Finset.univ.biUnion fun i ↦ listRecBallReal (Y i) ((n : ℝ) * w_tau) := by
      rw [← hY_cov]; exact Finset.mem_univ x
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx_univ
    have hdist_le : (listRecDist x (Y i) : ℝ) ≤ (n : ℝ) * w_tau := mem_listRecBallReal.mp hxi
    let d : ℝ := (listRecDist x (Y i) : ℝ) / n
    have hd_nn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hd_le : d ≤ w_tau := (div_le_iff₀ hn0).mpr (by simpa [mul_comm] using hdist_le)
    let k : ℕ := ⌊d / (2 * ε₁)⌋₊
    have hk_lt : k < K₁ := by
      have h1 : d / (2 * ε₁) ≤ w_tau / (2 * ε₁) :=
        div_le_div_of_nonneg_right hd_le (by positivity)
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)
    have hfloor_le : (k : ℝ) ≤ d / (2 * ε₁) := Nat.floor_le (div_nonneg hd_nn (by positivity))
    have hlt_floor : d / (2 * ε₁) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo_d : w_k k - ε₁ ≤ d := by
      have h1 : 2 * (k : ℝ) * ε₁ ≤ d := by
        have := mul_le_mul_of_nonneg_right hfloor_le (by positivity : 0 ≤ 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : w_k k ≤ (2 * (k : ℝ) + 1) * ε₁ := min_le_left _ _
      linarith
    have hhi_d : d ≤ w_k k + ε₁ := by
      have h1 : d < (2 * (k : ℝ) + 2) * ε₁ := by
        have := mul_lt_mul_of_pos_right hlt_floor (by positivity : 0 < 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : d ≤ w_tau + ε₁ := by linarith
      dsimp only [w_k]
      rw [min_add]
      exact le_min (by linarith) h2
    have hlo_n : (n : ℝ) * (w_k k - ε₁) ≤ (listRecDist x (Y i) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlo_d hn0.le
      rwa [show (n : ℝ) * d = (listRecDist x (Y i) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    have hhi_n : (listRecDist x (Y i) : ℝ) ≤ (n : ℝ) * (w_k k + ε₁) := by
      have := mul_le_mul_of_nonneg_left hhi_d hn0.le
      rwa [show (n : ℝ) * d = (listRecDist x (Y i) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    exact Finset.mem_biUnion.mpr
      ⟨(i, ⟨k, hk_lt⟩), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxC, hlo_n, hhi_n⟩⟩
  let M : ℕ := hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ)
  have hslice_lt : ∀ (i : Fin K) (k : Fin K₁), (Cik i k).card < M := by
    intro i k
    obtain ⟨perm, hperm⟩ := exists_coordPerm_listRecWt hℓq.le (Y i)
    let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight perm
    let C' : Finset (Fin n → Fin q) := (Cik i k).image fun x j ↦ perm j (x j)
    have hcard_eq : C'.card = (Cik i k).card :=
      Finset.card_image_of_injective _
        (show Function.Injective (fun (x : Fin n → Fin q) j ↦ perm j (x j)) from e.injective)
    have hw_k_le : w_k k.1 ≤ w_tau := min_le_right _ _
    have hthr_le : thresholdUpperFun q ℓ L (w_k k.1) + τ ≤ p := by
      have hm := monotoneOn_thresholdUpperFun q ℓ L hℓ1 hℓq (hw_k_mem k.1) hw_tau hw_k_le
      linarith [hw_eq]
    have hrec' : IsListRecoverable (thresholdUpperFun q ℓ L (w_k k.1) + τ) ℓ L C' :=
      ((hrec.subset (Finset.filter_subset _ C)).image_coordPerm perm).anti hthr_le
    have hwt' : ∀ y ∈ C',
        (n : ℝ) * (w_k k.1 - ε₁) ≤ (listRecWt ℓ y : ℝ) ∧
        (listRecWt ℓ y : ℝ) ≤ (n : ℝ) * (w_k k.1 + ε₁) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hperm x]
      exact (Finset.mem_filter.mp hx).2
    have hw_k_Icc : w_k k.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hw_k_mem k.1).1, (hw_k_mem k.1).2.trans (threshold_mem_Icc_unit' hℓq).2⟩
    have hlt := plotkin_list_rec_upper hq hℓ1 hℓq hL2 hw_k_Icc hτ0 hε₁_pos le_rfl C' hrec' hwt'
    have hmono : hypergraphRamseyNum (plotkinColorNum q L τ) L
        (plotkinApproxUpperM0 q ℓ L (w_k k.1) τ ε₁) ≤ M :=
      hypergraphRamseyNum_mono
        (plotkinApproxUpperM0_le_plotkinUnconstrM0 hℓ1 hℓq (by omega) hlip hw_k_Icc hτ0)
    rw [← hcard_eq]
    exact hlt.trans_le hmono
  have hsum_le : (C.card : ℝ) ≤ ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ) := by
    have hnat : C.card ≤ ∑ a : Fin K × Fin K₁, (Cik a.1 a.2).card :=
      (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_le_M : ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ) ≤
      (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := by
    calc ∑ a : Fin K × Fin K₁, ((Cik a.1 a.2).card : ℝ)
      _ ≤ ∑ _a : Fin K × Fin K₁, (M : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by exact_mod_cast (hslice_lt a.1 a.2).le
      _ = (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  let B₁ : ℝ := 4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1
  have hB₁_ge : 1 ≤ B₁ := by
    have hnn : 0 ≤ 4 * lipConstG q L ℓ / ((L : ℝ) * τ) := by positivity
    dsimp only [B₁]; linarith
  have hK₁_sq : (K₁ : ℝ) ≤ B₁ ^ 2 := by
    have h1 : (K₁ : ℝ) ≤ B₁ := hK₁_le
    have h2 : B₁ ≤ B₁ ^ 2 := by nlinarith
    exact h1.trans h2
  have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hK_rhs_nn : 0 ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
      (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w')) + 1 := by
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    positivity
  calc (C.card : ℝ)
    _ ≤ (K₁ : ℝ) * (M : ℝ) * (K : ℝ) := hsum_le.trans hsum_le_M
    _ ≤ B₁ ^ 2 * (M : ℝ) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁_sq hM_nn) hK_nn
    _ ≤ B₁ ^ 2 * (M : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w')) + 1) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)

/-- Exact-radius specialization of `eb_list_rec_upper` when `(n : ℝ) * w_tau` is an integer
`m ≥ 1`. -/
theorem eb_list_rec_upper_of_mul_eq_nat {n m q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) {p τ w_tau : ℝ} (hτ0 : 0 < τ)
    (hw_tau : w_tau ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q))
    (hw_eq : thresholdUpperFun q ℓ L w_tau = p - τ) (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm_eq : (n : ℝ) * w_tau = m) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable p ℓ L C) :
    (C.card : ℝ) ≤
      (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) ^ 2 *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ) *
        ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w_tau * (1 - w_tau)) *
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w_tau)) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hfl : ⌊(n : ℝ) * w_tau⌋₊ = m := by rw [hm_eq, Nat.floor_natCast]
  have hw' : (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n = w_tau := by
    rw [hfl, ← hm_eq, mul_div_cancel_left₀ _ hn0]
  have h := eb_list_rec_upper hq hℓ1 hℓq hL hτ0 hw_tau hw_eq hn (hfl ▸ hm1) C hrec
  dsimp only at h
  rwa [hw'] at h

private lemma listRecCapacity_zero_le {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 2 ≤ L) :
    listRecCapacity q ℓ L 0 ≤ 1 - Real.logb q (ℓ : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hℓ0 : (0 : ℝ) < ℓ := by positivity
  have hL1 : 1 ≤ L - 1 := by omega
  have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hL1
  have hlim : Tendsto
      (fun n : ℕ ↦ Real.logb q ((L - 1 : ℕ) : ℝ) / n + (1 - Real.logb q (ℓ : ℝ)))
      atTop (𝓝 (1 - Real.logb q (ℓ : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.logb q ((L - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h0.add tendsto_const_nhds
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_eps : ∀ᶠ n : ℕ in atTop,
      maxListRecRate q ℓ L n 0 ≤ (1 - Real.logb q (ℓ : ℝ)) + ε := by
    have h1 := hlim.eventually (Iic_mem_nhds (by linarith :
      1 - Real.logb q (ℓ : ℝ) < (1 - Real.logb q (ℓ : ℝ)) + ε))
    filter_upwards [Filter.eventually_ge_atTop 1, h1] with n hn1 hle_eps
    refine le_trans ?_ hle_eps
    rw [maxListRecRate_le_iff (by omega) hL]
    intro C hC hrec
    let I := Fin n → {S : Finset (Fin q) // S.card = ℓ}
    have hI_nonempty : Nonempty I := ⟨stdListRecTuple n q ℓ hℓq⟩
    have hI_pos : 0 < Fintype.card I := Fintype.card_pos
    have hball_le : ∀ Y : I, (C ∩ listRecBall Y 0).card ≤ L - 1 := fun Y ↦ by
      have hY := isListRecoverable_iff.mp hrec Y
      rw [mul_zero, ← Nat.cast_zero, listRecBallReal_natCast] at hY
      omega
    have hsum_ub : ∑ Y : I, (C ∩ listRecBall Y 0).card ≤ Fintype.card I * (L - 1) := by
      calc ∑ Y : I, (C ∩ listRecBall Y 0).card
        _ ≤ ∑ _Y : I, (L - 1) := Finset.sum_le_sum fun Y _ ↦ hball_le Y
        _ = Fintype.card I * (L - 1) := by simp
    have hswap : ∑ Y : I, (C ∩ listRecBall Y 0).card =
        ∑ x ∈ C, (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y 0).card := by
      have hLHS : ∀ Y : I, (C ∩ listRecBall Y 0).card =
          ∑ x ∈ C, if x ∈ listRecBall Y 0 then 1 else 0 := fun Y ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      simp_rw [hLHS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    have hvol0 : listRecBallVolume n q ℓ 0 = ℓ ^ n := by
      rw [listRecBallVolume_def]
      simp
    have hmul_eq : C.card * (Fintype.card I * ℓ ^ n) ≤ Fintype.card I * (L - 1) * q ^ n := by
      calc C.card * (Fintype.card I * ℓ ^ n)
        _ = ∑ _x ∈ C, Fintype.card I * listRecBallVolume n q ℓ 0 := by
            rw [hvol0, Finset.sum_const, smul_eq_mul]
        _ = ∑ x ∈ C, (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y 0).card * q ^ n := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact (card_listRecCenters_eq hℓq (Nat.zero_le n) x).symm
        _ = (∑ x ∈ C, (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y 0).card) * q ^ n := by
            rw [Finset.sum_mul]
        _ = (∑ Y : I, (C ∩ listRecBall Y 0).card) * q ^ n := by rw [← hswap]
        _ ≤ Fintype.card I * (L - 1) * q ^ n := Nat.mul_le_mul_right (q ^ n) hsum_ub
    have hcard_mul : C.card * ℓ ^ n ≤ (L - 1) * q ^ n := by
      have hmul_eq' : Fintype.card I * (C.card * ℓ ^ n) ≤ Fintype.card I * ((L - 1) * q ^ n) := by
        calc Fintype.card I * (C.card * ℓ ^ n)
          _ = C.card * (Fintype.card I * ℓ ^ n) := by ring
          _ ≤ Fintype.card I * (L - 1) * q ^ n := hmul_eq
          _ = Fintype.card I * ((L - 1) * q ^ n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_eq' hI_pos
    have hreal_le : (C.card : ℝ) * (ℓ : ℝ) ^ n ≤ ((L - 1 : ℕ) : ℝ) * (q : ℝ) ^ n := by
      exact_mod_cast hcard_mul
    have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    have hlog := Real.logb_le_logb_of_le hq1 (mul_pos hC_pos (pow_pos hℓ0 n)) hreal_le
    rw [Real.logb_mul hC_pos.ne' (pow_ne_zero n hℓ0.ne'),
      Real.logb_mul hL1_pos.ne' (pow_ne_zero n hq0.ne'),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
    have hn0 : (0 : ℝ) < n := by positivity
    rw [codeRate_def, div_le_iff₀ hn0]
    calc Real.logb q (C.card : ℝ)
      _ ≤ Real.logb q ((L - 1 : ℕ) : ℝ) + (n : ℝ) - (n : ℝ) * Real.logb q (ℓ : ℝ) := by
          linarith
      _ = (Real.logb q ((L - 1 : ℕ) : ℝ) / n + (1 - Real.logb q (ℓ : ℝ))) * n := by
          field_simp [hn0.ne']; ring
  exact listRecCapacity_le_of_eventually_le (by omega) hL hev_eps

/-- **Unconditional Elias–Bassalygo upper bound on list-recovery capacity**
(`\label{thm:eb-list-rec-main}` envelope repair): holds for all `2 ≤ q`, `1 ≤ ℓ < q`,
`ℓ + 1 ≤ L`, and `0 ≤ p < thresholdVal q ℓ L`, where `w_upper ∈ [0, (q - ℓ)/q]` satisfies
`thresholdUpperFun q ℓ L w_upper = p`. -/
theorem eb_list_rec_main_upper {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {p w_upper : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q ℓ L)
    (hw : w_upper ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q))
    (hw_eq : thresholdUpperFun q ℓ L w_upper = p) :
    listRecCapacity q ℓ L p ≤ 1 - listRecEntropyBase q ℓ w_upper := by
  have hL2 : 2 ≤ L := by omega
  have hpos_case : ∀ {p' w' : ℝ}, 0 < p' → p' < thresholdVal q ℓ L →
      w' ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) → thresholdUpperFun q ℓ L w' = p' →
      listRecCapacity q ℓ L p' ≤ 1 - listRecEntropyBase q ℓ w' := by
    intro p' w' hp'0 _ hw' hw'_eq
    have hw'_pos : 0 < w' := by
      rcases hw'.1.eq_or_lt with hw0 | hpos
      · have h0 : thresholdUpperFun q ℓ L 0 = 0 :=
          thresholdUpperFun_zero_eq hℓ1 hℓq.le (by omega)
        rw [hw0, hw'_eq] at h0
        linarith
      · exact hpos
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (listRecEntropyBase q ℓ) w' :=
      (continuous_listRecEntropyBase q ℓ).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let w_tau : ℝ := max (w' / 2) (w' - δ / 2)
    have hw_tau_pos : 0 < w_tau := lt_of_lt_of_le (half_pos hw'_pos) (le_max_left _ _)
    have hw_tau_lt : w_tau < w' := max_lt (half_lt_self hw'_pos) (by linarith)
    have hw_tau_mem : w_tau ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) :=
      ⟨hw_tau_pos.le, hw_tau_lt.le.trans hw'.2⟩
    have hw_tau_dist : dist w_tau w' < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw_tau_lt), neg_sub]
      have hge : w' - δ / 2 ≤ w_tau := le_max_right _ _
      linarith
    have hH_ub : 1 - listRecEntropyBase q ℓ w_tau < 1 - listRecEntropyBase q ℓ w' + ε := by
      have habs := hδ hw_tau_dist
      rw [Real.dist_eq, abs_lt] at habs
      linarith
    let τ : ℝ := p' - thresholdUpperFun q ℓ L w_tau
    have hτ_pos : 0 < τ := by
      have hmono := strictMonoOn_thresholdUpperFun hℓ1 hℓq hL hw_tau_mem hw' hw_tau_lt
      dsimp only [τ]
      linarith
    have hw_tau_eq : thresholdUpperFun q ℓ L w_tau = p' - τ := by dsimp only [τ]; ring
    let A : ℝ := (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) ^ 2 *
      (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ)
    have hM0_pos : 1 ≤ plotkinUnconstrM0 q ℓ L τ := by
      have hthr_nn : 0 ≤ thresholdVal q ℓ L := by
        rw [thresholdVal_def]
        exact thresholdFun_nonneg hℓ1 hℓq (by omega) (threshold_mem_Icc_unit' hℓq)
      have hrhs : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
          (8 * thresholdVal q ℓ L / τ + 2) + 1 := by
        have hnn : 0 ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q ℓ L / τ + 2) := by
          positivity
        linarith
      have hceil : (1 : ℝ) ≤ (plotkinUnconstrM0 q ℓ L τ : ℝ) := by
        rw [plotkinUnconstrM0_def]
        exact hrhs.trans ((le_max_right _ _).trans (Nat.le_ceil _))
      exact_mod_cast hceil
    have hM_pos : 1 ≤ hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) :=
      hypergraphRamseyNum_pos (one_le_plotkinColorNum q L τ) hM0_pos
    have hA_ge : 1 ≤ A := by
      have hlip_nn : 0 ≤ lipConstG q L ℓ := lipConstG_nonneg q L ℓ
      have hB_ge : 1 ≤ 4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1 := by
        have : 0 ≤ 4 * lipConstG q L ℓ / ((L : ℝ) * τ) := by positivity
        linarith
      have hM_ge : (1 : ℝ) ≤
          (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ) := by
        exact_mod_cast hM_pos
      have h1 : (1 : ℝ) ≤ (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) ^ 2 := by nlinarith
      dsimp only [A]
      nlinarith
    let K_const : ℝ := A * (8 * Real.log q + 1)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (0 : ℝ) < q := by positivity
    have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
    have hK_const_ge : 1 ≤ K_const := by
      dsimp only [K_const]
      nlinarith
    let upperSeq : ℕ → ℝ := fun n ↦
      Real.logb q K_const / n + 2 * (Real.logb q (n : ℝ) / n) +
        (1 - listRecEntropyBase q ℓ ((⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n))
    have hlim : Tendsto upperSeq atTop (𝓝 (1 - listRecEntropyBase q ℓ w_tau)) := by
      have ht1 : Tendsto (fun n : ℕ ↦ Real.logb q K_const / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb q (n : ℝ) / n)) atTop (𝓝 0) := by
        simpa using (tendsto_logb_div_nat_zero q).const_mul 2
      have ht3 : Tendsto
          (fun n : ℕ ↦ 1 - listRecEntropyBase q ℓ ((⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n))
          atTop (𝓝 (1 - listRecEntropyBase q ℓ w_tau)) :=
        tendsto_const_nhds.sub
          ((continuous_listRecEntropyBase q ℓ).continuousAt.tendsto.comp
            (tendsto_floor_mul_div_nat hw_tau_pos.le))
      have hadd := (ht1.add ht2).add ht3
      simpa [upperSeq] using hadd
    have hev_bound : ∀ᶠ n : ℕ in atTop,
        maxListRecRate q ℓ L n p' ≤ upperSeq n := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / w_tau)
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hN₀_le : (N₀ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
      have hnw_ge1 : (1 : ℝ) ≤ (n : ℝ) * w_tau := by
        have h1 : 1 / w_tau < (n : ℝ) := hN₀.trans_le hN₀_le
        rw [div_lt_iff₀ hw_tau_pos] at h1
        linarith
      have hm1 : 1 ≤ ⌊(n : ℝ) * w_tau⌋₊ := Nat.le_floor (by exact_mod_cast hnw_ge1)
      rw [maxListRecRate_le_iff (by omega) hL2]
      intro C hC hrec
      have heb := eb_list_rec_upper hq hℓ1 hℓq hL hτ_pos hw_tau_mem hw_tau_eq hn1 hm1 C hrec
      dsimp only at heb
      let wn : ℝ := (⌊(n : ℝ) * w_tau⌋₊ : ℝ) / n
      have hwn0 : 0 ≤ wn := div_nonneg (Nat.cast_nonneg _) hn0.le
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hwn1 : wn ≤ 1 := by
        dsimp only [wn]
        rw [div_le_one hn0]
        exact (Nat.floor_le (by positivity)).trans
          (mul_le_of_le_one_right hn0.le (hw_tau_mem.2.trans (threshold_lt_one' hℓ1 hℓq).le))
      have hprod_le : wn * (1 - wn) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.mpr hwn1) hwn1).trans (sub_le_self 1 hwn0)
      have h8n_ge1 : (1 : ℝ) ≤ 8 * (n : ℝ) := by linarith only [hn1_real]
      have hsqrt_le : Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤ 8 * (n : ℝ) := by
        have h1 : 8 * (n : ℝ) * wn * (1 - wn) ≤ 8 * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 8 * (n : ℝ))
          linarith only [this]
        have h2 : Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤ Real.sqrt (8 * (n : ℝ)) :=
          Real.sqrt_le_sqrt h1
        have h3 : Real.sqrt (8 * (n : ℝ)) ≤ 8 * (n : ℝ) := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity,
            (le_mul_of_one_le_left (by positivity : 0 ≤ 8 * (n : ℝ)) h8n_ge1).trans_eq
              (pow_two _).symm⟩
        exact h2.trans h3
      have hH_le1 : listRecEntropyBase q ℓ wn ≤ 1 :=
        listRecEntropyBase_le_one hq hℓ1 hℓq ⟨hwn0, hwn1⟩
      have hrpow_ge1 : 1 ≤ (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) :=
        Real.one_le_rpow hq1.le (mul_nonneg hn0.le (sub_nonneg.mpr hH_le1))
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hn1_real 2
      have h1_le_term : 1 ≤ (n : ℝ) ^ 2 *
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) :=
        one_le_mul_of_one_le_of_one_le hn2_ge1 hrpow_ge1
      have hcov_ub :
          (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) + 1 ≤
            (8 * Real.log q + 1) * (n : ℝ) ^ 2 *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by
        have hterm1 : (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) ≤
            8 * Real.log q * (n : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hn0.le hlogq_pos.le)).trans_eq (by ring)
        have hrpow_nn : 0 ≤ (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by positivity
        have hmul1 := mul_le_mul_of_nonneg_right hterm1 hrpow_nn
        calc (n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) + 1
          _ ≤ 8 * Real.log q * (n : ℝ) ^ 2 *
                (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) +
              (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) :=
            add_le_add hmul1 h1_le_term
          _ = (8 * Real.log q + 1) * (n : ℝ) ^ 2 *
                (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by ring
      have hA_nn : 0 ≤ A := by linarith only [hA_ge]
      have hC_ub : (C.card : ℝ) ≤
          K_const * (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by
        calc (C.card : ℝ)
          _ ≤ A * ((n : ℝ) * Real.log q * Real.sqrt (8 * (n : ℝ) * wn * (1 - wn)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) + 1) := heb
          _ ≤ A * ((8 * Real.log q + 1) * (n : ℝ) ^ 2 *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn))) :=
              mul_le_mul_of_nonneg_left hcov_ub hA_nn
          _ = K_const * (n : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by
              dsimp only [K_const]; ring
      have hlogC : Real.logb q (C.card : ℝ) ≤
          Real.logb q K_const + 2 * Real.logb q (n : ℝ) +
            (n : ℝ) * (1 - listRecEntropyBase q ℓ wn) := by
        have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
        have hK_pos : 0 < K_const := by linarith
        have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have hrpow_pos :
            0 < (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ wn)) := by positivity
        have hlog := Real.logb_le_logb_of_le hq1 hC_pos hC_ub
        rw [Real.logb_mul (mul_pos hK_pos hn2_pos).ne' hrpow_pos.ne',
          Real.logb_mul hK_pos.ne' hn2_pos.ne', Real.logb_pow,
          Real.logb_rpow hq0 hq1.ne'] at hlog
        simpa [Nat.cast_ofNat] using hlog
      rw [codeRate_def, div_le_iff₀ hn0]
      calc Real.logb q (C.card : ℝ)
        _ ≤ Real.logb q K_const + 2 * Real.logb q (n : ℝ) +
            (n : ℝ) * (1 - listRecEntropyBase q ℓ wn) := hlogC
        _ = upperSeq n * n := by
            dsimp only [upperSeq, wn]; field_simp [hn0.ne']
    have hcap_le_tau : listRecCapacity q ℓ L p' ≤ 1 - listRecEntropyBase q ℓ w_tau := by
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hev_eps : ∀ᶠ n : ℕ in atTop,
          maxListRecRate q ℓ L n p' ≤ (1 - listRecEntropyBase q ℓ w_tau) + ε' := by
        have h1 := hlim.eventually (Iic_mem_nhds (by linarith :
          1 - listRecEntropyBase q ℓ w_tau < 1 - listRecEntropyBase q ℓ w_tau + ε'))
        filter_upwards [hev_bound, h1] with n hn1 hn2
        exact hn1.trans hn2
      exact listRecCapacity_le_of_eventually_le (by omega) hL2 hev_eps
    linarith [hcap_le_tau, hH_ub]
  rcases hp0.eq_or_lt with rfl | hp_pos
  · have hw0_eq : w_upper = 0 := by
      have h0 : thresholdUpperFun q ℓ L 0 = 0 :=
        thresholdUpperFun_zero_eq hℓ1 hℓq.le (by omega)
      exact (strictMonoOn_thresholdUpperFun hℓ1 hℓq hL).injOn
        hw ⟨le_rfl, (threshold_mem_Icc_unit' hℓq).1⟩ (hw_eq.trans h0.symm)
    rw [hw0_eq, listRecEntropyBase_zero]
    exact listRecCapacity_zero_le hq hℓ1 hℓq.le hL2
  · exact hpos_case hp_pos hp_lt hw hw_eq

/-- Under convexity of `gPoly q L ℓ` on `[0, (q - ℓ)/q]`, `gPolyLowerEnv q L ℓ` coincides with
`gPoly q L ℓ` on `[0, (q - ℓ)/q]` (`1 ≤ ℓ < q`). -/
theorem gPolyLowerEnv_eq_gPoly_of_convexOn {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) (gPoly q L ℓ))
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) :
    gPolyLowerEnv q L ℓ w = gPoly q L ℓ w := by
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hw₀ := threshold_mem_Icc_unit' hℓq
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hw₀.2⟩
  let h : ℝ → ℝ := fun t ↦ gPoly q L ℓ (min t w₀)
  have hmin_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, min t w₀ ∈ Set.Icc (0 : ℝ) w₀ := fun t ht ↦
    ⟨le_min ht.1 hw₀.1, min_le_right t w₀⟩
  have h_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb_mem := convex_Icc (0 : ℝ) w₀ (hmin_mem x hx) (hmin_mem y hy) ha hb hab
    have hmin_ge : a * min x w₀ + b * min y w₀ ≤ min (a * x + b * y) w₀ := le_min
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) hcomb_mem.2
    have hanti := antitoneOn_gPoly q L ℓ hℓ1 hℓq hcomb_mem
      (hmin_mem (a * x + b * y) (convex_Icc (0 : ℝ) 1 hx hy ha hb hab)) hmin_ge
    have hcv := hconv.2 (hmin_mem x hx) (hmin_mem y hy) ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    exact hanti.trans hcv
  have h_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ gPoly q L ℓ t := fun t ht ↦ by
    dsimp only [h]
    rcases le_total t w₀ with htw | hwt
    · rw [min_eq_left htw]
    · rw [min_eq_right hwt]; exact gPoly_threshold_le hℓ1 hℓq ht
  have hminor : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) h :=
    (Convex.isConvexMinorantOf_of_convex (convex_Icc (0 : ℝ) 1)).mpr
      ((Convex.isConvexMinorantOn_def (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) h).mpr ⟨h_conv, h_le⟩)
  have hle_env := Convex.le_convexEnvelopeOf_of_mem hminor
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ hw_Icc)
  rw [← gPolyLowerEnv_apply] at hle_env
  have hhw : h w = gPoly q L ℓ w := by dsimp only [h]; rw [min_eq_left hw.2]
  rw [hhw] at hle_env
  exact le_antisymm (gPolyLowerEnv_le_gPoly q L ℓ hw_Icc) hle_env

/-- Under convexity of `gPoly q L ℓ` on `[0, (q - ℓ)/q]`, `thresholdUpperFun q ℓ L` coincides
with `thresholdFun q ℓ L` on `[0, (q - ℓ)/q]` (`1 ≤ ℓ < q`). -/
theorem thresholdUpperFun_eq_thresholdFun_of_convexOn {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) (gPoly q L ℓ))
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) :
    thresholdUpperFun q ℓ L w = thresholdFun q ℓ L w := by
  rw [thresholdUpperFun_def, thresholdFun_def,
    gPolyLowerEnv_eq_gPoly_of_convexOn hℓ1 hℓq hconv hw]

/-- **Conditional exact Elias–Bassalygo bound for list-recovery**: under `ConvexOn ℝ (Set.Icc 0
((q - ℓ)/q)) (gPoly q L ℓ)`,
for `0 ≤ p < thresholdVal q ℓ L` and `w_star ∈ [0, (q - ℓ)/q]` with
`thresholdFun q ℓ L w_star = p`, `listRecCapacity q ℓ L p ≤ 1 - listRecEntropyBase q ℓ w_star`. -/
theorem eb_list_rec_main_of_convexOn {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) (gPoly q L ℓ))
    {p w_star : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q ℓ L)
    (hw : w_star ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q))
    (hw_eq : thresholdFun q ℓ L w_star = p) :
    listRecCapacity q ℓ L p ≤ 1 - listRecEntropyBase q ℓ w_star := by
  have hw_upper : thresholdUpperFun q ℓ L w_star = p :=
    (thresholdUpperFun_eq_thresholdFun_of_convexOn hℓ1 hℓq hconv hw).trans hw_eq
  exact eb_list_rec_main_upper hq hℓ1 hℓq hL hp0 hp_lt hw hw_upper

/-- Paper-quantifier existence-and-uniqueness formulation of `\label{thm:eb-list-rec-main}`
(unconditional envelope bound via `thresholdUpperFun`). -/
theorem eb_list_rec_main_upper_unique {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q ℓ L) :
    ∃! w_upper, w_upper ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) ∧
      thresholdUpperFun q ℓ L w_upper = p ∧
      listRecCapacity q ℓ L p ≤ 1 - listRecEntropyBase q ℓ w_upper := by
  obtain ⟨w, hw, hw_u⟩ :=
    existsUnique_thresholdUpperFun_eq (q := q) (ℓ := ℓ) (L := L) hℓ1 hℓq hL ⟨hp0, hp_lt.le⟩
  exact ⟨w, ⟨hw.1, hw.2, eb_list_rec_main_upper hq hℓ1 hℓq hL hp0 hp_lt hw.1 hw.2⟩,
    fun w' hw' ↦ hw_u w' ⟨hw'.1, hw'.2.1⟩⟩

/-- Paper-quantifier existence-and-uniqueness formulation of `\label{thm:eb-list-rec-main}`
under `ConvexOn ℝ (Set.Icc 0 ((q - ℓ)/q)) (gPoly q L ℓ)`. -/
theorem eb_list_rec_main_of_convexOn_unique {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q)) (gPoly q L ℓ))
    {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < thresholdVal q ℓ L) :
    ∃! w_star, w_star ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) ∧
      thresholdFun q ℓ L w_star = p ∧
      listRecCapacity q ℓ L p ≤ 1 - listRecEntropyBase q ℓ w_star := by
  obtain ⟨w, hw, hw_u⟩ :=
    existsUnique_thresholdFun_eq (q := q) (ℓ := ℓ) (L := L) hℓ1 hℓq hL ⟨hp0, hp_lt.le⟩
  exact ⟨w, ⟨hw.1, hw.2, eb_list_rec_main_of_convexOn hq hℓ1 hℓq hL hconv hp0 hp_lt hw.1 hw.2⟩,
    fun w' hw' ↦ hw_u w' ⟨hw'.1, hw'.2.1⟩⟩

private lemma ellPlur_two_fin4 (a b c : Fin 4) :
    ellPlur 2 ![a, b, c] = if a ≠ b ∧ a ≠ c ∧ b ≠ c then 2 else 3 := by
  split_ifs with h
  · have hinj : Function.Injective ![a, b, c] := fun i j hij ↦ by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 => exact absurd hij h.1
      | 0, 2 => exact absurd hij h.2.1
      | 1, 0 => exact absurd hij.symm h.1
      | 1, 2 => exact absurd hij h.2.2
      | 2, 0 => exact absurd hij.symm h.2.1
      | 2, 1 => exact absurd hij.symm h.2.2
    have hsc : ∀ d : Fin 4, symbolCount ![a, b, c] d ≤ 1 := fun d ↦ by
      rw [symbolCount_apply, Finset.card_le_one]
      exact fun _ hi _ hj ↦
        hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    rw [ellPlur_def]
    apply le_antisymm
    · rw [topSum_def]
      refine Finset.sup_le fun S hS ↦ (Finset.sum_le_sum fun d _ ↦ hsc d).trans_eq ?_
      simp [(Finset.mem_powersetCard.mp hS).2]
    · have ha1 : 1 ≤ symbolCount ![a, b, c] a := by
        rw [symbolCount_apply, Finset.one_le_card]
        exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      have hb1 : 1 ≤ symbolCount ![a, b, c] b := by
        rw [symbolCount_apply, Finset.one_le_card]
        exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl⟩⟩
      have hsum2 : 2 ≤ ∑ d ∈ ({a, b} : Finset (Fin 4)), symbolCount ![a, b, c] d := by
        rw [Finset.sum_pair h.1]; omega
      exact hsum2.trans (sum_le_topSum (Finset.card_pair h.1) _)
  · have hsupp : (Finset.univ.filter fun d : Fin 4 ↦ symbolCount ![a, b, c] d ≠ 0).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun d : Fin 4 ↦ symbolCount ![a, b, c] d ≠ 0) ⊆
          {a, b, c} := fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
          Finset.card_ne_zero] at hd
        obtain ⟨i, hi⟩ := hd
        have hid := (Finset.mem_filter.mp hi).2
        subst d
        match i with
        | 0 => simp
        | 1 => simp
        | 2 => simp
      have hcard3 : ({a, b, c} : Finset (Fin 4)).card ≤ 2 := by
        by_cases hab : a = b
        · subst hab
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})]
          exact (Finset.card_insert_le a {c}).trans (by simp)
        · by_cases hac : a = c
          · subst hac
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
            exact (Finset.card_insert_le b {a}).trans (by simp)
          · have hbc : b = c := by tauto
            subst hbc
            rw [Finset.pair_eq_singleton]
            exact (Finset.card_insert_le a {b}).trans (by simp)
      exact (Finset.card_le_card hsub).trans hcard3
    rw [ellPlur_def, topSum_eq_sum_of_card_le (by omega) _ hsupp, sum_symbolCount]

private lemma thresholdVal_4_2_3_eq : thresholdVal 4 2 3 = 1 / 8 := by
  rw [thresholdVal_def, thresholdFun_def]
  have hhalf : (((4 - 2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have hdist : ∀ a : Fin 4, twoBlockDist 4 2 (1 / 2) a = 1 / 4 := fun a ↦ by
    rw [twoBlockDist_apply]; split_ifs <;> norm_num
  have hg : gPoly 4 3 2 (1 / 2) = 21 / 8 := by
    rw [gPoly_def, fPoly_def]
    have hprod : ∀ x : Fin 3 → Fin 4,
        (∏ i : Fin 3, twoBlockDist 4 2 (1 / 2) (x i)) = (1 / 64 : ℝ) := fun x ↦ by
      simp_rw [hdist]; norm_num
    simp_rw [hprod, ← Finset.sum_mul, ← Nat.cast_sum]
    have hsum : (∑ x : Fin 3 → Fin 4, ellPlur 2 x) = 168 := by
      let e : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
        ⟨fun x ↦ (x 0, x 1, x 2), fun p ↦ ![p.1, p.2.1, p.2.2],
          fun x ↦ funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl,
          fun ⟨_, _, _⟩ ↦ rfl⟩
      rw [← Fintype.sum_equiv e.symm (fun p ↦ ellPlur 2 ![p.1, p.2.1, p.2.2]) (ellPlur 2)
        (fun _ ↦ rfl)]
      simp_rw [ellPlur_two_fin4]
      decide
    rw [hsum]; norm_num
  rw [hhalf, hg]; norm_num

/-- Unconditional joint-hypothesis witness showing non-vacuity of
`eb_list_rec_main_of_convexOn_unique` (and `eb_list_rec_main_of_convexOn`) at
`(q, ℓ, L) = (4, 2, 3)` and `p = 1/16 < 1/8 = thresholdVal 4 2 3`. -/
theorem eb_list_rec_main_4_3_2 :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (((4 - 2 : ℕ) : ℝ) / 4)) (gPoly 4 3 2) ∧
      (1 / 16 : ℝ) < thresholdVal 4 2 3 ∧
      ∃! w_star, w_star ∈ Set.Icc (0 : ℝ) (((4 - 2 : ℕ) : ℝ) / 4) ∧
        thresholdFun 4 2 3 w_star = 1 / 16 ∧
        listRecCapacity 4 2 3 (1 / 16) ≤ 1 - listRecEntropyBase 4 2 w_star := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (((4 - 2 : ℕ) : ℝ) / 4)) (gPoly 4 3 2) :=
    convexOn_gPoly_4_3_2.subset
      (Set.Icc_subset_Icc_right (threshold_mem_Icc_unit' (by omega)).2) (convex_Icc _ _)
  have hp_lt : (1 / 16 : ℝ) < thresholdVal 4 2 3 := by
    rw [thresholdVal_4_2_3_eq]; norm_num
  exact ⟨hconv, hp_lt, eb_list_rec_main_of_convexOn_unique (q := 4) (ℓ := 2) (L := 3)
    (by omega) (by omega) (by omega) (by omega) hconv (by norm_num) hp_lt⟩

/-- **Unconditional $(q, \ell + 1)$-hashing capacity upper bound**:
specializing `eb_list_rec_main_upper` to `p = 0`, `L = ℓ + 1`, and `w_upper = 0` yields
`listRecCapacity q ℓ (ℓ + 1) 0 ≤ 1 - Real.logb q (ℓ : ℝ)` for all `2 ≤ q`, `1 ≤ ℓ < q`. -/
theorem eb_hashing_bound {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    listRecCapacity q ℓ (ℓ + 1) 0 ≤ 1 - Real.logb q (ℓ : ℝ) := by
  have hthr_pos : 0 < thresholdVal q ℓ (ℓ + 1) := by
    have hL0 : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
    rw [thresholdVal_def, thresholdFun_def, sub_pos, div_lt_one hL0]
    exact gPoly_threshold_lt_L hℓ1 hℓq le_rfl
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) :=
    ⟨le_rfl, (threshold_mem_Icc_unit' hℓq).1⟩
  have h := eb_list_rec_main_upper hq hℓ1 hℓq le_rfl le_rfl hthr_pos h0_mem
    (thresholdUpperFun_zero_eq hℓ1 hℓq.le (by omega))
  simpa using h

/-- **Unconditional $q$-hashing upper bound**: setting `ℓ = q - 1` yields the Körner–Marton bound
`listRecCapacity q (q - 1) q 0 ≤ Real.logb q (q / (q - 1))` for all `2 ≤ q`. -/
theorem eb_q_hashing_bound {q : ℕ} (hq : 2 ≤ q) :
    listRecCapacity q (q - 1) q 0 ≤ Real.logb q ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  have h := eb_hashing_bound (q := q) (ℓ := q - 1) hq (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have heq : 1 - Real.logb q ((q - 1 : ℕ) : ℝ) = Real.logb q ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    rw [Real.logb_div hq0.ne' hqm1_pos.ne', Real.logb_self_eq_one hq1]
  exact h.trans_eq heq

end ListRecoveryEB

/-! ### 3. Exact Zero-Rate Thresholds -/

section ZeroRateThresholds

/-- **Exact zero-rate threshold for $q$-ary list-decoding**:
`listDecZeroRateThreshold q L = thresholdVal q 1 L` for all `2 ≤ q`, `2 ≤ L`. -/
theorem listDecZeroRateThreshold_eq {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    listDecZeroRateThreshold q L = thresholdVal q 1 L :=
  le_antisymm (listDecZeroRateThreshold_le_thresholdVal hq hL)
    (thresholdVal_one_le_listDecZeroRateThreshold hq hL)

/-- Profile formula for `listDecZeroRateThreshold q L`. -/
theorem listDecZeroRateThreshold_eq_gQL {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    listDecZeroRateThreshold q L = 1 - gQL q L (((q - 1 : ℕ) : ℝ) / q) / L := by
  rw [listDecZeroRateThreshold_eq hq hL, thresholdVal_def, thresholdFun_def, gQL_eq_gPoly]

/-- Multinomial formula for `listDecZeroRateThreshold q L`. -/
theorem listDecZeroRateThreshold_eq_multinomial {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    listDecZeroRateThreshold q L =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (1 - ((Finset.univ.sup a : ℕ) : ℝ) / L) := by
  rw [listDecZeroRateThreshold_eq hq hL, thresholdVal_eq_multinomial le_rfl (by omega) (by omega)]
  simp only [topSum_one_eq_sup]

/-- **Exact zero-rate threshold for list-recovery**:
`listRecZeroRateThreshold q ℓ L = thresholdVal q ℓ L` for all `2 ≤ q`, `1 ≤ ℓ < q`, `2 ≤ L`. -/
theorem listRecZeroRateThreshold_eq {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) :
    listRecZeroRateThreshold q ℓ L = thresholdVal q ℓ L :=
  le_antisymm (listRecZeroRateThreshold_le_thresholdVal hq hℓ1 hℓq hL)
    (thresholdVal_le_listRecZeroRateThreshold hq hℓ1 hℓq hL)

/-- Profile formula for `listRecZeroRateThreshold q ℓ L`. -/
theorem listRecZeroRateThreshold_eq_gPoly {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) :
    listRecZeroRateThreshold q ℓ L = 1 - gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) / L := by
  rw [listRecZeroRateThreshold_eq hq hℓ1 hℓq hL, thresholdVal_def, thresholdFun_def]

/-- Multinomial formula for `listRecZeroRateThreshold q ℓ L`. -/
theorem listRecZeroRateThreshold_eq_multinomial {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : 2 ≤ L) :
    listRecZeroRateThreshold q ℓ L =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (1 - (topSum ℓ a : ℝ) / L) := by
  rw [listRecZeroRateThreshold_eq hq hℓ1 hℓq hL,
    thresholdVal_eq_multinomial hℓ1 hℓq.le (by omega)]

end ZeroRateThresholds

end Papers.arxiv_2210_07754
