module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.AdamsDavisonContinuants
public import PaperLib.Algebra.ContinuedFractions.PurePeriodic

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Galois Theorem on Reversed Periodic Continuants (`(\ref{Formule1})`)

Proves Galois's theorem on reversed continuant denominator ratios `q_{n+1} / q_n` for reduced
quadratic irrationals `α` (`1 < α`, `-1 < α* < 0`) with pure period `H ≥ 1`, deduces the exact
periodic `limsup` formula `limsup_{n → ∞} q_{n+1} / q_n = max(β₁, …, β_H)`, and specializes
to two-periodic quadratic irrationals `[c; d, c, d, …]`.

## Main declarations

- `Papers.arxiv_2202_10738.quadNorm`: norm `α * α*` of a real quadratic irrational.
- `Papers.arxiv_2202_10738.galoisBeta`: periodic reversed-continuant limit sequence `β_{n+1}`.
- `Papers.arxiv_2202_10738.tendsto_adDen_div_pred_sub_galoisBeta`: asymptotic approximation
  `q_{m+1} / q_m - β_{m+2} → 0`.
- `Papers.arxiv_2202_10738.tendsto_adDen_mul_period_div`: Galois's theorem `(\ref{Formule1})`:
  `lim_{k → ∞} q_{k H} / q_{k H - 1} = -1 / α* = -α / N(α)`.
- `Papers.arxiv_2202_10738.limsup_adDen_succ_div_eq_max`: exact `limsup` formula over one
  pure period.
- `Papers.arxiv_2202_10738.twoPeriodic_quad_and_beta`: two-periodic specialization `[c; d, …]`.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1880-1923`).

## Formalization Notes

None for `(\ref{Formule1})` or the reduced-quadratic `limsup` evaluation.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Topology

/-! ### Galois Theorem on reversed periodic continuants (`(\ref{Formule1})`) -/

/-- Norm `N(α) = α * α*` of a real quadratic irrational `α`. -/
noncomputable def quadNorm {α : ℝ} (hqi : Real.IsQuadraticIrrational α) : ℝ := α * hqi.conj

/-- Definitional formula for `quadNorm`. -/
theorem quadNorm_def {α : ℝ} (hqi : Real.IsQuadraticIrrational α) :
    quadNorm hqi = α * hqi.conj := by rfl

/-- The norm `quadNorm hqi` of a quadratic irrational is nonzero. -/
theorem quadNorm_ne_zero {α : ℝ} (hqi : Real.IsQuadraticIrrational α) : quadNorm hqi ≠ 0 :=
  mul_ne_zero hqi.ne_zero hqi.isQuadraticIrrational_conj.ne_zero

/-- The `0`-indexed Galois reversed-continuant limit sequence `β_{n+1}`. -/
noncomputable def galoisBeta {α : ℝ} (hqi : Real.IsQuadraticIrrational α) : ℕ → ℝ
  | 0 => -(hqi.conj)⁻¹
  | n + 1 => (Dynamics.cfPartQuot α n : ℝ) + (galoisBeta hqi n)⁻¹

/-- Definitional formula for `galoisBeta`. -/
theorem galoisBeta_def {α : ℝ} (hqi : Real.IsQuadraticIrrational α) (n : ℕ) :
    galoisBeta hqi n = match n with
      | 0 => -(hqi.conj)⁻¹
      | k + 1 => (Dynamics.cfPartQuot α k : ℝ) + (galoisBeta hqi k)⁻¹ := by cases n <;> rfl

/-- Base value `galoisBeta hqi 0 = -(hqi.conj)⁻¹`. -/
@[simp, grind =]
theorem galoisBeta_zero {α : ℝ} (hqi : Real.IsQuadraticIrrational α) :
    galoisBeta hqi 0 = -(hqi.conj)⁻¹ := by rfl

/-- Step recurrence for `galoisBeta`. -/
@[simp, grind =]
theorem galoisBeta_succ {α : ℝ} (hqi : Real.IsQuadraticIrrational α) (n : ℕ) :
    galoisBeta hqi (n + 1) = (Dynamics.cfPartQuot α n : ℝ) + (galoisBeta hqi n)⁻¹ := by rfl

/-- Norm identity `galoisBeta hqi 0 = -α / quadNorm hqi`. -/
theorem galoisBeta_eq_neg_div_quadNorm {α : ℝ} (hqi : Real.IsQuadraticIrrational α) :
    galoisBeta hqi 0 = -α / quadNorm hqi := by
  rw [galoisBeta_zero, quadNorm_def]
  field_simp [hqi.ne_zero, hqi.isQuadraticIrrational_conj.ne_zero]

/-- Exact conjugate formula `galoisBeta hqi n = -((hqi.cfIter n).conj)⁻¹` for all `n : ℕ`. -/
theorem galoisBeta_eq_neg_inv_conj_cfIter {α : ℝ} (hqi : Real.IsQuadraticIrrational α) (n : ℕ) :
    galoisBeta hqi n = -((hqi.cfIter n).conj)⁻¹ := by
  induction n with
  | zero =>
    rw [galoisBeta_zero]
    exact congrArg (fun x ↦ -x⁻¹)
      (Real.IsQuadraticIrrational.conj_eq_of_eq _ _ (Dynamics.cfIter_zero α).symm)
  | succ k ih =>
    rw [galoisBeta_succ, ih, hqi.conj_cfIter_step k, one_div, inv_inv, inv_neg, inv_inv]; ring

/-- Pure periodicity of `galoisBeta` when `α` is purely `H`-periodic. -/
theorem galoisBeta_add_period {α : ℝ} (hqi : Real.IsQuadraticIrrational α) {H : ℕ}
    (hper : Real.IsPurelyPeriodicWith α H) (n : ℕ) :
    galoisBeta hqi (n + H) = galoisBeta hqi n := by
  rw [galoisBeta_eq_neg_inv_conj_cfIter, galoisBeta_eq_neg_inv_conj_cfIter,
    Real.IsQuadraticIrrational.conj_eq_of_eq (hqi.cfIter (n + H)) (hqi.cfIter n)
      (hper.cfIter_add_period n)]

private lemma adDigit_succ_eq_cfPartQuot {α : ℝ} (hirr : Irrational α) (h1 : 1 < α) (n : ℕ) :
    (adDigit α (n + 1) : ℝ) = (Dynamics.cfPartQuot α n : ℝ) := by
  have hpos : 0 < α⁻¹ := inv_pos.mpr (zero_lt_one.trans h1)
  have hmem : α⁻¹ ∈ Set.Ico (0 : ℝ) 1 := ⟨hpos.le, inv_lt_one_of_one_lt₀ h1⟩
  have hdig : adDigit α (n + 1) = Dynamics.cfPartQuotNat α⁻¹ (n + 1) := by
    rw [adDigit_def, Int.fract_eq_self.mpr hmem, GenContFract.cfDigit_eq_cfPartQuotNat hmem n]
  have hcf : Dynamics.cfPartQuot α⁻¹ (n + 1) = Dynamics.cfPartQuot α n := by
    rw [Dynamics.cfPartQuot_def, Dynamics.cfPartQuot_def,
      PaperLib.Dynamics.cfIter_succ_eq_one_div hpos hmem.2 n, one_div, inv_inv]
  have h1_le : (1 : ℤ) ≤ Dynamics.cfPartQuot α n := by
    cases n with
    | zero => exact Int.le_floor.mpr (by exact_mod_cast h1.le)
    | succ k => exact Dynamics.one_le_cfPartQuot_succ hirr k
  rw [hdig, Dynamics.cfPartQuotNat_def, hcf, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

private lemma galoisBeta_pos_of_reduced {α : ℝ} (hqi : Real.IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < hqi.conj) (hhi : hqi.conj < 0) (n : ℕ) :
    1 < galoisBeta hqi n := by
  induction n with
  | zero => rw [galoisBeta_zero, ← inv_neg]; exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  | succ k ih =>
    rw [galoisBeta_succ]
    have hc : (1 : ℝ) ≤ (Dynamics.cfPartQuot α k : ℝ) := by
      rw [← adDigit_succ_eq_cfPartQuot hqi.irrational h1 k]
      exact_mod_cast one_le_adDigit_succ hqi.irrational k
    linarith [inv_pos.mpr (zero_lt_one.trans ih)]

private lemma galoisBeta_eq_add_finEvalTail {α : ℝ} (hqi : Real.IsQuadraticIrrational α)
    (h1 : 1 < α) (m : ℕ) :
    galoisBeta hqi (m + 1) = (adDigit α (m + 1) : ℝ) +
      GenContFract.finEvalTail
        (((List.range m).map fun i ↦ (adDigit α (m - i) : ℝ)) ++ [galoisBeta hqi 0]) := by
  induction m with
  | zero => simp [adDigit_succ_eq_cfPartQuot hqi.irrational h1 0, GenContFract.gaussBranch_eq_inv]
  | succ k ih =>
    have hcons : ((List.range (k + 1)).map fun i ↦ (adDigit α (k + 1 - i) : ℝ)) ++
          [galoisBeta hqi 0] = (adDigit α (k + 1) : ℝ) ::
          (((List.range k).map fun i ↦ (adDigit α (k - i) : ℝ)) ++ [galoisBeta hqi 0]) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      congr 2
      exact List.map_congr_left fun i _ ↦ by
        dsimp only [Function.comp_apply]; congr 2; omega
    rw [hcons, GenContFract.finEvalTail_cons, GenContFract.gaussBranch_eq_inv, ← ih,
      galoisBeta_succ, adDigit_succ_eq_cfPartQuot hqi.irrational h1 (k + 1)]

/-- **Asymptotic Galois reversed-continuant approximation**: for any reduced quadratic irrational
`α` (`1 < α`, `-1 < hqi.conj < 0`), `q_{m+1} / q_m - β_{m+2} → 0` as `m → ∞`. -/
theorem tendsto_adDen_div_pred_sub_galoisBeta {α : ℝ} (hqi : Real.IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < hqi.conj) (hhi : hqi.conj < 0) :
    Tendsto (fun m : ℕ ↦ (adDen α (m + 1) : ℝ) / (adDen α m : ℝ) - galoisBeta hqi (m + 1))
      atTop (𝓝 0) := by
  have hirr := hqi.irrational
  have hy_gt1 : 1 < galoisBeta hqi 0 := galoisBeta_pos_of_reduced hqi h1 hlo hhi 0
  have hy_pos : 0 < galoisBeta hqi 0 := zero_lt_one.trans hy_gt1
  refine squeeze_zero_norm' (a := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with m hm
  let a : ℕ → ℕ := adDigit α
  let bRev : ℕ → ℕ := fun i ↦ if i = 0 then a (m + 1) else if i ≤ m then a (m + 1 - i) else 1
  have hbRev_pos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ bRev j := fun j hj1 hjm ↦ by
    simp only [bRev, show j ≠ 0 by omega, ↓reduceIte, hjm]
    exact one_le_adDigit_of_pos hirr (by omega)
  have hmap_eq : ((List.range m).map fun i ↦ bRev (i + 1)) =
      (List.range m).map fun i ↦ a (m - i) := List.map_congr_left fun i hi ↦ by
    have := List.mem_range.mp hi
    dsimp only [bRev]; simp [show i + 1 ≤ m by omega, show m + 1 - (i + 1) = m - i by omega]
  have hgal : (adDen α (m + 1) : ℝ) / (adDen α m : ℝ) =
      (GenContFract.cfNumSeqInt (a (m + 1) : ℤ) bRev m : ℝ) /
        (GenContFract.cfDenSeq bRev m : ℝ) := by
    have h1' := GenContFract.cfDenSeq_div_prev_eq_finEvalList (a := a) (n := m + 1) (by omega)
      fun _ hi _ ↦ one_le_adDigit_of_pos hirr hi
    rw [Nat.add_sub_cancel, ← adDen_def, ← adDen_def] at h1'
    rw [h1', ← hmap_eq, ← GenContFract.finEvalInt_def, GenContFract.finEvalInt_eq_div _ hbRev_pos]
  have hbeta : galoisBeta hqi (m + 1) =
      (galoisBeta hqi 0 * (GenContFract.cfNumSeqInt (a (m + 1) : ℤ) bRev m : ℝ) +
          (GenContFract.cfNumSeqInt (a (m + 1) : ℤ) bRev (m - 1) : ℝ)) /
        (galoisBeta hqi 0 * (GenContFract.cfDenSeq bRev m : ℝ) +
          (GenContFract.cfDenSeq bRev (m - 1) : ℝ)) := by
    have hmob := GenContFract.add_finEvalTail_append_real_eq_mobius (a (m + 1) : ℤ)
      (a := bRev) (n := m + 1) (by omega) (by simpa only [Nat.add_sub_cancel] using hbRev_pos)
      hy_pos
    rw [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at hmob
    have hmap_real : ((List.range m).map fun i ↦ (bRev (i + 1) : ℝ)) =
        (List.range m).map fun i ↦ (a (m - i) : ℝ) := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (Nat.cast : ℕ → ℝ)) hmap_eq
    rw [hmap_real, Int.cast_natCast] at hmob
    rw [galoisBeta_eq_add_finEvalTail hqi h1 m, hmob]
  set P : ℤ := GenContFract.cfNumSeqInt (a (m + 1) : ℤ) bRev m
  set P' : ℤ := GenContFract.cfNumSeqInt (a (m + 1) : ℤ) bRev (m - 1)
  set Q : ℕ := GenContFract.cfDenSeq bRev m; set Q' : ℕ := GenContFract.cfDenSeq bRev (m - 1)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hbRev_pos)
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj1 hj2 ↦ hbRev_pos j hj1 (by omega))
  have hD_pos : 0 < galoisBeta hqi 0 * (Q : ℝ) + (Q' : ℝ) := by positivity
  have hcas : (P : ℝ) * (Q' : ℝ) - (P' : ℝ) * (Q : ℝ) = -((-1 : ℝ) ^ m) := by
    have hz := GenContFract.cfNumSeqInt_mul_cfDenSeq_sub (a (m + 1) : ℤ) bRev (m - 1)
    rw [Nat.sub_add_cancel hm] at hz
    exact_mod_cast (by linear_combination -hz : P * (Q' : ℤ) - P' * (Q : ℤ) = -((-1 : ℤ) ^ m))
  have hdiff : (adDen α (m + 1) : ℝ) / (adDen α m : ℝ) - galoisBeta hqi (m + 1) =
      -((-1 : ℝ) ^ m) / ((Q : ℝ) * (galoisBeta hqi 0 * (Q : ℝ) + (Q' : ℝ))) := by
    rw [hgal, hbeta]; field_simp [hQ_pos.ne', hD_pos.ne']; linear_combination hcas
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hQ_pos hD_pos)]
  have hm_le_Q : (m : ℝ) ≤ (Q : ℝ) := by exact_mod_cast GenContFract.le_cfDenSeq hbRev_pos
  have h1_le_Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast GenContFract.one_le_cfDenSeq hbRev_pos
  have hQ_le_D : 1 ≤ galoisBeta hqi 0 * (Q : ℝ) + (Q' : ℝ) := by
    have : 1 ≤ galoisBeta hqi 0 * (Q : ℝ) := one_le_mul_of_one_le_of_one_le hy_gt1.le h1_le_Q
    linarith
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (by nlinarith)

/-- **Galois Theorem on reversed periodic continuants (`(\ref{Formule1})`)**:
for a reduced quadratic irrational `α` with pure period `H ≥ 1`,
`lim_{k → ∞} q_{k H} / q_{k H - 1} = -(α*)⁻¹ = -α / N(α)`. -/
theorem tendsto_adDen_mul_period_div {α : ℝ} (hqi : Real.IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < hqi.conj) (hhi : hqi.conj < 0)
    {H : ℕ} (hper : Real.IsPurelyPeriodicWith α H) :
    Tendsto (fun k : ℕ ↦ (adDen α ((k + 1) * H) : ℝ) / (adDen α ((k + 1) * H - 1) : ℝ))
      atTop (𝓝 (-(hqi.conj)⁻¹)) := by
  let idx : ℕ → ℕ := fun k ↦ (k + 1) * H - 1
  have hidx_tend : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun k hk ↦ by
    have hmul : k + 1 ≤ (k + 1) * H := Nat.le_mul_of_pos_right _ hper.period_pos
    dsimp only [idx]; omega⟩
  have hsub := (tendsto_adDen_div_pred_sub_galoisBeta hqi h1 hlo hhi).comp hidx_tend
  have hper_beta : ∀ k : ℕ, galoisBeta hqi ((k + 1) * H) = -(hqi.conj)⁻¹ := fun k ↦ by
    induction k with
    | zero =>
      simp only [zero_add, one_mul]
      rw [← Nat.zero_add H, galoisBeta_add_period hqi hper 0, galoisBeta_zero]
    | succ k ih =>
      rw [show (k + 1 + 1) * H = (k + 1) * H + H by ring, galoisBeta_add_period hqi hper, ih]
  have hcongr : (fun k : ℕ ↦
      (adDen α ((k + 1) * H) : ℝ) / (adDen α ((k + 1) * H - 1) : ℝ) - (-(hqi.conj)⁻¹)) =
      (fun m : ℕ ↦ (adDen α (m + 1) : ℝ) / (adDen α m : ℝ) - galoisBeta hqi (m + 1)) ∘ idx := by
    ext k; dsimp only [Function.comp_apply, idx]
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hper.period_pos), hper_beta k]
  rw [← hcongr] at hsub
  simpa using hsub.add_const (-(hqi.conj)⁻¹)

/-- **Periodic `limsup` of consecutive denominator ratios**: for a reduced quadratic irrational `α`
with pure period `H ≥ 1`,
`limsup_{n → ∞} q_{n+1} / q_n = max(galoisBeta hqi 0, …, galoisBeta hqi (H - 1))`. -/
theorem limsup_adDen_succ_div_eq_max {α : ℝ} (hqi : Real.IsQuadraticIrrational α)
    (h1 : 1 < α) (hlo : -1 < hqi.conj) (hhi : hqi.conj < 0)
    {H : ℕ} (hper : Real.IsPurelyPeriodicWith α H) :
    limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ))) atTop =
      ENNReal.ofReal (Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, Finset.mem_univ _⟩
        fun i : Fin H ↦ galoisBeta hqi i.1) := by
  let hne : (Finset.univ : Finset (Fin H)).Nonempty := ⟨⟨0, hper.period_pos⟩, mem_univ _⟩
  let M : ℝ := sup' univ hne fun i : Fin H ↦ galoisBeta hqi i.1
  have hbeta_mod : ∀ n : ℕ, galoisBeta hqi n = galoisBeta hqi (n % H) := fun n ↦ by
    have hmul : ∀ q : ℕ, galoisBeta hqi (n % H + q * H) = galoisBeta hqi (n % H) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.add_mul, one_mul, ← Nat.add_assoc, galoisBeta_add_period hqi hper, ih]
    rw [← hmul (n / H), mul_comm (n / H) H, add_comm (n % H) (H * (n / H)), Nat.div_add_mod]
  have hbeta_le : ∀ n : ℕ, galoisBeta hqi n ≤ M := fun n ↦ by
    rw [hbeta_mod n]
    exact le_sup' (fun i : Fin H ↦ galoisBeta hqi i.1)
      (mem_univ ⟨n % H, Nat.mod_lt n hper.period_pos⟩)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (zero_lt_one.trans (galoisBeta_pos_of_reduced hqi h1 hlo hhi 0)) (hbeta_le 0)
  have hdiff := tendsto_adDen_div_pred_sub_galoisBeta hqi h1 hlo hhi
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop,
        (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) < galoisBeta hqi (n + 1) + (ε : ℝ) := by
      filter_upwards [hdiff.eventually (gt_mem_nhds (by exact_mod_cast hε : (0 : ℝ) < (ε : ℝ)))]
        with n hn; linarith
    have hle_ev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)) ≤
          ENNReal.ofReal M + (ε : ℝ≥0∞) := by
      filter_upwards [hev] with n hn
      calc ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ))
          ≤ ENNReal.ofReal (M + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (hn.le.trans (add_le_add (hbeta_le (n + 1)) le_rfl))
        _ = ENNReal.ofReal M + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add hM_pos.le (by positivity), ENNReal.ofReal_coe_nnreal]
    exact limsup_le_of_le (by isBoundedDefault) hle_ev
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' hne fun i : Fin H ↦ galoisBeta hqi i.1
    change M = galoisBeta hqi i₀.1 at hi₀
    let idx : ℕ → ℕ := fun k ↦ (k + 1) * H + i₀.1 - 1
    have hidx_tend : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by
      have hmul : k + 1 ≤ (k + 1) * H := Nat.le_mul_of_pos_right _ hper.period_pos
      dsimp only [idx]; omega⟩
    have hbeta_sub : ∀ k : ℕ, galoisBeta hqi (idx k + 1) = M := fun k ↦ by
      have hge1 : 1 ≤ (k + 1) * H + i₀.1 :=
        le_trans hper.period_pos (le_trans (Nat.le_mul_of_pos_left H (Nat.succ_pos k))
          (Nat.le_add_right _ _))
      dsimp only [idx]
      rw [Nat.sub_add_cancel hge1, hbeta_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₀.2,
        ← hi₀]
    have htend_sub : Tendsto (fun k : ℕ ↦
        (adDen α (idx k + 1) : ℝ) / (adDen α (idx k) : ℝ)) atTop (𝓝 M) := by
      have hsub' : Tendsto (fun k ↦ (adDen α (idx k + 1) : ℝ) / (adDen α (idx k) : ℝ) - M)
          atTop (𝓝 0) :=
        (hdiff.comp hidx_tend).congr fun k ↦ by dsimp only [Function.comp_apply]; rw [hbeta_sub k]
      simpa using hsub'.add_const M
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (((ENNReal.tendsto_ofReal htend_sub).eventually (lt_mem_nhds hr)).mono fun _ h ↦ h.le)
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
    obtain ⟨K', hK'⟩ := eventually_atTop.mp (hidx_tend.eventually_ge_atTop N)
    exact ⟨idx (max K K'), hK' _ (le_max_right _ _), hK _ (le_max_left _ _)⟩

/-- **Two-periodic quadratic irrational specialization** (`main.tex:1917-1923`): for positive
integers `c, d ≥ 1`, `α = [c; d, c, d, …]` is purely `2`-periodic, quadratic irrational solving
`d α² - c d α - c = 0`, reduced (`1 < α`, `-1 < α* < 0`), with `galoisBeta hqi 0 = α * d / c`
and `galoisBeta hqi 1 = α`. -/
theorem twoPeriodic_quad_and_beta {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let α := Real.ofContFract (c : ℤ) (fun k ↦ if k % 2 = 0 then d else c)
    Real.IsPurelyPeriodicWith α 2 ∧ Real.IsQuadraticIrrational α ∧
      (d : ℝ) * α ^ 2 - (c * d : ℝ) * α - (c : ℝ) = 0 ∧
      ∀ hqi : Real.IsQuadraticIrrational α,
        1 < α ∧ -1 < hqi.conj ∧ hqi.conj < 0 ∧
          galoisBeta hqi 0 = α * d / c ∧ galoisBeta hqi 1 = α := by
  let a : ℕ → ℕ := fun k ↦ if k % 2 = 0 then d else c
  let α : ℝ := Real.ofContFract (c : ℤ) a
  have ha : ∀ k, 1 ≤ a k := fun k ↦ by dsimp only [a]; split_ifs <;> omega
  have ha1 : ∀ k, 1 ≤ a (k + 1) := fun k ↦ ha (k + 1)
  have ha_sh : (fun k ↦ a (k + 2)) = a := funext fun k ↦ by simp [a]
  have hirr : Irrational α := Real.irrational_ofContFract (c : ℤ) ha
  let β : ℝ := Real.ofContFract (d : ℤ) (fun k ↦ a (k + 1))
  have hα_pos : 0 < α :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (Real.ofContFract_mem_Ioo (c : ℤ) ha).1
  have hβ_pos : 0 < β :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (Real.ofContFract_mem_Ioo (d : ℤ) ha1).1
  have ha0 : a 0 = d := by simp [a]
  have ha1_0 : a 1 = c := by simp [a]
  have hα_eq : α = (c : ℝ) + β⁻¹ := by
    simpa [α, β, ha0] using Real.ofContFract_eq_add_inv (c : ℤ) ha
  have hβ_eq : β = (d : ℝ) + α⁻¹ := by
    have h := Real.ofContFract_eq_add_inv (d : ℤ) ha1; rw [ha1_0] at h
    simpa [α, β, show (fun k ↦ a (k + 1 + 1)) = a from ha_sh] using h
  have hquad : (d : ℝ) * α ^ 2 - (c * d : ℝ) * α - (c : ℝ) = 0 := by
    have hden : (d : ℝ) + α⁻¹ ≠ 0 := hβ_eq ▸ hβ_pos.ne'
    rw [hβ_eq] at hα_eq; field_simp [hα_pos.ne', hden] at hα_eq; linear_combination hα_eq
  have hcf2 : Dynamics.cfIter α 2 = α := by
    have hcf1 : Dynamics.cfIter α 1 = β := by
      rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, Real.fract_ofContFract (c : ℤ) ha]
      simp [β, ha0]
    rw [Dynamics.cfIter_succ, hcf1, Real.fract_ofContFract (d : ℤ) ha1, ha1_0]
    simp [α, show (fun k ↦ a (k + 1 + 1)) = a from ha_sh]
  have hper : Real.IsPurelyPeriodicWith α 2 :=
    (Real.isPurelyPeriodicWith_iff_cfIter_eq hirr (by decide : 1 ≤ 2)).mpr hcf2
  refine ⟨hper, Real.IsPurelyPeriodic.isQuadraticIrrational ⟨2, hper⟩, hquad, fun hqi ↦ ?_⟩
  obtain ⟨h1, hlo, hhi⟩ := Real.IsPurelyPeriodic.conj_mem_Ioo ⟨2, hper⟩ hqi
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : α * hqi.conj * (d : ℝ) = -(c : ℝ) := by
    have hm := hqi.mul_conj (a := (d : ℤ)) (b := -((c : ℤ) * (d : ℤ))) (c := -(c : ℤ)) (by omega)
      (by push_cast; linear_combination hquad)
    push_cast at hm; field_simp [hdR] at hm; linarith
  have hb0 : galoisBeta hqi 0 = α * d / c := by
    rw [galoisBeta_zero]; field_simp [hqi.isQuadraticIrrational_conj.ne_zero, hcR]
    linear_combination -hmul
  have hb1 : galoisBeta hqi 1 = α := by
    have hfl : Dynamics.cfPartQuot α 0 = (c : ℤ) := by
      rw [Dynamics.cfPartQuot_zero]; exact Real.floor_ofContFract (c : ℤ) ha
    rw [galoisBeta_succ, hfl, hb0]; field_simp [hα_pos.ne', hcR, hdR]; linear_combination -hquad
  exact ⟨h1, hlo, hhi, hb0, hb1⟩

end Papers.arxiv_2202_10738
