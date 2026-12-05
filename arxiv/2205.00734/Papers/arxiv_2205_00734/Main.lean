module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00734.Defs
public import Papers.arxiv_2205_00734.LexWords
public import Papers.arxiv_2205_00734.Normality
public import Papers.arxiv_2205_00734.OutputBound
public import Papers.arxiv_2205_00734.Transducer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Compression Theorems (`pro:formal` and `thm:informal`)

This module combines the rewriting, transducer, output-bound, unit-block, and normality modules
to prove the two main results of Olivier Carton and Sylvain Perifel, *Deterministic pushdown
automata can compress some normal sequences* (`arXiv:2205.00734`, `main.tex` lines 136–139,
277–283, 479–493):

* `compression_factor_lt_one`: for every `k ≥ 7`,
  `(1 - (k - 1)^2 / (6 k^2)) * (log (k + 2) / log k) < 1`, reducing to `9^43 < 7^49`.
* `proposition_formal` (Proposition `pro:formal`, `main.tex:277–283`): for every `k ≥ 7`, the
  sequence `x = w₁ w̃₁ w₂ w̃₂ ⋯` over `{0, ..., k - 1}` is normal and is compressed by the
  deterministic one-to-one pushdown transducer `𝒯_k`.
* `theorem_informal` (Theorem `thm:informal`, `main.tex:136–139`): there exists a deterministic
  one-to-one pushdown transducer that compresses some normal sequence.
* `witness_k_seven`: explicit non-degenerate intended-domain witness at `k = 7`.
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Analytic Compression Factor Inequality (`k ≥ 7`) -/

/-- The asymptotic compression factor `(1 - (k - 1)^2 / (6 k^2)) * (log (k + 2) / log k)` is
strictly less than `1` for every integer `k ≥ 7` (`main.tex` lines 487–492). -/
theorem compression_factor_lt_one {k : ℕ} (hk : 7 ≤ k) :
    (1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)) *
      (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) < 1 := by
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog7_pos : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogk2_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  -- First factor decreases to `5/6`, hence is `≤ 43/49` for `k ≥ 7`.
  have hfac1 : 1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2) ≤ 43 / 49 := by
    have h6k2 : (0 : ℝ) < 6 * (k : ℝ) ^ 2 := by positivity
    have hsub : 6 / 49 ≤ ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 49) h6k2]
      nlinarith
    linarith
  -- Second factor decreases to `1`, hence is `≤ log 9 / log 7` for `k ≥ 7`.
  have hfac2 : Real.log ((k : ℝ) + 2) / Real.log (k : ℝ) ≤ Real.log 9 / Real.log 7 := by
    have h1 : Real.log ((k : ℝ) + 2) / Real.log (k : ℝ) =
        1 + Real.log (1 + 2 / (k : ℝ)) / Real.log (k : ℝ) := by
      have hk_mul : (k : ℝ) + 2 = (k : ℝ) * (1 + 2 / (k : ℝ)) := by field_simp
      rw [hk_mul, Real.log_mul hk_pos.ne' (by positivity), add_div,
        div_self hlogk_pos.ne']
    have h2 : Real.log (9 : ℝ) / Real.log (7 : ℝ) =
        1 + Real.log (1 + 2 / (7 : ℝ)) / Real.log (7 : ℝ) := by
      have h9 : (9 : ℝ) = 7 * (1 + 2 / 7) := by norm_num
      rw [h9, Real.log_mul (by norm_num) (by norm_num), add_div, div_self hlog7_pos.ne']
    rw [h1, h2]
    have hnum_le : Real.log (1 + 2 / (k : ℝ)) ≤ Real.log (1 + 2 / (7 : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hdiv : 2 / (k : ℝ) ≤ 2 / 7 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 7)]
        linarith
      linarith
    have hden_le : Real.log (7 : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) hk7
    have hnum_pos : 0 ≤ Real.log (1 + 2 / (k : ℝ)) := by
      apply Real.log_nonneg
      have : 0 < 2 / (k : ℝ) := by positivity
      linarith
    have hfrac_le : Real.log (1 + 2 / (k : ℝ)) / Real.log (k : ℝ) ≤
        Real.log (1 + 2 / (7 : ℝ)) / Real.log (7 : ℝ) := by
      calc
        Real.log (1 + 2 / (k : ℝ)) / Real.log (k : ℝ)
            ≤ Real.log (1 + 2 / (k : ℝ)) / Real.log (7 : ℝ) :=
              div_le_div_of_nonneg_left hnum_pos hlog7_pos hden_le
        _ ≤ Real.log (1 + 2 / (7 : ℝ)) / Real.log (7 : ℝ) :=
              div_le_div_of_nonneg_right hnum_le hlog7_pos.le
    linarith
  -- At `k = 7`, `(43/49) * (log 9 / log 7) < 1` reduces to `9^43 < 7^49`.
  have hseven : (43 / 49 : ℝ) * (Real.log 9 / Real.log 7) < 1 := by
    have hpow : (9 : ℝ) ^ 43 < (7 : ℝ) ^ 49 := by norm_num
    have hlog_pow : Real.log ((9 : ℝ) ^ 43) < Real.log ((7 : ℝ) ^ 49) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    have hdiv : (43 / 49 : ℝ) * (Real.log 9 / Real.log 7) =
        (43 * Real.log 9) / (49 * Real.log 7) := by ring
    rw [hdiv, div_lt_one (by positivity)]
    exact hlog_pow
  have hfac2_pos : 0 < Real.log ((k : ℝ) + 2) / Real.log (k : ℝ) :=
    div_pos hlogk2_pos hlogk_pos
  have hprod :
      (1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)) *
        (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) ≤
      (43 / 49 : ℝ) * (Real.log 9 / Real.log 7) := by
    calc
      (1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)) *
          (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ))
          ≤ (43 / 49 : ℝ) * (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac1 hfac2_pos.le
      _ ≤ (43 / 49 : ℝ) * (Real.log 9 / Real.log 7) :=
            mul_le_mul_of_nonneg_left hfac2 (by norm_num)
  exact lt_of_le_of_lt hprod hseven

/-! ## Cumulative Output Bound and Proposition `pro:formal` -/

private theorem outputPrefix_cumBlockLen_succ {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (transducerInfiniteRun (targetSeq k hk)).outputPrefix (cumBlockLen k (m + 1)) =
      (transducerInfiniteRun (targetSeq k hk)).outputPrefix (cumBlockLen k m) ++
        ((List.range (blockWord k (m + 1)).length).map (cumBlockLen k m + ·)).flatMap
          (transducerInfiniteRun (targetSeq k hk)).outputs := by
  rw [cumBlockLen_succ, PushdownTransducer.InfiniteRun.outputPrefix_add]

private theorem outputPrefix_cumBlockLen_length_le {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (((transducerInfiniteRun (targetSeq k hk)).outputPrefix (cumBlockLen k m)).length : ℝ) ≤
      (cumBlockLen k 2 : ℝ) +
        (1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)) * (cumBlockLen k m : ℝ) := by
  set α : ℝ := 1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h6k2 : (0 : ℝ) < 6 * (k : ℝ) ^ 2 := by positivity
    rw [sub_nonneg, div_le_one h6k2]
    nlinarith
  induction m with
  | zero =>
    simp only [cumBlockLen_zero, PushdownTransducer.InfiniteRun.outputPrefix_zero,
      List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact Nat.cast_nonneg _
  | succ m ih =>
    rw [outputPrefix_cumBlockLen_succ hk m, List.length_append]
    push_cast
    have hseg := transducerInfiniteRun_output_blockWord_le hk m
    by_cases hm2 : 2 ≤ m
    · have hm3 : 3 ≤ m + 1 := by omega
      have hodd := unitBlockCount_blockWord hk hm3
      have hseg_le :
          ((((List.range (blockWord k (m + 1)).length).map (cumBlockLen k m + ·)).flatMap
              (transducerInfiniteRun (targetSeq k hk)).outputs).length : ℝ) ≤
            α * ((blockWord k (m + 1)).length : ℝ) := by
        rw [hodd] at hseg
        have hlin : ((blockWord k (m + 1)).length : ℝ) -
            (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) * ((blockWord k (m + 1)).length : ℝ) / 6 =
            α * ((blockWord k (m + 1)).length : ℝ) := by
          dsimp only [α]
          ring
        linarith
      have hcum : (cumBlockLen k (m + 1) : ℝ) =
          (cumBlockLen k m : ℝ) + ((blockWord k (m + 1)).length : ℝ) := by
        rw [cumBlockLen_succ]; push_cast; rfl
      rw [hcum]
      linarith
    · -- `m = 0` or `m = 1`: cumulative output length after `≤ 2` blocks is `≤ cumBlockLen k 2`.
      have hseg_triv :
          ((((List.range (blockWord k (m + 1)).length).map (cumBlockLen k m + ·)).flatMap
              (transducerInfiniteRun (targetSeq k hk)).outputs).length : ℝ) ≤
            ((blockWord k (m + 1)).length : ℝ) := by
        have hnn : (0 : ℝ) ≤ (unitBlockCount (blockWord k (m + 1)) : ℝ) / 6 := by positivity
        linarith
      have htot_le : ∀ j : ℕ,
          (((transducerInfiniteRun (targetSeq k hk)).outputPrefix (cumBlockLen k j)).length : ℝ) ≤
            (cumBlockLen k j : ℝ) := by
        intro j
        induction j with
        | zero => simp
        | succ j' ihj =>
          rw [outputPrefix_cumBlockLen_succ hk j', List.length_append]
          push_cast
          have hs := transducerInfiniteRun_output_blockWord_le hk j'
          have hnn : (0 : ℝ) ≤ (unitBlockCount (blockWord k (j' + 1)) : ℝ) / 6 := by positivity
          rw [cumBlockLen_succ]
          push_cast
          linarith
      have hprev := htot_le m
      have hcum_le2 : (cumBlockLen k m : ℝ) + ((blockWord k (m + 1)).length : ℝ) ≤
          (cumBlockLen k 2 : ℝ) := by
        have hnat : cumBlockLen k (m + 1) ≤ cumBlockLen k 2 :=
          (cumBlockLen_strictMono hk).monotone (by omega)
        rw [cumBlockLen_succ] at hnat
        exact_mod_cast hnat
      have hterm_nn : 0 ≤ α * (cumBlockLen k (m + 1) : ℝ) := by positivity
      linarith

/-- Proposition `pro:formal` (`main.tex` lines 277–283): for every `k ≥ 7`, the infinite sequence
`x = w₁ w̃₁ w₂ w̃₂ ⋯` over `{0, ..., k - 1}` is normal and is compressed by the deterministic
one-to-one pushdown transducer `𝒯_k`. -/
theorem proposition_formal {k : ℕ} (hk : 7 ≤ k) :
    IsNormal (targetSeq k (by omega)) ∧
      (transducer k).IsDeterministic ∧
      (transducer k).Compresses (targetSeq k (by omega)) := by
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [PushdownTransducer.compresses_iff]
  refine ⟨isNormal_targetSeq hk2, transducer_isDeterministic k, ?_, ?_,
    transducer_isOneToOne k, ⟨transducerInfiniteRun (targetSeq k hk0)⟩, ?_⟩
  · simpa using hk2
  · rw [card_outSym]; omega
  · intro r
    have hr : r = transducerInfiniteRun (targetSeq k hk0) :=
      r.unique_of_isDeterministic (transducer_isDeterministic k) _
    subst hr
    rw [PushdownTransducer.InfiniteRun.compressionRatio_eq_liminf, card_outSym, Fintype.card_fin]
    set u : ℕ → ℝ := fun n ↦
      (((transducerInfiniteRun (targetSeq k hk0)).outputPrefix n).length : ℝ) *
        Real.log ((k + 2 : ℕ) : ℝ) / ((n : ℝ) * Real.log (k : ℝ))
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlogk2_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 2 by omega))
    have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
      dsimp only [u]
      positivity
    have hbdd : Filter.atTop.IsBoundedUnder (· ≥ ·) u :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nn)⟩
    set α : ℝ := 1 - ((k : ℝ) - 1) ^ 2 / (6 * (k : ℝ) ^ 2)
    set c : ℝ := α * (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ))
    have hc_lt : c < 1 := compression_factor_lt_one hk
    set ρ₀ : ℝ := (c + 1) / 2
    have hρ₀_lt : ρ₀ < 1 := by dsimp only [ρ₀]; linarith
    have hgap : 0 < (1 - c) / 2 := by linarith
    have hfreq : ∃ᶠ n in Filter.atTop, u n ≤ ρ₀ := by
      rw [Filter.frequently_atTop]
      intro N
      set C₀ : ℝ := (cumBlockLen k 2 : ℝ) * (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ))
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C₀ / ((1 - c) / 2))
      set m := max (max N m₀) 1
      refine ⟨cumBlockLen k m, le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (cumBlockLen_ge_id hk0 m), ?_⟩
      have hm_pos : 1 ≤ m := le_max_right _ _
      have hcum_ge_m : m ≤ cumBlockLen k m := cumBlockLen_ge_id hk0 m
      have hcum_pos : (0 : ℝ) < (cumBlockLen k m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hout := outputPrefix_cumBlockLen_length_le hk0 m
      have hcast_k2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; rfl
      have hmul :
          u (cumBlockLen k m) ≤ c + C₀ / (cumBlockLen k m : ℝ) := by
        dsimp only [u, c, C₀]
        rw [hcast_k2]
        have h1 : (((transducerInfiniteRun (targetSeq k hk0)).outputPrefix
            (cumBlockLen k m)).length : ℝ) * Real.log ((k : ℝ) + 2) ≤
            ((cumBlockLen k 2 : ℝ) + α * (cumBlockLen k m : ℝ)) * Real.log ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hout (by rw [← hcast_k2]; exact hlogk2_pos.le)
        have h2 :
            (((transducerInfiniteRun (targetSeq k hk0)).outputPrefix
              (cumBlockLen k m)).length : ℝ) * Real.log ((k : ℝ) + 2) /
              ((cumBlockLen k m : ℝ) * Real.log (k : ℝ)) ≤
            ((cumBlockLen k 2 : ℝ) + α * (cumBlockLen k m : ℝ)) * Real.log ((k : ℝ) + 2) /
              ((cumBlockLen k m : ℝ) * Real.log (k : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have h3 :
            ((cumBlockLen k 2 : ℝ) + α * (cumBlockLen k m : ℝ)) * Real.log ((k : ℝ) + 2) /
              ((cumBlockLen k m : ℝ) * Real.log (k : ℝ)) =
            α * (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) +
              (cumBlockLen k 2 : ℝ) * (Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) /
                (cumBlockLen k m : ℝ) := by
          field_simp
          ring
        linarith
      have hrem : C₀ / (cumBlockLen k m : ℝ) ≤ (1 - c) / 2 := by
        rw [div_le_iff₀ hcum_pos]
        have hm_gt : C₀ / ((1 - c) / 2) < (cumBlockLen k m : ℝ) :=
          lt_of_lt_of_le hm₀ (by
            exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcum_ge_m)
        have := (div_lt_iff₀ hgap).mp hm_gt
        linarith
      dsimp only [ρ₀]
      linarith
    have hlim : Filter.liminf u Filter.atTop ≤ ρ₀ := by
      have hbdd_const : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun _ : ℕ ↦ ρ₀) :=
        ⟨ρ₀, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ le_refl ρ₀)⟩
      have h := Filter.liminf_le_limsup_of_frequently_le (v := fun _ ↦ ρ₀) hfreq hbdd hbdd_const
      simpa using h
    exact lt_of_le_of_lt hlim hρ₀_lt

/-- Theorem `thm:informal` (`main.tex` lines 136–139): there exists a deterministic one-to-one
pushdown transducer that can compress some normal sequence. -/
theorem theorem_informal :
    ∃ (A B Z Q : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype Z) (_ : Fintype Q)
      (T : PushdownTransducer A B Z Q) (x : ℕ → A),
      T.IsDeterministic ∧ T.IsOneToOne ∧ IsNormal x ∧ T.Compresses x := by
  obtain ⟨hnorm, hdet, hcomp⟩ := proposition_formal (k := 7) le_rfl
  exact ⟨Fin 7, OutSym 7, StackSym 7, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, transducer 7, targetSeq 7 (by omega), hdet, transducer_isOneToOne 7,
    hnorm, hcomp⟩

/-- Non-degenerate intended-domain witness instantiating all main results at `k = 7` with exact
alphabet cardinalities (`#A = 7`, `#B = 9`, `#Z = 8`, `#Q = 2`), block size `|w₃ w̃₃| = 2058`, and
exact unit-block count `h(w₃ w̃₃) = 1512`. -/
theorem witness_k_seven :
    Fintype.card (Fin 7) = 7 ∧
    Fintype.card (OutSym 7) = 9 ∧
    Fintype.card (StackSym 7) = 8 ∧
    Fintype.card (Fin 2) = 2 ∧
    (blockWord 7 3).length = 2058 ∧
    unitBlockCount (blockWord 7 3) = 1512 ∧
    IsNormal (targetSeq 7 (by omega)) ∧
    (transducer 7).IsDeterministic ∧
    (transducer 7).Compresses (targetSeq 7 (by omega)) := by
  obtain ⟨hnorm, hdet, hcomp⟩ := proposition_formal (k := 7) le_rfl
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, hnorm, hdet, hcomp⟩
  · rw [length_blockWord]; norm_num
  · rw [unitBlockCount_blockWord_nat (by omega) (by omega)]; norm_num

end Papers.arxiv_2205_00734
