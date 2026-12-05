module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01082.Defs
public import Papers.arxiv_2203_01082.DepthThree
public import CslibFrontier.Logics.Propositional.CNF.Coding
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Logics.Propositional.Parity
import CslibFrontier.Logics.Propositional.Parity.DepthThree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coding-Lemma Lower Bounds for CNF Encodings of Parity

Formalizes Section 3.1 (`lemma:isolatedweight` and `eq:sm`, `parity_cnf_encodings.tex:512-615`),
Section 3.2 (`lemma:isolated` and `eq:sw`, `parity_cnf_encodings.tex:617-630`), the depth-3
consequences in Section 2.5 (`parity_cnf_encodings.tex:482-490`), and the counterexample for the
unrestricted-`s` wording of Equation (2) (`parity_cnf_encodings.tex:146-148`) of `arXiv:2203.01082`.

## Main results

* `Papers.arxiv_2203_01082.card_isolated_weight_ge_le`: Lemma 5 (`lemma:isolatedweight`, Lemma 5 of
  Paturi--Pudlák--Zane, `parity_cnf_encodings.tex:518-521`).
* `Papers.arxiv_2203_01082.card_isolated_kcnf_le`: Lemma 6 (`lemma:isolated`, Lemma 2 of
  Paturi--Pudlák--Zane, `parity_cnf_encodings.tex:620-622`).
* `Papers.arxiv_2203_01082.parity_encoding_width_mul_le`,
  `Papers.arxiv_2203_01082.parity_encoding_width_ge`: Theorem 1(2) (Equation (3), `eq:sw`,
  `k ≥ n / (s + 1)`).
* `Papers.arxiv_2203_01082.parity_encoding_size_lower_of_le_log`,
  `Papers.arxiv_2203_01082.parity_encoding_size_lower_of_le`,
  `Papers.arxiv_2203_01082.parity_encoding_size_lower_unconditional`: Theorem 1(1) (Equation (2),
  `eq:sm`), both the sharp `(s + 1) / n` lower bound under `s ≤ n` (or `s + 1 + 1 / n ≤ n log 2`)
  and the unconditional `(1 / n) * 2 ^ (n / (s + 1))` lower bound for all `s`.
* `Papers.arxiv_2203_01082.exists_parity_encoding_violating_unrestricted_sm`: counterexample
  showing that without an upper bound on `s`, the factor `s + 1` in Equation (2) cannot hold for
  any constant `c > 0`, even for clean deduplicated encodings in which every auxiliary variable
  occurs at least twice positively and at least twice negatively.
* `Papers.arxiv_2203_01082.sigma3_formula_parity_lower_via_encoding` and
  `Papers.arxiv_2203_01082.sigma3_circuit_parity_lower_via_encoding`: depth-3 lower bounds
  derived via Lemma 4 (`lemma:circuit2encoding`) and Equation (2) (`eq:sm`,
  `parity_cnf_encodings.tex:484-490`).
-/

public section

namespace Papers.arxiv_2203_01082

open Finset Cslib Cslib.Logic.PL

/-! ### Paturi--Pudlák--Zane isolated-solution lemmas (`lemma:isolatedweight`, `lemma:isolated`) -/

/-- `lemma:isolatedweight` (Lemma 5 of Paturi--Pudlák--Zane, `parity_cnf_encodings.tex:518-521`):
for any `μ : ℝ`, a CNF `φ` on `n` variables has at most `2 ^ (n - μ)` isolated satisfying
assignments of weight at least `μ`. Derived from
`Cslib.Logic.PL.CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le`. -/
theorem card_isolated_weight_ge_le {n : ℕ} (φ : CNF (Fin n)) (μ : ℝ) :
    (#((BitString.isolatedInputs φ.eval true).filter
        fun x => μ ≤ ∑ i : Fin n, 1 / (φ.critWidth x i : ℝ)) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - μ) := by
  have hsub :
      (BitString.isolatedInputs φ.eval true).filter
          (fun x => μ ≤ ∑ i : Fin n, 1 / (φ.critWidth x i : ℝ)) ⊆
        univ.filter (fun x : BitString n =>
          φ.eval x = true ∧ μ ≤ ∑ i : Fin n, 1 / (φ.critWidth x i : ℝ)) := by
    intro x hx
    obtain ⟨hiso, hw⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ x, (BitString.mem_isolatedInputs.1 hiso).1, hw⟩
  have hcard :
      (#((BitString.isolatedInputs φ.eval true).filter
          fun x => μ ≤ ∑ i : Fin n, 1 / (φ.critWidth x i : ℝ)) : ℝ) * (2 : ℝ) ^ μ ≤
        (2 : ℝ) ^ n := by
    calc _ ≤ (#(univ.filter fun x : BitString n =>
              φ.eval x = true ∧
                μ ≤ ∑ i : Fin n, 1 / (φ.critWidth x i : ℝ)) : ℝ) * (2 : ℝ) ^ μ := by
          gcongr
      _ ≤ (2 : ℝ) ^ n := CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le φ μ
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, le_div_iff₀ (by positivity)]
  exact hcard

/-- `lemma:isolated` (Lemma 2 of Paturi--Pudlák--Zane, `parity_cnf_encodings.tex:620-622`):
any `k`-CNF (`1 ≤ k`) on `n` variables has at most `2 ^ (n - n / k)` isolated satisfying
assignments. Derived from `Cslib.Logic.PL.CNF.card_isolatedInputs_mul_two_rpow_le`. -/
theorem card_isolated_kcnf_le {n k : ℕ} (hk1 : 1 ≤ k) {φ : CNF (Fin n)}
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / k) := by
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, le_div_iff₀ (by positivity)]
  exact CNF.card_isolatedInputs_mul_two_rpow_le hk1 hk

/-! ### Width lower bound (`eq:sw`, Theorem 1(2)) -/

/-- Natural-number form of Theorem 1(2) (`eq:sw`, `parity_cnf_encodings.tex:150-152, 624-630`):
if a `k`-CNF with `s` auxiliary variables encodes `PAR_n`, then `n ≤ k * (s + 1)`. -/
theorem parity_encoding_width_mul_le {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) (hk : ∀ c ∈ φ, c.length ≤ k) :
    n ≤ k * (s + 1) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  have hn : 1 ≤ n := by omega
  have htrue : ∃ x : BitString n, parity n x = true := by
    have hpos : 0 < #{x : BitString n | parity n x = true} := by
      rw [card_filter_parity_eq_true hn]; positivity
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    exact ⟨x, (mem_filter.1 hx).2⟩
  have hfalse : ∃ x : BitString n, parity n x = false := by
    have hpos : 0 < #{x : BitString n | parity n x = false} := by
      rw [card_filter_parity_eq_false hn]; positivity
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    exact ⟨x, (mem_filter.1 hx).2⟩
  have hk1 : 1 ≤ k := hEnc.one_le_width_of_nonconst hk htrue hfalse
  have hFs_w : ∀ ψ ∈ expandAux φ, ∀ c ∈ ψ, c.length ≤ k := by
    intro ψ hψ
    obtain ⟨y, rfl⟩ := exists_restrictAux_of_mem_expandAux hψ
    exact width_restrictAux_le hk y
  have hFs_eval : ∀ x, ((expandAux φ).any fun ψ => ψ.eval x) = parity n x := fun x => by
    rw [Bool.eq_iff_iff, List.any_eq_true, ← Sigma3Formula.eval_eq_true_iff,
      eval_expandAux_of_encodes hEnc x]
  have hbound := CNF.two_rpow_le_length_of_any_eval_eq_parity hn hk1 hFs_w hFs_eval
  have hlen : ((expandAux φ).length : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
    have hnat : (expandAux φ).length = 2 ^ s :=
      (Sigma3Formula.andCount_eq_length (expandAux φ)).symm.trans (andCount_expandAux φ)
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hlen, Real.rpow_le_rpow_left_iff one_lt_two] at hbound
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hreal : (n : ℝ) ≤ (k : ℝ) * ((s : ℝ) + 1) := by
    have h1 : (n : ℝ) / (k : ℝ) ≤ (s : ℝ) + 1 := by linarith
    have h2 := (div_le_iff₀ hkpos).1 h1
    linarith
  exact_mod_cast hreal

/-- Theorem 1(2) (`eq:sw`, `parity_cnf_encodings.tex:150-152, 624-630`):
any `k`-CNF encoding of `PAR_n` with `s` auxiliary variables satisfies `n / (s + 1) ≤ k`. -/
theorem parity_encoding_width_ge {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) (hk : ∀ c ∈ φ, c.length ≤ k) :
    (n : ℝ) / (s + 1 : ℝ) ≤ k := by
  have hpos : (0 : ℝ) < (s + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast parity_encoding_width_mul_le hEnc hk

/-! ### Size vs. non-determinism lower bound (`eq:sm`, Theorem 1(1)) -/

/-- Fiberwise double-counting of shortest critical clauses across a set of input--direction pairs
(`parity_cnf_encodings.tex:558-576`). -/
private theorem sum_inv_critWidth_mul_two_pow_le_distinct {n : ℕ}
    {Fs : List (CNF (Fin n))} {P : Finset (BitString n × Fin n)}
    {F : BitString n → CNF (Fin n)} (hF : ∀ p ∈ P, F p.1 ∈ Fs)
    (hcrit : ∀ p ∈ P, ∃ c ∈ F p.1, CNF.Critical p.1 c p.2) :
    (∑ p ∈ P,
      1 / (((F p.1).critWidth p.1 p.2 : ℝ) * 2 ^ (n - (F p.1).critWidth p.1 p.2))) ≤
      #(Fs.flatten.map List.toFinset).toFinset := by
  have hcl : ∀ p ∈ P, ∃ c ∈ F p.1, CNF.Critical p.1 c p.2 ∧
      (c.map Prod.fst).toFinset.card = (F p.1).critWidth p.1 p.2 := fun p hp =>
    CNF.exists_critical_card_eq_critWidth (hcrit p hp)
  choose! cl hclF hclc hclw using hcl
  have hvars (c : Clause (Fin n)) : (c.map Prod.fst).toFinset = c.toFinset.image Prod.fst := by
    ext; simp
  have hmaps : ∀ p ∈ P, (cl p).toFinset ∈ (Fs.flatten.map List.toFinset).toFinset := fun p hp =>
    List.mem_toFinset.2
      (List.mem_map.2 ⟨cl p, List.mem_flatten.2 ⟨F p.1, hF p hp, hclF p hp⟩, rfl⟩)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun C _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
  rcases ({p ∈ P | (cl p).toFinset = C} : Finset _).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he, sum_empty]; exact zero_le_one
  obtain ⟨hp₀P, hp₀C⟩ := mem_filter.1 hp₀
  set v := ((cl p₀).map Prod.fst).toFinset.card
  have hℓ : ∀ p ∈ ({p ∈ P | (cl p).toFinset = C} : Finset _),
      (F p.1).critWidth p.1 p.2 = v := fun p hp => by
    obtain ⟨hpP, hpC⟩ := mem_filter.1 hp
    rw [← hclw p hpP, hvars, hpC, ← hp₀C, ← hvars]
  have hv : 0 < v := hℓ p₀ hp₀ ▸ CNF.critWidth_pos (hcrit p₀ hp₀P)
  have hfib : #{p ∈ P | (cl p).toFinset = C} ≤ v * 2 ^ (n - v) := by
    refine (card_le_card fun p hp => ?_).trans (CNF.card_filter_critical_prod_le (cl p₀))
    obtain ⟨hpP, hpC⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_univ _, (CNF.critical_congr fun l => ?_).1 (hclc p hpP)⟩
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := cl p₀), hpC, hp₀C]
  rw [sum_congr rfl fun p hp => show
      1 / (((F p.1).critWidth p.1 p.2 : ℝ) * 2 ^ (n - (F p.1).critWidth p.1 p.2)) =
        1 / ((v : ℝ) * 2 ^ (n - v)) by rw [hℓ p hp],
    sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one (mul_pos (Nat.cast_pos.2 hv) (by positivity))]
  exact_mod_cast hfib

/-- Parameterized heavy/light trade-off inequality (`parity_cnf_encodings.tex:541-606`):
for any CNF encoding `φ` of `PAR_n` (`n ≥ 1`) with `s` auxiliary variables and any `ε > 0`
satisfying `s + 1 + ε ≤ n * log 2`,
`(1 / 2 - 2 ^ (-(ε + 1))) * (s + 1 + ε) * 2 ^ (n / (s + 1 + ε)) ≤ φ.length`. -/
theorem parity_encoding_size_param_lower {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n))
    {ε : ℝ} (hε0 : 0 < ε) (hμn : (s + 1 : ℝ) + ε ≤ n * Real.log 2) :
    ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * ((s + 1 : ℝ) + ε) *
        (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℝ) + ε)) ≤ (φ.length : ℝ) := by
  set μ : ℝ := (s + 1 : ℝ) + ε
  have hμ : 0 < μ := by positivity
  set Fs : List (CNF (Fin n)) := expandAux φ
  have hFs : ∀ x, (Fs.any fun ψ => ψ.eval x) = parity n x := fun x => by
    rw [Bool.eq_iff_iff, List.any_eq_true, ← Sigma3Formula.eval_eq_true_iff,
      eval_expandAux_of_encodes hEnc x]
  set S : Finset (BitString n) := BitString.isolatedInputs (parity n) true
  have hScard : (#S : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [BitString.card_isolatedInputs_parity hn true, Nat.cast_pow, Nat.cast_ofNat]
  -- Choose for each `x ∈ S` a CNF `F x ∈ Fs` accepting `x`.
  have hchoose : ∀ x ∈ S, ∃ ψ ∈ Fs, ψ.eval x = true := fun x hx =>
    List.any_eq_true.1 ((hFs x).trans (BitString.mem_isolatedInputs.1 hx).1)
  choose! F hF hFx using hchoose
  have hcrit : ∀ x ∈ S, ∀ i : Fin n, ∃ c ∈ F x, CNF.Critical x c i := fun x hx i =>
    CNF.exists_critical (hFx x hx) <| Bool.eq_false_iff.2 <| List.any_eq_false.1
      ((hFs _).trans ((BitString.mem_isolatedInputs.1 hx).2 i)) _ (hF x hx)
  set w : BitString n → ℝ := fun x => ∑ i : Fin n, 1 / ((F x).critWidth x i : ℝ)
  set H : Finset (BitString n) := S.filter fun x => μ ≤ w x
  set L : Finset (BitString n) := S.filter fun x => ¬ μ ≤ w x
  -- Step 1: Bound the heavy set `H` using `lemma:isolatedweight`.
  have hH_mul : (#H : ℝ) * (2 : ℝ) ^ μ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := by
    have hH_sub : H ⊆ Fs.toFinset.biUnion fun ψ =>
        univ.filter fun x : BitString n =>
          ψ.eval x = true ∧ μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ) := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.1 hx
      exact mem_biUnion.2 ⟨F x, List.mem_toFinset.2 (hF x hxS),
        mem_filter.2 ⟨mem_univ x, hFx x hxS, hwx⟩⟩
    have hsum := sum_le_card_nsmul Fs.toFinset
      (fun ψ => (#(univ.filter fun x : BitString n =>
        ψ.eval x = true ∧ μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ)) : ℝ) * (2 : ℝ) ^ μ)
      ((2 : ℝ) ^ n) (fun ψ _ => CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le ψ μ)
    rw [← sum_mul, nsmul_eq_mul] at hsum
    have hFslen : (#Fs.toFinset : ℝ) ≤ (2 : ℝ) ^ s := by
      have h1 : #Fs.toFinset ≤ Fs.length := List.toFinset_card_le Fs
      have h2 : Fs.length = 2 ^ s :=
        (Sigma3Formula.andCount_eq_length Fs).symm.trans (andCount_expandAux φ)
      exact_mod_cast h1.trans_eq h2
    calc (#H : ℝ) * (2 : ℝ) ^ μ
        ≤ (∑ ψ ∈ Fs.toFinset, (#(univ.filter fun x : BitString n =>
            ψ.eval x = true ∧
              μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ)) : ℝ)) * (2 : ℝ) ^ μ := by
          gcongr
          exact_mod_cast (card_le_card hH_sub).trans card_biUnion_le
      _ ≤ (#Fs.toFinset : ℝ) * (2 : ℝ) ^ n := hsum
      _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := by gcongr
  -- Step 2: Deduce the lower bound on the light set `L` (`eq:lightsize`).
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hH_le : (#H : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) := by
    have h2μ : (2 : ℝ) ^ μ = (2 : ℝ) ^ s * 2 * (2 : ℝ) ^ ε := by
      rw [show μ = ((s : ℝ) + 1) + ε by rfl, Real.rpow_add two_pos, Real.rpow_add two_pos,
        Real.rpow_natCast, Real.rpow_one]
    have hmul : (#H : ℝ) * (2 : ℝ) ^ μ ≤ ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε)) * (2 : ℝ) ^ μ := by
      refine hH_mul.trans_eq ?_
      rw [h2μ, h2n]
      have hinv : (2 : ℝ) ^ (-ε) * (2 : ℝ) ^ ε = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ s * ((2 : ℝ) ^ (n - 1) * 2)
          = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (-ε) * (2 : ℝ) ^ ε) * ((2 : ℝ) ^ s * 2) := by
            rw [hinv]; ring
        _ = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) * ((2 : ℝ) ^ s * 2 * (2 : ℝ) ^ ε) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hHL : (#H : ℝ) + (#L : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [← hScard]
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun x => μ ≤ w x)
  have hL_ge : ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (2 : ℝ) ^ n ≤ (#L : ℝ) := by
    have hneg : (2 : ℝ) ^ (-(ε + 1)) * 2 = (2 : ℝ) ^ (-ε) := by
      have : (2 : ℝ) ^ (-(ε + 1)) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      simpa using this
    rw [h2n]
    calc ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * ((2 : ℝ) ^ (n - 1) * 2)
        = (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (-(ε + 1)) * 2) := by ring
      _ = (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) := by rw [hneg]
      _ ≤ (#L : ℝ) := by linarith
  -- Step 3: Double-count shortest critical clauses over `L` using the tangent inequality.
  have ha := sum_inv_critWidth_mul_two_pow_le_distinct (Fs := Fs) (P := L ×ˢ univ) (F := F)
    (fun p hp => hF p.1 (mem_filter.1 (mem_product.1 hp).1).1)
    (fun p hp => hcrit p.1 (mem_filter.1 (mem_product.1 hp).1).1 p.2)
  have hb := card_nsmul_le_sum L _ _ fun x hx =>
    CNF.mul_two_rpow_div_le_two_pow_mul_sum_critWidth hμ hμn (hcrit x (mem_filter.1 hx).1)
      (not_le.1 (mem_filter.1 hx).2).le
  rw [sum_product] at ha
  rw [nsmul_eq_mul, ← mul_sum] at hb
  have hcl_le : (#(Fs.flatten.map List.toFinset).toFinset : ℝ) ≤ (φ.length : ℝ) := by
    rw [← Sigma3Formula.distinctClauseCount_eq_card]
    exact_mod_cast distinctClauseCount_expandAux_le φ
  have hfinal :
      ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ n * (φ.length : ℝ) := by
    calc ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) * (2 : ℝ) ^ n
        = ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (2 : ℝ) ^ n * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) := by
          ring
      _ ≤ (#L : ℝ) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) := by gcongr
      _ ≤ (2 : ℝ) ^ n * ∑ x ∈ L, ∑ i : Fin n,
            1 / (((F x).critWidth x i : ℝ) * 2 ^ (n - (F x).critWidth x i)) := hb
      _ ≤ (2 : ℝ) ^ n * (#(Fs.flatten.map List.toFinset).toFinset : ℝ) := by gcongr
      _ ≤ (2 : ℝ) ^ n * (φ.length : ℝ) := by gcongr
  rw [mul_comm ((2 : ℝ) ^ n) (φ.length : ℝ)] at hfinal
  have hres := le_of_mul_le_mul_right hfinal (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  simpa only [mul_assoc] using hres

/-- Elementary convexity bound: for `0 ≤ t ≤ 1`, `t / 2 ≤ 1 - 2 ^ (-t)`. -/
private theorem half_le_one_sub_two_rpow_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - (2 : ℝ) ^ (-t) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.2 ht1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one (by ring)
  have hpow : (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-t) := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  rw [hpow, Real.one_rpow, mul_one] at h
  linarith

/-- Theorem 1(1) (`eq:sm`, `parity_cnf_encodings.tex:146-148, 523-615`) in the primary regime
`s + 1 + 1 / n ≤ n * log 2`, with explicit constant `1 / 8`. -/
theorem parity_encoding_size_lower_of_le_log {n s : ℕ} (hn : 1 ≤ n)
    (hs : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε0 : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 hn_pos
  have hε1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hn
  have hparam := parity_encoding_size_param_lower hn hEnc hε0 hs
  -- Lower-bound `(1 / 2 - 2 ^ (-(1 / n + 1))) ≥ 1 / (4 * n)`
  have hfactor : (1 : ℝ) / (4 * (n : ℝ)) ≤ (1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1)) := by
    have hsplit : (2 : ℝ) ^ (-(1 / (n : ℝ) + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
    have hconv := half_le_one_sub_two_rpow_neg hε0.le hε1
    have hq : (1 : ℝ) / (4 * (n : ℝ)) = (1 / 2 : ℝ) * (1 / (n : ℝ) / 2) := by ring
    rw [hsplit, hq]
    linarith
  -- Split the exponent `n / (s + 1 + 1 / n) = n / (s + 1) - 1 / ((s + 1) * (s + 1 + 1 / n))`
  set A : ℝ := (s + 1 : ℝ)
  set B : ℝ := A + 1 / (n : ℝ)
  have hA1 : 1 ≤ A := by simp only [A]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hB1 : 1 < B := by simp only [B]; linarith
  have hexp : (n : ℝ) / B = (n : ℝ) / A - 1 / (A * B) := by
    have hA0 : A ≠ 0 := by linarith
    have hB0 : B ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only [B]
    field_simp
    ring
  have htail : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (A * B))) := by
    have hAB : 1 ≤ A * B := by nlinarith
    have hle : (-1 : ℝ) ≤ -(1 / (A * B)) := by
      have : 1 / (A * B) ≤ 1 := (div_le_one (by positivity)).2 hAB
      linarith
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ (2 : ℝ) ^ (-(1 / (A * B))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have h2split :
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A) ≤ (2 : ℝ) ^ ((n : ℝ) / B) := by
    rw [hexp, Real.rpow_sub two_pos]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A)
        ≤ (2 : ℝ) ^ (-(1 / (A * B))) * (2 : ℝ) ^ ((n : ℝ) / A) := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) / A) / (2 : ℝ) ^ (1 / (A * B)) := by
          rw [Real.rpow_neg two_pos.le, mul_comm, ← div_eq_mul_inv]
  calc (1 / 8 : ℝ) * ((A / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / A))
      = ((1 : ℝ) / (4 * (n : ℝ))) * A * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A)) := by ring
    _ ≤ ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1))) * B * (2 : ℝ) ^ ((n : ℝ) / B) := by
        have hAB_le : A ≤ B := by simp only [B]; linarith
        have hf_pos : (0 : ℝ) < (1 : ℝ) / (4 * (n : ℝ)) := by positivity
        have h1 : ((1 : ℝ) / (4 * (n : ℝ))) * A ≤
            ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1))) * B :=
          mul_le_mul hfactor hAB_le (by positivity) (by linarith)
        have hfA_pos : (0 : ℝ) < ((1 : ℝ) / (4 * (n : ℝ))) * A := by positivity
        exact mul_le_mul h1 h2split (by positivity) (by linarith)
    _ ≤ (φ.length : ℝ) := hparam

/-- Helper: when `n ≥ 1` and `s + 1 + 1 / n > n * log 2`, we have `2 ^ (n / (s + 1)) ≤ 4` for
`n ≥ 3`, and in all cases `(1 / n) * 2 ^ (n / (s + 1)) ≤ 4`. -/
private theorem two_rpow_div_le_of_gt_log {n s : ℕ} (hn : 1 ≤ n)
    (hgt : n * Real.log 2 < (s + 1 : ℝ) + 1 / (n : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := by
  have hs_pos : (0 : ℝ) < (s + 1 : ℝ) := by positivity
  by_cases hn3 : 3 ≤ n
  · have hL := Real.log_two_gt_d9
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hinv : 1 / (n : ℝ) ≤ (1 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hs_ge : (n : ℝ) / 2 ≤ (s + 1 : ℝ) := by nlinarith
    have hexp : (n : ℝ) / (s + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    calc (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 := by norm_num
  · have hn_le : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    have hs1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hexp : (n : ℝ) / (s + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    calc (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 := by norm_num

/-- Any CNF encoding of `PAR_n` (`n ≥ 1`) has at least `1` clause. -/
private theorem one_le_length_of_encodes_parity {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) : 1 ≤ φ.length := by
  have hpos : 0 < #{x : BitString n | parity n x = false} := by
    rw [card_filter_parity_eq_false hn]; positivity
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  exact hEnc.one_le_length_of_exists_false ⟨x, (mem_filter.1 hx).2⟩

/-- Theorem 1(1) (`eq:sm`, sharp repair for limited non-determinism `s ≤ n`):
for every `n ≥ 1`, `s ≤ n`, and CNF encoding `φ` of `PAR_n` with `s` auxiliary variables,
`(1 / 8) * ((s + 1) / n) * 2 ^ (n / (s + 1)) ≤ φ.length`. -/
theorem parity_encoding_size_lower_of_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  by_cases hlog : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2
  · exact parity_encoding_size_lower_of_le_log hn hlog hEnc
  · push Not at hlog
    have h2 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := two_rpow_div_le_of_gt_log hn hlog
    have hfrac : (s + 1 : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : (1 : ℝ) ≤ φ.length := by
      exact_mod_cast one_le_length_of_encodes_parity hn hEnc
    calc (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (2 * 4) := by gcongr
      _ = 1 := by norm_num
      _ ≤ (φ.length : ℝ) := h1

/-- Theorem 1(1) (unconditional form matching Abstract line 73 and proof line 595):
for ALL `n ≥ 1`, ALL `s : ℕ`, and every CNF encoding `φ` of `PAR_n` with `s` auxiliary variables,
`(1 / 8) * (1 / n) * 2 ^ (n / (s + 1)) ≤ φ.length`. -/
theorem parity_encoding_size_lower_unconditional {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  by_cases hlog : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2
  · have h := parity_encoding_size_lower_of_le_log hn hlog hEnc
    have hs1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    calc (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by
          gcongr
      _ ≤ (φ.length : ℝ) := h
  · push Not at hlog
    have h2 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := two_rpow_div_le_of_gt_log hn hlog
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < n)]; exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ φ.length := by
      exact_mod_cast one_le_length_of_encodes_parity hn hEnc
    calc (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (1 * 4) := by gcongr
      _ ≤ 1 := by norm_num
      _ ≤ (φ.length : ℝ) := h1

/-! ### Counterexample to the unrestricted-`s` wording of Equation (2) (`Formalization Notes`) -/

/-- Counterexample showing that the literal unrestricted-`s` form of Equation (2)
(`parity_cnf_encodings.tex:146-148`) fails for every constant `c > 0` and every `n ≥ 1`:
even requiring a clean deduplicated CNF in which every auxiliary variable occurs at least twice
positively and at least twice negatively, there exist arbitrarily large `s` and an encoding of
`PAR_n` of size `2 ^ (n - 1) + 4` strictly smaller than `c * ((s + 1) / n) * 2 ^ (n / (s + 1))`. -/
theorem exists_parity_encoding_violating_unrestricted_sm {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    ∃ (s : ℕ) (φ : CNF (Fin n ⊕ Fin s)),
      Encodes φ (parity n) ∧
      (∀ cl ∈ φ, cl.Nodup ∧ ∀ l ∈ cl, l.negate ∉ cl) ∧
      φ.Nodup ∧
      (∀ j : Fin s,
        2 ≤ (φ.filter fun cl => (Sum.inr j, true) ∈ cl).length ∧
        2 ≤ (φ.filter fun cl => (Sum.inr j, false) ∈ cl).length) ∧
      (φ.length : ℝ) < c * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by
  -- Choose `s ≥ 2` sufficiently large so `2 ^ (n - 1) + 4 < c * (s + 1) / n`.
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (((2 ^ (n - 1) + 4 : ℕ) : ℝ) * (n : ℝ) / c)
  set s := max s₀ 2
  have hs2 : 2 ≤ s := le_max_right _ _
  have hs_gt : (((2 ^ (n - 1) + 4 : ℕ) : ℝ) * (n : ℝ) / c) < (s : ℝ) :=
    hs₀.trans_le (by exact_mod_cast le_max_left s₀ 2)
  -- Take the deterministic CNF for `PAR_n` of size `2 ^ (n - 1)` lifted to `Fin n ⊕ Fin s`,
  -- and append 4 clauses mentioning all `s` auxiliary variables with both signs.
  let base : CNF (Fin n) := CNF.parityOnEq (univ : Finset (Fin n)) true
  let baseLift : CNF (Fin n ⊕ Fin s) := (base.relabel Sum.inl).dedup
  let posAux : Clause (Fin n ⊕ Fin s) := (List.finRange s).map fun j => (Sum.inr j, true)
  let negAux : Clause (Fin n ⊕ Fin s) := (List.finRange s).map fun j => (Sum.inr j, false)
  let x₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Clause (Fin n ⊕ Fin s) := (Sum.inl x₀, true) :: posAux
  let c₂ : Clause (Fin n ⊕ Fin s) := (Sum.inl x₀, false) :: posAux
  let c₃ : Clause (Fin n ⊕ Fin s) := (Sum.inl x₀, true) :: negAux
  let c₄ : Clause (Fin n ⊕ Fin s) := (Sum.inl x₀, false) :: negAux
  let φ : CNF (Fin n ⊕ Fin s) := baseLift ++ [c₁, c₂, c₃, c₄]
  have hbase_eval (x : BitString n) : base.eval x = parity n x := by
    rw [Bool.eq_iff_iff, CNF.eval_parityOnEq_eq_true_iff]; rfl
  have hbaseLift_eval (x : BitString n) (y : BitString s) :
      baseLift.eval (Sum.elim x y) = parity n x := by
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, ← hbase_eval x,
      show base.eval x = (base.relabel Sum.inl).eval (Sum.elim x y) by
        rw [CNF.eval_relabel]; rfl, CNF.eval_eq_true_iff]
    constructor
    · intro h c hc; exact h c (List.mem_dedup.2 hc)
    · intro h c hc; exact h c (List.mem_dedup.1 hc)
  have hbase_len : base.length = 2 ^ (n - 1) := by
    have hcard : #{A ∈ (univ : Finset (Fin n)).powerset |
        parityOn univ (fun i => decide (i ∈ A)) ≠ true} = 2 ^ (n - 1) := by
      have heq : #{A ∈ (univ : Finset (Fin n)).powerset |
          parityOn univ (fun i => decide (i ∈ A)) ≠ true} =
          #{x : BitString n | parity n x = false} := by
        refine Finset.card_bij (fun A _ => fun i : Fin n => decide (i ∈ A))
          (fun A hA => ?_) (fun A₁ _ A₂ _ h => ?_) (fun x hx => ?_)
        · rw [mem_filter] at hA ⊢
          refine ⟨mem_univ _, Bool.eq_false_iff.2 hA.2⟩
        · ext i
          simpa using congrFun h i
        · refine ⟨univ.filter fun i => x i = true, ?_, ?_⟩
          · rw [mem_filter] at hx ⊢
            refine ⟨mem_powerset.2 (subset_univ _), ?_⟩
            have hfn : (fun i : Fin n => decide (i ∈ univ.filter fun j => x j = true)) = x := by
              funext i; cases hxi : x i <;> simp [hxi]
            rw [hfn]; exact Bool.eq_false_iff.1 hx.2
          · funext i; cases hxi : x i <;> simp [hxi]
      rw [heq, card_filter_parity_eq_false hn]
    simpa [base, CNF.parityOnEq] using hcard
  have hEnc : Encodes φ (parity n) := by
    rw [encodes_iff]
    intro x
    constructor
    · intro hpar
      -- Pick `y` with `y 0 = true` and `y 1 = false` so `posAux` and `negAux` both hold.
      let y : BitString s := fun j => decide (j.val = 0)
      refine ⟨y, ?_⟩
      rw [CNF.eval_append, hbaseLift_eval, hpar, Bool.true_and]
      have hpos_eval : posAux.eval (Sum.elim x y) = true :=
        (Clause.eval_eq_true_iff _ _).2 ⟨(Sum.inr ⟨0, by omega⟩, true),
          List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩, by simp [y]⟩
      have hneg_eval : negAux.eval (Sum.elim x y) = true :=
        (Clause.eval_eq_true_iff _ _).2 ⟨(Sum.inr ⟨1, by omega⟩, false),
          List.mem_map.2 ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩, by simp [y]⟩
      simp [CNF.eval_cons, CNF.eval_nil, c₁, c₂, c₃, c₄, Clause.eval_cons, hpos_eval, hneg_eval]
    · rintro ⟨y, hy⟩
      rw [CNF.eval_append, Bool.and_eq_true, hbaseLift_eval] at hy
      exact hy.1
  -- Cleanliness: `Nodup` and non-tautological for each clause
  have hcl_clean : ∀ cl ∈ φ, cl.Nodup ∧ ∀ l ∈ cl, l.negate ∉ cl := by
    intro cl hcl
    rcases List.mem_append.1 hcl with hB | hE
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hB)
      obtain ⟨y', rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc
      have hnodup : (Clause.exclude (univ : Finset (Fin n)) y').Nodup := by
        rw [Clause.exclude]
        exact (nodup_toList _).map fun a b h => (Prod.mk.inj h).1
      refine ⟨hnodup.map fun a b h => by
        obtain ⟨u, b₁⟩ := a; obtain ⟨v, b₂⟩ := b
        have := Prod.mk.inj h
        exact Prod.ext (Sum.inl.inj this.1) this.2, ?_⟩
      intro l hl hneg
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.1 hl
      obtain ⟨l₂, hl₂, hneg_eq⟩ := List.mem_map.1 hneg
      have h1 := (Clause.mem_exclude.1 hl₁).2
      have h2 := (Clause.mem_exclude.1 hl₂).2
      have hfst : l₂.1 = l₁.1 := Sum.inl.inj (Prod.mk.inj hneg_eq).1
      have hsnd : l₂.2 = !l₁.2 := (Prod.mk.inj hneg_eq).2
      rw [hfst] at h2
      rw [h1, h2] at hsnd
      cases y' l₁.1 <;> simp at hsnd
    · have hclean_cons (b₁ b₂ : Bool) :
          let cl' : Clause (Fin n ⊕ Fin s) :=
            (Sum.inl x₀, b₁) :: (List.finRange s).map fun j => (Sum.inr j, b₂)
          cl'.Nodup ∧ ∀ l ∈ cl', l.negate ∉ cl' := by
        refine ⟨List.nodup_cons.2 ⟨by simp,
          (List.nodup_finRange s).map fun a b h => Sum.inr.inj (Prod.mk.inj h).1⟩, ?_⟩
        intro l hl hneg
        simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hl hneg
        rcases hl with rfl | ⟨j, rfl⟩
        · rcases hneg with h | ⟨k, hk⟩
          · simp [Std.Sat.Literal.negate] at h
          · simp [Std.Sat.Literal.negate] at hk
        · rcases hneg with h | ⟨k, hk⟩
          · simp [Std.Sat.Literal.negate] at h
          · simp [Std.Sat.Literal.negate] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl
      · exact hclean_cons true true
      · exact hclean_cons false true
      · exact hclean_cons true false
      · exact hclean_cons false false
  -- Distinct clauses `φ.Nodup`
  have hbase_nodup : baseLift.Nodup := List.nodup_dedup _
  have hno_inr (c : Clause (Fin n ⊕ Fin s)) (hc : c ∈ baseLift) (j : Fin s) (b : Bool) :
      (Sum.inr j, b) ∉ c := by
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
    simp [Clause.relabel]
  have hmem_pos (j : Fin s) : (Sum.inr j, true) ∈ posAux :=
    List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
  have hmem_neg (j : Fin s) : (Sum.inr j, false) ∈ negAux :=
    List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
  have hextra_nodup : ([c₁, c₂, c₃, c₄] : CNF (Fin n ⊕ Fin s)).Nodup := by
    have hpos_ne_neg : posAux ≠ negAux := fun h => by
      have hm : (Sum.inr ⟨0, by omega⟩, true) ∈ negAux := h ▸ hmem_pos ⟨0, by omega⟩
      simp [negAux] at hm
    simp [c₁, c₂, c₃, c₄, hpos_ne_neg]
  have hdisj_base : ∀ cl ∈ baseLift, cl ∉ ([c₁, c₂, c₃, c₄] : CNF (Fin n ⊕ Fin s)) := by
    intro cl hcl hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hno_inr _ hcl ⟨0, by omega⟩ true (List.mem_cons_of_mem _ (hmem_pos ⟨0, by omega⟩))
    · exact hno_inr _ hcl ⟨0, by omega⟩ true (List.mem_cons_of_mem _ (hmem_pos ⟨0, by omega⟩))
    · exact hno_inr _ hcl ⟨0, by omega⟩ false (List.mem_cons_of_mem _ (hmem_neg ⟨0, by omega⟩))
    · exact hno_inr _ hcl ⟨0, by omega⟩ false (List.mem_cons_of_mem _ (hmem_neg ⟨0, by omega⟩))
  have hφ_nodup : φ.Nodup :=
    List.nodup_append.2 ⟨hbase_nodup, hextra_nodup, fun a ha b hb h => hdisj_base a ha (h ▸ hb)⟩
  -- Every auxiliary variable appears at least twice positively and twice negatively
  have hocc : ∀ j : Fin s,
      2 ≤ (φ.filter fun cl => (Sum.inr j, true) ∈ cl).length ∧
      2 ≤ (φ.filter fun cl => (Sum.inr j, false) ∈ cl).length := by
    intro j
    have hnotpos : (Sum.inr j, true) ∉ negAux := by simp [negAux]
    have hnotneg : (Sum.inr j, false) ∉ posAux := by simp [posAux]
    constructor
    · rw [show φ = baseLift ++ [c₁, c₂, c₃, c₄] from rfl, List.filter_append, List.length_append]
      have htail : (([c₁, c₂, c₃, c₄] : CNF (Fin n ⊕ Fin s)).filter
          fun cl => decide ((Sum.inr j, true) ∈ cl)).length = 2 := by
        simp [c₁, c₂, c₃, c₄, hmem_pos j, hnotpos]
      omega
    · rw [show φ = baseLift ++ [c₁, c₂, c₃, c₄] from rfl, List.filter_append, List.length_append]
      have htail : (([c₁, c₂, c₃, c₄] : CNF (Fin n ⊕ Fin s)).filter
          fun cl => decide ((Sum.inr j, false) ∈ cl)).length = 2 := by
        simp [c₁, c₂, c₃, c₄, hmem_neg j, hnotneg]
      omega
  -- Size bound violation
  have hlen_φ : φ.length ≤ 2 ^ (n - 1) + 4 := by
    have hdedup : baseLift.length ≤ (base.relabel (Sum.inl : Fin n → Fin n ⊕ Fin s)).length :=
      (List.dedup_sublist _).length_le
    have hrel : (base.relabel (Sum.inl : Fin n → Fin n ⊕ Fin s)).length = base.length := by
      simp [CNF.relabel]
    simp only [φ, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlt : (φ.length : ℝ) <
      c * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by
    have hlen_real : (φ.length : ℝ) ≤ ((2 ^ (n - 1) + 4 : ℕ) : ℝ) := by exact_mod_cast hlen_φ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : ((2 ^ (n - 1) + 4 : ℕ) : ℝ) < c * ((s + 1 : ℝ) / (n : ℝ)) := by
      have hmul : ((2 ^ (n - 1) + 4 : ℕ) : ℝ) * (n : ℝ) < c * (s : ℝ) :=
        (div_lt_iff₀ hc).1 hs_gt |>.trans_eq (mul_comm _ _)
      have hmul' : ((2 ^ (n - 1) + 4 : ℕ) : ℝ) * (n : ℝ) < c * (s + 1 : ℝ) := by nlinarith
      rw [mul_div_assoc', lt_div_iff₀ hn_pos]
      exact hmul'
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc (φ.length : ℝ) ≤ ((2 ^ (n - 1) + 4 : ℕ) : ℝ) := hlen_real
      _ < c * ((s + 1 : ℝ) / (n : ℝ)) := h1
      _ = c * ((s + 1 : ℝ) / (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ c * ((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by gcongr
      _ = c * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by ring
  exact ⟨s, φ, hEnc, hcl_clean, hφ_nodup, hocc, hlt⟩

/-! ### Depth-3 parity lower bounds via CNF encodings (`parity_cnf_encodings.tex:484-490`) -/

/-- Section 2.5 depth-3 formula corollary (`parity_cnf_encodings.tex:484-487`):
combining `lemma:circuit2encoding` with `eq:sm` immediately implies
`size(F) ≥ (1 / 32) * (2 ^ √n / n)` for every `Σ₃`-formula computing `PAR_n` (`n ≥ 1`). -/
theorem sigma3_formula_parity_lower_via_encoding {n : ℕ} (hn : 1 ≤ n)
    {F : Sigma3Formula n} (hF : ∀ x, F.eval x = parity n x) :
    (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ)) ≤ (F.size : ℝ) := by
  have hpos_true : 0 < #{x : BitString n | parity n x = true} := by
    rw [card_filter_parity_eq_true hn]; positivity
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hpos_true
  have hFne : 1 ≤ F.andCount := by
    obtain ⟨ψ, hψ, -⟩ := (Sigma3Formula.eval_eq_true_iff F x₀).1
      ((hF x₀).trans (mem_filter.1 hx₀).2)
    rw [Sigma3Formula.andCount_eq_length]
    exact List.length_pos_of_mem hψ
  by_cases ht : (2 : ℝ) ^ √(n : ℝ) ≤ (F.andCount : ℝ)
  · have h1 : (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ √(n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiv : (2 : ℝ) ^ √(n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) :=
        div_le_self (by positivity) hn1
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) by positivity]
    have hle : (F.andCount : ℝ) ≤ (F.size : ℝ) := by
      rw [Sigma3Formula.size_eq_add]
      exact_mod_cast Nat.le_add_right F.andCount F.orCount
    exact h1.trans (ht.trans hle)
  · push Not at ht
    set s := Nat.clog 2 F.andCount
    obtain ⟨φ, hEnc, hlen⟩ := sigma3_formula_to_encoding hF hFne le_rfl le_rfl
    have hlb := parity_encoding_size_lower_unconditional hn hEnc
    have hs_le : s ≤ Nat.ceil √(n : ℝ) := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 ?_
      have hlt : (F.andCount : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil √(n : ℝ)) := by
        calc (F.andCount : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := ht.le
          _ ≤ (2 : ℝ) ^ ((Nat.ceil √(n : ℝ) : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = (2 : ℝ) ^ (Nat.ceil √(n : ℝ)) := Real.rpow_natCast _ _
      exact_mod_cast hlt
    have hs_real : (s + 1 : ℝ) ≤ √(n : ℝ) + 2 := by
      have h1 : (s : ℝ) ≤ (Nat.ceil √(n : ℝ) : ℝ) := by exact_mod_cast hs_le
      have h2 : (Nat.ceil √(n : ℝ) : ℝ) < √(n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hexp : √(n : ℝ) - 2 ≤ (n : ℝ) / (s + 1 : ℝ) := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < s + 1)]
      have h0 : (√(n : ℝ) - 2) * (s + 1 : ℝ) ≤ (√(n : ℝ) - 2) * (√(n : ℝ) + 2) ∨
          √(n : ℝ) - 2 ≤ 0 := by
        by_cases hsign : 0 ≤ √(n : ℝ) - 2
        · exact Or.inl (mul_le_mul_of_nonneg_left hs_real hsign)
        · exact Or.inr (le_of_not_ge hsign)
      rcases h0 with hpos_mul | hneg_mul
      · nlinarith
      · have : (√(n : ℝ) - 2) * (s + 1 : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg_mul (by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hpow : (1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ)
          = (2 : ℝ) ^ (√(n : ℝ) - 2) := by
            rw [Real.rpow_sub two_pos]; norm_num; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hor_le : (φ.length : ℝ) ≤ (F.size : ℝ) := by
      have h1 : φ.length ≤ F.size := by
        rw [Sigma3Formula.size_eq_add]
        exact hlen.trans (Nat.le_add_left F.orCount F.andCount)
      exact_mod_cast h1
    calc (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ))
        = (1 / 8 : ℝ) * ((1 / (n : ℝ)) * ((1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ))) := by ring
      _ ≤ (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by gcongr
      _ ≤ (φ.length : ℝ) := hlb
      _ ≤ (F.size : ℝ) := hor_le

/-- Section 2.5 depth-3 circuit corollary (`parity_cnf_encodings.tex:488-490`):
combining `lemma:circuit2encoding` with `eq:sm` immediately implies
`size(C) ≥ (1 / 128) * (2 ^ √(n / 2) / n)` for every `Σ₃`-circuit computing `PAR_n` (`n ≥ 1`). -/
theorem sigma3_circuit_parity_lower_via_encoding {n : ℕ} (hn : 1 ≤ n)
    {C : Sigma3Circuit n} (hC : ∀ x, C.eval x = parity n x) :
    (1 / 128 : ℝ) * ((2 : ℝ) ^ √((n : ℝ) / 2) / (n : ℝ)) ≤ (C.size : ℝ) := by
  have hpos_true : 0 < #{x : BitString n | parity n x = true} := by
    rw [card_filter_parity_eq_true hn]; positivity
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hpos_true
  have hCne : 1 ≤ C.numAnds := by
    obtain ⟨j, -⟩ := (Sigma3Circuit.eval_eq_true_iff C x₀).1 ((hC x₀).trans (mem_filter.1 hx₀).2)
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at j; exact j.elim0)
  set u : ℝ := √((n : ℝ) / 2)
  by_cases ht : (2 : ℝ) ^ u ≤ (C.numAnds : ℝ)
  · have h1 : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) ≤ (2 : ℝ) ^ u := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiv : (2 : ℝ) ^ u / (n : ℝ) ≤ (2 : ℝ) ^ u := div_le_self (by positivity) hn1
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ u by positivity]
    have hle : (C.numAnds : ℝ) ≤ (C.size : ℝ) := by
      rw [Sigma3Circuit.size_eq_add]
      exact_mod_cast Nat.le_add_right C.numAnds C.numClauses
    exact h1.trans (ht.trans hle)
  · push Not at ht
    set s := Nat.clog 2 C.numAnds
    obtain ⟨φ, hEnc, hlen, -⟩ := sigma3_circuit_to_encoding hC hCne le_rfl le_rfl
    have hlb := parity_encoding_size_lower_unconditional hn hEnc
    have hs_le : s ≤ Nat.ceil u := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 ?_
      have hlt : (C.numAnds : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil u) := by
        calc (C.numAnds : ℝ) ≤ (2 : ℝ) ^ u := ht.le
          _ ≤ (2 : ℝ) ^ ((Nat.ceil u : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = (2 : ℝ) ^ (Nat.ceil u) := Real.rpow_natCast _ _
      exact_mod_cast hlt
    have hs_real : (s + 1 : ℝ) ≤ u + 2 := by
      have h1 : (s : ℝ) ≤ (Nat.ceil u : ℝ) := by exact_mod_cast hs_le
      have h2 : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hexp : 2 * u - 4 ≤ (n : ℝ) / (s + 1 : ℝ) := by
      have hsq : u * u = (n : ℝ) / 2 := Real.mul_self_sqrt (by positivity)
      have hn_eq : (n : ℝ) = 2 * (u * u) := by linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < s + 1)]
      by_cases hsign : 0 ≤ 2 * u - 4
      · have hmul : (2 * u - 4) * (s + 1 : ℝ) ≤ (2 * u - 4) * (u + 2) :=
          mul_le_mul_of_nonneg_left hs_real hsign
        nlinarith
      · have hneg : (2 * u - 4) * (s + 1 : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hpow : (1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u) ≤
        (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      calc (1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u)
          = (2 : ℝ) ^ (2 * u - 4) := by
            rw [Real.rpow_sub two_pos, ← Real.rpow_add two_pos, show u + u = 2 * u by ring]
            norm_num; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hrt : (φ.length : ℝ) ≤ (C.numClauses : ℝ) * (C.numAnds : ℝ) := by exact_mod_cast hlen
    have hAndPos : (0 : ℝ) < (C.numAnds : ℝ) := by exact_mod_cast hCne
    have hr_ge : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) ≤ (C.numClauses : ℝ) := by
      have hmul : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (C.numAnds : ℝ) ≤
          (C.numClauses : ℝ) * (C.numAnds : ℝ) := by
        calc (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (C.numAnds : ℝ)
            ≤ (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (2 : ℝ) ^ u := by gcongr
          _ = (1 / 8 : ℝ) * ((1 / (n : ℝ)) * ((1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u))) := by
              ring
          _ ≤ (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by gcongr
          _ ≤ (φ.length : ℝ) := hlb
          _ ≤ (C.numClauses : ℝ) * (C.numAnds : ℝ) := hrt
      exact le_of_mul_le_mul_right hmul hAndPos
    have hle : (C.numClauses : ℝ) ≤ (C.size : ℝ) := by
      rw [Sigma3Circuit.size_eq_add]
      exact_mod_cast Nat.le_add_left C.numClauses C.numAnds
    exact hr_ge.trans hle

end Papers.arxiv_2203_01082
