module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_47.Defs
public import CslibFrontier.Logics.Propositional.CNF.Coding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.lipics_mfcs_2022_47.DepthThree
import Papers.lipics_mfcs_2022_47.UpperBounds
import CslibFrontier.Logics.Propositional.Parity
import CslibFrontier.Logics.Propositional.Parity.DepthThree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Lower Bounds for CNF Encodings of Parity with Limited Non-Determinism

This module formalizes Lemmas 5 and 6, Theorem 1 parts (1) and (2), and the Section 2.5 depth-3
formula and circuit lower bounds for `PARₙ` from *CNF Encodings of Parity*
(`doi:10.4230/LIPIcs.MFCS.2022.47`).

## Main results

* `Papers.lipics_mfcs_2022_47.lemma5_coding_weight`: Lemma 5 — the weighted satisfiability
  coding lemma (`CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le`).
* `Papers.lipics_mfcs_2022_47.lemma6_coding_width`: Lemma 6 — isolated solutions of a `k`-CNF
  (`CNF.card_isolatedInputs_mul_two_rpow_le`).
* `Papers.lipics_mfcs_2022_47.theorem1_part2_nat`,
  `Papers.lipics_mfcs_2022_47.theorem1_part2`: Theorem 1 (2) — any `k`-CNF encoding of `PARₙ`
  with `s` auxiliary variables satisfies `k ≥ n / (s + 1)`.
* `Papers.lipics_mfcs_2022_47.theorem1_part1_limited`: Theorem 1 (1) in the limited
  non-determinism regime `(s + 1) + 1 / n ≤ n * ln 2` —
  `((s + 1) / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`.
* `Papers.lipics_mfcs_2022_47.theorem1_part1_le_n`: Theorem 1 (1) for all `s ≤ n` —
  `((s + 1) / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`.
* `Papers.lipics_mfcs_2022_47.theorem1_part1_unconditional`: unconditional size lower bound
  for all `n ≥ 1` and all `s : ℕ` — `(1 / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`.
* `Papers.lipics_mfcs_2022_47.theorem1_part1_unbounded_s_counterexample`: Formalization Note
  counterexample showing that the extra `(s + 1)` factor cannot hold unconditionally for
  unbounded `s`, even when every auxiliary variable appears both positively and negatively.
* `Papers.lipics_mfcs_2022_47.sigmaThreeFormula_parity_lower_bound`,
  `Papers.lipics_mfcs_2022_47.sigmaThreeCircuit_parity_lower_bound`: Section 2.5 depth-3
  formula (`Ω(2 ^ √n / n)`) and circuit (`Ω(2 ^ √(n / 2) / n)`) lower bounds for `PARₙ`.
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### Lemmas 5 and 6: Satisfiability Coding Lemmas -/

/-- **Lemma 5** (Section 3.1, Paturi–Pudlák–Zane weighted coding lemma): in any CNF formula `φ` over
`n` variables, the number of satisfying assignments of critical-width weight at least `μ` is at
most `2 ^ (n - μ)` (stated multiplicatively as `#S * 2 ^ μ ≤ 2 ^ n`). -/
theorem lemma5_coding_weight {n : ℕ} (φ : CNF (Fin n)) (μ : ℝ) :
    (#{x : BitString n | φ.eval x = true ∧ μ ≤ ∑ i, 1 / (φ.critWidth x i : ℝ)} : ℝ) *
      (2 : ℝ) ^ μ ≤ (2 : ℝ) ^ n :=
  CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le φ μ

/-- **Lemma 6** (Section 3.2, Paturi–Pudlák–Zane width coding lemma): in any `k`-CNF formula `φ`
(`k ≥ 1`) over `n` variables, the number of isolated satisfying assignments is at most
`2 ^ (n * (1 - 1 / k))` (stated multiplicatively as `#S * 2 ^ (n / k) ≤ 2 ^ n`). -/
theorem lemma6_coding_width {n k : ℕ} (hk1 : 1 ≤ k) {φ : CNF (Fin n)}
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / k) ≤ (2 : ℝ) ^ n :=
  CNF.card_isolatedInputs_mul_two_rpow_le hk1 hk

/-! ### Theorem 1 (2): Clause width lower bound `k ≥ n / (s + 1)` -/

/-- **Theorem 1 (2)** (integer form, Section 3.2): If `F` is a `k`-CNF encoding of `PARₙ` with `s`
non-deterministic variables, then `n ≤ k * (s + 1)`. -/
theorem theorem1_part2_nat {n s k : ℕ} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding (parity n) F) (hk : ∀ c ∈ F, c.length ≤ k) :
    n ≤ k * (s + 1) := by
  by_cases hn0 : n = 0
  · subst hn0; omega
  have hn : 1 ≤ n := by omega
  by_cases hk0 : k = 0
  · subst hk0
    exfalso
    have hlen : 1 ≤ F.length := one_le_length_of_isCNFEncoding_parity hF
    obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (by omega : 0 < F.length)
    have hcnil : c = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hk c hc))
    have hx_true : ∃ x : BitString n, parity n x = true := by
      refine ⟨fun i ↦ decide (i.val = 0), ?_⟩
      change parityOn Finset.univ (fun i : Fin n ↦ decide (i.val = 0)) = true
      rw [parityOn_eq_sum]
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [this]
        rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨x, hx⟩ := hx_true
    obtain ⟨y, hy⟩ := (isCNFEncoding_iff.mp hF x).1 hx
    have hceval := (CNF.eval_eq_true_iff _ F).1 hy c hc
    rw [hcnil] at hceval
    exact Bool.false_ne_true hceval
  have hk1 : 1 ≤ k := by omega
  let Fs := expandToSigmaThreeFormula F
  have hFs3 := lemma3_formula hF
  obtain ⟨ht, _, heval⟩ := SigmaThreeFormula.isSigmaThree_iff.mp hFs3
  rw [SigmaThreeFormula.numAnds_def] at ht
  have hFs_eval : ∀ x, (Fs.any fun φ ↦ φ.eval x) = parity n x := fun x ↦ by
    simpa [SigmaThreeFormula.eval_def] using heval x
  have hFs_width : ∀ φ ∈ Fs, ∀ c ∈ φ, c.length ≤ k := by
    intro φ hφ c hc
    obtain ⟨y, rfl⟩ := mem_expandToSigmaThreeFormula.mp hφ
    exact length_le_of_mem_restrictAux hk y hc
  have hbound := CNF.two_rpow_le_length_of_any_eval_eq_parity hn hk1 hFs_width hFs_eval
  have hlen_le : (Fs.length : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast ht
  have hpow : (2 : ℝ) ^ ((n : ℝ) / k - 1) ≤ (2 : ℝ) ^ (s : ℝ) := hbound.trans hlen_le
  have hexp : (n : ℝ) / k - 1 ≤ (s : ℝ) :=
    (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
  have hkpos : (0 : ℝ) < k := by positivity
  have hmul : (n : ℝ) ≤ (k : ℝ) * ((s : ℝ) + 1) := by
    have : (n : ℝ) / k ≤ (s : ℝ) + 1 := by linarith
    rwa [div_le_iff₀ hkpos, mul_comm] at this
  have hnat : (n : ℝ) ≤ ((k * (s + 1) : ℕ) : ℝ) := by
    push_cast
    exact hmul
  exact_mod_cast hnat

/-- **Theorem 1 (2)** (Section 3.2): If `F` is a `k`-CNF encoding of `PARₙ` with `s`
non-deterministic variables, then `n / (s + 1) ≤ k`. -/
theorem theorem1_part2 {n s k : ℕ} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding (parity n) F) (hk : ∀ c ∈ F, c.length ≤ k) :
    (n : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hspos]
  have hnat : (n : ℝ) ≤ ((k * (s + 1) : ℕ) : ℝ) := by
    exact_mod_cast theorem1_part2_nat hF hk
  simpa [Nat.cast_mul] using hnat

/-! ### Theorem 1 (1): Size lower bound for CNF encodings with limited non-determinism -/

/-- Critical-width counting bound for the restrictions `restrictAux F y`: the sum of
`1 / (ℓ(x, i) * 2 ^ (n - ℓ(x, i)))` over pairs `(x, i) ∈ P` where `restrictAux F (Y x)` has a
critical clause for `i` at `x` is at most `F.length`. -/
private theorem sum_inv_critWidth_mul_two_pow_le_length {n s : ℕ} (F : CNF (Fin n ⊕ Fin s))
    {P : Finset (BitString n × Fin n)} {Y : BitString n → BitString s}
    (hcrit : ∀ p ∈ P, ∃ c ∈ restrictAux F (Y p.1), CNF.Critical p.1 c p.2) :
    (∑ p ∈ P,
      1 / (((restrictAux F (Y p.1)).critWidth p.1 p.2 : ℝ) *
        (2 : ℝ) ^ (n - (restrictAux F (Y p.1)).critWidth p.1 p.2))) ≤
      (F.length : ℝ) := by
  have hcl : ∀ p ∈ P, ∃ c ∈ restrictAux F (Y p.1), CNF.Critical p.1 c p.2 ∧
      (c.map Prod.fst).toFinset.card = (restrictAux F (Y p.1)).critWidth p.1 p.2 := fun p hp ↦
    CNF.exists_critical_card_eq_critWidth (hcrit p hp)
  choose! cl hclF hclc hclw using hcl
  have hvars (c : Clause (Fin n)) : (c.map Prod.fst).toFinset = c.toFinset.image Prod.fst := by
    ext; simp
  let Cl : Finset (Finset (Literal (Fin n))) := (F.map fun c ↦ (projectDet c).toFinset).toFinset
  have hmaps : ∀ p ∈ P, (cl p).toFinset ∈ Cl := fun p hp ↦ by
    obtain ⟨c, hcF, -, hproj⟩ := mem_restrictAux.mp (hclF p hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hcF, by rw [hproj]⟩)
  have hCl_card : (#Cl : ℝ) ≤ (F.length : ℝ) := by
    exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine ((Finset.sum_le_sum fun C _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])).trans hCl_card
  rcases ({p ∈ P | (cl p).toFinset = C} : Finset _).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he, Finset.sum_empty]; exact zero_le_one
  obtain ⟨hp₀P, hp₀C⟩ := Finset.mem_filter.mp hp₀
  set v := ((cl p₀).map Prod.fst).toFinset.card
  have hℓ : ∀ p ∈ ({p ∈ P | (cl p).toFinset = C} : Finset _),
      (restrictAux F (Y p.1)).critWidth p.1 p.2 = v := fun p hp ↦ by
    obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
    rw [← hclw p hpP, hvars, hpC, ← hp₀C, ← hvars]
  have hv : 0 < v := hℓ p₀ hp₀ ▸ CNF.critWidth_pos (hcrit p₀ hp₀P)
  have hfib : #{p ∈ P | (cl p).toFinset = C} ≤ v * 2 ^ (n - v) := by
    refine (Finset.card_le_card fun p hp ↦ ?_).trans (CNF.card_filter_critical_prod_le (cl p₀))
    obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (CNF.critical_congr fun l ↦ ?_).1 (hclc p hpP)⟩
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := cl p₀), hpC, hp₀C]
  rw [Finset.sum_congr rfl fun p hp ↦ show
      1 / (((restrictAux F (Y p.1)).critWidth p.1 p.2 : ℝ) *
          (2 : ℝ) ^ (n - (restrictAux F (Y p.1)).critWidth p.1 p.2)) =
        1 / ((v : ℝ) * (2 : ℝ) ^ (n - v)) by rw [hℓ p hp],
    Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one (mul_pos (Nat.cast_pos.mpr hv) (by positivity))]
  exact_mod_cast hfib

/-- Core split bound for any CNF encoding `F` of `PARₙ` (`n ≥ 1`) at threshold `0 < μ ≤ n * ln 2`:
`2 ^ (n - 1) * (1 - 2 ^ (s + 1 - μ)) * (μ * 2 ^ (n / μ)) ≤ 2 ^ n * F.length`. -/
private theorem parity_encoding_split_bound {n s : ℕ} (hn : 1 ≤ n)
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F)
    {μ : ℝ} (hμ : 0 < μ) (hμn : μ ≤ (n : ℝ) * Real.log 2) :
    ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n + s - μ)) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) ≤
      (F.length : ℝ) * (2 : ℝ) ^ n := by
  set S := BitString.isolatedInputs (parity n) true
  have hchoose : ∀ x ∈ S, ∃ y : BitString s, (restrictAux F y).eval x = true := fun x hx ↦ by
    obtain ⟨y, hy⟩ := (isCNFEncoding_iff.mp hF x).1 (BitString.mem_isolatedInputs.mp hx).1
    exact ⟨y, by rwa [eval_restrictAux]⟩
  choose! Y hYx using hchoose
  have hcrit : ∀ x ∈ S, ∀ i : Fin n, ∃ c ∈ restrictAux F (Y x), CNF.Critical x c i :=
    fun x hx i ↦ by
      refine CNF.exists_critical (hYx x hx) ?_
      rw [eval_restrictAux]
      have hpar : parity n (Function.update x i (!x i)) = false :=
        (BitString.mem_isolatedInputs.mp hx).2 i
      by_contra htrue
      have htrue' : F.eval (Sum.elim (Function.update x i (!x i)) (Y x)) = true :=
        Bool.eq_true_of_not_eq_false htrue
      have hp := (isCNFEncoding_iff.mp hF (Function.update x i (!x i))).2 ⟨Y x, htrue'⟩
      exact Bool.false_ne_true (hpar.symm.trans hp)
  set w : BitString n → ℝ := fun x ↦ ∑ i, 1 / ((restrictAux F (Y x)).critWidth x i : ℝ)
  set S₁ := S.filter fun x ↦ μ ≤ w x
  set S₂ := S.filter fun x ↦ ¬ μ ≤ w x
  -- Bound on heavy inputs `S₁` using Lemma 5 summed over all `y : BitString s`.
  have h₁ : (#S₁ : ℝ) * (2 : ℝ) ^ μ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := by
    let A : BitString s → Finset (BitString n) := fun y ↦
      Finset.univ.filter fun x ↦
        (restrictAux F y).eval x = true ∧ μ ≤ ∑ i, 1 / ((restrictAux F y).critWidth x i : ℝ)
    have hsub : S₁ ⊆ (Finset.univ : Finset (BitString s)).biUnion A := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨Y x, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYx x hxS, hwx⟩⟩
    have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (BitString s))
      (fun y ↦ (#(A y) : ℝ) * (2 : ℝ) ^ μ) ((2 : ℝ) ^ n)
      (fun y _ ↦ lemma5_coding_weight (restrictAux F y) μ)
    rw [← Finset.sum_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hsum
    have hcard_le : (#S₁ : ℝ) ≤ ∑ y : BitString s, (#(A y) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (#S₁ : ℝ) * (2 : ℝ) ^ μ
        ≤ (∑ y : BitString s, (#(A y) : ℝ)) * (2 : ℝ) ^ μ :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ n := hsum
      _ = (2 : ℝ) ^ s * (2 : ℝ) ^ n := by norm_cast
  -- Bound on light inputs `S₂` using critical-width convexity and distinct clause counting.
  have h₂ : (#S₂ : ℝ) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) ≤ (F.length : ℝ) * (2 : ℝ) ^ n := by
    have ha := sum_inv_critWidth_mul_two_pow_le_length F (P := S₂ ×ˢ Finset.univ) (Y := Y)
      (fun p hp ↦ hcrit p.1 (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1 p.2)
    have hb := Finset.card_nsmul_le_sum S₂
      (fun x ↦ (2 : ℝ) ^ n * ∑ i : Fin n,
        1 / (((restrictAux F (Y x)).critWidth x i : ℝ) *
          (2 : ℝ) ^ (n - (restrictAux F (Y x)).critWidth x i)))
      (μ * (2 : ℝ) ^ ((n : ℝ) / μ))
      (fun x hx ↦ CNF.mul_two_rpow_div_le_two_pow_mul_sum_critWidth hμ hμn
        (hcrit x (Finset.mem_filter.mp hx).1) (not_le.mp (Finset.mem_filter.mp hx).2).le)
    rw [Finset.sum_product] at ha
    rw [nsmul_eq_mul, ← Finset.mul_sum] at hb
    rw [mul_comm (F.length : ℝ)]
    exact hb.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  -- Combine `#S₁ + #S₂ = 2 ^ (n - 1)` with `h₁` and `h₂`.
  have hS : (#S₁ : ℝ) + (#S₂ : ℝ) = (2 : ℝ) ^ (n - 1) := by
    have hcard : #S₁ + #S₂ = #S := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ μ ≤ w x)
    rw [BitString.card_isolatedInputs_parity hn] at hcard
    exact_mod_cast hcard
  have hS₁_le : (#S₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + (s : ℝ) - μ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ μ := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    calc (#S₁ : ℝ) * (2 : ℝ) ^ μ
        ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := h₁
      _ = (2 : ℝ) ^ ((n : ℝ) + (s : ℝ)) := by
          rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast, mul_comm]
      _ = (2 : ℝ) ^ ((n : ℝ) + (s : ℝ) - μ) * (2 : ℝ) ^ μ := by
          rw [← Real.rpow_add two_pos, sub_add_cancel]
  have hS₂_ge : (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n : ℝ) + (s : ℝ) - μ) ≤ (#S₂ : ℝ) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hS₂_ge (by positivity)).trans h₂

/-- Elementary lower bound `1 / (4 * n) ≤ 1 - 2 ^ (- (1 / n))` for `1 ≤ n`. -/
private theorem one_div_four_mul_le_one_sub_two_rpow_neg_inv {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 - (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt : (1 : ℝ) / 2 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_lt : Real.log 2 < 1 := by
    linarith [Real.log_two_lt_d9]
  set u : ℝ := Real.log 2 / (n : ℝ)
  have hu : 0 < u := div_pos (by linarith) hnpos
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2pow : (2 : ℝ) ^ (-(1 / (n : ℝ))) = (Real.exp u)⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
    congr 1
    simp only [u]
    ring
  rw [h2pow]
  have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := by
    exact inv_anti₀ (by linarith) hexp
  have hfrac : (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 - (1 + u)⁻¹ := by
    have h1u : 0 < 1 + u := by linarith
    have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp
      ring
    rw [hsub, div_le_div_iff₀ (by positivity) h1u]
    have hnu : (n : ℝ) * u = Real.log 2 := mul_div_cancel₀ _ hnpos.ne'
    have hmul : 4 * (n : ℝ) * u = 4 * Real.log 2 := by
      rw [mul_assoc, hnu]
    nlinarith
  linarith

/-- **Theorem 1 (1)** (limited non-determinism regime, Section 3.1): For any CNF encoding `F` of
`PARₙ` (`n ≥ 1`) with `s` non-deterministic variables satisfying `s + 1 + 1 / n ≤ n * ln 2`,
`((s + 1) / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`. -/
theorem theorem1_part1_limited {n s : ℕ} (hn : 1 ≤ n)
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F)
    (hs : ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) * Real.log 2) :
    (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
      (F.length : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  set μ : ℝ := ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ)
  have hμ : 0 < μ := by positivity
  have hsplit := parity_encoding_split_bound hn hF hμ hs
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hpow_diff : (2 : ℝ) ^ ((n : ℝ) + (s : ℝ) - μ) =
      (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
    have hexp : (n : ℝ) + (s : ℝ) - μ = ((n - 1 : ℕ) : ℝ) + (-(1 / (n : ℝ))) := by
      have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      simp only [μ, hn', Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp, Real.rpow_add two_pos, Real.rpow_natCast]
  have hcoeff : (2 : ℝ) ^ (n - 1) * ((1 : ℝ) / (4 * (n : ℝ))) ≤
      (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n : ℝ) + (s : ℝ) - μ) := by
    rw [hpow_diff, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left
      (one_div_four_mul_le_one_sub_two_rpow_neg_inv hn) (by positivity)
  have hexp_ge : (n : ℝ) / ((s + 1 : ℕ) : ℝ) - 1 ≤ (n : ℝ) / μ := by
    have hdiff : (n : ℝ) / ((s + 1 : ℕ) : ℝ) - (n : ℝ) / μ =
        1 / (((s + 1 : ℕ) : ℝ) * μ) := by
      have hμ_sub : μ - ((s + 1 : ℕ) : ℝ) = 1 / (n : ℝ) := by simp [μ]
      field_simp [hspos.ne', hμ.ne', hnpos.ne']
      simp only [μ]
      field_simp [hnpos.ne']
      ring
    have hle1 : 1 / (((s + 1 : ℕ) : ℝ) * μ) ≤ 1 := by
      rw [div_le_one (mul_pos hspos hμ)]
      have hμ1 : (1 : ℝ) ≤ μ := by
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith
      nlinarith
    linarith
  have h2μ : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) / μ) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))
        = (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ) - 1) := by
          rw [Real.rpow_sub_one two_ne_zero]; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / μ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hμ_ge : ((s + 1 : ℕ) : ℝ) ≤ μ := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hprod : ((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))) ≤
      μ * (2 : ℝ) ^ ((n : ℝ) / μ) :=
    mul_le_mul hμ_ge h2μ (by positivity) hμ.le
  have hcomb : (2 : ℝ) ^ (n - 1) * ((1 : ℝ) / (4 * (n : ℝ))) *
      (((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)))) ≤
      (F.length : ℝ) * (2 : ℝ) ^ n :=
    (mul_le_mul hcoeff hprod (by positivity)
      ((mul_nonneg (by positivity) (by positivity)).trans hcoeff)).trans hsplit
  rw [h2n] at hcomb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hdiv : ((1 : ℝ) / (4 * (n : ℝ))) *
      (((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)))) ≤
      (F.length : ℝ) * 2 := by
    have hcomb' : (2 : ℝ) ^ (n - 1) * (((1 : ℝ) / (4 * (n : ℝ))) *
        (((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))))) ≤
        (2 : ℝ) ^ (n - 1) * ((F.length : ℝ) * 2) := by
      linarith
    exact le_of_mul_le_mul_left hcomb' hpos
  have heq : (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) *
      (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) * 2 =
      ((1 : ℝ) / (4 * (n : ℝ))) *
        (((s + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)))) := by
    ring
  linarith

/-- In the high-non-determinism regime `n * ln 2 < s + 1 + 1 / n` (for `n ≥ 1`), the exponent
`n / (s + 1)` is at most `3`, so `2 ^ (n / (s + 1)) ≤ 8`. -/
private theorem two_rpow_div_le_eight_of_large_s {n s : ℕ} (hn : 1 ≤ n)
    (hs : (n : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ 8 := by
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hexp : (n : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hspos]
    by_cases hn1 : n = 1
    · subst hn1
      have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      push_cast
      linarith
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by omega
        exact_mod_cast this
      have hinv : 1 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hlog : (69 / 100 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      nlinarith
  calc (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 8 := by norm_num

/-- **Theorem 1 (1)** (unconditional form, matching the Abstract and Section 2.5): For EVERY
`n ≥ 1`, EVERY `s : ℕ`, and every CNF encoding `F` of `PARₙ` with `s` non-deterministic
variables, `(1 / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`. -/
theorem theorem1_part1_unconditional {n s : ℕ} (hn : 1 ≤ n)
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F) :
    (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ (F.length : ℝ) := by
  by_cases hs : ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) * Real.log 2
  · have hlim := theorem1_part1_limited hn hF hs
    have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
    have hle : (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      gcongr
    exact hle.trans hlim
  · have hs' : (n : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) := lt_of_not_ge hs
    have h8 := two_rpow_div_le_eight_of_large_s hn hs'
    have hlen : (1 : ℝ) ≤ (F.length : ℝ) := by
      exact_mod_cast one_le_length_of_isCNFEncoding_parity hF
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (1 / (16 * (n : ℝ))) * 8 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h2 : (1 / (16 * (n : ℝ))) * 8 ≤ 1 := by
      have : (1 / (16 * (n : ℝ))) * 8 = 1 / (2 * (n : ℝ)) := by
        field_simp
        ring
      rw [this, div_le_one (by positivity)]
      linarith
    exact (h1.trans h2).trans hlen

/-- **Theorem 1 (1)** (sharp `(s + 1)` form for `s ≤ n`): For every `n ≥ 1`, every `s ≤ n`, and
every CNF encoding `F` of `PARₙ` with `s` non-deterministic variables,
`((s + 1) / (16 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`. -/
theorem theorem1_part1_le_n {n s : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n)
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F) :
    (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
      (F.length : ℝ) := by
  by_cases hs : ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) * Real.log 2
  · exact theorem1_part1_limited hn hF hs
  · have hs' : (n : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) := lt_of_not_ge hs
    have h8 := two_rpow_div_le_eight_of_large_s hn hs'
    have hlen : (1 : ℝ) ≤ (F.length : ℝ) := by
      exact_mod_cast one_le_length_of_isCNFEncoding_parity hF
    have hs_le : ((s + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : s + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have h1 : (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * 8 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h2 : (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * 8 ≤ 1 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have : (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * 8 = ((s + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        field_simp
        ring
      rw [this, div_le_one (by positivity)]
      exact hs_le
    exact (h1.trans h2).trans hlen

/-! ### Formalization Note witness: unbounded `s` counterexample for the extra `(s + 1)` factor -/

/-- For any `k` and `s` with `k + 3 ≤ s`, four non-tautological clauses over `Fin s` that contain
every variable twice positively and twice negatively, and are satisfied by any assignment `y'`
whose coordinates `k, k + 1, k + 2` are `true, true, false`. -/
private def fourAuxClausesAt (k s : ℕ) : CNF (Fin s) :=
  [ (List.finRange s).map (fun r ↦ (r, true)),
    (List.finRange s).map (fun r ↦ (r, false)),
    (List.finRange s).map (fun r ↦ (r, decide (r.val = k))),
    (List.finRange s).map (fun r ↦ (r, decide (r.val ≠ k))) ]

private theorem eval_fourAuxClausesAt {k s : ℕ} (hs : k + 3 ≤ s) {y' : BitString s}
    (h0 : y' ⟨k, by omega⟩ = true) (h1 : y' ⟨k + 1, by omega⟩ = true)
    (h2 : y' ⟨k + 2, by omega⟩ = false) :
    (fourAuxClausesAt k s).eval y' = true := by
  simp only [fourAuxClausesAt, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(⟨k, by omega⟩, true),
      List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩, h0⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(⟨k + 2, by omega⟩, false),
      List.mem_map.mpr ⟨⟨k + 2, by omega⟩, List.mem_finRange _, rfl⟩, h2⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(⟨k, by omega⟩, true),
      List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, by simp⟩, h0⟩
  · rw [Clause.eval_eq_true_iff]
    exact ⟨(⟨k + 1, by omega⟩, true),
      List.mem_map.mpr ⟨⟨k + 1, by omega⟩, List.mem_finRange _, by simp⟩, h1⟩

private theorem mem_fourAuxClausesAt_pos_neg {k s : ℕ} (r : Fin s) :
    (∃ cl ∈ fourAuxClausesAt k s, (r, true) ∈ cl) ∧
      (∃ cl ∈ fourAuxClausesAt k s, (r, false) ∈ cl) := by
  refine ⟨⟨(List.finRange s).map (fun r ↦ (r, true)), by simp [fourAuxClausesAt],
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩,
    ⟨(List.finRange s).map (fun r ↦ (r, false)), by simp [fourAuxClausesAt],
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩

/-- **Formalization Note witness** (Theorem 1 (1) / Eq. (2) for unbounded `s`): For any `n ≥ 1`
and any constant `c > 0`, there exist `s : ℕ` and a CNF encoding `F` of `PARₙ` with `s`
non-deterministic variables such that `F.length ≤ 4 * n + 4`, every auxiliary variable appears
both positively and negatively in `F`, and yet
`F.length < c * ((s + 1) / n) * 2 ^ (n / (s + 1))`. This shows that the `(s + 1)` numerator factor
in Theorem 1 (1) requires an upper bound on `s` (such as `s ≤ n` or `s + 1 ≤ n ^ 2`), whereas the
Abstract / Section 2.5 bound `Ω(2 ^ (n / (s + 1)) / n)` holds unconditionally for all `s`. -/
theorem theorem1_part1_unbounded_s_counterexample {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃ (s : ℕ) (F : CNF (Fin n ⊕ Fin s)),
      IsCNFEncoding (parity n) F ∧
      F.length ≤ 4 * n + 4 ∧
      (∀ r : Fin s, (∃ cl ∈ F, (Sum.inr r, true) ∈ cl) ∧
        (∃ cl ∈ F, (Sum.inr r, false) ∈ cl)) ∧
      (F.length : ℝ) <
        c * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt ((4 * (n : ℝ) + 4) * (n : ℝ) / c)
  let t : ℕ := max 3 t₀
  have ht3 : 3 ≤ t := le_max_left 3 t₀
  let s : ℕ := (n - 1) + t
  let embLeft : Fin n ⊕ Fin (n - 1) → Fin n ⊕ Fin s :=
    Sum.map id (Fin.castAdd t)
  let F₀ : CNF (Fin n ⊕ Fin (n - 1)) := parityBlockEncoding n (n - 1)
  let F : CNF (Fin n ⊕ Fin s) :=
    F₀.relabel embLeft ++ (fourAuxClausesAt (n - 1) s).relabel Sum.inr
  have hF0_enc : IsCNFEncoding (parity n) F₀ := isCNFEncoding_parityBlockEncoding n (n - 1)
  have hF0_len : F₀.length ≤ 4 * n := by
    dsimp only [F₀]
    have hq : (n + (n - 1)) / (n - 1 + 1) = 1 := by
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [h1]
      exact Nat.le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
        ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    have hlen := length_parityBlockEncoding_le_nat n (n - 1)
    rw [hq, Nat.sub_add_cancel hn] at hlen
    omega
  refine ⟨s, F, ?_, ?_, ?_, ?_⟩
  · -- Encoding correctness
    rw [isCNFEncoding_iff]
    intro x
    rw [isCNFEncoding_iff.mp hF0_enc x]
    constructor
    · rintro ⟨y, hy⟩
      let y' : BitString s := fun r ↦
        if h : r.val < n - 1 then y ⟨r.val, h⟩ else decide (r.val ≤ n)
      refine ⟨y', ?_⟩
      simp only [F, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have hcomp : Sum.elim x y' ∘ embLeft = Sum.elim x y := by
          funext v
          rcases v with i | r
          · rfl
          · simp [embLeft, y']
        rwa [hcomp]
      · have hcomp : Sum.elim x y' ∘ Sum.inr = y' := rfl
        rw [hcomp]
        refine eval_fourAuxClausesAt (k := n - 1) (s := s) (by omega) ?_ ?_ ?_
        · simp only [y', lt_irrefl, ↓reduceDIte, decide_eq_true_eq]; omega
        · have hnot : ¬ (n - 1 + 1 < n - 1) := by omega
          simp only [y', hnot, ↓reduceDIte, decide_eq_true_eq]; omega
        · have hnot : ¬ (n - 1 + 2 < n - 1) := by omega
          simp only [y', hnot, ↓reduceDIte, decide_eq_false_iff_not]; omega
    · rintro ⟨y', hy'⟩
      simp only [F, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hy'
      obtain ⟨hy1, _⟩ := hy'
      let y : BitString (n - 1) := fun r ↦ y' (Fin.castAdd t r)
      refine ⟨y, ?_⟩
      have hcomp : Sum.elim x y' ∘ embLeft = Sum.elim x y := by
        funext v
        rcases v with i | r <;> rfl
      rwa [hcomp] at hy1
  · -- Length bound `≤ 4 * n + 4`
    simp only [F, List.length_append, CNF.relabel, List.length_map, fourAuxClausesAt,
      List.length_cons, List.length_nil]
    omega
  · -- Every auxiliary variable appears both positively and negatively in `fourAuxClausesAt`
    intro r
    obtain ⟨⟨cl1, hcl1, hm1⟩, ⟨cl2, hcl2, hm2⟩⟩ := mem_fourAuxClausesAt_pos_neg (k := n - 1) r
    refine ⟨⟨cl1.relabel Sum.inr,
        List.mem_append_right _ (List.mem_map.mpr ⟨cl1, hcl1, rfl⟩),
        List.mem_map.mpr ⟨(r, true), hm1, rfl⟩⟩,
      ⟨cl2.relabel Sum.inr,
        List.mem_append_right _ (List.mem_map.mpr ⟨cl2, hcl2, rfl⟩),
        List.mem_map.mpr ⟨(r, false), hm2, rfl⟩⟩⟩
  · -- Strict inequality `F.length < c * ((s + 1) / n) * 2 ^ (n / (s + 1))`
    have hlenR : (F.length : ℝ) ≤ 4 * (n : ℝ) + 4 := by
      have hlen : F.length ≤ 4 * n + 4 := by
        simp only [F, List.length_append, CNF.relabel, List.length_map, fourAuxClausesAt,
          List.length_cons, List.length_nil]
        omega
      exact_mod_cast hlen
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have ht_lt : (4 * (n : ℝ) + 4) * (n : ℝ) / c < ((s + 1 : ℕ) : ℝ) := by
      have ht_le : (t₀ : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        have : t₀ ≤ s + 1 := by omega
        exact_mod_cast this
      exact ht₀.trans_le ht_le
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : 4 * (n : ℝ) + 4 < c * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [div_lt_iff₀ hc] at ht_lt
      rw [mul_div_assoc', lt_div_iff₀ hnpos]
      linarith
    calc (F.length : ℝ)
        ≤ 4 * (n : ℝ) + 4 := hlenR
      _ < c * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) := hmul
      _ = c * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ c * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2ge1 (by positivity)

/-! ### Section 2.5: Depth-3 `Σ₃`-formula and `Σ₃`-circuit lower bounds for `PARₙ` -/

/-- For every `t ≥ 1`, `2 ^ (Nat.clog 2 t + 1) ≤ 4 * t`. -/
private theorem two_pow_clog_add_one_le {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (Nat.clog 2 t + 1) ≤ 4 * t := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · have hpos : 1 ≤ Nat.clog 2 t := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 t - 1) < t := by
      by_contra hle
      have hle' : t ≤ 2 ^ (Nat.clog 2 t - 1) := not_lt.mp hle
      have hclog : Nat.clog 2 t ≤ Nat.clog 2 t - 1 :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr hle'
      omega
    have hpow : 2 ^ (Nat.clog 2 t + 1) = 4 * 2 ^ (Nat.clog 2 t - 1) := by
      have : Nat.clog 2 t + 1 = (Nat.clog 2 t - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [hpow]
    omega

/-- There exists an input `x : BitString n` with `parity n x = true` whenever `1 ≤ n`. -/
private theorem exists_parity_eq_true {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : BitString n, parity n x = true := by
  refine ⟨fun i ↦ decide (i.val = 0), ?_⟩
  change parityOn Finset.univ (fun i : Fin n ↦ decide (i.val = 0)) = true
  rw [parityOn_eq_sum, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [this]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 2.5 corollary (depth-3 formulas)**: Every `Σ₃(t, r)`-formula computing `PARₙ`
(`n ≥ 1`) has size `t + r ≥ 2 ^ √n / (16 * n)`. -/
theorem sigmaThreeFormula_parity_lower_bound {n t r : ℕ} (hn : 1 ≤ n)
    {Fs : SigmaThreeFormula n} (hFs : Fs.IsSigmaThree t r (parity n)) :
    (2 : ℝ) ^ Real.sqrt (n : ℝ) / (16 * (n : ℝ)) ≤ (t : ℝ) + (r : ℝ) := by
  obtain ⟨ht_le, _, heval⟩ := SigmaThreeFormula.isSigmaThree_iff.mp hFs
  have hFs_pos : 1 ≤ Fs.numAnds := by
    obtain ⟨x, hx⟩ := exists_parity_eq_true hn
    have htrue : Fs.eval x = true := (heval x).trans hx
    rw [SigmaThreeFormula.eval_def, List.any_eq_true] at htrue
    obtain ⟨φ, hφ, _⟩ := htrue
    rw [SigmaThreeFormula.numAnds_def]
    exact List.length_pos_of_mem hφ
  have ht1 : 1 ≤ t := hFs_pos.trans ht_le
  let s := Nat.clog 2 t
  obtain ⟨Φ, hΦ_enc, hΦ_len⟩ := lemma4_formula hFs_pos hFs
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hcase : Real.sqrt (n : ℝ) ≤ ((s + 1 : ℕ) : ℝ)
  · have h2t : (2 : ℝ) ^ (s + 1) ≤ 4 * (t : ℝ) := by
      exact_mod_cast two_pow_clog_add_one_le ht1
    have hpow : (2 : ℝ) ^ Real.sqrt (n : ℝ) ≤ 4 * (t : ℝ) := by
      calc (2 : ℝ) ^ Real.sqrt (n : ℝ)
          ≤ (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hcase
        _ = (2 : ℝ) ^ (s + 1) := Real.rpow_natCast 2 (s + 1)
        _ ≤ 4 * (t : ℝ) := h2t
    have hdiv : (2 : ℝ) ^ Real.sqrt (n : ℝ) / (16 * (n : ℝ)) ≤ (t : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
  · have hcase' : ((s + 1 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := lt_of_not_ge hcase
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hexp : Real.sqrt (n : ℝ) ≤ (n : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt (n : ℝ) * ((s + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hcase'.le hsqrt_pos.le
        _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le
    have hlb : (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (Φ.length : ℝ) :=
      theorem1_part1_unconditional hn hΦ_enc
    have hr : (Φ.length : ℝ) ≤ (r : ℝ) := by exact_mod_cast hΦ_len
    have hpow : (2 : ℝ) ^ Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h1 : (2 : ℝ) ^ Real.sqrt (n : ℝ) / (16 * (n : ℝ)) ≤
        (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    linarith [h1.trans (hlb.trans hr), show (0 : ℝ) ≤ (t : ℝ) by positivity]

/-- **Section 2.5 corollary (depth-3 circuits)**: Every `Σ₃(t, r)`-circuit computing `PARₙ`
(`n ≥ 1`) has size `t + r ≥ 2 ^ √(n / 2) / (4 * n)`. -/
theorem sigmaThreeCircuit_parity_lower_bound {n t r : ℕ} (hn : 1 ≤ n)
    {C : SigmaThreeCircuit n t r} (hC : C.Computes (parity n)) :
    (2 : ℝ) ^ Real.sqrt ((n : ℝ) / 2) / (4 * (n : ℝ)) ≤ (t : ℝ) + (r : ℝ) := by
  have ht1 : 1 ≤ t := by
    obtain ⟨x, hx⟩ := exists_parity_eq_true hn
    have htrue : C.eval x = true := (SigmaThreeCircuit.computes_iff.mp hC x).trans hx
    obtain ⟨j, _⟩ := (SigmaThreeCircuit.eval_eq_true_iff C x).mp htrue
    exact Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 j)
  let s := Nat.clog 2 t
  obtain ⟨Φ, hΦ_enc, hΦ_len⟩ := lemma4_circuit ht1 hC
  set u := Real.sqrt ((n : ℝ) / 2)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  by_cases hcase : u ≤ ((s + 1 : ℕ) : ℝ)
  · have h2t : (2 : ℝ) ^ (s + 1) ≤ 4 * (t : ℝ) := by
      exact_mod_cast two_pow_clog_add_one_le ht1
    have hpow : (2 : ℝ) ^ u ≤ 4 * (t : ℝ) := by
      calc (2 : ℝ) ^ u
          ≤ (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hcase
        _ = (2 : ℝ) ^ (s + 1) := Real.rpow_natCast 2 (s + 1)
        _ ≤ 4 * (t : ℝ) := h2t
    have hdiv : (2 : ℝ) ^ u / (4 * (n : ℝ)) ≤ (t : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
  · have hcase' : ((s + 1 : ℕ) : ℝ) < u := lt_of_not_ge hcase
    have hu_sq : u * u = (n : ℝ) / 2 := Real.mul_self_sqrt (by positivity)
    have hexp : 2 * u ≤ (n : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * u * ((s + 1 : ℕ) : ℝ)
          ≤ 2 * u * u := mul_le_mul_of_nonneg_left hcase'.le (by positivity)
        _ = 2 * (u * u) := by ring
        _ = (n : ℝ) := by rw [hu_sq]; ring
    have hlb : (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (Φ.length : ℝ) :=
      theorem1_part1_unconditional hn hΦ_enc
    have hlenR : (Φ.length : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) := by exact_mod_cast hΦ_len
    have hpow : ((2 : ℝ) ^ u) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      calc ((2 : ℝ) ^ u) ^ 2
          = (2 : ℝ) ^ u * (2 : ℝ) ^ u := sq _
        _ = (2 : ℝ) ^ (u + u) := (Real.rpow_add two_pos u u).symm
        _ = (2 : ℝ) ^ (2 * u) := by ring_nf
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hsq : ((2 : ℝ) ^ u / (4 * (n : ℝ))) ^ 2 ≤ ((t : ℝ) + (r : ℝ)) ^ 2 := by
      have h1 : ((2 : ℝ) ^ u / (4 * (n : ℝ))) ^ 2 ≤
          (1 / (16 * (n : ℝ))) * ((2 : ℝ) ^ u) ^ 2 := by
        rw [div_pow]
        have h16 : (16 * (n : ℝ)) ≤ (4 * (n : ℝ)) ^ 2 := by nlinarith
        have hdiv : ((2 : ℝ) ^ u) ^ 2 / (4 * (n : ℝ)) ^ 2 ≤
            ((2 : ℝ) ^ u) ^ 2 / (16 * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h16
        linarith [show (1 / (16 * (n : ℝ))) * ((2 : ℝ) ^ u) ^ 2 =
            ((2 : ℝ) ^ u) ^ 2 / (16 * (n : ℝ)) by ring]
      have h2 : (1 / (16 * (n : ℝ))) * ((2 : ℝ) ^ u) ^ 2 ≤
          (1 / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have h3 : 2 * (r : ℝ) * (t : ℝ) ≤ ((t : ℝ) + (r : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((t : ℝ) - (r : ℝ))]
      exact h1.trans (h2.trans (hlb.trans (hlenR.trans h3)))
    have hnonneg : 0 ≤ (t : ℝ) + (r : ℝ) := by positivity
    nlinarith [sq_nonneg ((t : ℝ) + (r : ℝ) - (2 : ℝ) ^ u / (4 * (n : ℝ)))]

end Papers.lipics_mfcs_2022_47

end
