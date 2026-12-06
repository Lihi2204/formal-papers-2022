module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs
public import Papers.arxiv_2202_14032.MaxInduced
public import Papers.arxiv_2202_14032.MaxInducedEH
public import Papers.arxiv_2202_14032.MaxInducedCatalan
public import Papers.arxiv_2202_14032.Separated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Stepping-Up Constructions (`arXiv:2202.14032v2`)

Formalizes Theorem `thm:step-up` (Section 1) and Section 3 of Dubroff–Girão–Hurley–Yap:

* `proposition_fmm` and `cliqueRainbowRamsey_fmm` — Proposition `fmm` via the first moment method
  (finite counting on edge colourings).
* `r_plus_one_step_up_first` and `r_plus_one_step_up_second` — Parts (a) and (b) of Theorem
  `thm:step-up`: the `k → k + 1` stepping-up inequalities (`p ≤ C_k - 2` and `p ≤ C_k`).
* `corollary_cliquescolours` and `corollary_3_3` — Corollaries `cor:cliquescolours` and
  `cor:(3,3)`: tower lower bounds of height `k - 1` for `r_k(t; q, 5)` and `r_k(t; 3, 3)`.
* `two_r_step_up` — Part (c) of Theorem `thm:step-up`: the `k → 2k` inequality (`p ≤ k!`).
* `theorem_step_up` — unified Theorem `thm:step-up` combining parts (a), (b), and (c).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### 1. Proposition `fmm`: First Moment Method Lower Bound -/

/-- Lower bound on binomial coefficients: for `2 * k ≤ t`, `t ^ k ≤ 2 ^ k * k! * t.choose k`. -/
private lemma pow_le_two_pow_mul_factorial_mul_choose {t k : ℕ} (hkt : 2 * k ≤ t) :
    t ^ k ≤ 2 ^ k * k.factorial * t.choose k := by
  have hdesc : t.choose k * k.factorial = t.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [mul_assoc, mul_comm k.factorial, hdesc]
  have hprod : t.descFactorial k = ∏ i ∈ Finset.range k, (t - i) :=
    Nat.descFactorial_eq_prod_range t k
  rw [hprod]
  have h2 : 2 ^ k * ∏ i ∈ Finset.range k, (t - i) = ∏ i ∈ Finset.range k, (2 * (t - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h2]
  calc t ^ k = ∏ _i ∈ Finset.range k, t := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, (2 * (t - i)) := by
        apply Finset.prod_le_prod
        intro i hi
        rw [Finset.mem_range] at hi
        omega

/-- Cardinality of `{e : Finset (Fin n) // e.card = k}` equals `n.choose k`. -/
private lemma card_kSubsets (n k : ℕ) :
    Fintype.card {e : Finset (Fin n) // e.card = k} = n.choose k := by
  have hcard : Fintype.card {e : Finset (Fin n) // e.card = k} =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Fintype.card_of_bijective (f := fun e => ⟨e.1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩⟩) ?_ |>.trans (Fintype.card_coe _)
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simpa using hab
    · rintro ⟨e, he⟩
      exact ⟨⟨e, (Finset.mem_powersetCard.mp he).2⟩, rfl⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Number of `q`-colourings of `K_n^{(k)}` avoiding colour `col` on all `k`-subsets of a fixed
`t`-subset `S`. -/
private lemma card_avoiding_color_on_subset {n k t q : ℕ} (S : Finset (Fin n)) (hS : S.card = t)
    (htn : t ≤ n) (col : Fin q) :
    (Finset.univ.filter fun c : {e : Finset (Fin n) // e.card = k} → Fin q =>
      ∀ e : {e : Finset (Fin n) // e.card = k}, e.1 ⊆ S → c e ≠ col).card =
    (q - 1) ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
  let E := {e : Finset (Fin n) // e.card = k}
  let E₁ : Finset E := Finset.univ.filter fun e : E => e.1 ⊆ S
  let E₂ : Finset E := Finset.univ.filter fun e : E => ¬ e.1 ⊆ S
  have hE₁_card : E₁.card = t.choose k := by
    have hbij : E₁.card = (S.powersetCard k).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
        exact ⟨⟨e, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, hS]
  have hE₂_card : E₂.card = n.choose k - t.choose k := by
    have hsum : E₁.card + E₂.card = Fintype.card E := by
      have hdisj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : E₁ ∪ E₂ = Finset.univ := by
        ext e
        simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (e.1 ⊆ S)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hE : Fintype.card E = n.choose k := card_kSubsets n k
    have hle : t.choose k ≤ n.choose k := Nat.choose_le_choose k htn
    rw [hE] at hsum
    omega
  let Tgt := (E₁ → {x : Fin q // x ≠ col}) × (E₂ → Fin q)
  have hTgt_card : Fintype.card Tgt = (q - 1) ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      hE₁_card, hE₂_card, Fintype.card_fin]
    have hne : Fintype.card {x : Fin q // x ≠ col} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [hne]
  rw [← hTgt_card, ← Finset.card_univ (α := Tgt)]
  refine Finset.card_bij
    (fun c hc =>
      (fun e => ⟨c e.1, (Finset.mem_filter.mp hc).2 e.1 (Finset.mem_filter.mp e.2).2⟩,
       fun e => c e.1))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro c₁ _ c₂ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    funext e
    by_cases hsub : e.1 ⊆ S
    · have he1 : e ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      exact congrArg Subtype.val (congrFun h1 ⟨e, he1⟩)
    · have he2 : e ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      exact congrFun h2 ⟨e, he2⟩
  · rintro ⟨f, g⟩ _
    let c : E → Fin q := fun e =>
      if h : e.1 ⊆ S then (f ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
      else g ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hc_mem : c ∈ Finset.univ.filter fun c : E → Fin q => ∀ e : E, e.1 ⊆ S → c e ≠ col := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e hsub => ?_⟩
      simp only [c, hsub, ↓reduceDIte]
      exact (f ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩).2
    refine ⟨c, hc_mem, ?_⟩
    apply Prod.ext
    · funext ⟨e, he⟩
      have hsub : e.1 ⊆ S := (Finset.mem_filter.mp he).2
      ext
      simp only [c, hsub, ↓reduceDIte]
    · funext ⟨e, he⟩
      have hsub : ¬ e.1 ⊆ S := (Finset.mem_filter.mp he).2
      simp only [c, hsub, ↓reduceDIte]

/-- **Proposition `fmm`**: For every `k` and `q ≥ 1`, there exist `ε > 0` and `t₀` such that
for all `t > t₀`, there is a `(t; q, q)`-rainbow `q`-colouring of $K_n^{(k)}$ with
$n = \lfloor 2^{\varepsilon t^{k-1}} \rfloor$. -/
theorem proposition_fmm {k q : ℕ} (hq : 1 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      ∃ c : {e : Finset (Fin ⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊) // e.card = k} → Fin q,
        IsRainbow k t q q ⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊ c := by
  classical
  by_cases hk : 2 ≤ k
  · let ε : ℝ := 1 / ((2 : ℝ) ^ (k + 1) * (q : ℝ) * (k.factorial : ℝ))
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hεpos : 0 < ε := by positivity
    let t₀ : ℕ := max (2 * k) (2 ^ (k + 1) * q ^ 2 * k.factorial)
    refine ⟨ε, hεpos, t₀, fun t ht => ?_⟩
    let n : ℕ := ⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊
    by_cases htn : t ≤ n
    · by_contra hno
      push Not at hno
      let E := {e : Finset (Fin n) // e.card = k}
      let Bad (S : Finset (Fin n)) (col : Fin q) : Finset (E → Fin q) :=
        Finset.univ.filter fun c => ∀ e : E, e.1 ⊆ S → c e ≠ col
      have hcover : (Finset.univ : Finset (E → Fin q)) ⊆
          (Finset.univ.powersetCard t).biUnion fun S =>
            (Finset.univ : Finset (Fin q)).biUnion fun col => Bad S col := by
        intro c _
        have hnot := hno c
        rw [isRainbow_iff] at hnot
        push Not at hnot
        obtain ⟨S, hScard, hlt⟩ := hnot
        have hne_univ : cliqueColorSet c S ≠ Finset.univ := by
          intro heq
          rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
          exact lt_irrefl _ hlt
        have hcol_ex : ∃ col : Fin q, col ∉ cliqueColorSet c S := by
          by_contra hall
          push Not at hall
          apply hne_univ
          ext col
          simp [hall col]
        obtain ⟨col, hcol⟩ := hcol_ex
        rw [Finset.mem_biUnion]
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨col, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩⟩
        intro hceq
        exact hcol (mem_cliqueColorSet_iff.mpr ⟨e.1, e.2, he, hceq⟩)
      have hcard_univ : (Finset.univ : Finset (E → Fin q)).card = q ^ (n.choose k) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_kSubsets]
      have hcard_bound : q ^ (n.choose k) ≤
          n.choose t * q * (q - 1) ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
        calc q ^ (n.choose k)
            = (Finset.univ : Finset (E → Fin q)).card := hcard_univ.symm
          _ ≤ ((Finset.univ.powersetCard t).biUnion fun S =>
                (Finset.univ : Finset (Fin q)).biUnion fun col => Bad S col).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ S ∈ Finset.univ.powersetCard t,
                ((Finset.univ : Finset (Fin q)).biUnion fun col => Bad S col).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ S ∈ Finset.univ.powersetCard t, ∑ col : Fin q, (Bad S col).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ = ∑ _S ∈ Finset.univ.powersetCard t, ∑ _col : Fin q,
                (q - 1) ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
              refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun col _ => ?_
              exact card_avoiding_color_on_subset S (Finset.mem_powersetCard.mp hS).2 htn col
          _ = n.choose t * q * (q - 1) ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Finset.card_powersetCard, smul_eq_mul]
              ring
      have hchoose_le : t.choose k ≤ n.choose k := Nat.choose_le_choose k htn
      have hsplit : q ^ (n.choose k) = q ^ (t.choose k) * q ^ (n.choose k - t.choose k) := by
        rw [← pow_add, Nat.add_sub_of_le hchoose_le]
      rw [hsplit] at hcard_bound
      have hcancel : q ^ (t.choose k) ≤ n.choose t * q * (q - 1) ^ (t.choose k) :=
        Nat.le_of_mul_le_mul_right hcard_bound (Nat.pow_pos hq)
      have hreal : (1 : ℝ) ≤
          (n.choose t : ℝ) * (q : ℝ) * (1 - 1 / (q : ℝ)) ^ (t.choose k) := by
        have hcast : ((q ^ (t.choose k) : ℕ) : ℝ) ≤
            ((n.choose t * q * (q - 1) ^ (t.choose k) : ℕ) : ℝ) := by exact_mod_cast hcancel
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hq,
          Nat.cast_one] at hcast
        have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (t.choose k) := pow_pos hqpos _
        have hdiv := (div_le_div_iff_of_pos_right hpow_pos).mpr hcast
        rw [div_self (ne_of_gt hpow_pos), mul_div_assoc, ← div_pow] at hdiv
        have hsub : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
          rw [sub_div, div_self (ne_of_gt hqpos)]
        rwa [hsub] at hdiv
      -- Upper bound each factor by `Real.exp`
      have hchoose_pow : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
        have hnat : n.choose t ≤ n ^ t :=
          calc n.choose t ≤ n.choose t * t.factorial :=
                Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
            _ = n.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
            _ ≤ n ^ t := Nat.descFactorial_le_pow n t
        exact_mod_cast hnat
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1)) :=
        Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
      have hnt_le : (n : ℝ) ^ t ≤ Real.exp (ε * (t : ℝ) ^ k) := by
        have h1 : (n : ℝ) ^ t ≤ ((2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))) ^ t :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le t
        have h2 : ((2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))) ^ t = (2 : ℝ) ^ (ε * (t : ℝ) ^ k) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          congr 1
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ]
          ring
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (2 : ℝ) ^ (ε * (t : ℝ) ^ k) ≤ Real.exp (ε * (t : ℝ) ^ k) := by
          calc (2 : ℝ) ^ (ε * (t : ℝ) ^ k)
              ≤ (Real.exp 1) ^ (ε * (t : ℝ) ^ k) :=
                Real.rpow_le_rpow (by norm_num) h2e (by positivity)
            _ = Real.exp (ε * (t : ℝ) ^ k) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        exact h1.trans (h2 ▸ h3)
      have hq_le : (q : ℝ) ≤ Real.exp (q : ℝ) := by linarith [Real.add_one_le_exp (q : ℝ)]
      have hnn_1q : 0 ≤ 1 - 1 / (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have : 1 / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr hq1
        linarith
      have h1q_le :
          (1 - 1 / (q : ℝ)) ^ (t.choose k) ≤ Real.exp (-(t.choose k : ℝ) / (q : ℝ)) := by
        have hbase : 1 - 1 / (q : ℝ) ≤ Real.exp (-1 / (q : ℝ)) := by
          have h1 := Real.add_one_le_exp (-1 / (q : ℝ))
          have h2 : -1 / (q : ℝ) + 1 = 1 - 1 / (q : ℝ) := by ring
          linarith
        calc (1 - 1 / (q : ℝ)) ^ (t.choose k)
            ≤ (Real.exp (-1 / (q : ℝ))) ^ (t.choose k) := pow_le_pow_left₀ hnn_1q hbase _
          _ = Real.exp (-(t.choose k : ℝ) / (q : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hprod_le : (n.choose t : ℝ) * (q : ℝ) * (1 - 1 / (q : ℝ)) ^ (t.choose k) ≤
          Real.exp (ε * (t : ℝ) ^ k + (q : ℝ) - (t.choose k : ℝ) / (q : ℝ)) := by
        have h1 : (n.choose t : ℝ) * (q : ℝ) ≤ Real.exp (ε * (t : ℝ) ^ k) * Real.exp (q : ℝ) :=
          mul_le_mul (hchoose_pow.trans hnt_le) hq_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        have h2 := mul_le_mul h1 h1q_le (pow_nonneg hnn_1q _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        rw [← Real.exp_add, ← Real.exp_add] at h2
        simpa only [sub_eq_add_neg, neg_div] using h2
      -- Show exponent is strictly negative
      have h2kt : 2 * k ≤ t := by omega
      have htk_real : (t : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (t.choose k : ℝ) := by
        exact_mod_cast pow_le_two_pow_mul_factorial_mul_choose h2kt
      have hhalf1 : ε * (t : ℝ) ^ k ≤ (t.choose k : ℝ) / (2 * (q : ℝ)) := by
        have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * (q : ℝ) * (k.factorial : ℝ) := by positivity
        rw [show ε * (t : ℝ) ^ k = (t : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) * (q : ℝ) * (k.factorial : ℝ))
          by simp only [ε]; ring]
        rw [div_le_div_iff₀ hden (by positivity), pow_succ]
        nlinarith
      have hhalf2 : (q : ℝ) < (t.choose k : ℝ) / (2 * (q : ℝ)) := by
        have ht_gt : 2 ^ (k + 1) * q ^ 2 * k.factorial < t := by omega
        have ht_le_pow : t ≤ t ^ k := by
          calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt_real : (2 : ℝ) ^ (k + 1) * (q : ℝ) ^ 2 * (k.factorial : ℝ) < (t : ℝ) ^ k := by
          exact_mod_cast lt_of_lt_of_le ht_gt ht_le_pow
        have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
        have hmul_lt : (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * (q : ℝ) ^ 2) <
            (2 : ℝ) ^ k * (k.factorial : ℝ) * (t.choose k : ℝ) := by
          rw [pow_succ] at hlt_real; linarith
        have hq2_lt : 2 * (q : ℝ) ^ 2 < (t.choose k : ℝ) :=
          lt_of_mul_lt_mul_left hmul_lt hfac_pos.le
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hsum_div : (t.choose k : ℝ) / (2 * (q : ℝ)) + (t.choose k : ℝ) / (2 * (q : ℝ)) =
          (t.choose k : ℝ) / (q : ℝ) := by ring
      have hexp_neg : ε * (t : ℝ) ^ k + (q : ℝ) - (t.choose k : ℝ) / (q : ℝ) < 0 := by linarith
      have hlt1 : Real.exp (ε * (t : ℝ) ^ k + (q : ℝ) - (t.choose k : ℝ) / (q : ℝ)) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr hexp_neg
      linarith
    · -- Vacuous case `n < t`: no `t`-subset of `Fin n` exists
      refine ⟨fun _ => ⟨0, hq⟩, isRainbow_iff.mpr fun S hS => ?_⟩
      have hle : S.card ≤ n := by
        calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
          _ = n := Finset.card_fin n
      omega
  · -- Degenerate case `k < 2`: `k - 1 = 0`, so `n = 2 < t` for `t > 2`
    refine ⟨1, by norm_num, 2, fun t ht => ⟨fun _ => ⟨0, hq⟩, isRainbow_iff.mpr fun S hS => ?_⟩⟩
    have hn : ⌊(2 : ℝ) ^ ((1 : ℝ) * (t : ℝ) ^ (k - 1))⌋₊ = 2 := by
      rw [show k - 1 = 0 by omega, pow_zero, mul_one, Real.rpow_one]; norm_num
    have hle : S.card ≤ _ := (Finset.card_le_univ S).trans (Finset.card_fin _).le
    omega

/-- Corollary of Proposition `fmm` for `cliqueRainbowRamsey`: for every `k` and `q ≥ 2`,
$r_k(t; q, q) > 2^{\varepsilon t^{k-1}}$ for sufficiently large `t`. -/
theorem cliqueRainbowRamsey_fmm {k q : ℕ} (hq : 2 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      (2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1)) < (cliqueRainbowRamsey k t q q : ℝ) := by
  obtain ⟨ε, hε, t₀, h⟩ := proposition_fmm (by omega : 1 ≤ q)
  refine ⟨ε, hε, t₀, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := h t ht
  have hlt_nat : ⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊ < cliqueRainbowRamsey k t q q :=
    (lt_cliqueRainbowRamsey_iff_exists_isRainbow hq).mpr ⟨c, hc⟩
  have hlt1 : (2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1)) <
      (⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle2 : (⌊(2 : ℝ) ^ (ε * (t : ℝ) ^ (k - 1))⌋₊ : ℝ) + 1 ≤
      (cliqueRainbowRamsey k t q q : ℝ) := by exact_mod_cast hlt_nat
  linarith

/-! ### 2. Theorem thm:step-up (Parts (a) and (b)) -/

/-- The unique `StrictMono` permutation of `Fin k` is the identity `Equiv.refl (Fin k)`. -/
private lemma perm_eq_refl_of_strictMono {k : ℕ} {π : Equiv.Perm (Fin k)} (h : StrictMono π) :
    π = Equiv.refl (Fin k) := by
  have hge : ∀ (σ : Equiv.Perm (Fin k)), StrictMono σ → ∀ i : Fin k, i ≤ σ i := by
    intro σ hσ i
    obtain ⟨m, hm⟩ := i
    induction m with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ m ih =>
      have h1 : (⟨m, by omega⟩ : Fin k) ≤ σ ⟨m, by omega⟩ := ih (by omega)
      have h2 : σ ⟨m, by omega⟩ < σ ⟨m + 1, hm⟩ := hσ (Fin.lt_def.mpr (by dsimp; omega))
      have h1' : m ≤ (σ ⟨m, by omega⟩).val := Fin.le_def.mp h1
      have h2' : (σ ⟨m, by omega⟩).val < (σ ⟨m + 1, hm⟩).val := Fin.lt_def.mp h2
      exact Fin.le_def.mpr (by dsimp; omega)
  have hsymm : StrictMono π.symm := by
    intro a b hab
    by_contra hle
    push Not at hle
    have := h.monotone hle
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  ext i
  have h1 : i ≤ π i := hge π h i
  have h2 : π i ≤ π.symm (π i) := hge π.symm hsymm (π i)
  rw [Equiv.symm_apply_apply] at h2
  exact congrArg Fin.val (le_antisymm h2 h1)

/-- The unique `StrictAnti` permutation of `Fin k` is `reversePerm (Equiv.refl (Fin k))`. -/
private lemma perm_eq_reverseRefl_of_strictAnti {k : ℕ} {π : Equiv.Perm (Fin k)}
    (h : StrictAnti π) : π = reversePerm (Equiv.refl (Fin k)) := by
  have hmono : StrictMono (reversePerm π) := by
    intro a b hab
    simp only [reversePerm_apply]
    exact h (Fin.rev_lt_rev.mpr hab)
  have heq := perm_eq_refl_of_strictMono hmono
  rw [← reversePerm_reversePerm π, heq]

/-- Two order-isomorphic permutations of `Fin k` are equal. -/
private lemma perm_eq_of_isOrderIsomorphic {k : ℕ} {π₁ π₂ : Equiv.Perm (Fin k)}
    (h : IsOrderIsomorphic π₁ π₂) : π₁ = π₂ := by
  have hmono : StrictMono (π₂.symm.trans π₁) := by
    intro a b hab
    simp only [Equiv.trans_apply]
    rw [(isOrderIsomorphic_def π₁ π₂).mp h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hab
  have heq := perm_eq_refl_of_strictMono hmono
  exact Equiv.ext fun i => by
    have := congrArg (fun σ : Equiv.Perm (Fin k) => σ (π₂ i)) heq
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] using this

/-- The identity permutation has both `HasLeftProperty` and `HasRightProperty`. -/
private lemma refl_hasLeft_and_hasRight (k : ℕ) :
    HasLeftProperty (Equiv.refl (Fin k)) ∧ HasRightProperty (Equiv.refl (Fin k)) := by
  constructor
  · rw [hasLeftProperty_iff_avoids_132 (Equiv.refl (Fin k)).injective]
    rintro ⟨i, j, l, hij, hjl, -, hlj⟩
    exact not_lt_of_gt hjl hlj
  · rw [hasRightProperty_iff_avoids_231 (Equiv.refl (Fin k)).injective]
    rintro ⟨i, j, l, hij, hjl, hli, -⟩
    exact not_lt_of_gt (hij.trans hjl) hli

/-- The reversal permutation has both `HasLeftProperty` and `HasRightProperty`. -/
private lemma reverseRefl_hasLeft_and_hasRight (k : ℕ) :
    HasLeftProperty (reversePerm (Equiv.refl (Fin k))) ∧
    HasRightProperty (reversePerm (Equiv.refl (Fin k))) :=
  ⟨(hasLeftProperty_reversePerm_iff _).mpr (refl_hasLeft_and_hasRight k).2,
   (hasRightProperty_reversePerm_iff _).mpr (refl_hasLeft_and_hasRight k).1⟩

/-- Partitioning non-homogeneous permutations into `p - 2` pairwise disjoint families, each
containing a left-property permutation and a right-property permutation. -/
private lemma exists_nonHomog_perm_classes {k p : ℕ} (hk : 3 ≤ k) (hp3 : 3 ≤ p)
    (hpC : p ≤ catalan k) :
    ∃ C : Fin (p - 2) → Finset (Equiv.Perm (Fin k)),
      (∀ i j : Fin (p - 2), i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ (i : Fin (p - 2)), ∀ π ∈ C i,
        π ≠ Equiv.refl (Fin k) ∧ π ≠ reversePerm (Equiv.refl (Fin k))) ∧
      (∀ i : Fin (p - 2), (∃ π ∈ C i, HasLeftProperty π) ∧ (∃ π ∈ C i, HasRightProperty π)) := by
  classical
  let idP : Equiv.Perm (Fin k) := Equiv.refl (Fin k)
  let revP : Equiv.Perm (Fin k) := reversePerm (Equiv.refl (Fin k))
  have hid_ne_rev : idP ≠ revP := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin k) => (σ ⟨0, by omega⟩).val) h
    simp only [idP, revP, Equiv.refl_apply, reversePerm_apply, Fin.val_rev] at h0
    omega
  let L : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun π => HasLeftProperty π
  let R : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun π => HasRightProperty π
  have hLcard : L.card = catalan k := card_leftProperty_perms_eq_catalan k
  have hRcard : R.card = catalan k := card_rightProperty_perms_eq_catalan k
  let L' : Finset (Equiv.Perm (Fin k)) := (L.erase idP).erase revP
  let R' : Finset (Equiv.Perm (Fin k)) := (R.erase idP).erase revP
  have hidL : idP ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (refl_hasLeft_and_hasRight k).1⟩
  have hrevL : revP ∈ L.erase idP :=
    Finset.mem_erase.mpr ⟨hid_ne_rev.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reverseRefl_hasLeft_and_hasRight k).1⟩⟩
  have hidR : idP ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (refl_hasLeft_and_hasRight k).2⟩
  have hrevR : revP ∈ R.erase idP :=
    Finset.mem_erase.mpr ⟨hid_ne_rev.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reverseRefl_hasLeft_and_hasRight k).2⟩⟩
  have hL'card : L'.card = catalan k - 2 := by
    rw [Finset.card_erase_of_mem hrevL, Finset.card_erase_of_mem hidL, hLcard]; omega
  have hR'card : R'.card = catalan k - 2 := by
    rw [Finset.card_erase_of_mem hrevR, Finset.card_erase_of_mem hidR, hRcard]; omega
  set B : Finset (Equiv.Perm (Fin k)) := L' ∩ R'
  set A : Finset (Equiv.Perm (Fin k)) := L' \ R'
  set D : Finset (Equiv.Perm (Fin k)) := R' \ L'
  have hBA : B.card + A.card = catalan k - 2 := by
    have h : A.card + B.card = L'.card := Finset.card_sdiff_add_card_inter L' R'
    omega
  have hBD : B.card + D.card = catalan k - 2 := by
    have h : D.card + B.card = R'.card := by
      rw [show B = R' ∩ L' from Finset.inter_comm L' R']
      exact Finset.card_sdiff_add_card_inter R' L'
    omega
  have hAD : A.card = D.card := by omega
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eD : Fin A.card ≃ D := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAD])).symm
  let C : Fin (p - 2) → Finset (Equiv.Perm (Fin k)) := fun i =>
    if h : i.val < B.card then {(eB ⟨i.val, h⟩).1}
    else {(eA ⟨i.val - B.card, by omega⟩).1, (eD ⟨i.val - B.card, by omega⟩).1}
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro π hπi hπj
    simp only [C] at hπi hπj
    by_cases hi : i.val < B.card <;> by_cases hj : j.val < B.card
    · simp only [hi, hj, ↓reduceDIte, Finset.mem_singleton] at hπi hπj
      have heq := congrArg Fin.val (eB.injective (Subtype.ext (hπi.symm.trans hπj)))
      dsimp only at heq
      exact hij (Fin.ext heq)
    · simp only [hi, hj, ↓reduceDIte, Finset.mem_singleton, Finset.mem_insert] at hπi hπj
      have hBmem : π ∈ B := hπi ▸ (eB ⟨i.val, hi⟩).2
      rcases hπj with hA | hD
      · have hAmem : π ∈ A := hA ▸ (eA ⟨j.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hAmem).2 (Finset.mem_inter.mp hBmem).2
      · have hDmem : π ∈ D := hD ▸ (eD ⟨j.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hDmem).2 (Finset.mem_inter.mp hBmem).1
    · simp only [hi, hj, ↓reduceDIte, Finset.mem_singleton, Finset.mem_insert] at hπi hπj
      have hBmem : π ∈ B := hπj ▸ (eB ⟨j.val, hj⟩).2
      rcases hπi with hA | hD
      · have hAmem : π ∈ A := hA ▸ (eA ⟨i.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hAmem).2 (Finset.mem_inter.mp hBmem).2
      · have hDmem : π ∈ D := hD ▸ (eD ⟨i.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hDmem).2 (Finset.mem_inter.mp hBmem).1
    · simp only [hi, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hπi hπj
      rcases hπi with hAi | hDi <;> rcases hπj with hAj | hDj
      · have heq := congrArg Fin.val (eA.injective (Subtype.ext (hAi.symm.trans hAj)))
        exact hij (Fin.ext (by dsimp at heq; omega))
      · have hAmem : π ∈ A := hAi ▸ (eA ⟨i.val - B.card, by omega⟩).2
        have hDmem : π ∈ D := hDj ▸ (eD ⟨j.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hAmem).2 (Finset.mem_sdiff.mp hDmem).1
      · have hDmem : π ∈ D := hDi ▸ (eD ⟨i.val - B.card, by omega⟩).2
        have hAmem : π ∈ A := hAj ▸ (eA ⟨j.val - B.card, by omega⟩).2
        exact (Finset.mem_sdiff.mp hAmem).2 (Finset.mem_sdiff.mp hDmem).1
      · have heq := congrArg Fin.val (eD.injective (Subtype.ext (hDi.symm.trans hDj)))
        exact hij (Fin.ext (by dsimp at heq; omega))
  · intro i π hπ
    have hnot : ∀ σ ∈ L' ∪ R', σ ≠ idP ∧ σ ≠ revP := by
      intro σ hσ
      rcases Finset.mem_union.mp hσ with h | h
      · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1, (Finset.mem_erase.mp h).1⟩
      · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1, (Finset.mem_erase.mp h).1⟩
    apply hnot
    simp only [C] at hπ
    by_cases hi : i.val < B.card
    · simp only [hi, ↓reduceDIte, Finset.mem_singleton] at hπ
      exact Finset.mem_union_left _ (Finset.mem_inter.mp (hπ ▸ (eB ⟨i.val, hi⟩).2)).1
    · simp only [hi, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hπ
      rcases hπ with hA | hD
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mp (hA ▸ (eA ⟨i.val - B.card, by omega⟩).2)).1
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mp (hD ▸ (eD ⟨i.val - B.card, by omega⟩).2)).1
  · intro i
    simp only [C]
    by_cases hi : i.val < B.card
    · simp only [hi, ↓reduceDIte]
      have hBmem := (eB ⟨i.val, hi⟩).2
      have hLmem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hBmem).1).2).2
      have hRmem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hBmem).2).2).2
      exact ⟨⟨_, Finset.mem_singleton_self _, (Finset.mem_filter.mp hLmem).2⟩,
             ⟨_, Finset.mem_singleton_self _, (Finset.mem_filter.mp hRmem).2⟩⟩
    · simp only [hi, ↓reduceDIte]
      have hAmem := (eA ⟨i.val - B.card, by omega⟩).2
      have hDmem := (eD ⟨i.val - B.card, by omega⟩).2
      have hLmem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hAmem).1).2).2
      have hRmem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hDmem).1).2).2
      exact ⟨⟨_, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hLmem).2⟩,
             ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
               (Finset.mem_filter.mp hRmem).2⟩⟩

/-- Uniqueness of `orderEmbOfFin`: `(univ.image u).orderEmbOfFin _ = u` for `u : Fin m ↪o α`. -/
private lemma orderEmbOfFin_image_eq {m : ℕ} {α : Type*} [LinearOrder α]
    (u : Fin m ↪o α) (hcard : (Finset.univ.image u).card = m) :
    (Finset.univ.image u).orderEmbOfFin hcard = u :=
  DFunLike.ext' (Finset.orderEmbOfFin_unique hcard
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) u.strictMono).symm

/-- Any homogeneous `deltaSeq` is strictly monotone or strictly antitone. -/
private lemma strictMono_or_strictAnti_of_deltaSeq_homogeneous {n t : ℕ}
    (w : Fin (t + 1) ↪o Fin (2 ^ n)) (hhom : IsHomogeneous (deltaSeq w)) :
    StrictMono (deltaSeq w) ∨ StrictAnti (deltaSeq w) := by
  have hadj : ∀ (j : Fin t) (hj : j.val + 1 < t), deltaSeq w j ≠ deltaSeq w ⟨j.val + 1, hj⟩ := by
    intro j hj
    have h1 : w j.castSucc < w j.succ := w.strictMono Fin.castSucc_lt_succ
    have h2 : w j.succ < w ⟨j.val + 2, by omega⟩ :=
      w.strictMono (Fin.lt_def.mpr (by simp))
    have hne := (delta_trans_eq_max h1 h2).2
    have heq1 : (⟨j.val + 1, hj⟩ : Fin t).castSucc = j.succ := by ext; simp
    have heq2 : (⟨j.val + 1, hj⟩ : Fin t).succ = ⟨j.val + 2, by omega⟩ := by ext; simp
    simpa only [deltaSeq_apply, heq1, heq2] using hne
  rcases isHomogeneous_iff.mp hhom with hmono | hanti
  · left
    intro a b hab
    have hle : deltaSeq w a ≤ deltaSeq w b := hmono hab.le
    have hnext : (⟨a.val + 1, by omega⟩ : Fin t) ≤ b :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp hab; dsimp; omega)
    have h1 : deltaSeq w a ≤ deltaSeq w ⟨a.val + 1, by omega⟩ :=
      hmono (Fin.le_def.mpr (by dsimp; omega))
    have h2 : deltaSeq w ⟨a.val + 1, by omega⟩ ≤ deltaSeq w b := hmono hnext
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 (hadj a (by omega))) h2
  · right
    intro a b hab
    have hnext : (⟨a.val + 1, by omega⟩ : Fin t) ≤ b :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp hab; dsimp; omega)
    have h1 : deltaSeq w ⟨a.val + 1, by omega⟩ ≤ deltaSeq w a :=
      hanti (Fin.le_def.mpr (by dsimp; omega))
    have h2 : deltaSeq w b ≤ deltaSeq w ⟨a.val + 1, by omega⟩ := hanti hnext
    exact lt_of_le_of_lt h2 (lt_of_le_of_ne h1 (hadj a (by omega)).symm)

/-- Lifting lemma for a max-induced homogeneous subsequence of length `≥ t` in `deltaSeq v`:
produces a `t`-subset `D ⊆ Fin n` and a direction (`StrictMono` or `StrictAnti`) such that every
`k`-subset `f ⊆ D` is realized as `Finset.univ.image (deltaSeq (e.orderEmbOfFin he))` for a
`(k + 1)`-subset `e ⊆ S` whose `deltaSeq` is strictly monotone (resp. strictly antitone). -/
private lemma lift_homogeneous_subseq {n k t l : ℕ} {S : Finset (Fin (2 ^ n))}
    (v : Fin (l + 1) ↪o Fin (2 ^ n)) (hvS : ∀ r, v r ∈ S)
    {m : ℕ} (idx : Fin m ↪o Fin l) (hMI : IsMaxInduced (deltaSeq v) idx)
    (hhom : IsHomogeneous (deltaSeq v ∘ idx)) (htm : t ≤ m) :
    ∃ D : Finset (Fin n), D.card = t ∧
      ((∀ (f : Finset (Fin n)), f.card = k → f ⊆ D →
          ∃ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1), e ⊆ S ∧
            StrictMono (deltaSeq (e.orderEmbOfFin he)) ∧
            Finset.univ.image (deltaSeq (e.orderEmbOfFin he)) = f) ∨
       (∀ (f : Finset (Fin n)), f.card = k → f ⊆ D →
          ∃ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1), e ⊆ S ∧
            StrictAnti (deltaSeq (e.orderEmbOfFin he)) ∧
            Finset.univ.image (deltaSeq (e.orderEmbOfFin he)) = f)) := by
  let pref : Fin t ↪o Fin m :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩) (fun _ _ h => h)
  let idx' : Fin t ↪o Fin l := pref.trans idx
  have hMI' : IsMaxInduced (deltaSeq v) idx' := by
    rw [isMaxInduced_iff] at hMI ⊢
    intro j hj r hr1 hr2
    exact hMI ⟨j.val, by omega⟩ (by dsimp; omega) r hr1 hr2
  have hhom' : IsHomogeneous (deltaSeq v ∘ idx') := by
    rcases isHomogeneous_iff.mp hhom with h | h
    · exact isHomogeneous_iff.mpr (Or.inl fun a b hab => h (pref.monotone hab))
    · exact isHomogeneous_iff.mpr (Or.inr fun a b hab => h (pref.monotone hab))
  obtain ⟨w, hw_mem, hw_delta⟩ := claim_correspEdge v idx' hMI'
  have hwS : ∀ s : Fin (t + 1), w s ∈ S := fun s => by
    obtain ⟨r, hr⟩ := hw_mem s
    rw [hr]; exact hvS r
  have hdir : StrictMono (deltaSeq w) ∨ StrictAnti (deltaSeq w) :=
    strictMono_or_strictAnti_of_deltaSeq_homogeneous w (hw_delta ▸ hhom')
  have hinj : Function.Injective (deltaSeq w) := by
    rcases hdir with h | h
    · exact h.injective
    · exact h.injective
  let D : Finset (Fin n) := Finset.univ.image (deltaSeq w)
  have hDcard : D.card = t := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrealize : ∀ (f : Finset (Fin n)), f.card = k → f ⊆ D →
      ∃ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1) (sub : Fin k ↪o Fin t),
        e ⊆ S ∧ deltaSeq (e.orderEmbOfFin he) = deltaSeq w ∘ sub ∧
        Finset.univ.image (deltaSeq (e.orderEmbOfFin he)) = f := by
    intro f hfcard hfsub
    let I : Finset (Fin t) := Finset.univ.filter fun i : Fin t => deltaSeq w i ∈ f
    have hI_img : I.image (deltaSeq w) = f := by
      ext x
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hfsub hx)
        exact ⟨i, hx, rfl⟩
    have hIcard : I.card = k := by
      rw [← Finset.card_image_of_injective I hinj, hI_img, hfcard]
    let sub : Fin k ↪o Fin t := I.orderEmbOfFin hIcard
    have hsub_MI : IsMaxInduced (deltaSeq w) sub := by
      rw [isMaxInduced_iff]
      intro j hj r hr1 hr2
      rcases hdir with hm | ha
      · exact (hm.monotone hr2).trans (le_max_right _ _)
      · exact (ha.antitone hr1).trans (le_max_left _ _)
    obtain ⟨u, hu_mem, hu_delta⟩ := claim_correspEdge w sub hsub_MI
    let e : Finset (Fin (2 ^ n)) := Finset.univ.image u
    have hecard : e.card = k + 1 := by
      rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
    have heS : e ⊆ S := by
      intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, hr⟩ := hu_mem s
      rw [hr]; exact hwS r
    have hemb : e.orderEmbOfFin hecard = u := orderEmbOfFin_image_eq u hecard
    refine ⟨e, hecard, sub, heS, by rw [hemb, hu_delta], ?_⟩
    rw [hemb, hu_delta]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hIcard j)).2
    · intro hx
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp (hI_img.symm ▸ hx)
      have hmem : i ∈ Set.range sub := by rw [Finset.range_orderEmbOfFin]; exact hiI
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, rfl⟩
  refine ⟨D, hDcard, ?_⟩
  rcases hdir with hm | ha
  · left
    intro f hfcard hfsub
    obtain ⟨e, he, sub, heS, hdeq, himg⟩ := hrealize f hfcard hfsub
    exact ⟨e, he, heS, by rw [hdeq]; exact hm.comp sub.strictMono, himg⟩
  · right
    intro f hfcard hfsub
    obtain ⟨e, he, sub, heS, hdeq, himg⟩ := hrealize f hfcard hfsub
    exact ⟨e, he, heS, by rw [hdeq]; exact ha.comp_strictMono sub.strictMono, himg⟩

/-- Numerical lemma for `c = 16 ^ k + 1`: for `t ≥ 2`,
`(t : ℝ) ≤ (t ^ (16 ^ k + 1) - 1) ^ (4 ^ (-2k))`. -/
private lemma rpow_step_up_ge_t {k t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) ≤ ((t ^ (16 ^ k + 1) - 1 : ℕ) : ℝ) ^ ((4 : ℝ) ^ (-((k + k : ℕ) : ℤ))) := by
  have h16 : (4 : ℝ) ^ (-((k + k : ℕ) : ℤ)) = 1 / ((16 ^ k : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ^ (k + k) = ((16 ^ k : ℕ) : ℝ) := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [zpow_neg, zpow_natCast, h4, one_div]
  rw [h16]
  have hpos : 0 < 16 ^ k := Nat.pow_pos (by norm_num)
  have hnat : t ^ (16 ^ k) ≤ t ^ (16 ^ k + 1) - 1 := by
    have hp : 1 ≤ t ^ (16 ^ k) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * t ^ (16 ^ k) ≤ t ^ (16 ^ k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ ht
    omega
  have hreal : (t : ℝ) ^ (16 ^ k) ≤ ((t ^ (16 ^ k + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hpow := Real.rpow_le_rpow (by positivity) hreal
    (by positivity : (0 : ℝ) ≤ 1 / ((16 ^ k : ℕ) : ℝ))
  have hlhs : ((t : ℝ) ^ (16 ^ k)) ^ (1 / ((16 ^ k : ℕ) : ℝ)) = (t : ℝ) := by
    rw [← Real.rpow_natCast (t : ℝ), ← Real.rpow_mul (Nat.cast_nonneg t)]
    have hne : ((16 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    rw [mul_one_div_cancel hne, Real.rpow_one]
  rwa [hlhs] at hpow

/-- Realizing a max-induced permutation pattern `π` in `deltaSeq v` as a `(k + 1)`-edge `e ⊆ S`. -/
private lemma realize_maxInduced_perm {n k l : ℕ} {S : Finset (Fin (2 ^ n))}
    (v : Fin (l + 1) ↪o Fin (2 ^ n)) (hvS : ∀ r, v r ∈ S)
    (π : Equiv.Perm (Fin k)) (hcont : ContainsMaxInducedPattern (fun j => (deltaSeq v j).val) π) :
    ∃ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1), e ⊆ S ∧
      IsOrderIsomorphic (deltaSeq (e.orderEmbOfFin he)) π := by
  have hcont' : ContainsMaxInducedPattern (deltaSeq v) π :=
    (IsOrderIsomorphic.containsMaxInducedPattern_iff_left (isOrderIsomorphic_finVal _)).mp hcont
  obtain ⟨idx, hMI, hiso⟩ := containsMaxInducedPattern_iff.mp hcont'
  obtain ⟨u, hu_mem, hu_delta⟩ := claim_correspEdge v idx hMI
  let e : Finset (Fin (2 ^ n)) := Finset.univ.image u
  have hecard : e.card = k + 1 := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
  have heS : e ⊆ S := by
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr⟩ := hu_mem s
    rw [hr]; exact hvS r
  have hemb : e.orderEmbOfFin hecard = u := orderEmbOfFin_image_eq u hecard
  exact ⟨e, hecard, heS, by rw [hemb, hu_delta]; exact hiso⟩

/-- A sequence order-isomorphic to a non-homogeneous permutation is neither `StrictMono` nor
`StrictAnti`. -/
private lemma nonhom_not_mono_anti {n k : ℕ} {δ : Fin k → Fin n} {π : Equiv.Perm (Fin k)}
    (hnonhom : π ≠ Equiv.refl (Fin k) ∧ π ≠ reversePerm (Equiv.refl (Fin k)))
    (hiso : IsOrderIsomorphic δ π) : ¬ StrictMono δ ∧ ¬ StrictAnti δ := by
  refine ⟨fun hm => hnonhom.1 (perm_eq_refl_of_strictMono fun a b hab =>
      (isOrderIsomorphic_def _ _).mp hiso a b |>.mp (hm hab)),
    fun ha => hnonhom.2 (perm_eq_reverseRefl_of_strictAnti fun a b hab =>
      (isOrderIsomorphic_def _ _).mp hiso b a |>.mp (ha hab))⟩

/-- Dichotomy for `deltaSeq v`: either `deltaSeq v` has a max-induced homogeneous subsequence of
length at least `t`, or for every `(L, R)` with the left and right properties, `deltaSeq v`
contains a max-induced pattern `L` or `R`. -/
private lemma deltaSeq_homog_or_LR {n k l t : ℕ} (v : Fin (l + 1) ↪o Fin (2 ^ n))
    (hlen : (t : ℝ) ≤ (l : ℝ) ^ ((4 : ℝ) ^ (-((k + k : ℕ) : ℤ)))) :
    (∃ (m : ℕ) (idx : Fin m ↪o Fin l),
      IsMaxInduced (deltaSeq v) idx ∧ IsHomogeneous (deltaSeq v ∘ idx) ∧ t ≤ m) ∨
    (∀ (L R : Equiv.Perm (Fin k)), HasLeftProperty L → HasRightProperty R →
      ContainsMaxInducedPattern (fun j => (deltaSeq v j).val) L ∨
      ContainsMaxInducedPattern (fun j => (deltaSeq v j).val) R) := by
  by_cases hhom_ex : ∃ (m : ℕ) (idx : Fin m ↪o Fin l),
      IsMaxInduced (deltaSeq v) idx ∧ IsHomogeneous (deltaSeq v ∘ idx) ∧ t ≤ m
  · exact Or.inl hhom_ex
  · refine Or.inr fun L R hL hR => ?_
    rcases maxInduced_dichotomy L R hL hR l (fun j => (deltaSeq v j).val) with
      h | h | ⟨m, idx, hm, hh, hlen'⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      apply hhom_ex
      have hMI' : IsMaxInduced (deltaSeq v) idx := by rw [isMaxInduced_iff] at hm ⊢; exact hm
      have hhom' : IsHomogeneous (deltaSeq v ∘ idx) := by
        rcases isHomogeneous_iff.mp hh with h | h
        · exact isHomogeneous_iff.mpr (Or.inl fun a b hab => h hab)
        · exact isHomogeneous_iff.mpr (Or.inr fun a b hab => h hab)
      exact ⟨m, idx, hMI', hhom', by exact_mod_cast hlen.trans hlen'⟩

/-- For `t > 2`, `1 ≤ q`, and `2 ≤ p`, there exists a `(t; q, p)`-rainbow colouring of
$K_{r_k(t; q, p) - 1}^{(k)}$. -/
private lemma exists_isRainbow_pred (k t q p : ℕ) (ht : 2 < t) (hq : 1 ≤ q) (hp : 2 ≤ p) :
    ∃ χ : {e : Finset (Fin (cliqueRainbowRamsey k t q p - 1)) // e.card = k} → Fin q,
      IsRainbow k t q p (cliqueRainbowRamsey k t q p - 1) χ := by
  have hr_ge : t ≤ cliqueRainbowRamsey k t q p := by
    rw [cliqueRainbowRamsey_def]
    simpa using card_le_rainbowRamsey (TauCeti.UniformHypergraph.complete k (Fin t)) hq hp
  have hn_lt : cliqueRainbowRamsey k t q p - 1 < cliqueRainbowRamsey k t q p := by omega
  exact (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp).mp hn_lt

/-- **Theorem `thm:step-up` (`thm:step-up2`, part (b))**: For `k, q, p ≥ 3` with `p ≤ catalan k`,
there exist `c ≥ 1` and `t₀` such that for all `t > t₀`,
$r_{k+1}(t^c; 2q + p, p) > 2^{r_k(t; q, p) - 1}$. -/
theorem r_plus_one_step_up_second {k q p : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) (hp : 3 ≤ p)
    (hpC : p ≤ catalan k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      2 ^ (cliqueRainbowRamsey k t q p - 1) <
        cliqueRainbowRamsey (k + 1) (t ^ c) (2 * q + p) p := by
  classical
  obtain ⟨C, hC_disj, hC_nonhom, hC_LR⟩ := exists_nonHomog_perm_classes hk hp hpC
  let c : ℕ := 16 ^ k + 1
  refine ⟨c, Nat.succ_pos _, 2, fun t ht => ?_⟩
  let n : ℕ := cliqueRainbowRamsey k t q p - 1
  obtain ⟨χ, hχ⟩ : ∃ χ : {e : Finset (Fin n) // e.card = k} → Fin q, IsRainbow k t q p n χ :=
    exists_isRainbow_pred k t q p (by omega) (by omega) (by omega)
  rw [lt_cliqueRainbowRamsey_iff_exists_isRainbow (by omega : 2 ≤ p)]
  let encL : Fin q ↪ Fin (2 * q + p) :=
    ⟨fun x => ⟨x.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let encR : Fin q ↪ Fin (2 * q + p) :=
    ⟨fun x => ⟨q + x.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)⟩
  let encC : Fin (p - 2) ↪ Fin (2 * q + p) :=
    ⟨fun i => ⟨2 * q + i.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)⟩
  let χ' : {e : Finset (Fin (2 ^ n)) // e.card = k + 1} → Fin (2 * q + p) := fun e =>
    let δ := deltaSeq (e.1.orderEmbOfFin e.2)
    if h1 : StrictMono δ then
      encL (χ ⟨Finset.univ.image δ, by
        rw [Finset.card_image_of_injective _ h1.injective, Finset.card_univ, Fintype.card_fin]⟩)
    else if h2 : StrictAnti δ then
      encR (χ ⟨Finset.univ.image δ, by
        rw [Finset.card_image_of_injective _ h2.injective, Finset.card_univ, Fintype.card_fin]⟩)
    else if h3 : ∃ i : Fin (p - 2), ∃ π ∈ C i, IsOrderIsomorphic δ π then
      encC (Classical.choose h3)
    else ⟨0, by omega⟩
  have hχ'_mono : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1)
      (hm : StrictMono (deltaSeq (e.orderEmbOfFin he))),
      χ' ⟨e, he⟩ = encL (χ ⟨Finset.univ.image (deltaSeq (e.orderEmbOfFin he)), by
        rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]⟩) :=
    fun e he hm => by simp only [χ', hm, ↓reduceDIte]
  have hχ'_anti : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1)
      (ha : StrictAnti (deltaSeq (e.orderEmbOfFin he))),
      χ' ⟨e, he⟩ = encR (χ ⟨Finset.univ.image (deltaSeq (e.orderEmbOfFin he)), by
        rw [Finset.card_image_of_injective _ ha.injective, Finset.card_univ,
          Fintype.card_fin]⟩) := by
    intro e he ha
    have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have hnm : ¬ StrictMono (deltaSeq (e.orderEmbOfFin he)) := fun hm =>
      lt_asymm (hm h01) (ha h01)
    simp only [χ', hnm, ha, ↓reduceDIte]
  have hχ'_class : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1)
      (i : Fin (p - 2)) (π : Equiv.Perm (Fin k)), π ∈ C i →
      IsOrderIsomorphic (deltaSeq (e.orderEmbOfFin he)) π → χ' ⟨e, he⟩ = encC i := by
    intro e he i π hπ hiso
    obtain ⟨hnm, hna⟩ := nonhom_not_mono_anti (hC_nonhom i π hπ) hiso
    have hex : ∃ j : Fin (p - 2), ∃ σ ∈ C j, IsOrderIsomorphic (deltaSeq (e.orderEmbOfFin he)) σ :=
      ⟨i, π, hπ, hiso⟩
    simp only [χ', hnm, hna, hex, ↓reduceDIte]
    congr 1
    obtain ⟨σ, hσ, hiso'⟩ := Classical.choose_spec hex
    by_contra hji
    exact Finset.disjoint_left.mp (hC_disj _ i hji) hσ
      (perm_eq_of_isOrderIsomorphic (hiso.symm.trans hiso') ▸ hπ)
  refine ⟨χ', isRainbow_iff.mpr fun S hS => ?_⟩
  have htc_pos : 1 ≤ t ^ c := Nat.one_le_pow _ _ (by omega)
  let l : ℕ := t ^ c - 1
  have hS' : S.card = l + 1 := by omega
  let v : Fin (l + 1) ↪o Fin (2 ^ n) := S.orderEmbOfFin hS'
  have hvS : ∀ r, v r ∈ S := Finset.orderEmbOfFin_mem S hS'
  rcases deltaSeq_homog_or_LR (k := k) v (rpow_step_up_ge_t (by omega)) with
    ⟨m, idx, hMI, hhom, htm⟩ | hno_nat
  · -- Case 1: max-induced homogeneous subsequence of length ≥ t
    obtain ⟨D, hDcard, hDdir⟩ := lift_homogeneous_subseq v hvS idx hMI hhom htm
    have hχD : p ≤ (cliqueColorSet χ D).card := isRainbow_iff.mp hχ D hDcard
    rcases hDdir with hL | hR
    · have hsub : (cliqueColorSet χ D).image encL ⊆ cliqueColorSet χ' S := by
        intro col hcol
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcol
        obtain ⟨f, hfcard, hfsub, rfl⟩ := mem_cliqueColorSet_iff.mp hc₀
        obtain ⟨e, hecard, heS, hmono, himg⟩ := hL f hfcard hfsub
        exact mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, by
          rw [hχ'_mono e hecard hmono]; congr 2; exact Subtype.ext himg⟩
      calc p ≤ (cliqueColorSet χ D).card := hχD
        _ = ((cliqueColorSet χ D).image encL).card :=
            (Finset.card_image_of_injective _ encL.injective).symm
        _ ≤ (cliqueColorSet χ' S).card := Finset.card_le_card hsub
    · have hsub : (cliqueColorSet χ D).image encR ⊆ cliqueColorSet χ' S := by
        intro col hcol
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcol
        obtain ⟨f, hfcard, hfsub, rfl⟩ := mem_cliqueColorSet_iff.mp hc₀
        obtain ⟨e, hecard, heS, hanti, himg⟩ := hR f hfcard hfsub
        exact mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, by
          rw [hχ'_anti e hecard hanti]; congr 2; exact Subtype.ext himg⟩
      calc p ≤ (cliqueColorSet χ D).card := hχD
        _ = ((cliqueColorSet χ D).image encR).card :=
            (Finset.card_image_of_injective _ encR.injective).symm
        _ ≤ (cliqueColorSet χ' S).card := Finset.card_le_card hsub
  · -- Case 2: contains a max-induced pattern from every `C i`, `{id}`, and `{rev}`
    have hinc : ∃ col ∈ cliqueColorSet χ' S, col.val < q := by
      have hcont : ContainsMaxInducedPattern
          (fun j => (deltaSeq v j).val) (Equiv.refl (Fin k)) := by
        rcases hno_nat _ _ (refl_hasLeft_and_hasRight k).1 (refl_hasLeft_and_hasRight k).2 with
          h | h <;> exact h
      obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS _ hcont
      have hm : StrictMono (deltaSeq (e.orderEmbOfFin he)) := fun a b hab =>
        (isOrderIsomorphic_def _ _).mp hiso a b |>.mpr hab
      refine ⟨χ' ⟨e, he⟩, mem_cliqueColorSet_iff.mpr ⟨e, he, heS, rfl⟩, ?_⟩
      rw [hχ'_mono e he hm]
      exact (χ _).isLt
    have hdec : ∃ col ∈ cliqueColorSet χ' S, q ≤ col.val ∧ col.val < 2 * q := by
      have hcont : ContainsMaxInducedPattern (fun j => (deltaSeq v j).val)
          (reversePerm (Equiv.refl (Fin k))) := by
        rcases hno_nat _ _ (reverseRefl_hasLeft_and_hasRight k).1
          (reverseRefl_hasLeft_and_hasRight k).2 with h | h <;> exact h
      obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS _ hcont
      have ha : StrictAnti (deltaSeq (e.orderEmbOfFin he)) := fun a b hab =>
        (isOrderIsomorphic_def _ _).mp hiso b a |>.mpr (by
          simp only [reversePerm_apply, Equiv.refl_apply]; exact Fin.rev_lt_rev.mpr hab)
      refine ⟨χ' ⟨e, he⟩, mem_cliqueColorSet_iff.mpr ⟨e, he, heS, rfl⟩, ?_⟩
      rw [hχ'_anti e he ha]
      generalize χ ⟨Finset.univ.image (deltaSeq (e.orderEmbOfFin he)), _⟩ = cR
      change q ≤ q + cR.val ∧ q + cR.val < 2 * q
      exact ⟨Nat.le_add_right q cR.val, by have := cR.isLt; omega⟩
    have hcls : ∀ i : Fin (p - 2), encC i ∈ cliqueColorSet χ' S := by
      intro i
      obtain ⟨⟨πL, hπL, hL⟩, ⟨πR, hπR, hR⟩⟩ := hC_LR i
      rcases hno_nat πL πR hL hR with hcont | hcont
      · obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS πL hcont
        exact mem_cliqueColorSet_iff.mpr ⟨e, he, heS, hχ'_class e he i πL hπL hiso⟩
      · obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS πR hcont
        exact mem_cliqueColorSet_iff.mpr ⟨e, he, heS, hχ'_class e he i πR hπR hiso⟩
    obtain ⟨colL, hcolL, hcolL_lt⟩ := hinc
    obtain ⟨colR, hcolR, hcolR_ge, hcolR_lt⟩ := hdec
    let Ccols : Finset (Fin (2 * q + p)) := Finset.univ.image encC
    have hCcols_sub : insert colL (insert colR Ccols) ⊆ cliqueColorSet χ' S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hcolL
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hcolR
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx''
          exact hcls i
    have hcolR_not : colR ∉ Ccols := by
      intro hmem
      obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hmem
      have hv : 2 * q + i.val = colR.val := congrArg Fin.val heq
      omega
    have hcolL_not : colL ∉ insert colR Ccols := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hmem'
        have hv : 2 * q + i.val = colL.val := congrArg Fin.val heq
        omega
    have hcard_ins : (insert colL (insert colR Ccols)).card = p := by
      rw [Finset.card_insert_of_notMem hcolL_not, Finset.card_insert_of_notMem hcolR_not,
        Finset.card_image_of_injective _ encC.injective, Finset.card_univ, Fintype.card_fin]
      omega
    calc p = (insert colL (insert colR Ccols)).card := hcard_ins.symm
      _ ≤ (cliqueColorSet χ' S).card := Finset.card_le_card hCcols_sub

/-- **Theorem `thm:step-up` (`thm:step-up1`, part (a))**: For `k, q, p ≥ 3` with `p ≤ q`
(standing domain of $r_k(G; q, p)$) and `p ≤ catalan k - 2`, there exist `c ≥ 1` and `t₀`
such that for all `t > t₀`, $r_{k+1}(t^c; q, p) > 2^{r_k(t; q, p) - 1}$. -/
theorem r_plus_one_step_up_first {k q p : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) (hp : 3 ≤ p)
    (hqp : p ≤ q) (hpC : p ≤ catalan k - 2) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      2 ^ (cliqueRainbowRamsey k t q p - 1) <
        cliqueRainbowRamsey (k + 1) (t ^ c) q p := by
  classical
  obtain ⟨C, hC_disj, hC_nonhom, hC_LR⟩ :=
    exists_nonHomog_perm_classes hk (by omega : 3 ≤ p + 2) (by omega : p + 2 ≤ catalan k)
  let c : ℕ := 16 ^ k + 1
  refine ⟨c, Nat.succ_pos _, 2, fun t ht => ?_⟩
  let n : ℕ := cliqueRainbowRamsey k t q p - 1
  obtain ⟨χ, hχ⟩ : ∃ χ : {e : Finset (Fin n) // e.card = k} → Fin q, IsRainbow k t q p n χ :=
    exists_isRainbow_pred k t q p (by omega) (by omega) (by omega)
  rw [lt_cliqueRainbowRamsey_iff_exists_isRainbow (by omega : 2 ≤ p)]
  let encC : Fin (p + 2 - 2) ↪ Fin q :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let χ'' : {e : Finset (Fin (2 ^ n)) // e.card = k + 1} → Fin q := fun e =>
    let δ := deltaSeq (e.1.orderEmbOfFin e.2)
    if h1 : StrictMono δ ∨ StrictAnti δ then
      χ ⟨Finset.univ.image δ, by
        have hinj := h1.elim StrictMono.injective StrictAnti.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    else if h2 : ∃ i : Fin (p + 2 - 2), ∃ π ∈ C i, IsOrderIsomorphic δ π then
      encC (Classical.choose h2)
    else ⟨0, by omega⟩
  have hχ''_hom : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1)
      (hh : StrictMono (deltaSeq (e.orderEmbOfFin he)) ∨
        StrictAnti (deltaSeq (e.orderEmbOfFin he))),
      χ'' ⟨e, he⟩ = χ ⟨Finset.univ.image (deltaSeq (e.orderEmbOfFin he)), by
        have hinj := hh.elim StrictMono.injective StrictAnti.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩ :=
    fun e he hh => by simp only [χ'', hh, ↓reduceDIte]
  have hχ''_class : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = k + 1)
      (i : Fin (p + 2 - 2)) (π : Equiv.Perm (Fin k)), π ∈ C i →
      IsOrderIsomorphic (deltaSeq (e.orderEmbOfFin he)) π → χ'' ⟨e, he⟩ = encC i := by
    intro e he i π hπ hiso
    obtain ⟨hnm, hna⟩ := nonhom_not_mono_anti (hC_nonhom i π hπ) hiso
    have hnh : ¬ (StrictMono (deltaSeq (e.orderEmbOfFin he)) ∨
        StrictAnti (deltaSeq (e.orderEmbOfFin he))) := fun h => h.elim hnm hna
    have hex : ∃ j : Fin (p + 2 - 2), ∃ σ ∈ C j,
        IsOrderIsomorphic (deltaSeq (e.orderEmbOfFin he)) σ := ⟨i, π, hπ, hiso⟩
    simp only [χ'', hnh, hex, ↓reduceDIte]
    congr 1
    obtain ⟨σ, hσ, hiso'⟩ := Classical.choose_spec hex
    by_contra hji
    exact Finset.disjoint_left.mp (hC_disj _ i hji) hσ
      (perm_eq_of_isOrderIsomorphic (hiso.symm.trans hiso') ▸ hπ)
  refine ⟨χ'', isRainbow_iff.mpr fun S hS => ?_⟩
  have htc_pos : 1 ≤ t ^ c := Nat.one_le_pow _ _ (by omega)
  let l : ℕ := t ^ c - 1
  have hS' : S.card = l + 1 := by omega
  let v : Fin (l + 1) ↪o Fin (2 ^ n) := S.orderEmbOfFin hS'
  have hvS : ∀ r, v r ∈ S := Finset.orderEmbOfFin_mem S hS'
  rcases deltaSeq_homog_or_LR (k := k) v (rpow_step_up_ge_t (by omega)) with
    ⟨m, idx, hMI, hhom, htm⟩ | hno_nat
  · obtain ⟨D, hDcard, hDdir⟩ := lift_homogeneous_subseq v hvS idx hMI hhom htm
    have hχD : p ≤ (cliqueColorSet χ D).card := isRainbow_iff.mp hχ D hDcard
    refine hχD.trans (Finset.card_le_card fun col hcol => ?_)
    obtain ⟨f, hfcard, hfsub, rfl⟩ := mem_cliqueColorSet_iff.mp hcol
    rcases hDdir with hL | hR
    · obtain ⟨e, hecard, heS, hmono, himg⟩ := hL f hfcard hfsub
      exact mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, by
        rw [hχ''_hom e hecard (Or.inl hmono)]; congr 1; exact Subtype.ext himg⟩
    · obtain ⟨e, hecard, heS, hanti, himg⟩ := hR f hfcard hfsub
      exact mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, by
        rw [hχ''_hom e hecard (Or.inr hanti)]; congr 1; exact Subtype.ext himg⟩
  · have hsub : Finset.univ.image encC ⊆ cliqueColorSet χ'' S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨πL, hπL, hL⟩, ⟨πR, hπR, hR⟩⟩ := hC_LR i
      rcases hno_nat πL πR hL hR with hcont | hcont
      · obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS πL hcont
        exact mem_cliqueColorSet_iff.mpr ⟨e, he, heS, hχ''_class e he i πL hπL hiso⟩
      · obtain ⟨e, he, heS, hiso⟩ := realize_maxInduced_perm v hvS πR hcont
        exact mem_cliqueColorSet_iff.mpr ⟨e, he, heS, hχ''_class e he i πR hπR hiso⟩
    calc p = (Finset.univ.image encC).card := by
          rw [Finset.card_image_of_injective _ encC.injective, Finset.card_univ, Fintype.card_fin]
          omega
      _ ≤ (cliqueColorSet χ'' S).card := Finset.card_le_card hsub

/-! ### 3. Corollaries `cor:cliquescolours` and `cor:(3,3)` -/

/-- `catalan` is monotone: `catalan n ≤ catalan (n + 1)`. -/
private lemma catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h := Finset.single_le_sum (f := fun i : Fin (n + 1) => catalan i * catalan (n - i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1)))
  simpa [catalan_zero] using h

/-- For `3 ≤ k`, `5 ≤ catalan k`. -/
private lemma five_le_catalan {k : ℕ} (hk : 3 ≤ k) : 5 ≤ catalan k := by
  have hmono : Monotone catalan := monotone_nat_of_le_succ catalan_le_succ
  have h3 : catalan 3 = 5 := by
    rw [catalan_eq_centralBinom_div]
    decide
  exact h3 ▸ hmono hk

/-- Base case `k = 3` for the tower inductions: for `q ≥ 2`, `Real.binaryTower 2 t + 1 ≤
r_3(t; q, q)` for sufficiently large `t`. -/
private lemma tower_two_add_one_le_cliqueRainbowRamsey_three {q : ℕ} (hq : 2 ≤ q) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower 2 (t : ℝ) + 1 ≤ (cliqueRainbowRamsey 3 t q q : ℝ) := by
  obtain ⟨ε, hε, t₁, h⟩ := cliqueRainbowRamsey_fmm (k := 3) hq
  let t₀ : ℕ := max (t₁ + 1) (max 2 (Nat.ceil (2 / ε)))
  refine ⟨t₀, fun t ht => ?_⟩
  have ht1 : t > t₁ := by omega
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
  have hteps : 2 / ε ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / ε) ≤ t by omega))
  have hmul : 2 ≤ ε * (t : ℝ) := by linarith [(div_le_iff₀ hε).mp hteps]
  have hexp : (t : ℝ) + 1 ≤ ε * (t : ℝ) ^ (3 - 1) := by
    have : ε * (t : ℝ) ^ (3 - 1) = (ε * (t : ℝ)) * (t : ℝ) := by norm_num; ring
    rw [this]; nlinarith
  have h2t_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hstep1 : Real.binaryTower 2 (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t : ℝ) + 1) := by
    rw [Real.binaryTower_two, Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hstep2 : (2 : ℝ) ^ ((t : ℝ) + 1) ≤ (2 : ℝ) ^ (ε * (t : ℝ) ^ (3 - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact le_trans hstep1 (le_trans hstep2 (le_of_lt (h t ht1)))

/-- Inductive tower lifting step: given `Real.binaryTower (m - 1) s + 1 ≤ r_m(s ^ C; q, p)` and a
stepping-up inequality `2 ^ (r_m(u; q, p) - 1) < r_{m+1}(u ^ c'; q', p)`, deduces
`Real.binaryTower m s + 1 ≤ r_{m+1}(s ^ (C * c'); q', p)` for sufficiently large `s`. -/
private lemma tower_step_from_ramsey {m q q' p C c' s₁ t₂ : ℕ}
    (hm : 2 ≤ m) (hC1 : 1 ≤ C)
    (hs₁ : ∀ s ≥ s₁,
      Real.binaryTower (m - 1) (s : ℝ) + 1 ≤ (cliqueRainbowRamsey m (s ^ C) q p : ℝ))
    (hstep : ∀ u > t₂,
      2 ^ (cliqueRainbowRamsey m u q p - 1) < cliqueRainbowRamsey (m + 1) (u ^ c') q' p) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Real.binaryTower m (s : ℝ) + 1 ≤ (cliqueRainbowRamsey (m + 1) (s ^ (C * c')) q' p : ℝ) := by
  refine ⟨max (max s₁ 1) (t₂ + 1), fun s hs => ?_⟩
  have hs_s₁ : s₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_1 : 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_t₂ : t₂ < s ^ C := by
    have h1 : t₂ + 1 ≤ s := le_trans (le_max_right _ _) hs
    have h2 : s ≤ s ^ C :=
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ C := Nat.pow_le_pow_right hs_1 hC1
    omega
  have hih_s := hs₁ s hs_s₁
  have hst := hstep (s ^ C) hs_t₂
  rw [← pow_mul] at hst
  have htw_pos : (1 : ℝ) ≤ Real.binaryTower (m - 1) (s : ℝ) :=
    Real.one_le_binaryTower (by exact_mod_cast hs_1)
  have hr_ge1 : 1 ≤ cliqueRainbowRamsey m (s ^ C) q p := by
    have : (2 : ℝ) ≤ (cliqueRainbowRamsey m (s ^ C) q p : ℝ) := by linarith
    have h2 : 2 ≤ cliqueRainbowRamsey m (s ^ C) q p := by exact_mod_cast this
    omega
  have hexp_le : Real.binaryTower (m - 1) (s : ℝ) ≤
      ((cliqueRainbowRamsey m (s ^ C) q p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr_ge1, Nat.cast_one]; linarith
  have h2_le : Real.binaryTower m (s : ℝ) ≤
      ((2 ^ (cliqueRainbowRamsey m (s ^ C) q p - 1) : ℕ) : ℝ) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [Real.binaryTower_succ_of_one_le (by omega : 1 ≤ m - 1)]
    calc (2 : ℝ) ^ Real.binaryTower (m - 1) (s : ℝ)
        ≤ (2 : ℝ) ^ ((cliqueRainbowRamsey m (s ^ C) q p - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ (cliqueRainbowRamsey m (s ^ C) q p - 1) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
  have hnext : ((2 ^ (cliqueRainbowRamsey m (s ^ C) q p - 1) : ℕ) : ℝ) + 1 ≤
      (cliqueRainbowRamsey (m + 1) (s ^ (C * c')) q' p : ℝ) := by
    exact_mod_cast hst
  linarith

/-- Rescaling lemma: converting `Real.binaryTower (k - 1) s ≤ r_k(s ^ C; q, p)` into
`Real.binaryTower (k - 1) (t ^ c) ≤ r_k(t; q, p)` for `c = 1 / (2 * C)`. -/
private lemma tower_rescale_from_pow {k q p C s₀ : ℕ} (hC : 1 ≤ C) (hp : 2 ≤ p)
    (h : ∀ s ≥ s₀,
      Real.binaryTower (k - 1) (s : ℝ) ≤ (cliqueRainbowRamsey k (s ^ C) q p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower (k - 1) ((t : ℝ) ^ c) ≤ (cliqueRainbowRamsey k t q p : ℝ) := by
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  let c : ℝ := 1 / (2 * (C : ℝ))
  refine ⟨c, by positivity, max (s₀ ^ C) (2 ^ (2 * C)), fun t ht => ?_⟩
  let s : ℕ := ⌊(t : ℝ) ^ (1 / (C : ℝ))⌋₊
  have hs_pow_le : s ^ C ≤ t := by
    have h1 : (s : ℝ) ≤ (t : ℝ) ^ (1 / (C : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
    have h2 : (s : ℝ) ^ C ≤ ((t : ℝ) ^ (1 / (C : ℝ))) ^ C :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) h1 C
    have h3 : ((t : ℝ) ^ (1 / (C : ℝ))) ^ C = (t : ℝ) := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t),
        one_div_mul_cancel (ne_of_gt hCpos), Real.rpow_one]
    rw [h3] at h2
    exact_mod_cast h2
  have hs_ge_s₀ : s₀ ≤ s := by
    apply Nat.le_floor
    have ht1 : (s₀ : ℝ) ^ C ≤ (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
    have h1 := Real.rpow_le_rpow (by positivity) ht1 (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ))
    have hlhs : ((s₀ : ℝ) ^ C) ^ (1 / (C : ℝ)) = (s₀ : ℝ) := by
      rw [← Real.rpow_natCast (s₀ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg s₀),
        mul_one_div_cancel (ne_of_gt hCpos), Real.rpow_one]
    rwa [hlhs] at h1
  have hu_le_s : (t : ℝ) ^ c ≤ (s : ℝ) := by
    let u : ℝ := (t : ℝ) ^ c
    have hu2_eq : u ^ 2 = (t : ℝ) ^ (1 / (C : ℝ)) := by
      dsimp only [u, c]
      rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg t)]
      congr 1; push_cast; field_simp [ne_of_gt hCpos]
    have hu_ge2 : (2 : ℝ) ≤ u := by
      have ht2 : ((2 : ℝ) ^ (2 * C)) ≤ (t : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) ht)
      have h1 := Real.rpow_le_rpow (by positivity) ht2 (by positivity : (0 : ℝ) ≤ c)
      have hlhs : ((2 : ℝ) ^ (2 * C)) ^ c = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        have hmul : ((2 * C : ℕ) : ℝ) * c = 1 := by
          dsimp only [c]; push_cast; field_simp [ne_of_gt hCpos]
        rw [hmul, Real.rpow_one]
      rwa [hlhs] at h1
    have hfl : (t : ℝ) ^ (1 / (C : ℝ)) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
    rw [← hu2_eq] at hfl
    nlinarith
  calc Real.binaryTower (k - 1) ((t : ℝ) ^ c)
      ≤ Real.binaryTower (k - 1) (s : ℝ) := Real.monotone_binaryTower (k - 1) hu_le_s
    _ ≤ (cliqueRainbowRamsey k (s ^ C) q p : ℝ) := h s hs_ge_s₀
    _ ≤ (cliqueRainbowRamsey k t q p : ℝ) := by
        exact_mod_cast cliqueRainbowRamsey_mono_t hp hs_pow_le

/-- **Corollary `cor:cliquescolours`**: For every `k ≥ 4`, there exist `q : ℕ`, `c > 0`, and `t₀`
such that `Real.binaryTower (k - 1) (t ^ c) ≤ cliqueRainbowRamsey k t q 5` for all `t ≥ t₀`. -/
theorem corollary_cliquescolours {k : ℕ} (hk : 4 ≤ k) :
    ∃ q : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower (k - 1) ((t : ℝ) ^ c) ≤ (cliqueRainbowRamsey k t q 5 : ℝ) := by
  have hind : ∀ m : ℕ, 3 ≤ m →
      ∃ q : ℕ, 5 ≤ q ∧ ∃ C : ℕ, 1 ≤ C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
        Real.binaryTower (m - 1) (s : ℝ) + 1 ≤ (cliqueRainbowRamsey m (s ^ C) q 5 : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h3 | hgt
      · have hm2 : m = 2 := by omega
        subst hm2
        obtain ⟨t₀, ht₀⟩ := tower_two_add_one_le_cliqueRainbowRamsey_three (q := 5) (by norm_num)
        exact ⟨5, le_rfl, 1, le_rfl, t₀, fun s hs => by simpa only [pow_one] using ht₀ s hs⟩
      · obtain ⟨q, hq5, C, hC1, s₁, hs₁⟩ := ih (by omega)
        obtain ⟨c', hc'1, t₂, hstep⟩ :=
          r_plus_one_step_up_second (k := m) (q := q) (p := 5) (by omega) (by omega) (by norm_num)
            (five_le_catalan (by omega))
        obtain ⟨s₀, hs₀⟩ := tower_step_from_ramsey (by omega) hC1 hs₁ hstep
        exact ⟨2 * q + 5, by omega, C * c', Nat.mul_pos hC1 hc'1, s₀,
          fun s hs => by simpa only [Nat.add_sub_cancel] using hs₀ s hs⟩
  obtain ⟨q, -, C, hC1, s₀, hs₀⟩ := hind k (by omega)
  obtain ⟨c, hc, t₀, ht₀⟩ :=
    tower_rescale_from_pow hC1 (by norm_num : 2 ≤ 5) (fun s hs => by linarith [hs₀ s hs])
  exact ⟨q, c, hc, t₀, ht₀⟩

/-- **Corollary `cor:(3,3)`**: For every `k ≥ 4`, there exist `c > 0` and `t₀` such that
`Real.binaryTower (k - 1) (t ^ c) ≤ cliqueRainbowRamsey k t 3 3` for all `t ≥ t₀`. -/
theorem corollary_3_3 {k : ℕ} (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Real.binaryTower (k - 1) ((t : ℝ) ^ c) ≤ (cliqueRainbowRamsey k t 3 3 : ℝ) := by
  have hind : ∀ m : ℕ, 3 ≤ m →
      ∃ C : ℕ, 1 ≤ C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
        Real.binaryTower (m - 1) (s : ℝ) + 1 ≤ (cliqueRainbowRamsey m (s ^ C) 3 3 : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h3 | hgt
      · have hm2 : m = 2 := by omega
        subst hm2
        obtain ⟨t₀, ht₀⟩ := tower_two_add_one_le_cliqueRainbowRamsey_three (q := 3) (by norm_num)
        exact ⟨1, le_rfl, t₀, fun s hs => by simpa only [pow_one] using ht₀ s hs⟩
      · obtain ⟨C, hC1, s₁, hs₁⟩ := ih (by omega)
        obtain ⟨c', hc'1, t₂, hstep⟩ :=
          r_plus_one_step_up_first (k := m) (q := 3) (p := 3) (by omega) (by omega) le_rfl
            le_rfl (by have := five_le_catalan (by omega : 3 ≤ m); omega)
        obtain ⟨s₀, hs₀⟩ := tower_step_from_ramsey (by omega) hC1 hs₁ hstep
        exact ⟨C * c', Nat.mul_pos hC1 hc'1, s₀,
          fun s hs => by simpa only [Nat.add_sub_cancel] using hs₀ s hs⟩
  obtain ⟨C, hC1, s₀, hs₀⟩ := hind k (by omega)
  exact tower_rescale_from_pow hC1 (by norm_num : 2 ≤ 3) (fun s hs => by linarith [hs₀ s hs])

/-! ### 4. Theorem `thm:step-up` (Part (c)): Doubling Uniformity Step-Up -/

/-- The odd-indexed $\delta$-sequence $(\delta(v_0, v_1), \delta(v_2, v_3), \dots,
\delta(v_{2k-2}, v_{2k-1}))$ of a strictly increasing `2k`-tuple of binary vectors. -/
private def oddDelta {n k : ℕ} (v : Fin (2 * k) ↪o Fin (2 ^ n)) : Fin k → Fin n :=
  fun s => delta (v ⟨2 * s.val, by omega⟩) (v ⟨2 * s.val + 1, by omega⟩)
    (ne_of_lt (v.strictMono (Fin.lt_def.mpr (by dsimp; omega))))

/-- If a sequence `a : Fin m → α` has at least `2 * t` distinct values, it contains a separated
subsequence of length `t` with pairwise distinct values. -/
private lemma exists_separated_inj_of_numDistinctValues {m t : ℕ} {α : Type*} [DecidableEq α]
    (a : Fin m → α) (h : 2 * t ≤ numDistinctValues a) :
    ∃ idx : Fin t ↪o Fin m, IsSeparated idx ∧ Function.Injective (a ∘ idx) := by
  classical
  let img := Finset.univ.image a
  have himg_card : 2 * t ≤ img.card := by simpa only [numDistinctValues_def] using h
  let pre : ∀ x ∈ img, Fin m := fun x hx => Classical.choose (Finset.mem_image.mp hx)
  have hpre : ∀ (x : α) (hx : x ∈ img), a (pre x hx) = x :=
    fun x hx => (Classical.choose_spec (Finset.mem_image.mp hx)).2
  let J : Finset (Fin m) := img.attach.image fun ⟨x, hx⟩ => pre x hx
  have hJ_card : J.card = img.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      apply Subtype.ext
      dsimp only at heq ⊢
      rw [← hpre x₁ hx₁, ← hpre x₂ hx₂, heq]
  have hJ_inj : ∀ i₁ ∈ J, ∀ i₂ ∈ J, a i₁ = a i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ haeq
    obtain ⟨⟨x₁, hx₁⟩, -, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨⟨x₂, hx₂⟩, -, rfl⟩ := Finset.mem_image.mp hi₂
    have hx : x₁ = x₂ := by rw [← hpre x₁ hx₁, ← hpre x₂ hx₂, haeq]
    subst hx; rfl
  let embJ : Fin J.card ↪o Fin m := J.orderEmbOfFin rfl
  let idx : Fin t ↪o Fin m :=
    OrderEmbedding.ofStrictMono (fun r => embJ ⟨2 * r.val, by omega⟩)
      (fun r₁ r₂ hr => embJ.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hr; dsimp; omega)))
  refine ⟨idx, ?_, ?_⟩
  · rw [isSeparated_iff]
    intro r hr
    have h1 : (embJ ⟨2 * r.val, by omega⟩).val < (embJ ⟨2 * r.val + 1, by omega⟩).val :=
      Fin.lt_def.mp (embJ.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    have h2 : (embJ ⟨2 * r.val + 1, by omega⟩).val < (embJ ⟨2 * (r.val + 1), by omega⟩).val :=
      Fin.lt_def.mp (embJ.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    change (embJ ⟨2 * r.val, by omega⟩).val + 1 < (embJ ⟨2 * (r.val + 1), by omega⟩).val
    omega
  · intro r₁ r₂ haeq
    have h1 : idx r₁ ∈ J := Finset.orderEmbOfFin_mem J rfl _
    have h2 : idx r₂ ∈ J := Finset.orderEmbOfFin_mem J rfl _
    exact idx.injective (hJ_inj _ h1 _ h2 haeq)

/-- A subsequence of a separated subsequence is separated. -/
private lemma isSeparated_trans {m t k : ℕ} {sub : Fin k ↪o Fin t} {idx : Fin t ↪o Fin m}
    (hSep : IsSeparated idx) : IsSeparated (sub.trans idx) := by
  rw [isSeparated_iff] at hSep ⊢
  intro j hj
  have hlt : (sub j).val < (sub ⟨j.val + 1, hj⟩).val :=
    Fin.lt_def.mp (sub.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hstep := hSep (sub j) (by omega)
  have hle : (idx ⟨(sub j).val + 1, by omega⟩).val ≤ (idx (sub ⟨j.val + 1, hj⟩)).val :=
    Fin.le_def.mp (idx.monotone (Fin.le_def.mpr (by dsimp; omega)))
  simp only [RelEmbedding.trans_apply]
  omega

/-- **Theorem `thm:step-up` (`thm:step-up3`, part (c))**: For `k, q, p ≥ 3` with `p ≤ k!`, there
exist `c ≥ 1` and `t₀` such that for all `t > t₀`, $r_{2k}(t^c; qp, p) > 2^{r_k(t; q, p) - 1}$. -/
theorem two_r_step_up {k q p : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) (hp : 3 ≤ p)
    (hpf : p ≤ k.factorial) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      2 ^ (cliqueRainbowRamsey k t q p - 1) <
        cliqueRainbowRamsey (2 * k) (t ^ c) (q * p) p := by
  classical
  let c : ℕ := k + 2
  refine ⟨c, by omega, 2 ^ (k + 1), fun t ht => ?_⟩
  have h2pow_ge : 16 ≤ 2 ^ (k + 1) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let n : ℕ := cliqueRainbowRamsey k t q p - 1
  obtain ⟨χ, hχ⟩ : ∃ χ : {e : Finset (Fin n) // e.card = k} → Fin q, IsRainbow k t q p n χ :=
    exists_isRainbow_pred k t q p (by omega) (by omega) (by omega)
  rw [lt_cliqueRainbowRamsey_iff_exists_isRainbow (by omega : 2 ≤ p)]
  -- Pick `p` distinct permutations of `Fin k`
  let ePerm : Fin k.factorial ≃ Equiv.Perm (Fin k) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  let permIdx : Fin p ↪ Equiv.Perm (Fin k) := (Fin.castLEEmb hpf).trans ePerm.toEmbedding
  -- Define `χ'` on `(2 * k)`-subsets of `Fin (2 ^ n)` into `Fin (q * p) ≃ Fin q × Fin p`
  let χ' : {e : Finset (Fin (2 ^ n)) // e.card = 2 * k} → Fin (q * p) := fun e =>
    let δ := oddDelta (e.1.orderEmbOfFin e.2)
    if hinj : Function.Injective δ then
      let c1 : Fin q := χ ⟨Finset.univ.image δ, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      if hex : ∃ i : Fin p, IsOrderIsomorphic δ (permIdx i) then
        finProdFinEquiv (c1, Classical.choose hex)
      else
        finProdFinEquiv (c1, ⟨0, by omega⟩)
    else
      finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hχ'_fst : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = 2 * k)
      (hinj : Function.Injective (oddDelta (e.orderEmbOfFin he))),
      (finProdFinEquiv.symm (χ' ⟨e, he⟩)).1 =
        χ ⟨Finset.univ.image (oddDelta (e.orderEmbOfFin he)), by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩ := by
    intro e he hinj
    simp only [χ', hinj, ↓reduceDIte]
    split_ifs <;> simp only [Equiv.symm_apply_apply]
  have hχ'_snd : ∀ (e : Finset (Fin (2 ^ n))) (he : e.card = 2 * k) (i : Fin p),
      IsOrderIsomorphic (oddDelta (e.orderEmbOfFin he)) (permIdx i) →
      (finProdFinEquiv.symm (χ' ⟨e, he⟩)).2 = i := by
    intro e he i hiso
    have hinj : Function.Injective (oddDelta (e.orderEmbOfFin he)) :=
      (IsOrderIsomorphic.injective_iff hiso).mpr (permIdx i).injective
    have hex : ∃ j : Fin p, IsOrderIsomorphic (oddDelta (e.orderEmbOfFin he)) (permIdx j) :=
      ⟨i, hiso⟩
    simp only [χ', hinj, hex, ↓reduceDIte, Equiv.symm_apply_apply]
    have hiso' := Classical.choose_spec hex
    exact permIdx.injective (perm_eq_of_isOrderIsomorphic (hiso'.symm.trans hiso))
  refine ⟨χ', isRainbow_iff.mpr fun S hS => ?_⟩
  have htc_pos : 1 ≤ t ^ c := Nat.one_le_pow _ _ (by omega)
  let m : ℕ := t ^ c - 1
  have hS' : S.card = m + 1 := by omega
  let v : Fin (m + 1) ↪o Fin (2 ^ n) := S.orderEmbOfFin hS'
  have hvS : ∀ r, v r ∈ S := Finset.orderEmbOfFin_mem S hS'
  by_cases hmany : 2 * t ≤ numDistinctValues (deltaSeq v)
  · -- Case 1: at least `2 * t` distinct values in `deltaSeq v`
    obtain ⟨idx, hSep, hinj⟩ := exists_separated_inj_of_numDistinctValues (deltaSeq v) hmany
    let D : Finset (Fin n) := Finset.univ.image (deltaSeq v ∘ idx)
    have hDcard : D.card = t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hχD : p ≤ (cliqueColorSet χ D).card := isRainbow_iff.mp hχ D hDcard
    have hsub : cliqueColorSet χ D ⊆
        (cliqueColorSet χ' S).image (fun col => (finProdFinEquiv.symm col).1) := by
      intro col hcol
      obtain ⟨f, hfcard, hfsub, rfl⟩ := mem_cliqueColorSet_iff.mp hcol
      let I : Finset (Fin t) := Finset.univ.filter fun r : Fin t => deltaSeq v (idx r) ∈ f
      have hI_img : I.image (deltaSeq v ∘ idx) = f := by
        ext x
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hx
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (hfsub hx)
          exact ⟨r, hx, rfl⟩
      have hIcard : I.card = k := by
        rw [← Finset.card_image_of_injective I hinj, hI_img, hfcard]
      let sub : Fin k ↪o Fin t := I.orderEmbOfFin hIcard
      obtain ⟨w, hw_mem, hw_odd⟩ := separated_delta_corresp v (sub.trans idx)
        (isSeparated_trans hSep)
      let e : Finset (Fin (2 ^ n)) := Finset.univ.image w
      have hecard : e.card = 2 * k := by
        rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
      have heS : e ⊆ S := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r, hr⟩ := hw_mem s
        rw [hr]; exact hvS r
      have hemb : e.orderEmbOfFin hecard = w := orderEmbOfFin_image_eq w hecard
      have hodd_eq : oddDelta (e.orderEmbOfFin hecard) = (deltaSeq v ∘ idx) ∘ sub := by
        funext s; rw [hemb]; exact hw_odd s
      have hodd_inj : Function.Injective (oddDelta (e.orderEmbOfFin hecard)) := by
        rw [hodd_eq]; exact hinj.comp sub.injective
      have hodd_img : Finset.univ.image (oddDelta (e.orderEmbOfFin hecard)) = f := by
        rw [hodd_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨s, rfl⟩
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hIcard s)).2
        · intro hx
          obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp (hI_img.symm ▸ hx)
          have hmem : r ∈ Set.range sub := by rw [Finset.range_orderEmbOfFin]; exact hrI
          obtain ⟨s, rfl⟩ := hmem
          exact ⟨s, rfl⟩
      refine Finset.mem_image.mpr ⟨χ' ⟨e, hecard⟩,
        mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, rfl⟩, ?_⟩
      rw [hχ'_fst e hecard hodd_inj]
      congr 1; exact Subtype.ext hodd_img
    calc p ≤ (cliqueColorSet χ D).card := hχD
      _ ≤ ((cliqueColorSet χ' S).image (fun col => (finProdFinEquiv.symm col).1)).card :=
          Finset.card_le_card hsub
      _ ≤ (cliqueColorSet χ' S).card := Finset.card_image_le
  · -- Case 2: fewer than `2 * t` distinct values; apply Lemma `lem:spread_or_all`
    push Not at hmany
    have hpow_lt : (numDistinctValues (deltaSeq v)) ^ (k + 1) < m := by
      have h1 : (numDistinctValues (deltaSeq v)) ^ (k + 1) < (2 * t) ^ (k + 1) :=
        Nat.pow_lt_pow_left hmany (by omega)
      have h2 : (2 * t) ^ (k + 1) + 1 ≤ t ^ c := by
        have hc_eq : t ^ c = t * t ^ (k + 1) := by dsimp only [c]; rw [pow_succ']
        rw [mul_pow, hc_eq]
        have htp : 1 ≤ t ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have hmul : (2 ^ (k + 1) + 1) * t ^ (k + 1) ≤ t * t ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hadd : 2 ^ (k + 1) * t ^ (k + 1) + 1 ≤ (2 ^ (k + 1) + 1) * t ^ (k + 1) := by
          rw [add_mul, one_mul]; omega
        exact hadd.trans hmul
      have hm_eq : m + 1 = t ^ c := by omega
      omega
    have hdist : (numDistinctValues (deltaSeq v) : ℝ) <
        (m : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hcast : ((numDistinctValues (deltaSeq v) : ℝ) ^ (k + 1)) < (m : ℝ) := by
        exact_mod_cast hpow_lt
      have h1 := Real.rpow_lt_rpow (by positivity) hcast
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      have hlhs : ((numDistinctValues (deltaSeq v) : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) =
          (numDistinctValues (deltaSeq v) : ℝ) := by
        rw [← Real.rpow_natCast (numDistinctValues _ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
        have hmul : ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) = 1 := by
          push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        rw [hmul, Real.rpow_one]
      rwa [hlhs] at h1
    have hsub : (Finset.univ : Finset (Fin p)) ⊆
        (cliqueColorSet χ' S).image (fun col => (finProdFinEquiv.symm col).2) := by
      intro i _
      have hcont := containsSeparatedPattern_of_hasUniqueMax (deltaSeq v)
        (deltaSeq_hasUniqueMax v) hdist (permIdx i)
      obtain ⟨idx, hSep, hiso⟩ := containsSeparatedPattern_iff.mp hcont
      obtain ⟨w, hw_mem, hw_odd⟩ := separated_delta_corresp v idx hSep
      let e : Finset (Fin (2 ^ n)) := Finset.univ.image w
      have hecard : e.card = 2 * k := by
        rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
      have heS : e ⊆ S := by
        intro x hx
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r, hr⟩ := hw_mem s
        rw [hr]; exact hvS r
      have hemb : e.orderEmbOfFin hecard = w := orderEmbOfFin_image_eq w hecard
      have hodd_eq : oddDelta (e.orderEmbOfFin hecard) = deltaSeq v ∘ idx := by
        funext s; rw [hemb]; exact hw_odd s
      have hiso' : IsOrderIsomorphic (oddDelta (e.orderEmbOfFin hecard)) (permIdx i) := by
        rw [hodd_eq]; exact hiso
      exact Finset.mem_image.mpr ⟨χ' ⟨e, hecard⟩,
        mem_cliqueColorSet_iff.mpr ⟨e, hecard, heS, rfl⟩,
        hχ'_snd e hecard i hiso'⟩
    calc p = (Finset.univ : Finset (Fin p)).card := (Finset.card_fin p).symm
      _ ≤ ((cliqueColorSet χ' S).image (fun col => (finProdFinEquiv.symm col).2)).card :=
          Finset.card_le_card hsub
      _ ≤ (cliqueColorSet χ' S).card := Finset.card_image_le

/-- **Theorem `thm:step-up` (unified)**: For `k, q, p ≥ 3`, there exist `c ≥ 1` and `t₀`
such that for all `t > t₀`:
(a) if `p ≤ q` and `p ≤ catalan k - 2`, `2 ^ (r_k(t; q, p) - 1) < r_{k+1}(t^c; q, p)`;
(b) if `p ≤ catalan k`, `2 ^ (r_k(t; q, p) - 1) < r_{k+1}(t^c; 2q + p, p)`;
(c) if `p ≤ k!`, `2 ^ (r_k(t; q, p) - 1) < r_{2k}(t^c; qp, p)`. -/
theorem theorem_step_up {k q p : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q) (hp : 3 ≤ p) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      (p ≤ q → p ≤ catalan k - 2 →
        2 ^ (cliqueRainbowRamsey k t q p - 1) < cliqueRainbowRamsey (k + 1) (t ^ c) q p) ∧
      (p ≤ catalan k → 2 ^ (cliqueRainbowRamsey k t q p - 1) <
        cliqueRainbowRamsey (k + 1) (t ^ c) (2 * q + p) p) ∧
      (p ≤ k.factorial → 2 ^ (cliqueRainbowRamsey k t q p - 1) <
        cliqueRainbowRamsey (2 * k) (t ^ c) (q * p) p) := by
  classical
  have wrap {P : Prop} {F : ℕ → ℕ → Prop} (h : P → ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, ∀ t > t₀, F c t) :
      ∃ c : ℕ, 1 ≤ c ∧ ∃ t₀ : ℕ, P → ∀ t > t₀, F c t := by
    by_cases hp' : P
    · obtain ⟨c, hc, t₀, ht⟩ := h hp'; exact ⟨c, hc, t₀, fun _ => ht⟩
    · exact ⟨1, le_rfl, 0, fun hp'' => absurd hp'' hp'⟩
  obtain ⟨c₁, hc₁, t₁, hf₁⟩ :=
    wrap fun h : p ≤ q ∧ p ≤ catalan k - 2 => r_plus_one_step_up_first hk hq hp h.1 h.2
  obtain ⟨c₂, _, t₂, hf₂⟩ := wrap (r_plus_one_step_up_second hk hq hp)
  obtain ⟨c₃, _, t₃, hf₃⟩ := wrap (two_r_step_up hk hq hp)
  refine ⟨max (max c₁ c₂) c₃, by omega, max (max t₁ t₂) t₃, fun t ht =>
    ⟨fun h1 h2 => lt_of_lt_of_le (hf₁ ⟨h1, h2⟩ t (by omega)) ?_,
     fun h1 => lt_of_lt_of_le (hf₂ h1 t (by omega)) ?_,
     fun h1 => lt_of_lt_of_le (hf₃ h1 t (by omega)) ?_⟩⟩ <;>
    exact cliqueRainbowRamsey_mono_t (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end Papers.arxiv_2202_14032

end
