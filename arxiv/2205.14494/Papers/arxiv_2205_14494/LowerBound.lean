module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2205_14494.LoadNorm

/-!
# Binomial Lower Bound for the Maximum-Loaded Bin

This module establishes the binomial tail lower bound for the maximum load after throwing `m`
independent balls according to a finite categorical distribution `p`:

- **Negative-binomial tail identity**:
  `Papers.«arxiv-2205.14494».binomial_real_Iic_eq_neg_binom_sum`
  rewrites the lower binomial tail `Bin(m, α).real {j | j ≤ t}` for `1 ≤ m` and `t < m` in
  negative-binomial form.
- **Two-bin lower bound**: `Papers.«arxiv-2205.14494».twoBinLoadNormSimplex` constructs the two-bin
  distribution `(1 - ‖p‖_k, ‖p‖_k)`, and
  `Papers.«arxiv-2205.14494».binomial_loadNorm_le_maxLoad_finTwo`
  and `Papers.«arxiv-2205.14494».binLoad_twoBinLoadNormSimplex_le_maxLoad` prove the lower bound for
  `Fin 2`.
- **Adjacent-pair modification**: `Papers.«arxiv-2205.14494».modifySimplexAt` shifts probability
  mass
  on two adjacent coordinates `(q_j, q_{j+1})` to `(q_j + q_{j+1} - ‖(q_j, q_{j+1})‖_k,
  ‖(q_j, q_{j+1})‖_k)`, and
  `Papers.«arxiv-2205.14494».measureReal_maxLoadFrom_lt_le_modifySimplexAt`
  proves the one-step suffix-load domination inequality.
- **General lower bound**: `Papers.«arxiv-2205.14494».prop_lower_bound` and
  `Papers.«arxiv-2205.14494».prop_lower_bound_canonicalBallsMeasure` prove
  `Bin(m, ‖p‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoad X m ω}` for every finite bin type.

## Main declarations

* `Papers.«arxiv-2205.14494».binomial_real_Iic_eq_neg_binom_sum`
* `Papers.«arxiv-2205.14494».twoBinLoadNormSimplex`
* `Papers.«arxiv-2205.14494».binomial_loadNorm_le_maxLoad_finTwo`
* `Papers.«arxiv-2205.14494».binLoad_twoBinLoadNormSimplex_le_maxLoad`
* `Papers.«arxiv-2205.14494».modifySimplexAt`
* `Papers.«arxiv-2205.14494».measureReal_maxLoadFrom_lt_le_modifySimplexAt`
* `Papers.«arxiv-2205.14494».prop_lower_bound`
* `Papers.«arxiv-2205.14494».prop_lower_bound_canonicalBallsMeasure`

## Source correspondence

Formalizes Section 3 (`\label{sec:lower}`, lines 257–367) of `arXiv:2205.14494`
(`max-loaded-bin_fin.tex`):

* Fact (`\label{fact:binom-rewrite}`, lines 269–282):
  `Papers.«arxiv-2205.14494».binomial_real_Iic_eq_neg_binom_sum`.
* Lemma (`\label{lemma:lower-case-2}`, lines 284–317):
  `Papers.«arxiv-2205.14494».twoBinLoadNormSimplex`,
  `Papers.«arxiv-2205.14494».binLoad_twoBinLoadNormSimplex_le_maxLoad`,
  `Papers.«arxiv-2205.14494».binomial_loadNorm_le_maxLoad_finTwo`.
* Lemma (`\label{lemma:modify-step}`, lines 325–352):
  `Papers.«arxiv-2205.14494».modifySimplexAt`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoadFrom_lt_le_modifySimplexAt`.
* Proposition (`\label{prop:lower-bound}`, lines 262–264, 355–366):
  `Papers.«arxiv-2205.14494».prop_lower_bound`,
  `Papers.«arxiv-2205.14494».prop_lower_bound_canonicalBallsMeasure`.

-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_14494

/-! ### Negative-binomial tail rewrite -/

section BinomRewrite

private lemma neg_binom_sum_aux (a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ {t : ℕ}, t < m →
      (∑ j ∈ Finset.range (t + 1), (m.choose j : ℝ) * a ^ j * (1 - a) ^ (m - j)) =
        (1 - a) ^ (m - t) *
          ∑ j ∈ Finset.range (t + 1), ((m - t - 1 + j).choose j : ℝ) * a ^ j := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro t ht
    obtain rfl : t = 0 := by omega
    simp
  | succ m _ ih =>
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp
    by_cases htm : t = m
    · rw [htm]
      have hbinom :
          (∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose j : ℝ) * a ^ j * (1 - a) ^ (m + 1 - j)) =
            1 - a ^ (m + 1) := by
        have hpow : (a + (1 - a)) ^ (m + 1) =
            ∑ j ∈ Finset.range (m + 2),
              a ^ j * (1 - a) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) :=
          add_pow a (1 - a) (m + 1)
        rw [add_sub_cancel, one_pow, Finset.sum_range_succ] at hpow
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hpow
        have hsum_eq :
            (∑ j ∈ Finset.range (m + 1),
                ((m + 1).choose j : ℝ) * a ^ j * (1 - a) ^ (m + 1 - j)) =
              ∑ j ∈ Finset.range (m + 1),
                a ^ j * (1 - a) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        linarith
      have hgeom :
          (1 - a) ^ (m + 1 - m) *
              ∑ j ∈ Finset.range (m + 1), ((m + 1 - m - 1 + j).choose j : ℝ) * a ^ j =
            1 - a ^ (m + 1) := by
        have hsub1 : m + 1 - m = 1 := by omega
        rw [hsub1, pow_one]
        simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
        have hg := geom_sum_mul a (m + 1)
        linarith
      exact hbinom.trans hgeom.symm
    · have htlt : t < m := by omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      simp only [Nat.succ_eq_add_one] at ht htlt ⊢
      have hu : u < m := by omega
      have hu1 : u + 1 < m := htlt
      have hlhs_rec :
          (∑ j ∈ Finset.range (u + 1 + 1),
              ((m + 1).choose j : ℝ) * a ^ j * (1 - a) ^ (m + 1 - j)) =
            (1 - a) * (∑ j ∈ Finset.range (u + 2),
                (m.choose j : ℝ) * a ^ j * (1 - a) ^ (m - j)) +
              a * (∑ j ∈ Finset.range (u + 1),
                (m.choose j : ℝ) * a ^ j * (1 - a) ^ (m - j)) := by
        rw [Finset.sum_range_succ' (f := fun j ↦
          ((m + 1).choose j : ℝ) * a ^ j * (1 - a) ^ (m + 1 - j))]
        have hsplit_terms :
            (∑ r ∈ Finset.range (u + 1),
                ((m + 1).choose (r + 1) : ℝ) * a ^ (r + 1) * (1 - a) ^ (m + 1 - (r + 1))) =
              (1 - a) * (∑ r ∈ Finset.range (u + 1),
                  (m.choose (r + 1) : ℝ) * a ^ (r + 1) * (1 - a) ^ (m - (r + 1))) +
                a * (∑ r ∈ Finset.range (u + 1),
                  (m.choose r : ℝ) * a ^ r * (1 - a) ^ (m - r)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_le : r + 1 ≤ u + 1 := Finset.mem_range.mp hr
          have hm_sub : m + 1 - (r + 1) = m - r := by omega
          have hm_sub' : m - r = (m - (r + 1)) + 1 := by omega
          have hpow1 : (1 - a) ^ (m - r) = (1 - a) * (1 - a) ^ (m - (r + 1)) := by
            rw [hm_sub', pow_succ']
          have hpow2 : a ^ (r + 1) = a * a ^ r := pow_succ' a r
          rw [hm_sub, Nat.choose_succ_succ m r]
          push_cast
          calc
            ((m.choose r : ℝ) + (m.choose (r + 1) : ℝ)) * a ^ (r + 1) * (1 - a) ^ (m - r)
                = (m.choose (r + 1) : ℝ) * a ^ (r + 1) * ((1 - a) * (1 - a) ^ (m - (r + 1))) +
                    (m.choose r : ℝ) * (a * a ^ r) * (1 - a) ^ (m - r) := by
                  conv_lhs =>
                    rw [add_mul, add_mul]
                    congr
                    · rw [hpow2]
                    · rw [hpow1]
                  ring
            _ = (1 - a) * ((m.choose (r + 1) : ℝ) * a ^ (r + 1) * (1 - a) ^ (m - (r + 1))) +
                  a * ((m.choose r : ℝ) * a ^ r * (1 - a) ^ (m - r)) := by ring
        have hrhs_split :
            (∑ j ∈ Finset.range (u + 2), (m.choose j : ℝ) * a ^ j * (1 - a) ^ (m - j)) =
              (∑ r ∈ Finset.range (u + 1),
                (m.choose (r + 1) : ℝ) * a ^ (r + 1) * (1 - a) ^ (m - (r + 1))) +
                (1 - a) ^ m := by
          rw [Finset.sum_range_succ' (f := fun j ↦ (m.choose j : ℝ) * a ^ j * (1 - a) ^ (m - j))]
          simp
        rw [hsplit_terms, hrhs_split]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
        rw [mul_add, ← pow_succ']
        ring
      rw [hlhs_rec, ih hu1, ih hu]
      have hd1 : m - u = m - (u + 1) + 1 := by omega
      have hd2 : m + 1 - (u + 1) = m - u := by omega
      rw [hd2, ← mul_assoc, ← pow_succ', ← hd1]
      have hpull :
          a * ((1 - a) ^ (m - u) *
              ∑ j ∈ Finset.range (u + 1), ((m - u - 1 + j).choose j : ℝ) * a ^ j) =
            (1 - a) ^ (m - u) *
              ∑ j ∈ Finset.range (u + 1), ((m - u - 1 + j).choose j : ℝ) * a ^ (j + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]
        ring
      rw [hpull, ← mul_add]
      congr 1
      have h_rhs_split :
          (∑ j ∈ Finset.range (u + 1 + 1), ((m - u - 1 + j).choose j : ℝ) * a ^ j) =
            (∑ r ∈ Finset.range (u + 1),
              ((m - u - 1 + (r + 1)).choose (r + 1) : ℝ) * a ^ (r + 1)) + 1 := by
        rw [Finset.sum_range_succ' (f := fun j ↦ ((m - u - 1 + j).choose j : ℝ) * a ^ j)]
        simp
      rw [Finset.sum_range_succ' (f := fun j ↦ ((m - (u + 1) - 1 + j).choose j : ℝ) * a ^ j),
        h_rhs_split]
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      rw [add_right_comm]
      congr 1
      rw [add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < u + 1 := Finset.mem_range.mp hr
      have hidx1 : m - (u + 1) - 1 + (r + 1) = m - u - 1 + r := by omega
      have hidx2 : m - u - 1 + (r + 1) = (m - u - 1 + r) + 1 := by omega
      rw [hidx1, hidx2, Nat.choose_succ_succ]
      push_cast
      ring

/-- Negative-binomial expansion of the lower binomial tail: for `1 ≤ m` and `t < m`,
`Bin(m, α).real {j : ℕ | j ≤ t} = (1 - α) ^ (m - t) * ∑ j ≤ t, C(m - t - 1 + j, j) * α ^ j`.
-/
theorem binomial_real_Iic_eq_neg_binom_sum (α : unitInterval) {m t : ℕ}
    (hm : 1 ≤ m) (ht : t < m) :
    Bin(m, α).real {j : ℕ | j ≤ t} =
      (1 - (α : ℝ)) ^ (m - t) *
        ∑ j ∈ Finset.range (t + 1), ((m - t - 1 + j).choose j : ℝ) * (α : ℝ) ^ j := by
  have hset : {j : ℕ | j ≤ t} = ((Finset.range (t + 1) : Finset ℕ) : Set ℕ) := by
    ext j
    simp
  rw [hset, ← sum_measureReal_singleton (Finset.range (t + 1))]
  simp_rw [binomial_real_singleton]
  exact neg_binom_sum_aux (α : ℝ) hm ht

end BinomRewrite

/-! ### Two-bin lower bound -/

section TwoBinLowerBound

/-- The two-bin probability vector `(1 - ‖p‖_k, ‖p‖_k)` on `Fin 2` associated to `p` and `1 ≤ k`.
-/
def twoBinLoadNormSimplex (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ) (hk : 1 ≤ k) :
    Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm
    ![⟨1 - loadNorm p k, sub_nonneg.mpr (loadNorm_le_one p hk)⟩,
      ⟨loadNorm p k, loadNorm_nonneg p k⟩]
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]
    apply NNReal.coe_injective
    push_cast
    exact sub_add_cancel _ _

/-- Weight of bin `0` under `twoBinLoadNormSimplex p k hk`. -/
@[simp, grind =]
theorem twoBinLoadNormSimplex_weights_zero (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ)
    (hk : 1 ≤ k) :
    (twoBinLoadNormSimplex p k hk).weights 0 =
      ⟨1 - loadNorm p k, sub_nonneg.mpr (loadNorm_le_one p hk)⟩ := by
  rfl

/-- Weight of bin `1` under `twoBinLoadNormSimplex p k hk`. -/
@[simp, grind =]
theorem twoBinLoadNormSimplex_weights_one (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ)
    (hk : 1 ≤ k) :
    (twoBinLoadNormSimplex p k hk).weights 1 = ⟨loadNorm p k, loadNorm_nonneg p k⟩ := by
  rfl

/-- Real value of bin `0` weight under `twoBinLoadNormSimplex p k hk`. -/
theorem coe_twoBinLoadNormSimplex_weights_zero (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ)
    (hk : 1 ≤ k) :
    ((twoBinLoadNormSimplex p k hk).weights 0 : ℝ) = 1 - loadNorm p k :=
  rfl

/-- Real value of bin `1` weight under `twoBinLoadNormSimplex p k hk`. -/
theorem coe_twoBinLoadNormSimplex_weights_one (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ)
    (hk : 1 ≤ k) :
    ((twoBinLoadNormSimplex p k hk).weights 1 : ℝ) = loadNorm p k :=
  rfl

/-- General coordinate formula for `twoBinLoadNormSimplex`. -/
theorem twoBinLoadNormSimplex_weights_apply (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ)
    (hk : 1 ≤ k) (i : Fin 2) :
    (twoBinLoadNormSimplex p k hk).weights i =
      if i = 0 then ⟨1 - loadNorm p k, sub_nonneg.mpr (loadNorm_le_one p hk)⟩
      else ⟨loadNorm p k, loadNorm_nonneg p k⟩ := by
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    exact twoBinLoadNormSimplex_weights_zero p k hk
  · have hi1 : i = 1 := by omega
    subst hi1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    exact twoBinLoadNormSimplex_weights_one p k hk

/-- The multinomial cell probability of bin `1` in `twoBinLoadNormSimplex p k hk` equals
`loadNormToUnitInterval p k hk`. -/
@[simp, grind =]
theorem multinomialCellProbability_twoBinLoadNormSimplex_one
    (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (k : ℝ) (hk : 1 ≤ k) :
    (twoBinLoadNormSimplex p k hk).multinomialCellProbability 1 =
      loadNormToUnitInterval p k hk := by
  ext
  rw [StdSimplex.coe_multinomialCellProbability, coe_twoBinLoadNormSimplex_weights_one,
    coe_loadNormToUnitInterval]

private lemma binomial_real_Ici_eq_Iic_symm (α : unitInterval) {m k : ℕ} (hkm : k ≤ m) :
    Bin(m, α).real {j : ℕ | k ≤ j} =
      Bin(m, unitInterval.symm α).real {j : ℕ | j ≤ m - k} := by
  have hae : {j : ℕ | k ≤ j} =ᵐ[Bin(m, α)] ((Finset.Icc k m : Finset ℕ) : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, α)))] with j hj
    dsimp only [id_eq] at hj
    exact ⟨fun h ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by change k ≤ j at h; exact h, hj⟩),
      fun h ↦ (Finset.mem_Icc.mp (Finset.mem_coe.mp h)).1⟩
  have hset2 : {j : ℕ | j ≤ m - k} = ((Finset.range (m - k + 1) : Finset ℕ) : Set ℕ) := by
    ext j; simp
  rw [measureReal_congr hae, ← sum_measureReal_singleton (Finset.Icc k m),
    hset2, ← sum_measureReal_singleton (Finset.range (m - k + 1))]
  simp_rw [binomial_real_singleton]
  symm
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m j⟩
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact ⟨m - r, Finset.mem_range.mpr (by omega), Nat.sub_sub_self hr.2⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hjm : j ≤ m := by omega
    rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm, unitInterval.coe_symm_eq, sub_sub_cancel]
    ring

/-- Binomial lower bound on `Fin 2`: throwing `m` i.i.d. balls into two bins with distribution `p`
achieves maximum load at least `k` (`1 ≤ k`) with at least probability
`Bin(m, ‖p‖_k).real {j | k ≤ j}`. -/
theorem binomial_loadNorm_le_maxLoad_finTwo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 (Fin 2)} {X : ℕ → Ω → Fin 2}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoad X m ω} := by
  have _ := hind.isProbabilityMeasure
  let α : unitInterval := loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)
  by_cases hmk : m < k
  · have hzero : {j : ℕ | k ≤ j} =ᵐ[Bin(m, α)] (∅ : Set ℕ) := by
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, α)))] with j hj
      dsimp only [id_eq] at hj
      exact ⟨fun h ↦ by change k ≤ j at h; omega, False.elim⟩
    rw [measureReal_congr hzero, measureReal_empty]
    exact measureReal_nonneg
  have hkm : k ≤ m := Nat.le_of_not_lt hmk
  by_cases h2k : 2 * k - 1 ≤ m
  · have huniv : {ω | k ≤ maxLoad X m ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hsum := sum_binLoad X m ω
      rw [Fin.sum_univ_two] at hsum
      rw [le_maxLoad_iff X hk m ω]
      by_cases h0 : k ≤ binLoad X m 0 ω
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    rw [huniv, probReal_univ]
    exact measureReal_le_one
  have hm2 : m ≤ 2 * k - 2 := by omega
  have hsplit : {ω | k ≤ maxLoad X m ω} =
      {ω | k ≤ binLoad X m 0 ω} ∪ {ω | k ≤ binLoad X m 1 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [le_maxLoad_iff X hk m ω, Fin.exists_fin_two]
  have hdisj : Disjoint {ω | k ≤ binLoad X m 0 ω} {ω | k ≤ binLoad X m 1 ω} := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    simp only [Set.mem_ofPred_eq] at h0 h1
    have hsum := sum_binLoad X m ω
    rw [Fin.sum_univ_two] at hsum
    omega
  have hlaw0 : HasLaw (binLoad X m 0) Bin(m, p.multinomialCellProbability 0) P :=
    hasLaw_binLoad_apply_binomial hind hX m 0
  have hlaw1 : HasLaw (binLoad X m 1) Bin(m, p.multinomialCellProbability 1) P :=
    hasLaw_binLoad_apply_binomial hind hX m 1
  have hm1 : NullMeasurableSet {ω | k ≤ binLoad X m 1 ω} P :=
    hlaw1.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
  have hrhs_union :
      P.real {ω | k ≤ maxLoad X m ω} =
        P.real {ω | k ≤ binLoad X m 0 ω} + P.real {ω | k ≤ binLoad X m 1 ω} := by
    rw [hsplit]
    exact measureReal_union₀ hm1 hdisj.aedisjoint
  have hev0 : {ω | k ≤ binLoad X m 0 ω} = {ω | binLoad X m 1 ω ≤ m - k} := by
    ext ω
    have hsum := sum_binLoad X m ω
    rw [Fin.sum_univ_two] at hsum
    simp only [Set.mem_ofPred_eq]
    omega
  have hev1 : {ω | k ≤ binLoad X m 1 ω} = {ω | binLoad X m 0 ω ≤ m - k} := by
    ext ω
    have hsum := sum_binLoad X m ω
    rw [Fin.sum_univ_two] at hsum
    simp only [Set.mem_ofPred_eq]
    omega
  have hp0 : P.real {ω | k ≤ binLoad X m 0 ω} =
      Bin(m, p.multinomialCellProbability 1).real {j : ℕ | j ≤ m - k} := by
    rw [hev0]
    exact hlaw1.measureReal_eq (p := fun j ↦ j ≤ m - k) measurableSet_Iic
  have hp1 : P.real {ω | k ≤ binLoad X m 1 ω} =
      Bin(m, p.multinomialCellProbability 0).real {j : ℕ | j ≤ m - k} := by
    rw [hev1]
    exact hlaw0.measureReal_eq (p := fun j ↦ j ≤ m - k) measurableSet_Iic
  have hm_pos : 1 ≤ m := hk.trans hkm
  have htk : m - k < m := by omega
  have hmk_k : m - (m - k) = k := by omega
  have hsum_weights : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) = 1 := by
    exact_mod_cast p.total_fin_two
  have h1sub0 : 1 - (p.multinomialCellProbability 0 : ℝ) = (p.weights 1 : ℝ) := by
    simp only [StdSimplex.coe_multinomialCellProbability]
    linarith
  have h1sub1 : 1 - (p.multinomialCellProbability 1 : ℝ) = (p.weights 0 : ℝ) := by
    simp only [StdSimplex.coe_multinomialCellProbability]
    linarith
  have hlhs_eq :
      Bin(m, α).real {j : ℕ | k ≤ j} =
        ∑ j ∈ Finset.range (m - k + 1),
          ((k - 1 + j).choose j : ℝ) * (loadNorm p k ^ k * (1 - loadNorm p k) ^ j) := by
    rw [binomial_real_Ici_eq_Iic_symm α hkm,
      binomial_real_Iic_eq_neg_binom_sum (unitInterval.symm α) hm_pos htk, hmk_k,
      unitInterval.coe_symm_eq, sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [α, coe_loadNormToUnitInterval]
    ring
  have hrhs_eq :
      P.real {ω | k ≤ maxLoad X m ω} =
        ∑ j ∈ Finset.range (m - k + 1),
          ((k - 1 + j).choose j : ℝ) *
            ((p.weights 0 : ℝ) ^ k * (p.weights 1 : ℝ) ^ j +
              (p.weights 1 : ℝ) ^ k * (p.weights 0 : ℝ) ^ j) := by
    rw [hrhs_union, hp0, hp1,
      binomial_real_Iic_eq_neg_binom_sum (p.multinomialCellProbability 1) hm_pos htk,
      binomial_real_Iic_eq_neg_binom_sum (p.multinomialCellProbability 0) hm_pos htk,
      hmk_k, h1sub1, h1sub0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [StdSimplex.coe_multinomialCellProbability]
    ring
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk_real
  have h1_nonneg : 0 ≤ 1 - loadNorm p k := sub_nonneg.mpr (loadNorm_le_one p hk_real)
  have hle_p0 : 1 - loadNorm p k ≤ (p.weights 0 : ℝ) := by
    have h1 : (p.weights 1 : ℝ) ≤ loadNorm p k := le_loadNorm p hk_pos 1
    linarith
  have hle_p1 : 1 - loadNorm p k ≤ (p.weights 1 : ℝ) := by
    have h0 : (p.weights 0 : ℝ) ≤ loadNorm p k := le_loadNorm p hk_pos 0
    linarith
  have hpow0 : (1 - loadNorm p k) ^ j ≤ (p.weights 0 : ℝ) ^ j :=
    pow_le_pow_left₀ h1_nonneg hle_p0 j
  have hpow1 : (1 - loadNorm p k) ^ j ≤ (p.weights 1 : ℝ) ^ j :=
    pow_le_pow_left₀ h1_nonneg hle_p1 j
  rw [loadNorm_pow p hk, Fin.sum_univ_two, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (p.weights 0).coe_nonneg k))
    (mul_le_mul_of_nonneg_left hpow0 (pow_nonneg (p.weights 1).coe_nonneg k))

/-- Two-bin comparison with `twoBinLoadNormSimplex p k`: the load of bin `1` under
`(1 - ‖p‖_k, ‖p‖_k)` is stochastically dominated by the maximum load of `p`. -/
theorem binLoad_twoBinLoadNormSimplex_le_maxLoad {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {p : Convexity.StdSimplex ℝ≥0 (Fin 2)} {X : ℕ → Ω → Fin 2} {X' : ℕ → Ω' → Fin 2}
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (hind' : iIndepFun X' P')
    (hX' : ∀ j, HasLaw (X' j)
      (categoricalMeasure (twoBinLoadNormSimplex p k (Nat.one_le_cast.mpr hk))) P') :
    P'.real {ω' | k ≤ binLoad X' m 1 ω'} ≤ P.real {ω | k ≤ maxLoad X m ω} := by
  have hlaw' := hasLaw_binLoad_apply_binomial hind' hX' m 1
  rw [multinomialCellProbability_twoBinLoadNormSimplex_one] at hlaw'
  rw [hlaw'.measureReal_eq (p := fun j ↦ k ≤ j) measurableSet_Ici]
  exact binomial_loadNorm_le_maxLoad_finTwo hind hX m hk

end TwoBinLowerBound

/-! ### Pair modification and suffix-load domination -/

section PairModify

private lemma pairNormNN_le_add {a b : ℝ≥0} {k : ℝ} (hk : 1 ≤ k) :
    (a ^ k + b ^ k) ^ (1 / k) ≤ a + b :=
  NNReal.rpow_add_rpow_le_add a b hk

/-- Replace coordinates `(q_j, q_{j+1})` by `(q_j + q_{j+1} - ‖(q_j, q_{j+1})‖_k,
‖(q_j, q_{j+1})‖_k)` while keeping all other coordinates unchanged. -/
def modifySimplexAt {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) : Convexity.StdSimplex ℝ≥0 (Fin n) :=
  let j₀ : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j₁ : Fin n := ⟨j + 1, hj⟩
  let pairNorm : ℝ≥0 := (q.weights j₀ ^ k + q.weights j₁ ^ k) ^ (1 / k)
  { weights := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
      if i.1 = j then q.weights j₀ + q.weights j₁ - pairNorm
      else if i.1 = j + 1 then pairNorm
      else q.weights i
    nonneg := fun _ ↦ bot_le
    total := by
      classical
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      have hjne : j₀ ≠ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp [j₀, j₁] at hv
        omega
      have hj₀_mem : j₀ ∈ Finset.univ := Finset.mem_univ j₀
      have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
        Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ hj₀_mem,
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _ hj₁_mem]
      have h0 : (if j₀.1 = j then q.weights j₀ + q.weights j₁ - pairNorm
          else if j₀.1 = j + 1 then pairNorm else q.weights j₀) =
          q.weights j₀ + q.weights j₁ - pairNorm := by
        simp [j₀]
      have h1 : (if j₁.1 = j then q.weights j₀ + q.weights j₁ - pairNorm
          else if j₁.1 = j + 1 then pairNorm else q.weights j₁) = pairNorm := by
        simp [j₁]
      have hrest :
          (∑ i ∈ (Finset.univ.erase j₀).erase j₁,
              if i.1 = j then q.weights j₀ + q.weights j₁ - pairNorm
              else if i.1 = j + 1 then pairNorm else q.weights i) =
            ∑ i ∈ (Finset.univ.erase j₀).erase j₁, q.weights i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hvi0 : i.1 ≠ j := fun h ↦ hi0 (Fin.ext h)
        have hvi1 : i.1 ≠ j + 1 := fun h ↦ hi1 (Fin.ext h)
        simp [hvi0, hvi1]
      rw [h0, h1, hrest, ← add_assoc, tsub_add_cancel_of_le (pairNormNN_le_add hk), add_assoc,
        Finset.add_sum_erase (Finset.univ.erase j₀) q.weights hj₁_mem,
        Finset.add_sum_erase Finset.univ q.weights hj₀_mem]
      exact q.total_of_fintype }

/-- Coordinate formula for `modifySimplexAt`. -/
@[simp, grind =]
theorem modifySimplexAt_weights_apply {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) (i : Fin n) :
    (modifySimplexAt q hj k hk).weights i =
      if i.1 = j then
        q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ + q.weights ⟨j + 1, hj⟩ -
          (q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ ^ k + q.weights ⟨j + 1, hj⟩ ^ k) ^ (1 / k)
      else if i.1 = j + 1 then
        (q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ ^ k + q.weights ⟨j + 1, hj⟩ ^ k) ^ (1 / k)
      else q.weights i := by
  simp [modifySimplexAt]

/-- Weight at index `j` under `modifySimplexAt`. -/
theorem modifySimplexAt_weights_self {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) :
    (modifySimplexAt q hj k hk).weights ⟨j, Nat.lt_of_succ_lt hj⟩ =
      q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ + q.weights ⟨j + 1, hj⟩ -
        (q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ ^ k + q.weights ⟨j + 1, hj⟩ ^ k) ^ (1 / k) := by
  simp [modifySimplexAt_weights_apply]

/-- Weight at index `j + 1` under `modifySimplexAt`. -/
theorem modifySimplexAt_weights_succ {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) :
    (modifySimplexAt q hj k hk).weights ⟨j + 1, hj⟩ =
      (q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ ^ k + q.weights ⟨j + 1, hj⟩ ^ k) ^ (1 / k) := by
  simp [modifySimplexAt_weights_apply]

/-- Weights at indices other than `j` and `j + 1` are preserved by `modifySimplexAt`. -/
theorem modifySimplexAt_weights_of_ne {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) {i : Fin n}
    (h0 : i.1 ≠ j) (h1 : i.1 ≠ j + 1) :
    (modifySimplexAt q hj k hk).weights i = q.weights i := by
  simp [modifySimplexAt_weights_apply, h0, h1]

/-- Real value of bin `j` weight under `modifySimplexAt`. -/
theorem coe_modifySimplexAt_weights_self {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) :
    ((modifySimplexAt q hj k hk).weights ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) =
      (q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) + (q.weights ⟨j + 1, hj⟩ : ℝ) -
        ((q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) ^ k +
          (q.weights ⟨j + 1, hj⟩ : ℝ) ^ k) ^ (1 / k) := by
  rw [modifySimplexAt_weights_self, NNReal.coe_sub (pairNormNN_le_add hk)]
  simp

/-- Real value of bin `j + 1` weight under `modifySimplexAt`. -/
theorem coe_modifySimplexAt_weights_succ {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) :
    ((modifySimplexAt q hj k hk).weights ⟨j + 1, hj⟩ : ℝ) =
      ((q.weights ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) ^ k +
        (q.weights ⟨j + 1, hj⟩ : ℝ) ^ k) ^ (1 / k) := by
  rw [modifySimplexAt_weights_succ]
  simp

/-- Real value of weights at indices other than `j` and `j + 1` under `modifySimplexAt`. -/
theorem coe_modifySimplexAt_weights_of_ne {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n))
    {j : ℕ} (hj : j + 1 < n) (k : ℝ) (hk : 1 ≤ k) {i : Fin n}
    (h0 : i.1 ≠ j) (h1 : i.1 ≠ j + 1) :
    ((modifySimplexAt q hj k hk).weights i : ℝ) = (q.weights i : ℝ) := by
  rw [modifySimplexAt_weights_of_ne q hj k hk h0 h1]

private lemma binLoad_eq_card_univ_fin {Ω ι : Type*} [DecidableEq ι]
    (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X m i ω = (Finset.univ.filter fun a : Fin m ↦ X a.1 ω = i).card := by
  rw [binLoad_def]
  symm
  refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_range.mpr a.2, ha.2⟩
  · intro _ _ _ _ h
    exact Fin.ext h
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩

private lemma measureReal_maxLoadFrom_lt_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin n))
    {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ r, HasLaw (X r) (categoricalMeasure p) P) (s m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | maxLoadFrom X s m ω < k} =
      ∑ x : Fin m → Fin n,
        if (∀ i : Fin n, s ≤ i.1 →
            (Finset.univ.filter fun a : Fin m ↦ x a = i).card < k)
        then ∏ a : Fin m, (p.weights (x a) : ℝ)
        else 0 := by
  classical
  have _ := hind.isProbabilityMeasure
  let Y : Fin m → Ω → Fin n := fun a ω ↦ X a.1 ω
  have hindY : iIndepFun Y P := hind.precomp Fin.val_injective
  have haeY : ∀ a : Fin m, AEMeasurable (Y a) P := fun a ↦ (hX a.1).aemeasurable
  have hpi : P.map (fun ω a ↦ Y a ω) = Measure.pi fun _ : Fin m ↦ categoricalMeasure p := by
    rw [hindY.map_fun_eq_pi_map haeY]
    congr 1
    ext a : 1
    exact (hX a.1).map_eq
  let μ : Measure (Fin m → Fin n) := Measure.pi fun _ : Fin m ↦ categoricalMeasure p
  have hlaw_pi : HasLaw (fun ω (a : Fin m) ↦ X a.1 ω) μ P :=
    ⟨aemeasurable_pi_iff.mpr haeY, hpi⟩
  let S : Set (Fin m → Fin n) :=
    {x | ∀ i : Fin n, s ≤ i.1 → (Finset.univ.filter fun a : Fin m ↦ x a = i).card < k}
  have hev : {ω | maxLoadFrom X s m ω < k} = (fun ω (a : Fin m) ↦ X a.1 ω) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    have hlt_iff : maxLoadFrom X s m ω < k ↔ maxLoadFrom X s m ω ≤ k - 1 := by omega
    rw [hlt_iff, maxLoadFrom_le_iff]
    refine forall₂_congr fun i _ ↦ ?_
    rw [binLoad_eq_card_univ_fin]
    omega
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hlaw_real : P.real {ω | maxLoadFrom X s m ω < k} = μ.real S := by
    rw [hev]
    exact hlaw_pi.measureReal_eq (p := (· ∈ S)) hS_meas
  let F : Finset (Fin m → Fin n) := Finset.univ.filter fun x ↦ x ∈ S
  have hS_union : S = ⋃ x ∈ F, ({x} : Set (Fin m → Fin n)) := by
    ext x
    simp [F]
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin m → Fin n))
      (fun x ↦ ({x} : Set (Fin m → Fin n))) := fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hsing_meas : ∀ x : Fin m → Fin n, MeasurableSet ({x} : Set (Fin m → Fin n)) := fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hμ_sing : ∀ x : Fin m → Fin n, μ.real {x} = ∏ a : Fin m, (p.weights (x a) : ℝ) := by
    intro x
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp_rw [categoricalMeasure_singleton, ENNReal.toReal_prod, ENNReal.coe_toReal]
  rw [hlaw_real, hS_union, measureReal_biUnion_finset hdisj (fun x _ ↦ hsing_meas x)]
  simp_rw [hμ_sing, F, Finset.sum_filter, S, Set.mem_ofPred_eq]

private lemma sum_finTwo_lt_le_of_add_eq_zero (t : ℕ) {k : ℕ} (hk : 1 ≤ k) {q₀ q₁ : ℝ≥0}
    (hs : q₀ + q₁ = 0) :
    (∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
            (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t, (if y a = 0 then (q₀ : ℝ) else (q₁ : ℝ))
        else 0) ≤
      (∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t,
          (if y a = 0 then
            (q₀ : ℝ) + (q₁ : ℝ) - ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ))
          else ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)))
        else 0) := by
  have hq0 : q₀ = 0 := (add_eq_zero.mp hs).1
  have hq1 : q₁ = 0 := (add_eq_zero.mp hs).2
  have hnorm0 : ((0 : ℝ) ^ (k : ℝ) + (0 : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) = 0 := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Real.zero_rpow hkpos.ne', add_zero, Real.zero_rpow (one_div_pos.mpr hkpos).ne']
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hk0 : 0 < k := hk
    simp [hk0]
  · have hlhs0 :
        (∑ y : Fin t → Fin 2,
            if (Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
                (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
            then ∏ a : Fin t, (if y a = 0 then (q₀ : ℝ) else (q₁ : ℝ))
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, ht⟩) (by simp [hq0, hq1])
      · rfl
    have hrhs0 :
        (∑ y : Fin t → Fin 2,
            if (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
            then ∏ a : Fin t,
              (if y a = 0 then (q₀ : ℝ) + (q₁ : ℝ) -
                  ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ))
              else ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)))
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs
      · refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, ht⟩) ?_
        rw [hq0, hq1, NNReal.coe_zero, zero_add, hnorm0, sub_self, ite_self]
      · rfl
    rw [hlhs0, hrhs0]

private lemma sum_finTwo_lt_le_of_le (t : ℕ) {k : ℕ} (hk : 1 ≤ k) (q₀ q₁ : ℝ≥0) :
    (∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
            (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t, (if y a = 0 then (q₀ : ℝ) else (q₁ : ℝ))
        else 0) ≤
      (∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t,
          (if y a = 0 then
            (q₀ : ℝ) + (q₁ : ℝ) - ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ))
          else ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)))
        else 0) := by
  classical
  let s : ℝ≥0 := q₀ + q₁
  by_cases hs : s = 0
  · exact sum_finTwo_lt_le_of_add_eq_zero t hk hs
  have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  let r : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm ![q₀ / s, q₁ / s]
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [← add_div, div_self hs] }
  have hr0 : (r.weights 0 : ℝ) = (q₀ : ℝ) / (s : ℝ) := by simp [r]
  have hr1 : (r.weights 1 : ℝ) = (q₁ : ℝ) / (s : ℝ) := by simp [r]
  let hkR : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  let r' : Convexity.StdSimplex ℝ≥0 (Fin 2) := twoBinLoadNormSimplex r k hkR
  have hload_r : loadNorm r (k : ℝ) =
      ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) / (s : ℝ) := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [loadNorm_def, loadNormIn_def, Fin.sum_univ_two, hr0, hr1,
      Real.div_rpow (q₀.coe_nonneg) hs_pos.le, Real.div_rpow (q₁.coe_nonneg) hs_pos.le,
      ← add_div, Real.div_rpow (add_nonneg (Real.rpow_nonneg q₀.coe_nonneg _)
        (Real.rpow_nonneg q₁.coe_nonneg _)) (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hs_pos.le, mul_one_div_cancel hkpos.ne', Real.rpow_one]
  have hr'0 : (r'.weights 0 : ℝ) =
      ((q₀ : ℝ) + (q₁ : ℝ) - ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ))) /
        (s : ℝ) := by
    rw [coe_twoBinLoadNormSimplex_weights_zero, hload_r]
    have hsr : (s : ℝ) = (q₀ : ℝ) + (q₁ : ℝ) := rfl
    field_simp [hs_pos.ne']
    rw [hsr]
  have hr'1 : (r'.weights 1 : ℝ) =
      ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) / (s : ℝ) := by
    rw [coe_twoBinLoadNormSimplex_weights_one, hload_r]
  have hlhs_fac :
      (∑ y : Fin t → Fin 2,
          if (Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
              (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
          then ∏ a : Fin t, (if y a = 0 then (q₀ : ℝ) else (q₁ : ℝ))
          else 0) =
        (s : ℝ) ^ t * (canonicalBallsMeasure r).real
          {ω | maxLoadFrom (fun j (x : ℕ → Fin 2) ↦ x j) 0 t ω < k} := by
    rw [measureReal_maxLoadFrom_lt_eq_sum r (iIndepFun_eval_canonicalBallsMeasure r)
      (hasLaw_eval_canonicalBallsMeasure r) 0 t hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcond :
        ((Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
            (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k) ↔
          (∀ i : Fin 2, 0 ≤ i.1 → (Finset.univ.filter fun a : Fin t ↦ y a = i).card < k) := by
      rw [Fin.forall_fin_two]
      simp
    simp_rw [hcond]
    split_ifs
    · calc
        (∏ a : Fin t, (if y a = 0 then (q₀ : ℝ) else (q₁ : ℝ))) =
            ∏ a : Fin t, ((s : ℝ) * (r.weights (y a) : ℝ)) := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          by_cases hya : y a = 0
          · simp [hya, hr0, mul_div_cancel₀ _ hs_pos.ne']
          · have hya1 : y a = 1 := by omega
            simp [hya1, hr1, mul_div_cancel₀ _ hs_pos.ne']
        _ = (s : ℝ) ^ t * ∏ a : Fin t, (r.weights (y a) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    · simp
  have hrhs_fac :
      (∑ y : Fin t → Fin 2,
          if (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
          then ∏ a : Fin t,
            (if y a = 0 then (q₀ : ℝ) + (q₁ : ℝ) -
                ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ))
            else ((q₀ : ℝ) ^ (k : ℝ) + (q₁ : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)))
          else 0) =
        (s : ℝ) ^ t * (canonicalBallsMeasure r').real
          {ω' | maxLoadFrom (fun j (x : ℕ → Fin 2) ↦ x j) 1 t ω' < k} := by
    rw [measureReal_maxLoadFrom_lt_eq_sum r' (iIndepFun_eval_canonicalBallsMeasure r')
      (hasLaw_eval_canonicalBallsMeasure r') 1 t hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcond :
        ((Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k) ↔
          (∀ i : Fin 2, 1 ≤ i.1 → (Finset.univ.filter fun a : Fin t ↦ y a = i).card < k) := by
      rw [Fin.forall_fin_two]
      simp
    simp_rw [hcond]
    split_ifs
    · calc
        _ = ∏ a : Fin t, ((s : ℝ) * (r'.weights (y a) : ℝ)) := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          by_cases hya : y a = 0
          · simp [hya, hr'0, mul_div_cancel₀ _ hs_pos.ne']
          · have hya1 : y a = 1 := by omega
            simp [hya1, hr'1, mul_div_cancel₀ _ hs_pos.ne']
        _ = (s : ℝ) ^ t * ∏ a : Fin t, (r'.weights (y a) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    · simp
  rw [hlhs_fac, hrhs_fac]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le t)
  have h1 :
      (canonicalBallsMeasure r).real
          {ω | maxLoadFrom (fun j (x : ℕ → Fin 2) ↦ x j) 0 t ω < k} =
        1 - (canonicalBallsMeasure r).real
          {ω | k ≤ maxLoad (fun j (x : ℕ → Fin 2) ↦ x j) t ω} := by
    have hcompl :
        {ω : ℕ → Fin 2 | maxLoadFrom (fun j x ↦ x j) 0 t ω < k} =
          ({ω : ℕ → Fin 2 | k ≤ maxLoad (fun j x ↦ x j) t ω})ᶜ := by
      ext ω
      simp [maxLoadFrom_zero_left]
    have hm_set : MeasurableSet {ω : ℕ → Fin 2 | k ≤ maxLoad (fun j x ↦ x j) t ω} :=
      (measurable_maxLoad (fun j ↦ measurable_pi_apply j) t) measurableSet_Ici
    have hadd := measureReal_add_measureReal_compl hm_set (μ := canonicalBallsMeasure r)
    rw [probReal_univ] at hadd
    rw [hcompl]
    linarith
  have h2 :
      (canonicalBallsMeasure r').real
          {ω' | maxLoadFrom (fun j (x : ℕ → Fin 2) ↦ x j) 1 t ω' < k} =
        1 - (canonicalBallsMeasure r').real
          {ω' | k ≤ binLoad (fun j (x : ℕ → Fin 2) ↦ x j) t 1 ω'} := by
    have hcompl :
        {ω' : ℕ → Fin 2 | maxLoadFrom (fun j x ↦ x j) 1 t ω' < k} =
          ({ω' : ℕ → Fin 2 | k ≤ binLoad (fun j x ↦ x j) t 1 ω'})ᶜ := by
      ext ω'
      have hlast :
          maxLoadFrom (fun j (x : ℕ → Fin 2) ↦ x j) 1 t ω' =
            binLoad (fun j (x : ℕ → Fin 2) ↦ x j) t 1 ω' :=
        maxLoadFrom_last (n := 2) (fun j (x : ℕ → Fin 2) ↦ x j) t ω'
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [hlast]
    have hm_set : MeasurableSet {ω' : ℕ → Fin 2 | k ≤ binLoad (fun j x ↦ x j) t 1 ω'} :=
      (measurable_binLoad (ι := Fin 2) (fun j ↦ measurable_pi_apply j) t 1) measurableSet_Ici
    have hadd := measureReal_add_measureReal_compl hm_set (μ := canonicalBallsMeasure r')
    rw [probReal_univ] at hadd
    rw [hcompl]
    linarith
  rw [h1, h2]
  have hlem1 := binLoad_twoBinLoadNormSimplex_le_maxLoad t hk
    (iIndepFun_eval_canonicalBallsMeasure r) (hasLaw_eval_canonicalBallsMeasure r)
    (iIndepFun_eval_canonicalBallsMeasure r') (hasLaw_eval_canonicalBallsMeasure r')
  linarith

private def hitSet {n m : ℕ} (j₀ j₁ : Fin n) (x : Fin m → Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun a ↦ x a = j₀ ∨ x a = j₁

private def combineAssign {n m : ℕ} (j₀ j₁ : Fin n) (T : Finset (Fin m))
    (y : T → Fin 2) (z : {a : Fin m // a ∉ T} → {i : Fin n // i ≠ j₀ ∧ i ≠ j₁})
    (a : Fin m) : Fin n :=
  if ha : a ∈ T then (if y ⟨a, ha⟩ = 0 then j₀ else j₁) else (z ⟨a, ha⟩).1

private lemma sum_filter_hitSet_eq {n m : ℕ} {j₀ j₁ : Fin n} (hjne : j₀ ≠ j₁)
    (T : Finset (Fin m)) (f : (Fin m → Fin n) → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ hitSet j₀ j₁ x = T), f x) =
      ∑ p : (T → Fin 2) × ({a : Fin m // a ∉ T} → {i : Fin n // i ≠ j₀ ∧ i ≠ j₁}),
        f (combineAssign j₀ j₁ T p.1 p.2) := by
  classical
  symm
  refine Finset.sum_bij (fun p _ ↦ combineAssign j₀ j₁ T p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨y, z⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext a
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, combineAssign]
    by_cases ha : a ∈ T
    · simp only [ha, ↓reduceDIte]
      by_cases hya : y ⟨a, ha⟩ = 0
      · simp [hya]
      · have hya1 : y ⟨a, ha⟩ = 1 := by omega
        simp [hya1]
    · simp only [ha, ↓reduceDIte]
      rcases (z ⟨a, ha⟩).2 with ⟨h0, h1⟩
      exact ⟨fun h ↦ h.elim h0 h1, False.elim⟩
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
    refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ Subtype.ext ?_)
    · have ha := congrFun h a.1
      simp only [combineAssign, a.2, ↓reduceDIte] at ha
      by_cases h1 : y₁ a = 0 <;> by_cases h2 : y₂ a = 0
      · simp [h1, h2]
      · have h2' : y₂ a = 1 := by omega
        simp only [h1, ↓reduceIte, h2', Fin.isValue] at ha
        exact absurd ha hjne
      · have h1' : y₁ a = 1 := by omega
        simp only [h1', ↓reduceIte, h2, Fin.isValue] at ha
        exact absurd ha hjne.symm
      · have h1' : y₁ a = 1 := by omega
        have h2' : y₂ a = 1 := by omega
        simp [h1', h2']
    · have ha := congrFun h a.1
      simp only [combineAssign, a.2, ↓reduceDIte] at ha
      exact ha
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxT : ∀ a : Fin m, a ∈ T ↔ x a = j₀ ∨ x a = j₁ := fun a ↦ by
      rw [← hx.2]
      simp [hitSet]
    refine ⟨(fun a ↦ if x a.1 = j₀ then 0 else 1,
        fun a ↦ ⟨x a.1, not_or.mp ((hxT a.1).not.mp a.2)⟩), Finset.mem_univ _, ?_⟩
    ext a
    by_cases ha : a ∈ T
    · simp only [combineAssign, ha, ↓reduceDIte]
      rcases (hxT a).mp ha with h0 | h1
      · simp [h0]
      · simp [h1, hjne.symm]
    · simp [combineAssign, ha]

private lemma card_combineAssign_outside {n m : ℕ} {j : ℕ} (hj : j + 1 < n)
    (T : Finset (Fin m)) (y : T → Fin 2)
    (z : {a : Fin m // a ∉ T} →
      {i : Fin n // i ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ ∧ i ≠ ⟨j + 1, hj⟩})
    {i : Fin n} (hi : j + 2 ≤ i.1) :
    (Finset.univ.filter fun a : Fin m ↦
        combineAssign ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ T y z a = i).card =
      (Finset.univ.filter fun a : {a : Fin m // a ∉ T} ↦ (z a).1 = i).card := by
  refine Finset.card_bij (fun a ha ↦ ⟨a, fun haT ↦ by
    rw [Finset.mem_filter] at ha
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    split_ifs at hcomb <;> [have hv := congrArg Fin.val hcomb; have hv := congrArg Fin.val hcomb]
    · dsimp at hv; omega
    · dsimp at hv; omega⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have haT : a ∉ T := fun hmem ↦ by
      have hcomb := ha.2
      simp only [combineAssign, hmem, ↓reduceDIte] at hcomb
      split_ifs at hcomb <;> [have hv := congrArg Fin.val hcomb; have hv := congrArg Fin.val hcomb]
      · dsimp at hv; omega
      · dsimp at hv; omega
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    exact hcomb
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
    simp [combineAssign, a.2, ha.2]

private lemma card_combineAssign_fst {n m : ℕ} {j₀ j₁ : Fin n} (hjne : j₀ ≠ j₁)
    (T : Finset (Fin m)) (y : T → Fin 2)
    (z : {a : Fin m // a ∉ T} → {i : Fin n // i ≠ j₀ ∧ i ≠ j₁}) :
    (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = j₀).card =
      (Finset.univ.filter fun a : T ↦ y a = 0).card := by
  refine Finset.card_bij (fun a ha ↦ ⟨a, by
    rw [Finset.mem_filter] at ha
    by_contra haT
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    exact (z ⟨a, haT⟩).2.1 hcomb⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have haT : a ∈ T := by
      by_contra hnot
      have hcomb := ha.2
      simp only [combineAssign, hnot, ↓reduceDIte] at hcomb
      exact (z ⟨a, hnot⟩).2.1 hcomb
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    by_cases hya : y ⟨a, haT⟩ = 0
    · exact hya
    · have hya1 : y ⟨a, haT⟩ = 1 := by omega
      simp [hya1, hjne.symm] at hcomb
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [combineAssign, a.2, ha.2]⟩,
      Subtype.ext rfl⟩

private lemma card_combineAssign_snd {n m : ℕ} {j₀ j₁ : Fin n} (hjne : j₀ ≠ j₁)
    (T : Finset (Fin m)) (y : T → Fin 2)
    (z : {a : Fin m // a ∉ T} → {i : Fin n // i ≠ j₀ ∧ i ≠ j₁}) :
    (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = j₁).card =
      (Finset.univ.filter fun a : T ↦ y a = 1).card := by
  refine Finset.card_bij (fun a ha ↦ ⟨a, by
    rw [Finset.mem_filter] at ha
    by_contra haT
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    exact (z ⟨a, haT⟩).2.2 hcomb⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have haT : a ∈ T := by
      by_contra hnot
      have hcomb := ha.2
      simp only [combineAssign, hnot, ↓reduceDIte] at hcomb
      exact (z ⟨a, hnot⟩).2.2 hcomb
    have hcomb := ha.2
    simp only [combineAssign, haT, ↓reduceDIte] at hcomb
    by_cases hya : y ⟨a, haT⟩ = 0
    · simp [hya, hjne] at hcomb
    · omega
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
    have hne0 : y a ≠ 0 := by simp [ha.2]
    simp [combineAssign, a.2, hne0]

private lemma prod_combineAssign_weights {n m : ℕ} {j₀ j₁ : Fin n}
    (p : Convexity.StdSimplex ℝ≥0 (Fin n)) (T : Finset (Fin m)) (y : T → Fin 2)
    (z : {a : Fin m // a ∉ T} → {i : Fin n // i ≠ j₀ ∧ i ≠ j₁}) :
    (∏ a : Fin m, (p.weights (combineAssign j₀ j₁ T y z a) : ℝ)) =
      (∏ a : T, (if y a = 0 then (p.weights j₀ : ℝ) else (p.weights j₁ : ℝ))) *
        ∏ a : {a : Fin m // a ∉ T}, (p.weights (z a).1 : ℝ) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin m ↦ a ∈ T)]
  congr 1
  · refine Finset.prod_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Subtype.ext rfl⟩)
      (fun a ha ↦ ?_)
    have haT : a ∈ T := (Finset.mem_filter.mp ha).2
    simp only [combineAssign, haT, ↓reduceDIte]
    split_ifs <;> rfl
  · refine Finset.prod_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Subtype.ext rfl⟩)
      (fun a ha ↦ ?_)
    have haT : a ∉ T := (Finset.mem_filter.mp ha).2
    simp [combineAssign, haT]

private lemma card_filter_piCongrLeft {α β : Type*} [Fintype α] [DecidableEq β]
    {t : ℕ} (e : α ≃ Fin t) (y : α → β) (b : β) :
    (Finset.univ.filter fun a : α ↦ y a = b).card =
      (Finset.univ.filter fun a : Fin t ↦
        (Equiv.piCongrLeft (fun _ ↦ β) e y) a = b).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Equiv.piCongrLeft_apply_apply] using (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun a ha ↦ ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have ha' := (Finset.mem_filter.mp ha).2
      rw [← e.apply_symm_apply a, Equiv.piCongrLeft_apply_apply] at ha'
      exact ha'⟩, e.apply_symm_apply a⟩)

private lemma sum_finTwo_reindex_lhs {T : Type*} [Fintype T] [DecidableEq T] {t : ℕ}
    (eT : T ≃ Fin t) (k : ℕ) (w₀ w₁ : ℝ) :
    (∑ y : T → Fin 2,
        if (Finset.univ.filter fun a : T ↦ y a = 0).card < k ∧
            (Finset.univ.filter fun a : T ↦ y a = 1).card < k
        then ∏ a : T, (if y a = 0 then w₀ else w₁) else 0) =
      ∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 0).card < k ∧
            (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t, (if y a = 0 then w₀ else w₁) else 0 := by
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Fin 2) eT) _ _ fun y ↦ ?_
  rw [card_filter_piCongrLeft eT y 0, card_filter_piCongrLeft eT y 1]
  split_ifs
  · refine Fintype.prod_equiv eT _ _ fun a ↦ ?_
    rw [Equiv.piCongrLeft_apply_apply]
  · rfl

private lemma sum_finTwo_reindex_rhs {T : Type*} [Fintype T] [DecidableEq T] {t : ℕ}
    (eT : T ≃ Fin t) (k : ℕ) (w₀ w₁ u₀ u₁ : ℝ) (hu0 : u₀ = w₀) (hu1 : u₁ = w₁) :
    (∑ y : T → Fin 2,
        if (Finset.univ.filter fun a : T ↦ y a = 1).card < k
        then ∏ a : T, (if y a = 0 then u₀ else u₁) else 0) =
      ∑ y : Fin t → Fin 2,
        if (Finset.univ.filter fun a : Fin t ↦ y a = 1).card < k
        then ∏ a : Fin t, (if y a = 0 then w₀ else w₁) else 0 := by
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Fin 2) eT) _ _ fun y ↦ ?_
  rw [card_filter_piCongrLeft eT y 1]
  split_ifs
  · refine Fintype.prod_equiv eT _ _ fun a ↦ ?_
    rw [Equiv.piCongrLeft_apply_apply, hu0, hu1]
  · rfl

/-- One-step suffix-load domination: modifying `(q_j, q_{j+1})` to
`(q_j + q_{j+1} - ‖(q_j, q_{j+1})‖_k, ‖(q_j, q_{j+1})‖_k)` can only increase the probability
that the suffix maximum load from `j + 1` stays strictly below `k`. -/
theorem measureReal_maxLoadFrom_lt_le_modifySimplexAt {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {n : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin n)) {j : ℕ} (hj : j + 1 < n)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ r, HasLaw (X r) (categoricalMeasure q) P)
    {X' : ℕ → Ω' → Fin n} (hind' : iIndepFun X' P')
    (hX' : ∀ r, HasLaw (X' r)
      (categoricalMeasure (modifySimplexAt q hj (k : ℝ) (Nat.one_le_cast.mpr hk))) P') :
    P.real {ω | maxLoadFrom X j m ω < k} ≤ P'.real {ω' | maxLoadFrom X' (j + 1) m ω' < k} := by
  classical
  let q' := modifySimplexAt q hj (k : ℝ) (Nat.one_le_cast.mpr hk)
  let j₀ : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j₁ : Fin n := ⟨j + 1, hj⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j₀, j₁] at hv
    omega
  rw [measureReal_maxLoadFrom_lt_eq_sum q hind hX j m hk,
    measureReal_maxLoadFrom_lt_eq_sum q' hind' hX' (j + 1) m hk,
    ← Finset.sum_fiberwise Finset.univ (hitSet j₀ j₁),
    ← Finset.sum_fiberwise Finset.univ (hitSet j₀ j₁)]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  rw [sum_filter_hitSet_eq hjne T, sum_filter_hitSet_eq hjne T,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  let outsideOK : Prop := ∀ i : Fin n, j + 2 ≤ i.1 →
    (Finset.univ.filter fun a : {a : Fin m // a ∉ T} ↦ (z a).1 = i).card < k
  have hout_eq :
      (∏ a : {a : Fin m // a ∉ T}, (q'.weights (z a).1 : ℝ)) =
        ∏ a : {a : Fin m // a ∉ T}, (q.weights (z a).1 : ℝ) :=
    Finset.prod_congr rfl fun a _ ↦ by
      have hne0 : (z a).1.1 ≠ j := fun h ↦ (z a).2.1 (Fin.ext h)
      have hne1 : (z a).1.1 ≠ j + 1 := fun h ↦ (z a).2.2 (Fin.ext h)
      rw [modifySimplexAt_weights_of_ne q hj (k : ℝ) (Nat.one_le_cast.mpr hk) hne0 hne1]
  by_cases hz_ok : outsideOK
  · let w_out : ℝ := ∏ a : {a : Fin m // a ∉ T}, (q.weights (z a).1 : ℝ)
    have hw_out : 0 ≤ w_out := Finset.prod_nonneg fun a _ ↦ (q.weights _).coe_nonneg
    have hlhs_z :
        (∑ y : T → Fin 2,
            if (∀ i : Fin n, j ≤ i.1 →
                (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k)
            then ∏ a : Fin m, (q.weights (combineAssign j₀ j₁ T y z a) : ℝ) else 0) =
          w_out * ∑ y : T → Fin 2,
            if (Finset.univ.filter fun a : T ↦ y a = 0).card < k ∧
                (Finset.univ.filter fun a : T ↦ y a = 1).card < k
            then ∏ a : T, (if y a = 0 then (q.weights j₀ : ℝ) else (q.weights j₁ : ℝ))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcond :
          (∀ i : Fin n, j ≤ i.1 →
              (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k) ↔
            (Finset.univ.filter fun a : T ↦ y a = 0).card < k ∧
              (Finset.univ.filter fun a : T ↦ y a = 1).card < k := by
        refine ⟨fun h ↦ ⟨card_combineAssign_fst hjne T y z ▸ h j₀ (le_refl j),
          card_combineAssign_snd hjne T y z ▸ h j₁ (Nat.le_succ j)⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
        rcases (by omega : i.1 = j ∨ i.1 = j + 1 ∨ j + 2 ≤ i.1) with hij | hij | hij
        · have hi0 : i = j₀ := Fin.ext hij
          rw [hi0, card_combineAssign_fst hjne T y z]
          exact h0
        · have hi1 : i = j₁ := Fin.ext hij
          rw [hi1, card_combineAssign_snd hjne T y z]
          exact h1
        · exact (card_combineAssign_outside hj T y z hij).symm ▸ hz_ok i hij
      simp_rw [hcond]
      split_ifs
      · rw [prod_combineAssign_weights q T y z, mul_comm]
      · simp
    have hrhs_z :
        (∑ y : T → Fin 2,
            if (∀ i : Fin n, j + 1 ≤ i.1 →
                (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k)
            then ∏ a : Fin m, (q'.weights (combineAssign j₀ j₁ T y z a) : ℝ) else 0) =
          w_out * ∑ y : T → Fin 2,
            if (Finset.univ.filter fun a : T ↦ y a = 1).card < k
            then ∏ a : T, (if y a = 0 then (q'.weights j₀ : ℝ) else (q'.weights j₁ : ℝ))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcond :
          (∀ i : Fin n, j + 1 ≤ i.1 →
              (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k) ↔
            (Finset.univ.filter fun a : T ↦ y a = 1).card < k := by
        refine ⟨fun h ↦ card_combineAssign_snd hjne T y z ▸ h j₁ (le_refl (j + 1)),
          fun h1 i hi ↦ ?_⟩
        rcases (by omega : i.1 = j + 1 ∨ j + 2 ≤ i.1) with hij | hij
        · have hi1 : i = j₁ := Fin.ext hij
          rw [hi1, card_combineAssign_snd hjne T y z]
          exact h1
        · exact (card_combineAssign_outside hj T y z hij).symm ▸ hz_ok i hij
      simp_rw [hcond]
      split_ifs
      · rw [prod_combineAssign_weights q' T y z, hout_eq, mul_comm]
      · simp
    let eT : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    rw [hlhs_z, hrhs_z]
    refine mul_le_mul_of_nonneg_left ?_ hw_out
    rw [sum_finTwo_reindex_lhs eT k (q.weights j₀) (q.weights j₁),
      sum_finTwo_reindex_rhs eT k _ _ (q'.weights j₀) (q'.weights j₁)
        (coe_modifySimplexAt_weights_self q hj (k : ℝ) (Nat.one_le_cast.mpr hk))
        (coe_modifySimplexAt_weights_succ q hj (k : ℝ) (Nat.one_le_cast.mpr hk))]
    exact sum_finTwo_lt_le_of_le T.card hk (q.weights j₀) (q.weights j₁)
  · have hlhs0 :
        (∑ y : T → Fin 2,
            if (∀ i : Fin n, j ≤ i.1 →
                (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k)
            then ∏ a : Fin m, (q.weights (combineAssign j₀ j₁ T y z a) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hfalse : ¬ ∀ i : Fin n, j ≤ i.1 →
          (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k := fun h ↦
        hz_ok fun i hi ↦ (card_combineAssign_outside hj T y z hi) ▸ h i (by omega)
      by_cases h : ∀ i : Fin n, j ≤ i.1 →
          (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k
      · exact absurd h hfalse
      · simp only [h, ↓reduceIte]
    have hrhs0 :
        (∑ y : T → Fin 2,
            if (∀ i : Fin n, j + 1 ≤ i.1 →
                (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k)
            then ∏ a : Fin m, (q'.weights (combineAssign j₀ j₁ T y z a) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hfalse : ¬ ∀ i : Fin n, j + 1 ≤ i.1 →
          (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k := fun h ↦
        hz_ok fun i hi ↦ (card_combineAssign_outside hj T y z hi) ▸ h i (by omega)
      by_cases h : ∀ i : Fin n, j + 1 ≤ i.1 →
          (Finset.univ.filter fun a : Fin m ↦ combineAssign j₀ j₁ T y z a = i).card < k
      · exact absurd h hfalse
      · simp only [h, ↓reduceIte]
    rw [hlhs0, hrhs0]

end PairModify

/-! ### General `n`-bin lower bound -/

section LowerBound

private lemma prop_lower_bound_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 (Fin n)} {X : ℕ → Ω → Fin n}
    (hind : iIndepFun X P) (hX : ∀ r, HasLaw (X r) (categoricalMeasure p) P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoad X m ω} := by
  have _ := hind.isProbabilityMeasure
  have hinduc : ∀ j : ℕ, ∀ hj : j < n,
      ∃ q : Convexity.StdSimplex ℝ≥0 (Fin n),
        P.real {ω | maxLoad X m ω < k} ≤
          (canonicalBallsMeasure q).real
            {ω' | maxLoadFrom (fun r (x : ℕ → Fin n) ↦ x r) j m ω' < k} ∧
        (∀ i : Fin n, j < i.1 → q.weights i = p.weights i) ∧
        (q.weights ⟨j, hj⟩ : ℝ) =
          loadNormIn p (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j) (k : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro h0
      refine ⟨p, ?_, fun _ _ ↦ rfl, ?_⟩
      · have heq := measureReal_maxLoad_eq_of_hasLaw hind hX
          (iIndepFun_eval_canonicalBallsMeasure p) (hasLaw_eval_canonicalBallsMeasure p) m k
        have hmX : NullMeasurableSet {ω | k ≤ maxLoad X m ω} P :=
          (aemeasurable_maxLoad (fun r ↦ (hX r).aemeasurable) m).nullMeasurableSet_preimage
            measurableSet_Ici
        have hmC : MeasurableSet {ω' : ℕ → Fin n | k ≤ maxLoad (fun r x ↦ x r) m ω'} :=
          (measurable_maxLoad (fun r ↦ measurable_pi_apply r) m) measurableSet_Ici
        have hcompX : {ω | maxLoad X m ω < k} = ({ω | k ≤ maxLoad X m ω})ᶜ := by
          ext ω; simp
        have hcompC : {ω' : ℕ → Fin n | maxLoadFrom (fun r x ↦ x r) 0 m ω' < k} =
            ({ω' : ℕ → Fin n | k ≤ maxLoad (fun r x ↦ x r) m ω'})ᶜ := by
          ext ω'; simp [maxLoadFrom_zero_left]
        have h1 := measureReal_add_measureReal_compl₀ hmX
        have h2 := measureReal_add_measureReal_compl hmC (μ := canonicalBallsMeasure p)
        rw [probReal_univ] at h1 h2
        rw [hcompX, hcompC]
        linarith
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ 0) = {⟨0, h0⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [loadNormIn_def, hfilt, Finset.sum_singleton,
          ← Real.rpow_mul (p.weights ⟨0, h0⟩).coe_nonneg, mul_one_div_cancel hkpos.ne',
          Real.rpow_one]
    | succ j ih =>
      intro hj1
      have hj : j < n := Nat.lt_of_succ_lt hj1
      obtain ⟨q, hprob, htail, hdiag⟩ := ih hj
      let hkR : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      let q' : Convexity.StdSimplex ℝ≥0 (Fin n) := modifySimplexAt q hj1 (k : ℝ) hkR
      refine ⟨q', ?_, ?_, ?_⟩
      · exact hprob.trans (measureReal_maxLoadFrom_lt_le_modifySimplexAt q hj1 m hk
          (iIndepFun_eval_canonicalBallsMeasure q) (hasLaw_eval_canonicalBallsMeasure q)
          (iIndepFun_eval_canonicalBallsMeasure q') (hasLaw_eval_canonicalBallsMeasure q'))
      · intro i hi
        have hne0 : i.1 ≠ j := by omega
        have hne1 : i.1 ≠ j + 1 := by omega
        rw [modifySimplexAt_weights_of_ne q hj1 (k : ℝ) hkR hne0 hne1]
        exact htail i (by omega)
      · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hq_succ : (q.weights ⟨j + 1, hj1⟩ : ℝ) = (p.weights ⟨j + 1, hj1⟩ : ℝ) := by
          exact_mod_cast htail ⟨j + 1, hj1⟩ (Nat.lt_succ_self j)
        have hq_pow : (q.weights ⟨j, hj⟩ : ℝ) ^ (k : ℝ) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j), (p.weights i : ℝ) ^ (k : ℝ) := by
          rw [hdiag, loadNormIn_rpow p _ hkpos]
        have hfilt_eq :
            (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j + 1) =
              insert ⟨j + 1, hj1⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot_mem : ⟨j + 1, hj1⟩ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j) := by
          simp
        rw [coe_modifySimplexAt_weights_succ q hj1 (k : ℝ) hkR, hq_pow, hq_succ,
          loadNormIn_def, hfilt_eq, Finset.sum_insert hnot_mem, add_comm]
  have hn1 : n - 1 < n := Nat.sub_lt (NeZero.pos n) one_pos
  obtain ⟨q, hprob, _, hdiag⟩ := hinduc (n - 1) hn1
  have hfilt_univ : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ n - 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilt_univ, ← loadNorm_def] at hdiag
  have hcell : q.multinomialCellProbability ⟨n - 1, hn1⟩ =
      loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk) := by
    ext
    simp [hdiag]
  have hlaw_last :
      HasLaw (binLoad (fun r (x : ℕ → Fin n) ↦ x r) m ⟨n - 1, hn1⟩)
        Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)) (canonicalBallsMeasure q) := by
    rw [← hcell]
    exact hasLaw_binLoad_apply_binomial (iIndepFun_eval_canonicalBallsMeasure q)
      (hasLaw_eval_canonicalBallsMeasure q) m ⟨n - 1, hn1⟩
  have hlast_eq :
      (canonicalBallsMeasure q).real
          {ω' | maxLoadFrom (fun r (x : ℕ → Fin n) ↦ x r) (n - 1) m ω' < k} =
        1 - Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} := by
    have hcomp :
        {ω' : ℕ → Fin n | maxLoadFrom (fun r x ↦ x r) (n - 1) m ω' < k} =
          ({ω' : ℕ → Fin n | k ≤ binLoad (fun r x ↦ x r) m ⟨n - 1, hn1⟩ ω'})ᶜ := by
      ext ω'
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        maxLoadFrom_last (fun r (x : ℕ → Fin n) ↦ x r) m ω', not_le]
    have hm_last :
        MeasurableSet {ω' : ℕ → Fin n | k ≤ binLoad (fun r x ↦ x r) m ⟨n - 1, hn1⟩ ω'} :=
      (measurable_binLoad (ι := Fin n) (fun r ↦ measurable_pi_apply r) m ⟨n - 1, hn1⟩)
        measurableSet_Ici
    have hadd := measureReal_add_measureReal_compl hm_last (μ := canonicalBallsMeasure q)
    rw [probReal_univ] at hadd
    rw [hcomp, ← hlaw_last.measureReal_eq (p := fun j ↦ k ≤ j) measurableSet_Ici]
    linarith
  have hmX : NullMeasurableSet {ω | k ≤ maxLoad X m ω} P :=
    (aemeasurable_maxLoad (fun r ↦ (hX r).aemeasurable) m).nullMeasurableSet_preimage
      measurableSet_Ici
  have haddX := measureReal_add_measureReal_compl₀ hmX
  rw [probReal_univ] at haddX
  have hcompX : {ω | maxLoad X m ω < k} = ({ω | k ≤ maxLoad X m ω})ᶜ := by
    ext ω; simp
  rw [hcompX, hlast_eq] at hprob
  linarith

/-- Binomial lower bound for the maximum load across any finite bin space `ι`:
for `m` independent balls with distribution `p : Convexity.StdSimplex ℝ≥0 ι` and `1 ≤ k`,
`Bin(m, ‖p‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoad X m ω}`. -/
theorem prop_lower_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoad X m ω} := by
  classical
  let n : ℕ := Fintype.card ι
  have hne : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have htot := p.total_of_fintype
    simp at htot
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let p' : Convexity.StdSimplex ℝ≥0 (Fin n) := p.map e
  let Y : ℕ → Ω → Fin n := fun j ω ↦ e (X j ω)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ (e : ι → Fin n)) fun _ ↦ measurable_of_finite e
  have hY : ∀ j, HasLaw (Y j) (categoricalMeasure p') P := fun j ↦ by
    have hmap : HasLaw (e : ι → Fin n) (categoricalMeasure p') (categoricalMeasure p) :=
      ⟨(measurable_of_finite e).aemeasurable, map_categoricalMeasure e p⟩
    exact hmap.comp (hX j)
  have hnorm : loadNormToUnitInterval p' k (Nat.one_le_cast.mpr hk) =
      loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk) := by
    ext
    simp only [coe_loadNormToUnitInterval, loadNorm_def, loadNormIn_def]
    congr 1
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    simp [p', Finsupp.mapDomain_equiv_apply]
  have hmax : ∀ ω, maxLoad Y m ω = maxLoad X m ω := fun ω ↦ by
    have hbin : ∀ i : ι, binLoad Y m (e i) ω = binLoad X m i ω := fun i ↦ by
      simp only [binLoad_def, Y, e.apply_eq_iff_eq]
    refine le_antisymm ?_ ?_
    · rw [maxLoad_le_iff]
      intro j
      have h := binLoad_le_maxLoad X m (e.symm j) ω
      rw [← hbin (e.symm j), e.apply_symm_apply] at h
      exact h
    · rw [maxLoad_le_iff]
      intro i
      rw [← hbin i]
      exact binLoad_le_maxLoad Y m (e i) ω
  have hfin := prop_lower_bound_fin hindY hY m hk
  rw [hnorm] at hfin
  simpa only [hmax] using hfin

/-- Specialization of `prop_lower_bound` to the canonical infinite product space
`canonicalBallsMeasure p`. -/
theorem prop_lower_bound_canonicalBallsMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      (canonicalBallsMeasure p).real {ω | k ≤ maxLoad (fun j (x : ℕ → ι) ↦ x j) m ω} :=
  prop_lower_bound (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) m hk

end LowerBound

end Papers.arxiv_2205_14494
