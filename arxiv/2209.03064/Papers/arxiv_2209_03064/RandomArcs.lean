module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Oliver Roche-Newton,
   "Counting arcs in $\mathbb F_q^2$", arXiv:2209.03064, https://arxiv.org/abs/2209.03064.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03064.Containers
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Largest Arcs in $p$-Random Subsets of $\mathbb F_q^2$

This module formalizes the random point set model and Theorem 4.3 of
*Counting arcs in $\mathbb F_q^2$* (`arXiv:2209.03064`):

1. **Largest arc size (`largestArcSize`, `le_largestArcSize_iff`)**:
   For `P ⊆ F × F`, `largestArcSize P` ($a(P)$) is the maximum cardinality of an arc `P' ⊆ P`.
2. **$p$-random subset distribution (`pRandomPMF`, `pRandomMeasure`)**:
   For `0 ≤ p ≤ 1`, `pRandomPMF F p hp0 hp1` defines the `PMF` on `Finset (F × F)` where each
   point of `F × F` is included independently with probability `p`. We prove that every subset
   `T ⊆ F × F` is contained in the random subset `Q` with probability `p ^ #T`
   (`prob_subset_pRandomMeasure`), that each point `x` lies in `Q` with probability `p`
   (`prob_mem_pRandomMeasure`), and that the vertex inclusion events `{Q | x ∈ Q}` are mutually
   independent (`iIndepSet_mem_pRandomMeasure`).
3. **Asymptotic upper bound on $a(Q_p)$ (`tendsto_prob_largestArcSize_ge_zero`, Theorem 4.3)**:
   For `p = q ^ a` with `-1 / 3 < a < 0` and any function `f : ℝ → ℝ` with `f(q) → ∞` as
   `q → ∞`, we prove `lim_{q → ∞} ℙ[a(Q_p) ≥ q * p * f(q)] = 0`.

## Main declarations

- `Papers.arxiv_2209_03064.largestArcSize`
- `Papers.arxiv_2209_03064.pRandomPMF`
- `Papers.arxiv_2209_03064.pRandomMeasure`
- `Papers.arxiv_2209_03064.prob_subset_pRandomMeasure`
- `Papers.arxiv_2209_03064.prob_mem_pRandomMeasure`
- `Papers.arxiv_2209_03064.iIndepSet_mem_pRandomMeasure`
- `Papers.arxiv_2209_03064.tendsto_prob_largestArcSize_ge_zero`
-/

public section

namespace Papers.arxiv_2209_03064

open Finset

section LargestArc

/-- The size `a(P)` of the largest arc contained in a point set `P ⊆ F × F`. -/
@[expose] noncomputable def largestArcSize {F : Type*} [Field F]
    (P : Finset (F × F)) : ℕ :=
  (@Finset.filter _ (@IsArc F _) (Classical.decPred (@IsArc F _)) P.powerset).sup Finset.card

/-- `m ≤ largestArcSize P` if and only if `P` contains an arc of cardinality `m`. -/
theorem le_largestArcSize_iff {F : Type*} [Field F]
    {P : Finset (F × F)} {m : ℕ} :
    m ≤ largestArcSize P ↔ ∃ P' ⊆ P, IsArc P' ∧ #P' = m := by
  classical
  let S_arcs : Finset (Finset (F × F)) :=
    @Finset.filter _ (@IsArc F _) (Classical.decPred (@IsArc F _)) P.powerset
  have hsup_def : largestArcSize P = S_arcs.sup Finset.card := rfl
  constructor
  · intro hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨∅, empty_subset P, ?_, card_empty⟩
      intro S hS hS3 _
      have := card_le_card hS
      rw [card_empty, hS3] at this
      omega
    · have hne : S_arcs.Nonempty := by
        refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset P, ?_⟩⟩
        intro S hS hS3 _
        have := card_le_card hS
        rw [card_empty, hS3] at this
        omega
      obtain ⟨Q, hQ_mem, hQ_sup⟩ := exists_mem_eq_sup S_arcs hne Finset.card
      rcases mem_filter.mp hQ_mem with ⟨hQP, hQarc⟩
      have hQP' : Q ⊆ P := mem_powerset.mp hQP
      have hmQ : m ≤ #Q := by
        rw [hsup_def, hQ_sup] at hm
        exact hm
      obtain ⟨P', hP'Q, hP'm⟩ := exists_subset_card_eq hmQ
      exact ⟨P', hP'Q.trans hQP', hQarc.subset hP'Q, hP'm⟩
  · rintro ⟨P', hP'P, hP'arc, rfl⟩
    have hmem : P' ∈ S_arcs := mem_filter.mpr ⟨mem_powerset.mpr hP'P, hP'arc⟩
    rw [hsup_def]
    exact le_sup (f := Finset.card) hmem

end LargestArc

section PRandomSubset

private lemma sum_powerset_binomial {α : Type*} (S : Finset α) (p : ℝ) :
    ∑ R ∈ S.powerset, p ^ (#R) * (1 - p) ^ (#S - #R) = 1 := by
  classical
  have hmaps : ∀ R ∈ S.powerset, #R ∈ range (#S + 1) := fun R hR ↦
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hR)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∀ k ∈ range (#S + 1),
        ∑ R ∈ S.powerset.filter (fun R ↦ #R = k), p ^ (#R) * (1 - p) ^ (#S - #R) =
          p ^ k * (1 - p) ^ (#S - k) * ((#S).choose k : ℝ) := by
    intro k _
    have hset : S.powerset.filter (fun R ↦ #R = k) = S.powersetCard k := by
      ext R
      simp [mem_powersetCard]
    rw [hset]
    have hcongr :
        ∑ R ∈ S.powersetCard k, p ^ (#R) * (1 - p) ^ (#S - #R) =
          ∑ _R ∈ S.powersetCard k, p ^ k * (1 - p) ^ (#S - k) := by
      refine sum_congr rfl fun R hR ↦ ?_
      rw [(mem_powersetCard.mp hR).2]
    rw [hcongr, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hfiber, ← add_pow p (1 - p) (#S)]
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow]

/-- The probability mass `p ^ #Q * (1 - p) ^ (q ^ 2 - #Q)` of a subset `Q ⊆ F × F` under the
`p`-random subset model. -/
@[expose] noncomputable def pRandomWeight (F : Type*) [Fintype F]
    (p : ℝ) (Q : Finset (F × F)) : ENNReal :=
  ENNReal.ofReal (p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q))

theorem tsum_pRandomWeight_eq_one (F : Type*) [Fintype F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑' Q : Finset (F × F), pRandomWeight F p Q = 1 := by
  classical
  rw [tsum_fintype]
  have hsum :
      ∑ Q : Finset (F × F), p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q) = 1 := by
    have huniv :
        (Finset.univ : Finset (Finset (F × F))) = (Finset.univ : Finset (F × F)).powerset := by
      ext Q
      simp
    rw [huniv]
    simpa [card_univ] using sum_powerset_binomial (Finset.univ : Finset (F × F)) p
  have hnonneg :
      ∀ Q ∈ (Finset.univ : Finset (Finset (F × F))),
        0 ≤ p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q) :=
    fun Q _ ↦ mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  dsimp only [pRandomWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hsum, ENNReal.ofReal_one]

/-- The `PMF` of a `p`-random subset `Q_p ⊆ F × F`, in which each point of `F × F` is included
independently with probability `p`. -/
@[expose] noncomputable def pRandomPMF (F : Type*) [Fintype F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Finset (F × F)) :=
  ⟨pRandomWeight F p,
    (tsum_pRandomWeight_eq_one F hp0 hp1) ▸
      (CompleteLattice.summable (f := pRandomWeight F p)).hasSum⟩

/-- The probability measure on `Finset (F × F)` (equipped with the discrete measurable space `⊤`)
associated to `pRandomPMF`. -/
@[expose] noncomputable def pRandomMeasure (F : Type*) [Fintype F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    @MeasureTheory.Measure (Finset (F × F)) ⊤ :=
  @PMF.toMeasure (Finset (F × F)) ⊤ (pRandomPMF F p hp0 hp1)

instance isProbabilityMeasure_pRandomMeasure (F : Type*) [Fintype F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    @MeasureTheory.IsProbabilityMeasure (Finset (F × F)) ⊤ (pRandomMeasure F p hp0 hp1) :=
  @PMF.toMeasure.isProbabilityMeasure (Finset (F × F)) ⊤ (pRandomPMF F p hp0 hp1)

/-- For any fixed subset `T ⊆ F × F`, the `p`-random subset `Q_p` contains `T` with probability
`p ^ #T`. -/
theorem prob_subset_pRandomMeasure {F : Type*} [Fintype F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (F × F)) :
    (pRandomMeasure F p hp0 hp1).real {Q : Finset (F × F) | T ⊆ Q} = p ^ (#T) := by
  classical
  have hmeas : @MeasurableSet (Finset (F × F)) ⊤ {Q : Finset (F × F) | T ⊆ Q} := trivial
  have hto :
      pRandomMeasure F p hp0 hp1 {Q : Finset (F × F) | T ⊆ Q} =
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (F × F) ↦ T ⊆ Q), pRandomWeight F p Q := by
    dsimp only [pRandomMeasure]
    rw [@PMF.toMeasure_apply (Finset (F × F)) ⊤ _ _ hmeas, tsum_fintype]
    have hfun :
        (fun Q : Finset (F × F) ↦ ({Q | T ⊆ Q} : Set (Finset (F × F))).indicator
          (pRandomPMF F p hp0 hp1) Q) =
        (fun Q : Finset (F × F) ↦ if T ⊆ Q then pRandomWeight F p Q else 0) := by
      ext Q
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    rw [hfun, sum_filter]
  have hbij :
      ∑ R ∈ (Finset.univ \ T).powerset,
          p ^ (#(T ∪ R)) * (1 - p) ^ (Fintype.card (F × F) - #(T ∪ R)) =
        ∑ Q ∈ Finset.univ.filter (fun Q : Finset (F × F) ↦ T ⊆ Q),
          p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q) := by
    refine sum_nbij (fun R ↦ T ∪ R) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro R _
      simp only [mem_filter, mem_univ, true_and]
      exact subset_union_left
    · intro R₁ hR₁ R₂ hR₂ heq
      dsimp only at heq
      have hd₁ : Disjoint T R₁ := disjoint_left.mpr fun x hxT hxR ↦
        (mem_sdiff.mp (mem_powerset.mp hR₁ hxR)).2 hxT
      have hd₂ : Disjoint T R₂ := disjoint_left.mpr fun x hxT hxR ↦
        (mem_sdiff.mp (mem_powerset.mp hR₂ hxR)).2 hxT
      have h1 : (T ∪ R₁) \ T = R₁ := union_sdiff_cancel_left hd₁
      have h2 : (T ∪ R₂) \ T = R₂ := union_sdiff_cancel_left hd₂
      rw [← h1, ← h2, heq]
    · intro Q hQ
      have hTQ : T ⊆ Q := (mem_filter.mp hQ).2
      refine ⟨Q \ T, mem_powerset.mpr ?_, union_sdiff_of_subset hTQ⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
  have hreal_sum :
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset (F × F) ↦ T ⊆ Q),
          p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q) = p ^ (#T) := by
    rw [← hbij]
    have hcongr :
        ∑ R ∈ (Finset.univ \ T).powerset,
            p ^ (#(T ∪ R)) * (1 - p) ^ (Fintype.card (F × F) - #(T ∪ R)) =
          ∑ R ∈ (Finset.univ \ T).powerset,
            p ^ (#T) * (p ^ (#R) * (1 - p) ^ (#(Finset.univ \ T) - #R)) := by
      refine sum_congr rfl fun R hR ↦ ?_
      have hd : Disjoint T R := disjoint_left.mpr fun x hxT hxR ↦
        (mem_sdiff.mp (mem_powerset.mp hR hxR)).2 hxT
      have hcard_u : #(T ∪ R) = #T + #R := card_union_of_disjoint hd
      have hcard_sdiff : #(Finset.univ \ T) = Fintype.card (F × F) - #T := by
        rw [card_sdiff, inter_univ, card_univ]
      rw [hcard_u, hcard_sdiff, pow_add,
        show Fintype.card (F × F) - (#T + #R) = Fintype.card (F × F) - #T - #R by omega]
      ring
    rw [hcongr, ← mul_sum, sum_powerset_binomial _ p, mul_one]
  have hnonneg :
      ∀ Q ∈ Finset.univ.filter (fun Q : Finset (F × F) ↦ T ⊆ Q),
        0 ≤ p ^ (#Q) * (1 - p) ^ (Fintype.card (F × F) - #Q) :=
    fun Q _ ↦ mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  rw [MeasureTheory.measureReal_def, hto]
  dsimp only [pRandomWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hreal_sum,
    ENNReal.toReal_ofReal (pow_nonneg hp0 _)]

/-- Each point `x ∈ F × F` belongs to the `p`-random subset `Q_p` with probability `p`. -/
theorem prob_mem_pRandomMeasure {F : Type*} [Fintype F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : F × F) :
    (pRandomMeasure F p hp0 hp1).real {Q : Finset (F × F) | x ∈ Q} = p := by
  have hset : {Q : Finset (F × F) | x ∈ Q} = {Q : Finset (F × F) | ({x} : Finset (F × F)) ⊆ Q} := by
    ext Q
    simp
  rw [hset, prob_subset_pRandomMeasure hp0 hp1 {x}, card_singleton, pow_one]

/-- The point inclusion events `{Q | x ∈ Q}` (`x ∈ F × F`) are mutually independent under
`pRandomMeasure`. -/
theorem iIndepSet_mem_pRandomMeasure {F : Type*} [Fintype F]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    @ProbabilityTheory.iIndepSet (Finset (F × F)) (F × F) ⊤
      (fun x : F × F ↦ {Q : Finset (F × F) | x ∈ Q}) (pRandomMeasure F p hp0 hp1) := by
  classical
  rw [@ProbabilityTheory.iIndepSet_iff_meas_biInter (Finset (F × F)) (F × F) ⊤ _ _
    (fun _ ↦ trivial)]
  intro S
  have hinter : (⋂ x ∈ S, {Q : Finset (F × F) | x ∈ Q}) = {Q : Finset (F × F) | S ⊆ Q} := by
    ext Q
    simp [subset_iff]
  rw [hinter]
  have h1 :
      pRandomMeasure F p hp0 hp1 {Q : Finset (F × F) | S ⊆ Q} =
        ENNReal.ofReal ((pRandomMeasure F p hp0 hp1).real {Q : Finset (F × F) | S ⊆ Q}) :=
    (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)).symm
  rw [h1, prob_subset_pRandomMeasure hp0 hp1 S]
  have hprod :
      ∏ x ∈ S, pRandomMeasure F p hp0 hp1 {Q : Finset (F × F) | x ∈ Q} =
        ∏ _x ∈ S, ENNReal.ofReal p := by
    refine prod_congr rfl fun x _ ↦ ?_
    have hx :
        pRandomMeasure F p hp0 hp1 {Q : Finset (F × F) | x ∈ Q} =
          ENNReal.ofReal ((pRandomMeasure F p hp0 hp1).real {Q : Finset (F × F) | x ∈ Q}) :=
      (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)).symm
    rw [hx, prob_mem_pRandomMeasure hp0 hp1 x]
  rw [hprod, prod_const, ← ENNReal.ofReal_pow hp0]

end PRandomSubset

section RandomArcThreshold

private lemma exists_nat_const_le_rpow_rand {C α : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → C ≤ (q : ℝ) ^ α := by
  let M : ℝ := max 1 C
  refine ⟨⌈M ^ (1 / α)⌉₊ + 2, by omega, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hceil : M ^ (1 / α) ≤ (q : ℝ) := by
    have hc : (⌈M ^ (1 / α)⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈M ^ (1 / α)⌉₊ ≤ q)
    exact (Nat.le_ceil _).trans hc
  have hr := Real.rpow_le_rpow (by positivity) hceil hα.le
  rw [← Real.rpow_mul (by positivity),
    show 1 / α * α = 1 by field_simp [hα.ne'], Real.rpow_one] at hr
  exact (le_max_right 1 C).trans hr

private lemma choose_le_exp_mul_div_pow (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hchoose_nat : m.factorial * n.choose m ≤ n ^ m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n m
  have hchoose_real : (m.factorial : ℝ) * (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast hchoose_nat
  have hfact_bound : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have hterm :
        (m : ℝ) ^ m / (m.factorial : ℝ) ≤
          ∑ k ∈ range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
      single_le_sum (f := fun k ↦ (m : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self m))
    have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← mul_one (m : ℝ), Real.exp_nat_mul]
    exact hterm.trans (hexp.trans_eq hexp_eq)
  have hmpow_le : (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp hfact_bound
  have hmul_le :
      (n.choose m : ℝ) * (m : ℝ) ^ m ≤ (Real.exp 1 * (n : ℝ)) ^ m := by
    calc (n.choose m : ℝ) * (m : ℝ) ^ m
        ≤ (n.choose m : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmpow_le (Nat.cast_nonneg _)
      _ = (Real.exp 1) ^ m * ((m.factorial : ℝ) * (n.choose m : ℝ)) := by ring
      _ ≤ (Real.exp 1) ^ m * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hchoose_real (by positivity)
      _ = (Real.exp 1 * (n : ℝ)) ^ m := (mul_pow _ _ _).symm
  rw [div_pow, le_div_iff₀ (pow_pos hm_pos m)]
  exact hmul_le

/-- **Threshold for largest arcs in $p$-random subsets** (Theorem 4.3, ):
suppose `p = q ^ a` for some `-1 / 3 < a < 0` and `f : ℝ → ℝ` satisfies `f(q) → ∞` as `q → ∞`.
Then `lim_{q → ∞} ℙ[a(Q_p) ≥ q * p * f(q)] = 0`. -/
theorem tendsto_prob_largestArcSize_ge_zero.{u} {a : ℝ} (ha_lo : -(1 : ℝ) / 3 < a)
    (ha_hi : a < 0) {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      ∀ (hp0 : 0 ≤ (Fintype.card F : ℝ) ^ a) (hp1 : (Fintype.card F : ℝ) ^ a ≤ 1),
        (pRandomMeasure F ((Fintype.card F : ℝ) ^ a) hp0 hp1).real
          {Q : Finset (F × F) |
            (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ a) * f (Fintype.card F : ℝ) ≤
              (largestArcSize Q : ℝ)} < ε := by
  let δ : ℝ := (a + 1 / 3) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨c, hc, hcont2⟩ := exists_second_arc_containers.{u}
  obtain ⟨q₁, hq₁⟩ := hcont2 hδ
  obtain ⟨q₂, _, hq₂⟩ :=
    exists_nat_const_le_rpow_rand (C := c) (α := 3 / 8) (by positivity)
  let B : ℝ := max (4 * Real.exp 1) (4 * Real.exp 1 / ε + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hf.eventually (Filter.eventually_ge_atTop B))
  let q₃ : ℕ := max (⌈R⌉₊ + 2) 8
  refine ⟨max (max q₁ q₂) q₃, fun F _ _ _ hq hp0 hp1 ↦ ?_⟩
  have hq3 : q₃ ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq8 : 8 ≤ Fintype.card F := le_trans (le_max_right _ _) hq3
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hR_le : R ≤ (Fintype.card F : ℝ) := by
    have hceil : (⌈R⌉₊ : ℝ) ≤ (Fintype.card F : ℝ) := by
      have : ⌈R⌉₊ ≤ Fintype.card F := le_trans (by omega) (le_trans (le_max_left _ _) hq3)
      exact_mod_cast this
    exact (Nat.le_ceil R).trans hceil
  have hf_ge : B ≤ f (Fintype.card F : ℝ) := hR (Fintype.card F : ℝ) hR_le
  have hf_pos : 0 < f (Fintype.card F : ℝ) := lt_of_lt_of_le hB_pos hf_ge
  have hγ_lo : c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) ≤ (1 : ℝ) := by
    have hq38 : c ≤ (Fintype.card F : ℝ) ^ ((3 : ℝ) / 8) :=
      hq₂ (Fintype.card F) ((le_max_right _ _).trans ((le_max_left _ _).trans hq))
    have hexp_le : -(1 : ℝ) / 2 + 3 * δ / 2 ≤ -(3 : ℝ) / 8 := by
      dsimp only [δ]
      linarith
    have hr : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2) ≤
        (Fintype.card F : ℝ) ^ (-(3 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
    calc c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ / 2)
        ≤ (Fintype.card F : ℝ) ^ ((3 : ℝ) / 8) * (Fintype.card F : ℝ) ^ (-(3 : ℝ) / 8) :=
          mul_le_mul hq38 hr (by positivity) (by positivity)
      _ = 1 := by
          rw [← Real.rpow_add hq_pos, show (3 : ℝ) / 8 + -(3 : ℝ) / 8 = 0 by norm_num,
            Real.rpow_zero]
  obtain ⟨𝒞, h𝒞_card, h𝒞_size, h𝒞_cov⟩ :=
    hq₁ F ((le_max_left _ _).trans ((le_max_left _ _).trans hq)) hγ_lo le_rfl
  rw [Real.one_rpow, one_mul] at h𝒞_card
  let p : ℝ := (Fintype.card F : ℝ) ^ a
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hq_pos a
  have hqp_eq : (Fintype.card F : ℝ) * p = (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 4 * δ) := by
    dsimp only [p, δ]
    conv_lhs => enter [1]; rw [← Real.rpow_one (Fintype.card F : ℝ)]
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have hqp_ge1 : 1 ≤ (Fintype.card F : ℝ) * p := by
    rw [hqp_eq]
    exact Real.one_le_rpow hq_gt1.le (by positivity)
  have hf_ge4 : 4 * Real.exp 1 ≤ f (Fintype.card F : ℝ) := (le_max_left _ _).trans hf_ge
  have hexp1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let m : ℕ := ⌈(Fintype.card F : ℝ) * p * f (Fintype.card F : ℝ)⌉₊
  have hm_ge : (Fintype.card F : ℝ) * p * f (Fintype.card F : ℝ) ≤ (m : ℝ) :=
    Nat.le_ceil _
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by
    nlinarith
  have hm_pos_nat : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    rw [h0, Nat.cast_zero] at hm_ge4
    linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let E : Set (Finset (F × F)) :=
    {Q : Finset (F × F) |
      (Fintype.card F : ℝ) * p * f (Fintype.card F : ℝ) ≤ (largestArcSize Q : ℝ)}
  have hE_sub :
      E ⊆ ⋃ C ∈ 𝒞, ⋃ P ∈ C.powersetCard m, {Q : Finset (F × F) | P ⊆ Q} := by
    intro Q hQ
    have hmQ : m ≤ largestArcSize Q := Nat.ceil_le.mpr hQ
    obtain ⟨P, hPQ, hParc, hPm⟩ := le_largestArcSize_iff.mp hmQ
    obtain ⟨C, hC𝒞, hPC⟩ := h𝒞_cov P hParc
    rw [Set.mem_iUnion]
    refine ⟨C, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨hC𝒞, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨P, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨mem_powersetCard.mpr ⟨hPC, hPm⟩, hPQ⟩
  have hprob_le :
      (pRandomMeasure F p hp0 hp1).real E ≤
        (#𝒞 : ℝ) * ((2 * Fintype.card F).choose m : ℝ) * p ^ m := by
    let μ := pRandomMeasure F p hp0 hp1
    have henn :
        μ E ≤ ∑ C ∈ 𝒞, ∑ P ∈ C.powersetCard m, μ {Q : Finset (F × F) | P ⊆ Q} := by
      refine (MeasureTheory.measure_mono hE_sub).trans ?_
      refine (MeasureTheory.measure_biUnion_finset_le 𝒞 _).trans ?_
      refine sum_le_sum fun C _ ↦ ?_
      exact MeasureTheory.measure_biUnion_finset_le (C.powersetCard m) _
    have hreal :
        μ.real E ≤
          ∑ C ∈ 𝒞, ∑ P ∈ C.powersetCard m, μ.real {Q : Finset (F × F) | P ⊆ Q} := by
      have hfin :
          ∑ C ∈ 𝒞, ∑ P ∈ C.powersetCard m, μ {Q : Finset (F × F) | P ⊆ Q} ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
          MeasureTheory.measure_ne_top _ _
      have h1 := ENNReal.toReal_sum (s := 𝒞)
        (f := fun C ↦ ∑ P ∈ C.powersetCard m, μ {Q : Finset (F × F) | P ⊆ Q})
        (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ MeasureTheory.measure_ne_top _ _)
      have h2 (C : Finset (F × F)) := ENNReal.toReal_sum (s := C.powersetCard m)
        (f := fun P ↦ μ {Q : Finset (F × F) | P ⊆ Q})
        (fun _ _ ↦ MeasureTheory.measure_ne_top _ _)
      have htr := ENNReal.toReal_mono hfin henn
      rw [h1] at htr
      simp_rw [h2] at htr
      exact htr
    have hterm :
        ∑ C ∈ 𝒞, ∑ P ∈ C.powersetCard m, μ.real {Q : Finset (F × F) | P ⊆ Q} ≤
          ∑ _C ∈ 𝒞, ((2 * Fintype.card F).choose m : ℝ) * p ^ m := by
      refine sum_le_sum fun C hC ↦ ?_
      have hC_sz : #C ≤ 2 * Fintype.card F := by
        have h1 : (#C : ℝ) ≤ (2 * Fintype.card F : ℕ) := by
          have := h𝒞_size C hC
          push_cast
          linarith
        exact Nat.cast_le.mp h1
      have hinner :
          ∑ P ∈ C.powersetCard m, μ.real {Q : Finset (F × F) | P ⊆ Q} =
            ((#C).choose m : ℝ) * p ^ m := by
        have hcongr :
            ∑ P ∈ C.powersetCard m, μ.real {Q : Finset (F × F) | P ⊆ Q} =
              ∑ _P ∈ C.powersetCard m, p ^ m := by
          refine sum_congr rfl fun P hP ↦ ?_
          dsimp only [μ]
          rw [prob_subset_pRandomMeasure hp0 hp1 P, (mem_powersetCard.mp hP).2]
        rw [hcongr, sum_const, card_powersetCard, nsmul_eq_mul]
      rw [hinner]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose m hC_sz)) (pow_nonneg hp0 m)
    refine hreal.trans (hterm.trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  have hchoose_p :
      ((2 * Fintype.card F).choose m : ℝ) * p ^ m ≤
        (2 * Real.exp 1 / f (Fintype.card F : ℝ)) ^ m := by
    have hch := choose_le_exp_mul_div_pow (2 * Fintype.card F) m hm_pos_nat
    have hbase :
        Real.exp 1 * ((2 * Fintype.card F : ℕ) : ℝ) / (m : ℝ) * p ≤
          2 * Real.exp 1 / f (Fintype.card F : ℝ) := by
      have hcast : ((2 * Fintype.card F : ℕ) : ℝ) = 2 * (Fintype.card F : ℝ) := by push_cast; ring
      rw [hcast, div_mul_eq_mul_div, div_le_div_iff₀ hm_pos hf_pos]
      calc Real.exp 1 * (2 * (Fintype.card F : ℝ)) * p * f (Fintype.card F : ℝ)
          = (2 * Real.exp 1) * ((Fintype.card F : ℝ) * p * f (Fintype.card F : ℝ)) := by ring
        _ ≤ (2 * Real.exp 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm_ge (by positivity)
    calc ((2 * Fintype.card F).choose m : ℝ) * p ^ m
        ≤ (Real.exp 1 * ((2 * Fintype.card F : ℕ) : ℝ) / (m : ℝ)) ^ m * p ^ m :=
          mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 m)
      _ = (Real.exp 1 * ((2 * Fintype.card F : ℕ) : ℝ) / (m : ℝ) * p) ^ m :=
          (mul_pow _ _ _).symm
      _ ≤ (2 * Real.exp 1 / f (Fintype.card F : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
  have h𝒞_le_2m : (#𝒞 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hexp_le_m : (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) ≤ (m : ℝ) := by
      have hr : (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) ≤
          (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 4 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
      rw [← hqp_eq] at hr
      nlinarith
    calc (#𝒞 : ℝ)
        ≤ (2 : ℝ) ^ ((Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ)) := h𝒞_card
      _ ≤ (2 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_m
      _ = (2 : ℝ) ^ m := Real.rpow_natCast _ m
  have hratio_le1 : 4 * Real.exp 1 / f (Fintype.card F : ℝ) ≤ 1 :=
    (div_le_one hf_pos).mpr hf_ge4
  have hratio_lt_eps : 4 * Real.exp 1 / f (Fintype.card F : ℝ) < ε := by
    rw [div_lt_iff₀ hf_pos]
    have hB2 : 4 * Real.exp 1 / ε + 1 ≤ f (Fintype.card F : ℝ) := (le_max_right _ _).trans hf_ge
    have hB3 : 4 * Real.exp 1 + ε ≤ ε * f (Fintype.card F : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hB2 hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at hmul
      exact hmul
    linarith
  calc (pRandomMeasure F p hp0 hp1).real E
      ≤ (#𝒞 : ℝ) * ((2 * Fintype.card F).choose m : ℝ) * p ^ m := hprob_le
    _ = (#𝒞 : ℝ) * (((2 * Fintype.card F).choose m : ℝ) * p ^ m) := by ring
    _ ≤ (2 : ℝ) ^ m * (2 * Real.exp 1 / f (Fintype.card F : ℝ)) ^ m :=
        mul_le_mul h𝒞_le_2m hchoose_p (by positivity) (by positivity)
    _ = (2 * (2 * Real.exp 1 / f (Fintype.card F : ℝ))) ^ m := (mul_pow _ _ _).symm
    _ = (4 * Real.exp 1 / f (Fintype.card F : ℝ)) ^ m := by
        congr 1
        ring
    _ ≤ (4 * Real.exp 1 / f (Fintype.card F : ℝ)) ^ (1 : ℕ) :=
        pow_le_pow_of_le_one (by positivity) hratio_le1 hm_pos_nat
    _ = 4 * Real.exp 1 / f (Fintype.card F : ℝ) := pow_one _
    _ < ε := hratio_lt_eps

end RandomArcThreshold

end Papers.arxiv_2209_03064
