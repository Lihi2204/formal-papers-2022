module

public import Papers.arxiv_2204_04331.CalderonZygmundTemplate
public import Papers.arxiv_2204_04331.VariableSeqSpace

/-!
# Strong and Weak Variable-Exponent Bounds for `M_α`

Formalization of the strong `(p(·), q(·))` and weak `(p(·), q(·))` inequalities for the
uncentered discrete fractional Hardy–Littlewood maximal operator `M_α` on `ℓ^{p(·)}(ℤ)` from
Section 5 of `arXiv:2204.04331` (`main.tex`).

## Main declarations

* Pointwise finiteness and superlevel equivalence (`main.tex` lines 783–914):
  `Papers.arxiv_2204_04331.discreteFracMaximalENorm_lt_top_of_memVarSeqSpace`,
  `Papers.arxiv_2204_04331.setOf_ofReal_lt_discreteFracMaximalENorm_eq`.
* Theorem 5.1 (`main.tex` lines 783–886):
  `Papers.arxiv_2204_04331.fractionalMaximal_strong_varExp`, establishing strong `(p(·), q(·))`
  boundedness of `M_α` from `ℓ^{p(·)}(ℤ)` to `ℓ^{q(·)}(ℤ)` for `0 ≤ α`, `p ∈ 𝒮`, `1 < p_-`,
  `α * p_+ < 1`, and `p ∈ LH_∞(ℤ)` with `q(k) = p(k) / (1 - α * p(k))`.
* Theorem 5.2 (`main.tex` lines 889–914):
  `Papers.arxiv_2204_04331.fractionalMaximal_weak_varExp`,
  `Papers.arxiv_2204_04331.fractionalMaximal_weak_varExp_iSup`, and
  `Papers.arxiv_2204_04331.fractionalMaximal_weak_varExp_ennreal`, establishing the weak
  `(p(·), q(·))` inequality for `M_α` for all `p ∈ 𝒮` (`1 ≤ p_-`), `0 ≤ α`, `α * p_+ < 1`, and
  `p ∈ LH_∞(ℤ)`.
* Intended-domain non-vacuity witnesses:
  `Papers.arxiv_2204_04331.fractionalMaximal_strong_varExp_nonvacuity`,
  `Papers.arxiv_2204_04331.fractionalMaximal_weak_varExp_nonvacuity_inf_one`.

## Source correspondence

* S. S. S. Anupindi and A. M. Alphonse, *The boundedness of Fractional Hardy-Littlewood maximal
  operator on variable `lp(Z)` spaces using Calderon-Zygmund decomposition*, `arXiv:2204.04331`
  (`CC0 1.0`, `main.tex`, Section 5, lines 776–915):
  - Theorem 5.1 (lines 783–787): `fractionalMaximal_strong_varExp`.
  - Theorem 5.2 (lines 889–892): `fractionalMaximal_weak_varExp`,
    `fractionalMaximal_weak_varExp_iSup`, `fractionalMaximal_weak_varExp_ennreal`.

## Formalization Notes

* Section 5 of `main.tex` states Theorems 5.1–5.2 in prose for nonnegative sequences `{a(i)}`
  while defining `M_α` and `‖·‖_{ℓ^{p(·)}(ℤ)}` via `|a|`; our statements apply to all
  `a : ℤ → ℝ`.
* Theorem 5.1 (`main.tex` lines 783–787) lists `α < 1` and `q(·) ∈ LH_∞(ℤ)` as separate
  hypotheses; both follow automatically from `0 ≤ α`, `p ∈ 𝒮`, `α * p_+ < 1`, and `p ∈ LH_∞(ℤ)`.
  The proof in `main.tex` lines 802–879 invokes the small-`t` version of `CD_Template`
  (`0 < t < 1/9`) and the unscaled `(CD5)` inequality; here `fractionalMaximal_strong_varExp`
  is proved via the `t = 1` (`A = 9`) form `calderon_zygmund_template`, `sak_lem1_cd6`, and
  `rpow_varExp_le_of_isLogHolderInftyWith`.
* Theorem 5.2 (`main.tex` lines 889–892) restricts to `p_- = 1` and its proof (lines 905–909)
  invokes the `p_- > 1` reduction directly; `fractionalMaximal_weak_varExp` holds for all
  `p ∈ 𝒮` (`1 ≤ p_-`) with `α * p_+ < 1` and `p ∈ LH_∞(ℤ)`, proved by splitting on `p_∞ = 1`
  versus `1 < p_∞` (decomposing `b = b₁ + b₂` across `[-N₀, N₀]` and applying Theorem 5.1 to a
  shifted exponent `p₂` with `1 < (p₂)_-`).
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Finiteness, Level-Set Identification, and Partition Sums -/

private lemma alpha_lt_one_of_mul_varExpSup_lt_one {α : ℝ} {p : ℤ → ℝ} (hα : 0 ≤ α)
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) : α < 1 := by
  have hsup1 : 1 ≤ varExpSup p := (one_le_varExpInf hp_bdd).trans (varExpInf_le_varExpSup hp_bdd)
  exact (le_mul_of_one_le_right hα hsup1).trans_lt hαp

/-- Pointwise finiteness of `discreteFracMaximalENorm α a n` for every `a ∈ ℓ^{p(·)}(ℤ)` when
`p ∈ 𝒮` and `α * p_+ ≤ 1`. -/
theorem discreteFracMaximalENorm_lt_top_of_memVarSeqSpace {α : ℝ} {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p ≤ 1) {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a) (n : ℤ) :
    discreteFracMaximalENorm α a n < ⊤ :=
  discreteFracMaximalENorm_lt_top_of_summable_rpow
    ((one_le_varExpInf hp_bdd).trans (varExpInf_le_varExpSup hp_bdd))
    hαp (summable_rpow_sup_of_memVarSeqSpace hp_bdd ha) n

/-- Equivalence of the `ℝ≥0∞`-valued and real-valued superlevel sets `{M_α a > 9t}` for
`a ∈ ℓ^{p(·)}(ℤ)` when `p ∈ 𝒮`, `α * p_+ ≤ 1`, and `0 ≤ t`. -/
theorem setOf_ofReal_lt_discreteFracMaximalENorm_eq {α : ℝ} {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p ≤ 1) {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a) {t : ℝ} (ht : 0 ≤ t) :
    {n : ℤ | ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n} =
      {n : ℤ | 9 * t < discreteFracMaximal α a n} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  have hfin := discreteFracMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd hαp ha n
  rw [← ENNReal.ofReal_toReal hfin.ne, ← discreteFracMaximal_def]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by norm_num) ht)

private lemma tsum_partition_le_tsum {ι κ : Type*} (s : ℤ → Finset ι) (P : ℤ → ι → Finset κ)
    (hdisj : (Set.univ : Set (ℤ × ι)).PairwiseDisjoint (fun p ↦ P p.1 p.2))
    (f : κ → ℝ≥0∞) :
    (∑' k : ℤ, ∑ u ∈ s k, ∑ i ∈ P k u, f i) ≤ ∑' i : κ, f i := by
  let T : ℤ → Set κ := fun k ↦ ⋃ u ∈ (s k : Set ι), (P k u : Set κ)
  have hT_disj : Set.univ.PairwiseDisjoint T := by
    intro k₁ _ k₂ _ hk
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [T, Set.mem_iUnion, Finset.mem_coe] at hx₁ hx₂
    obtain ⟨u₁, -, hxu₁⟩ := hx₁
    obtain ⟨u₂, -, hxu₂⟩ := hx₂
    have hd := hdisj (Set.mem_univ (k₁, u₁)) (Set.mem_univ (k₂, u₂))
      (fun h ↦ hk (congrArg Prod.fst h))
    exact Finset.disjoint_left.mp hd hxu₁ hxu₂
  have hk_eq : ∀ k : ℤ, ∑ u ∈ s k, ∑ i ∈ P k u, f i = ∑' i : ↥(T k), f i := by
    intro k
    have hdisj_k : (s k : Set ι).PairwiseDisjoint (fun u ↦ (P k u : Set κ)) := by
      intro u₁ _ u₂ _ hu
      exact Finset.disjoint_coe.mpr
        (hdisj (Set.mem_univ (k, u₁)) (Set.mem_univ (k, u₂)) (fun h ↦ hu (congrArg Prod.snd h)))
    symm
    rw [tsum_biUnion hdisj_k, Finset.tsum_subtype' (s k) fun u ↦ ∑' i : ↥(P k u : Set κ), f i]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.tsum_subtype' (P k u) f
  have hS_eq :
      (∑' k : ℤ, ∑ u ∈ s k, ∑ i ∈ P k u, f i) = ∑' i : ↥(⋃ k : ℤ, T k), f i := by
    rw [tsum_congr hk_eq, ← tsum_iUnion hT_disj]
  rw [hS_eq]
  have huniv : (Set.univ : Set κ) = (⋃ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ :=
    (Set.union_compl_self _).symm
  calc
    ∑' i : ↥(⋃ k : ℤ, T k), f i
      ≤ (∑' i : ↥(⋃ k : ℤ, T k), f i) + ∑' i : ↥((⋃ k : ℤ, T k)ᶜ), f i := le_self_add
    _ = ∑' i : ↥(Set.univ : Set κ), f i := by
        rw [← tsum_union_of_disjoint disjoint_compl_right, ← huniv]
    _ = ∑' i : κ, f i := tsum_univ f

private lemma one_div_one_sub_le_varExpFracConj {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) (k : ℤ) :
    1 / (1 - α) ≤ varExpFracConj α p k := by
  have hα1 : α < 1 := alpha_lt_one_of_mul_varExpSup_lt_one hα hp_bdd hαp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpk1 : 1 ≤ p k := one_le_p_of_isBoundedExponent hp_bdd k
  have hpksup : p k ≤ varExpSup p := le_varExpSup hp_bdd k
  have hden : 0 < 1 - α * p k := by nlinarith
  rw [varExpFracConj_def, div_le_div_iff₀ h1α hden]
  nlinarith

private lemma pos_of_one_lt_nat_mul {N : ℕ} {r : ℝ} (hr : 0 < r) (hNr : 1 < (N : ℝ) * r) :
    0 < (N : ℝ) := by
  by_contra h
  rw [not_lt] at h
  have : (N : ℝ) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hr.le
  linarith

private lemma summable_and_tsum_rpow_limit_of_unit {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    {C_p pInf : ℝ} (hlh_p : IsLogHolderInftyWith p C_p pInf) {N₁ : ℕ}
    (hN₁_mul : 1 < (N₁ : ℝ) * pInf) (hN₁_sum : ∑' k : ℤ, logHolderDecay (N₁ : ℝ) k ^ pInf ≤ 1)
    {b : ℤ → ℝ} (hb_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) b)
    (hb_norm : varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) b ≤ 1) :
    Summable (fun k : ℤ ↦ |b k| ^ pInf) ∧
      ∑' k : ℤ, |b k| ^ pInf ≤ 2 * Real.exp ((N₁ : ℝ) * C_p) := by
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  have hb_abs_le : ∀ r : ℤ, |b r| ≤ 1 := abs_le_one_of_varSeqNorm_le_one hb_mem hb_norm
  have hb_mod_le : varSeqModular p hp b ≤ 1 :=
    (varSeqModular_le_varSeqNorm_of_le_one hb_mem hb_norm).trans (ENNReal.ofReal_le_one.mpr hb_norm)
  obtain ⟨hb_sum_p, hb_tsum_p⟩ := (varSeqModular_le_one_iff p hp b).1 hb_mod_le
  have hb_sum_pInf : Summable (fun k : ℤ ↦ |b k| ^ pInf) := by
    have h_univ := summable_rpow_limit_of_summable_varExp hlh_p hN₁_mul Set.univ
      (fun y _ ↦ abs_nonneg (b y)) (fun y _ ↦ hb_abs_le y)
      (hb_sum_p.comp_injective Subtype.coe_injective)
    have h_comp : Summable ((fun k : ℤ ↦ |b k| ^ pInf) ∘ Equiv.Set.univ ℤ) := h_univ
    exact (Equiv.Set.univ ℤ).summable_iff.mp h_comp
  refine ⟨hb_sum_pInf, ?_⟩
  have hcd6 := sak_lem1_cd6 hlh_p hN₁_mul Set.univ
    (fun y _ ↦ abs_nonneg (b y)) (fun y _ ↦ hb_abs_le y)
    (hb_sum_p.comp_injective Subtype.coe_injective)
  rw [tsum_univ (fun k : ℤ ↦ |b k| ^ pInf), tsum_univ (fun k : ℤ ↦ |b k| ^ p k),
    tsum_univ (fun k : ℤ ↦ logHolderDecay (N₁ : ℝ) k ^ pInf)] at hcd6
  calc
    ∑' k : ℤ, |b k| ^ pInf
      ≤ Real.exp ((N₁ : ℝ) * C_p) * ∑' k : ℤ, |b k| ^ p k +
          Real.exp ((N₁ : ℝ) * C_p) * ∑' k : ℤ, logHolderDecay (N₁ : ℝ) k ^ pInf := hcd6
    _ ≤ Real.exp ((N₁ : ℝ) * C_p) * 1 + Real.exp ((N₁ : ℝ) * C_p) * 1 := by
        gcongr
    _ = 2 * Real.exp ((N₁ : ℝ) * C_p) := by ring

private lemma setOf_lt_discreteFracMaximal_smul_eq {α t N : ℝ} (hN : 0 < N) {a b : ℤ → ℝ}
    (ha_eq : a = N • b) :
    {n : ℤ | 9 * t < discreteFracMaximal α a n} =
      {n : ℤ | 9 * (t / N) < discreteFracMaximal α b n} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  nth_rw 1 [ha_eq]
  rw [discreteFracMaximal_const_smul, abs_of_pos hN,
    show 9 * t = N * (9 * (t / N)) by field_simp]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hN.le, fun h ↦ mul_lt_mul_of_pos_left h hN⟩

private lemma weak_varExp_zero_case {α t C : ℝ} (ht : 0 < t) {q : ℤ → ℝ}
    (hq : ∀ n : ℤ, 1 ≤ q n) :
    MemVarSeqSpace q hq
        (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α 0 n} (fun _ ↦ 1)) ∧
      t * varSeqNorm q hq
        (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α 0 n} (fun _ ↦ 1)) ≤ C * 0 := by
  have hχ0 : Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α 0 n} (fun _ ↦ (1 : ℝ)) = 0 := by
    ext n
    by_cases hn : 9 * t < discreteFracMaximal α 0 n
    · rw [discreteFracMaximal_zero] at hn
      linarith
    · exact Set.indicator_of_notMem hn _
  rw [hχ0, varSeqNorm_zero, mul_zero, mul_zero]
  exact ⟨memVarSeqSpace_zero q hq, le_rfl⟩

/-! ### 2. Strong `(p(·), q(·))` Inequality for `M_α` (Theorem 5.1) -/

private lemma strong_varExp_cell_bound {α pInf qInf C_q : ℝ} (hα : 0 ≤ α)
    (hpInf_gt : 1 < pInf) (hαpInf : α * pInf < 1) (hpqInf : pInf⁻¹ - qInf⁻¹ = α)
    (hpq_div_pos : 0 < pInf / qInf) {q : ℤ → ℝ} (hq_bdd : IsBoundedExponent q)
    (hlh_q : IsLogHolderInftyWith q C_q qInf) {N₂ : ℕ} (hN₂_pos : 0 < (N₂ : ℝ))
    {b : ℤ → ℝ} (hb_abs : ∀ r : ℤ, |b r| ≤ 1) (hb_sum : Summable (fun r : ℤ ↦ |b r| ^ pInf))
    {K_p : ℝ} (hKp_ge1 : 1 ≤ K_p) (hb_tsum : ∑' r : ℤ, |b r| ^ pInf ≤ K_p)
    (hb_hl_fin : ∀ i : ℤ, discreteFracMaximalENorm 0 b i < ⊤)
    (k : ℤ) (u : ℕ × ℤ) (i : ℤ) (hi : i ∈ czPartitionSet α b 9 k u) :
    ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ r ∈ discreteDyadicDouble u.1 u.2, |b r|) ^ (q i) ≤
      ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) *
        ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf +
          Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf) := by
  have hq : ∀ n : ℤ, 1 ≤ q n := one_le_p_of_isBoundedExponent hq_bdd
  have hqInf_pos : 0 < qInf := hlh_q.pos_limit
  have hK1_ge1 : 1 ≤ K_p ^ α := Real.one_le_rpow hKp_ge1 hα
  set I : Finset ℤ := discreteDyadicDouble u.1 u.2
  have hI : IsDiscreteInterval I := isDiscreteInterval_discreteDyadicDouble u.1 u.2
  have hiI : i ∈ I := czPartitionSet_subset_discreteDyadicDouble α b 9 k u hi
  set B : ℝ := (I.card : ℝ) ^ (α - 1) * ∑ r ∈ I, |b r|
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hholder :=
    frac_holder_interval_le hα hpInf_gt hαpInf hpqInf hI (fun r _ ↦ abs_nonneg (b r))
  have h1p1q : 1 / pInf - 1 / qInf = α := by simpa only [one_div] using hpqInf
  have hsumI_le : ∑ r ∈ I, |b r| ^ pInf ≤ K_p :=
    (hb_sum.sum_le_tsum I fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hb_tsum
  have hfac1 : (∑ r ∈ I, |b r| ^ pInf) ^ (1 / pInf - 1 / qInf) ≤ K_p ^ α := by
    rw [h1p1q]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsumI_le hα
  have havg_le_M : (∑ r ∈ I, |b r|) / (I.card : ℝ) ≤ discreteHLMaximal b i := by
    have hm := mul_sum_abs_le_discreteFracMaximal (hb_hl_fin i) hI hiI
    rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div, ← discreteHLMaximal_def] at hm
    exact hm
  set M_i : ℝ := discreteHLMaximal b i
  have hM0 : 0 ≤ M_i := discreteHLMaximal_nonneg b i
  have hM1 : M_i ≤ 1 := discreteHLMaximal_le_of_bdd hb_abs i
  set y_i : ℝ := M_i ^ (pInf / qInf)
  have hy0 : 0 ≤ y_i := Real.rpow_nonneg hM0 _
  have hy1 : y_i ≤ 1 := Real.rpow_le_one hM0 hM1 hpq_div_pos.le
  have hfac2 : ((∑ r ∈ I, |b r|) / (I.card : ℝ)) ^ (pInf / qInf) ≤ y_i :=
    Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _))
      havg_le_M hpq_div_pos.le
  have hB_le : B ≤ K_p ^ α * y_i :=
    hholder.trans (mul_le_mul hfac1 hfac2
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Nat.cast_nonneg _)) _) (zero_le_one.trans hK1_ge1))
  have hqi_pos : 0 < q i := zero_lt_one.trans_le (hq i)
  have hBq_le : B ^ (q i) ≤ (K_p ^ α) ^ varExpSup q * y_i ^ (q i) := by
    calc
      B ^ (q i) ≤ (K_p ^ α * y_i) ^ (q i) := Real.rpow_le_rpow hB_nonneg hB_le hqi_pos.le
      _ = (K_p ^ α) ^ (q i) * y_i ^ (q i) := Real.mul_rpow (zero_le_one.trans hK1_ge1) hy0
      _ ≤ (K_p ^ α) ^ varExpSup q * y_i ^ (q i) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hK1_ge1 (le_varExpSup hq_bdd i))
          (Real.rpow_nonneg hy0 _)
  have hy_lh := rpow_varExp_le_of_isLogHolderInftyWith hlh_q
    (fun m ↦ zero_le_one.trans (hq m)) hN₂_pos i hy0 hy1
  have hy_qInf : y_i ^ qInf = M_i ^ pInf := by
    dsimp only [y_i]
    rw [← Real.rpow_mul hM0, div_mul_cancel₀ _ hqInf_pos.ne']
  rw [hy_qInf] at hy_lh
  have hfinal_real :
      B ^ (q i) ≤
        (K_p ^ α) ^ varExpSup q *
          (Real.exp ((N₂ : ℝ) * C_q) * M_i ^ pInf +
            Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf) :=
    hBq_le.trans
      (mul_le_mul_of_nonneg_left hy_lh (Real.rpow_nonneg (zero_le_one.trans hK1_ge1) _))
  change ENNReal.ofReal B ^ (q i) ≤ _
  rw [ENNReal.ofReal_rpow_of_nonneg hB_nonneg hqi_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hK1_ge1) _)]
  exact ENNReal.ofReal_le_ofReal hfinal_real

private lemma strong_varExp_rhs_tsum_bound {pInf qInf C_q C_M K_p : ℝ} (hqInf_pos : 0 < qInf)
    (hCM_pos : 0 < C_M) (hKp_nonneg : 0 ≤ K_p) {N₂ : ℕ} (hN₂_mul : 1 < (N₂ : ℝ) * qInf)
    (hN₂_sum : ∑' i : ℤ, logHolderDecay (N₂ : ℝ) i ^ qInf ≤ 1) {b : ℤ → ℝ}
    (hM_sum : Summable (fun i : ℤ ↦ discreteHLMaximal b i ^ pInf))
    (hM_tsum : ∑' i : ℤ, discreteHLMaximal b i ^ pInf ≤ C_M * K_p) :
    ∑' i : ℤ,
        ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf +
          Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf) ≤
      ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * (C_M * K_p + 1)) := by
  have hsplit :
      ∀ i : ℤ,
        ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf +
            Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf) =
          ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
              ENNReal.ofReal (discreteHLMaximal b i ^ pInf) +
            ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
              ENNReal.ofReal (logHolderDecay (N₂ : ℝ) i ^ qInf) := fun i ↦ by
    have h1 : 0 ≤ Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (discreteHLMaximal_nonneg b i) _)
    have h2 : 0 ≤ Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (logHolderDecay_nonneg (N₂ : ℝ) i) _)
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hR_sum : Summable (fun i : ℤ ↦ logHolderDecay (N₂ : ℝ) i ^ qInf) :=
    summable_logHolderDecay_rpow hqInf_pos hN₂_mul
  have htsum_M :
      ∑' i : ℤ, ENNReal.ofReal (discreteHLMaximal b i ^ pInf) ≤ ENNReal.ofReal (C_M * K_p) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ Real.rpow_nonneg (discreteHLMaximal_nonneg b i) _) hM_sum]
    exact ENNReal.ofReal_le_ofReal hM_tsum
  have htsum_R : ∑' i : ℤ, ENNReal.ofReal (logHolderDecay (N₂ : ℝ) i ^ qInf) ≤ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ Real.rpow_nonneg (logHolderDecay_nonneg (N₂ : ℝ) i) _) hR_sum, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hN₂_sum
  calc
    ∑' i : ℤ,
        ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf +
          Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf)
      = (∑' i : ℤ, ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
            ENNReal.ofReal (discreteHLMaximal b i ^ pInf)) +
          ∑' i : ℤ, ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
            ENNReal.ofReal (logHolderDecay (N₂ : ℝ) i ^ qInf) := by
        rw [tsum_congr hsplit, tsum_add]
    _ = ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
            ∑' i : ℤ, ENNReal.ofReal (discreteHLMaximal b i ^ pInf) +
          ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) *
            ∑' i : ℤ, ENNReal.ofReal (logHolderDecay (N₂ : ℝ) i ^ qInf) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) * ENNReal.ofReal (C_M * K_p) +
          ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q)) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * (C_M * K_p + 1)) := by
        rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (mul_nonneg hCM_pos.le hKp_nonneg))
            (Real.exp_pos _).le]
        congr 1
        ring

private lemma fractionalMaximal_strong_varExp_unit {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hp_inf : 1 < varExpInf p) (hαp : α * varExpSup p < 1)
    {C_p pInf : ℝ} (hlh_p : IsLogHolderInftyWith p C_p pInf) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ b : ℤ → ℝ, MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) b →
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) b ≤ 1 →
        MemVarSeqSpace (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (discreteFracMaximal α b) ∧
        varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (discreteFracMaximal α b) ≤ ε⁻¹ := by
  have hpInf_pos : 0 < pInf := hlh_p.pos_limit
  have hpInf_gt_one : 1 < pInf :=
    hp_inf.trans_le (varExpInf_le_limit_of_isLogHolderInftyWith hlh_p)
  have hαpInf : α * pInf < 1 :=
    (mul_le_mul_of_nonneg_left (limit_le_varExpSup_of_isLogHolderInftyWith hlh_p) hα).trans_lt hαp
  have hα1 : α < 1 := alpha_lt_one_of_mul_varExpSup_lt_one hα hp_bdd hαp
  set q : ℤ → ℝ := varExpFracConj α p
  have hq_bdd : IsBoundedExponent q := isBoundedExponent_varExpFracConj hα hp_bdd hαp
  have hq : ∀ n : ℤ, 1 ≤ q n := one_le_p_of_isBoundedExponent hq_bdd
  have hq_inf : 1 < varExpInf q :=
    one_lt_varExpInf_varExpFracConj_of_one_lt_varExpInf hα hp_bdd hp_inf hαp
  have hq_inf_pos : 0 < varExpInf q := zero_lt_one.trans hq_inf
  have hq_sup_ge1 : 1 ≤ varExpSup q :=
    (one_le_varExpInf hq_bdd).trans (varExpInf_le_varExpSup hq_bdd)
  set qInf : ℝ := varExpFracConj α (fun _ ↦ pInf) 0
  set C_q : ℝ := C_p / (1 - α * varExpSup p) ^ 2
  have hlh_q : IsLogHolderInftyWith q C_q qInf := hlh_p.varExpFracConj hα hp_bdd hαp
  have hqInf_pos : 0 < qInf := hlh_q.pos_limit
  have hpqInf : pInf⁻¹ - qInf⁻¹ = α :=
    one_div_sub_one_div_varExpFracConj (p := fun _ : ℤ ↦ pInf) (n := 0) hαpInf hpInf_pos
  have hpInf_div_qInf_pos : 0 < pInf / qInf := by
    have hqinv : qInf⁻¹ = pInf⁻¹ - α := by linarith
    rw [div_eq_mul_inv, hqinv, mul_sub, mul_inv_cancel₀ hpInf_pos.ne', mul_comm pInf α]
    linarith
  obtain ⟨N₁, hN₁_mul, hN₁_sum⟩ := exists_nat_tsum_logHolderDecay_rpow_le_one hpInf_pos
  have hN₁_pos : 0 < (N₁ : ℝ) := pos_of_one_lt_nat_mul hpInf_pos hN₁_mul
  obtain ⟨N₂, hN₂_mul, hN₂_sum⟩ := exists_nat_tsum_logHolderDecay_rpow_le_one hqInf_pos
  have hN₂_pos : 0 < (N₂ : ℝ) := pos_of_one_lt_nat_mul hqInf_pos hN₂_mul
  obtain ⟨C_M, hCM_pos, hCM_bound⟩ := discreteHLMaximal_summable_rpow hpInf_gt_one
  set K_p : ℝ := 2 * Real.exp ((N₁ : ℝ) * C_p)
  have hKp_ge1 : 1 ≤ K_p := by
    have hexp1 : 1 ≤ Real.exp ((N₁ : ℝ) * C_p) :=
      Real.one_le_exp (mul_nonneg hN₁_pos.le hlh_p.pos_const.le)
    dsimp only [K_p]
    linarith
  have hK1_ge1 : 1 ≤ K_p ^ α := Real.one_le_rpow hKp_ge1 hα
  set C_T : ℝ := (9 ^ 2 * (2 : ℝ) ^ (1 - α)) ^ varExpSup q
  have hCT_ge1 : 1 ≤ C_T := by
    have h2pow : 1 ≤ (2 : ℝ) ^ (1 - α) := Real.one_le_rpow one_le_two (by linarith)
    exact Real.one_le_rpow (by nlinarith) (zero_le_one.trans hq_sup_ge1)
  have hexp2_ge1 : 1 ≤ Real.exp ((N₂ : ℝ) * C_q) :=
    Real.one_le_exp (mul_nonneg hN₂_pos.le hlh_q.pos_const.le)
  set K_total : ℝ := C_T * (K_p ^ α) ^ varExpSup q * Real.exp ((N₂ : ℝ) * C_q) * (C_M * K_p + 1)
  have hKtot_ge1 : 1 ≤ K_total := by
    have h1 : 1 ≤ (K_p ^ α) ^ varExpSup q := Real.one_le_rpow hK1_ge1 (zero_le_one.trans hq_sup_ge1)
    have h2 : 1 ≤ C_M * K_p + 1 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCT_ge1 h1) hexp2_ge1) h2
  have hKtot_pos : 0 < K_total := zero_lt_one.trans_le hKtot_ge1
  set ε : ℝ := K_total ^ (-(varExpInf q)⁻¹)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hKtot_pos _
  have hε_le1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hKtot_ge1 (neg_nonpos.mpr (inv_nonneg.mpr hq_inf_pos.le))
  refine ⟨ε, hε_pos, hε_le1, fun b hb_mem hb_norm ↦ ?_⟩
  have hb_abs_le : ∀ r : ℤ, |b r| ≤ 1 := abs_le_one_of_varSeqNorm_le_one hb_mem hb_norm
  obtain ⟨hb_sum_pInf, hb_tsum_pInf⟩ :=
    summable_and_tsum_rpow_limit_of_unit hp_bdd hlh_p hN₁_mul hN₁_sum hb_mem hb_norm
  obtain ⟨hM_sum, hM_tsum⟩ := hCM_bound b hb_sum_pInf
  have hb_max_fin : ∀ i : ℤ, discreteFracMaximalENorm α b i < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow hpInf_gt_one.le hαpInf.le hb_sum_pInf
  have hb_hl_fin : ∀ i : ℤ, discreteFracMaximalENorm 0 b i < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow hpInf_gt_one.le (by linarith) hb_sum_pInf
  have hcz :=
    calderon_zygmund_template hα hα1 hpInf_gt_one.le hαpInf.le hb_sum_pInf hq_bdd (le_refl 1)
  dsimp only at hcz
  rw [mul_one] at hcz
  let F_rhs : ℤ → ℝ≥0∞ := fun i ↦
    ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * discreteHLMaximal b i ^ pInf +
      Real.exp ((N₂ : ℝ) * C_q) * logHolderDecay (N₂ : ℝ) i ^ qInf)
  have hsum_cells :
      (∑' k : ℤ, ∑ u ∈ czDyadicFinset α b (9 ^ (k - 1)),
        ∑ i ∈ czPartitionSet α b 9 k u,
          ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ r ∈ discreteDyadicDouble u.1 u.2, |b r|) ^ (q i)) ≤
        ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) * ∑' i : ℤ, F_rhs i := by
    calc
      ∑' k : ℤ, ∑ u ∈ czDyadicFinset α b (9 ^ (k - 1)),
          ∑ i ∈ czPartitionSet α b 9 k u,
            ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
              ∑ r ∈ discreteDyadicDouble u.1 u.2, |b r|) ^ (q i)
        ≤ ∑' k : ℤ, ∑ u ∈ czDyadicFinset α b (9 ^ (k - 1)),
            ∑ i ∈ czPartitionSet α b 9 k u, ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) * F_rhs i :=
          tsum_le_tsum fun k ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun i hi ↦
            strong_varExp_cell_bound hα hpInf_gt_one hαpInf hpqInf hpInf_div_qInf_pos hq_bdd hlh_q
              hN₂_pos hb_abs_le hb_sum_pInf hKp_ge1 hb_tsum_pInf hb_hl_fin k u i hi
      _ = ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) *
            ∑' k : ℤ, ∑ u ∈ czDyadicFinset α b (9 ^ (k - 1)),
              ∑ i ∈ czPartitionSet α b 9 k u, F_rhs i := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) * ∑' i : ℤ, F_rhs i :=
          mul_le_mul_right
            (tsum_partition_le_tsum (fun k ↦ czDyadicFinset α b (9 ^ (k - 1)))
              (czPartitionSet α b 9) (czPartitionSet_pairwiseDisjoint (by norm_num)) F_rhs) _
  have hF_rhs_tsum := strong_varExp_rhs_tsum_bound (C_q := C_q) hqInf_pos hCM_pos
    (zero_le_one.trans hKp_ge1) hN₂_mul hN₂_sum hM_sum
    (hM_tsum.trans (mul_le_mul_of_nonneg_left hb_tsum_pInf hCM_pos.le))
  have hmod_unscaled : varSeqModular q hq (discreteFracMaximal α b) ≤ ENNReal.ofReal K_total := by
    have hmod_eq :
        varSeqModular q hq (discreteFracMaximal α b) =
          ∑' i : ℤ, discreteFracMaximalENorm α b i ^ (q i) := by
      rw [varSeqModular_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      rw [abs_of_nonneg (discreteFracMaximal_nonneg α b i),
        ← ENNReal.ofReal_rpow_of_nonneg (discreteFracMaximal_nonneg α b i)
          (zero_le_one.trans (hq i)),
        discreteFracMaximal_def, ENNReal.ofReal_toReal (hb_max_fin i).ne]
    rw [hmod_eq]
    calc
      ∑' i : ℤ, discreteFracMaximalENorm α b i ^ (q i)
        ≤ ENNReal.ofReal C_T * (ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) * ∑' i : ℤ, F_rhs i) :=
          hcz.trans (mul_le_mul_right hsum_cells _)
      _ ≤ ENNReal.ofReal C_T * (ENNReal.ofReal ((K_p ^ α) ^ varExpSup q) *
            ENNReal.ofReal (Real.exp ((N₂ : ℝ) * C_q) * (C_M * K_p + 1))) :=
          mul_le_mul_right (mul_le_mul_right hF_rhs_tsum _) _
      _ = ENNReal.ofReal K_total := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hK1_ge1) _),
            ← ENNReal.ofReal_mul (zero_le_one.trans hCT_ge1)]
          congr 1
          dsimp only [K_total]
          ring
  have hmod_scaled : varSeqModular q hq (fun i ↦ discreteFracMaximal α b i / ε⁻¹) ≤ 1 := by
    have hdiv_eq : (fun i ↦ discreteFracMaximal α b i / ε⁻¹) = ε • discreteFracMaximal α b := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, div_inv_eq_mul, mul_comm]
    have hε_pow : ε ^ varExpInf q = K_total⁻¹ := by
      dsimp only [ε]
      rw [← Real.rpow_mul hKtot_pos.le, neg_mul, inv_mul_cancel₀ hq_inf_pos.ne',
        Real.rpow_neg_one]
    rw [hdiv_eq]
    calc
      varSeqModular q hq (ε • discreteFracMaximal α b)
        ≤ ENNReal.ofReal (ε ^ varExpInf q) * varSeqModular q hq (discreteFracMaximal α b) :=
          (varSeqModular_smul_of_le_one hq_bdd hε_pos hε_le1 (discreteFracMaximal α b)).2
      _ ≤ ENNReal.ofReal K_total⁻¹ * ENNReal.ofReal K_total := by
          rw [hε_pow]
          exact mul_le_mul_right hmod_unscaled _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hKtot_pos.le),
            inv_mul_cancel₀ hKtot_pos.ne', ENNReal.ofReal_one]
  exact ⟨(memVarSeqSpace_iff_exists_le_one q hq _).2 ⟨ε⁻¹, inv_pos.mpr hε_pos, hmod_scaled⟩,
    varSeqNorm_le_of_varSeqModular_le_one (inv_pos.mpr hε_pos) hmod_scaled⟩

/-- Strong `(p(·), q(·))` inequality for the uncentered discrete fractional Hardy–Littlewood
maximal operator `M_α` on `ℓ^{p(·)}(ℤ)`: for `0 ≤ α`, `p ∈ 𝒮` with `1 < p_-`, `α * p_+ < 1`,
and `p ∈ LH_∞(ℤ)`, there exists `C > 0` such that every `a ∈ ℓ^{p(·)}(ℤ)` satisfies
`M_α a(n) < ∞` everywhere, `M_α a ∈ ℓ^{q(·)}(ℤ)`, and
`‖M_α a‖_{ℓ^{q(·)}(ℤ)} ≤ C ‖a‖_{ℓ^{p(·)}(ℤ)}` where `1 / p(k) - 1 / q(k) = α`. -/
theorem fractionalMaximal_strong_varExp {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hp_inf : 1 < varExpInf p) (hαp : α * varExpSup p < 1)
    (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      (∀ n : ℤ, discreteFracMaximalENorm α a n < ⊤) ∧
      MemVarSeqSpace (varExpFracConj α p)
        (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
        (discreteFracMaximal α a) ∧
      varSeqNorm (varExpFracConj α p)
        (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
        (discreteFracMaximal α a) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C_p, pInf, hlh_p⟩ := isLogHolderInfty_iff.1 hp_lh
  obtain ⟨ε, hε_pos, -, hunit⟩ :=
    fractionalMaximal_strong_varExp_unit hα hp_bdd hp_inf hαp hlh_p
  set q : ℤ → ℝ := varExpFracConj α p
  have hq : ∀ n : ℤ, 1 ≤ q n :=
    one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp)
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  refine ⟨ε⁻¹, inv_pos.mpr hε_pos, fun a ha ↦ ?_⟩
  refine ⟨discreteFracMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd hαp.le ha, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hzero : discreteFracMaximal α 0 = 0 := funext fun n ↦ discreteFracMaximal_zero α n
    rw [hzero, varSeqNorm_zero, varSeqNorm_zero, mul_zero]
    exact ⟨memVarSeqSpace_zero q hq, le_rfl⟩
  · have hN_pos : 0 < varSeqNorm p hp a := (varSeqNorm_pos_iff ha).2 ha0
    set N : ℝ := varSeqNorm p hp a
    set b : ℤ → ℝ := N⁻¹ • a
    have hb_mem : MemVarSeqSpace p hp b := ha.smul N⁻¹
    have hb_norm : varSeqNorm p hp b ≤ 1 := by
      dsimp only [b]
      rw [varSeqNorm_smul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
    obtain ⟨hb_qmem, hb_qnorm⟩ := hunit b hb_mem hb_norm
    have ha_eq : a = N • b := by
      ext k
      simp only [b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    have hmax_eq : discreteFracMaximal α a = N • discreteFracMaximal α b := by
      ext n
      nth_rw 1 [ha_eq]
      rw [discreteFracMaximal_const_smul, abs_of_pos hN_pos, Pi.smul_apply, smul_eq_mul]
    rw [hmax_eq]
    refine ⟨hb_qmem.smul N, ?_⟩
    rw [varSeqNorm_smul, abs_of_pos hN_pos, mul_comm N _]
    exact mul_le_mul_of_nonneg_right hb_qnorm hN_pos.le

/-! ### 3. Weak `(p(·), q(·))` Inequality for `M_α` (Theorem 5.2) -/

private lemma weak_one_varFracConj_of_summable_abs {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) {u : ℤ → ℝ}
    (hu_sum : Summable (fun k : ℤ ↦ |u k|)) {K_u : ℝ} (hKu_pos : 0 < K_u)
    (hKu_le : ∑' k : ℤ, |u k| ≤ K_u) {s : ℝ} (hs : 0 < s) :
    MemVarSeqSpace (varExpFracConj α p)
      (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
      (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α u n} (fun _ ↦ 1)) ∧
    s * varSeqNorm (varExpFracConj α p)
      (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
      (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α u n} (fun _ ↦ 1)) ≤ 2 * K_u := by
  set q : ℤ → ℝ := varExpFracConj α p
  have hq : ∀ n : ℤ, 1 ≤ q n :=
    one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp)
  have hα1 : α < 1 := alpha_lt_one_of_mul_varExpSup_lt_one hα hp_bdd hαp
  set Ω : Set ℤ := {n : ℤ | 9 * s < discreteFracMaximal α u n}
  set χ : ℤ → ℝ := Set.indicator Ω (fun _ ↦ (1 : ℝ))
  by_cases hlarge : K_u ≤ 9 * s
  · have hu_sum1 : Summable (fun k : ℤ ↦ |u k| ^ (1 : ℝ)) := by
      simpa only [Real.rpow_one] using hu_sum
    have hΩ_empty : Ω = ∅ := by
      ext n
      simp only [Ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmax := discreteFracMaximal_le_rpow_tsum le_rfl (by linarith : α * 1 ≤ 1) hu_sum1 n
      simp only [Real.rpow_one, div_one] at hmax
      exact hmax.trans (hKu_le.trans hlarge)
    have hχ0 : χ = 0 := by ext n; simp [χ, hΩ_empty]
    rw [hχ0, varSeqNorm_zero, mul_zero]
    exact ⟨memVarSeqSpace_zero q hq, by positivity⟩
  · push Not at hlarge
    obtain ⟨hΩ_fin, hΩ_card⟩ := discreteFracMaximal_weak_one_cov_card hα hα1 hu_sum hs
    set Ω_fin : Finset ℤ := hΩ_fin.toFinset
    have hχ_eq : χ = Set.indicator (Ω_fin : Set ℤ) (fun _ ↦ (1 : ℝ)) := by
      have hset : (Ω_fin : Set ℤ) = Ω := hΩ_fin.coe_toFinset
      rw [hset]
    have hχ_mem : MemVarSeqSpace q hq χ := by
      rw [hχ_eq]
      exact memVarSeqSpace_indicator_finset q hq Ω_fin (fun _ ↦ 1)
    set q₀ : ℝ := 1 / (1 - α)
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hq₀_ge1 : 1 ≤ q₀ := (one_le_div h1α_pos).mpr (by linarith)
    have hq_ge : ∀ k : ℤ, q₀ ≤ q k := one_div_one_sub_le_varExpFracConj hα hp_bdd hαp
    set C : ℝ := 2 * K_u
    have hC_pos : 0 < C := by positivity
    have hsK_pos : 0 < s / K_u := div_pos hs hKu_pos
    have hsK_lt1 : s / K_u < 1 := by rw [div_lt_one hKu_pos]; linarith
    have hsC_eq : s / C = (1 / 2 : ℝ) * (s / K_u) := by dsimp only [C]; ring
    have hmod_le : varSeqModular q hq (fun k ↦ (s • χ) k / C) ≤ 1 := by
      rw [varSeqModular_eq_tsum]
      have hsupp : ∀ k ∉ Ω_fin, ENNReal.ofReal (|(s • χ) k / C| ^ q k) = 0 := by
        intro k hk
        have hk_not : k ∉ Ω := by simpa only [Ω_fin, Set.Finite.mem_toFinset] using hk
        simp only [χ, Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hk_not, mul_zero,
          zero_div, abs_zero, Real.zero_rpow (zero_lt_one.trans_le (hq k)).ne', ENNReal.ofReal_zero]
      rw [tsum_eq_sum hsupp]
      have hterm_le : ∀ k ∈ Ω_fin, |(s • χ) k / C| ^ q k ≤ (1 / 2 : ℝ) * (s / K_u) ^ q₀ := by
        intro k hk
        have hkΩ : k ∈ Ω := by simpa only [Ω_fin, Set.Finite.mem_toFinset] using hk
        have hval : (s • χ) k / C = s / C := by
          simp only [χ, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hkΩ, mul_one]
        rw [hval, abs_of_pos (div_pos hs hC_pos), hsC_eq,
          Real.mul_rpow (by norm_num) hsK_pos.le]
        have hhalf : (1 / 2 : ℝ) ^ q k ≤ 1 / 2 :=
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hq k)).trans_eq
            (Real.rpow_one _)
        have hsk : (s / K_u) ^ q k ≤ (s / K_u) ^ q₀ :=
          Real.rpow_le_rpow_of_exponent_ge hsK_pos hsK_lt1.le (hq_ge k)
        exact mul_le_mul hhalf hsk (Real.rpow_nonneg hsK_pos.le _) (by norm_num)
      have hsum_real :
          ∑ k ∈ Ω_fin, |(s • χ) k / C| ^ q k ≤
            (Ω_fin.card : ℝ) * ((1 / 2 : ℝ) * (s / K_u) ^ q₀) :=
        (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hncard_eq : (Ω_fin.card : ℝ) = (Ω.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_eq_toFinset_card Ω hΩ_fin).symm
      have hOmega_le : (Ω.ncard : ℝ) ≤ 2 * (K_u / s) ^ q₀ := by
        refine hΩ_card.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        exact Real.rpow_le_rpow (div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hs.le)
          (div_le_div_of_nonneg_right hKu_le hs.le) (zero_le_one.trans hq₀_ge1)
      have hprod : (2 * (K_u / s) ^ q₀) * ((1 / 2 : ℝ) * (s / K_u) ^ q₀) = 1 := by
        have hcancel : (K_u / s) ^ q₀ * (s / K_u) ^ q₀ = 1 := by
          rw [← Real.mul_rpow (div_nonneg hKu_pos.le hs.le) hsK_pos.le]
          have h1 : K_u / s * (s / K_u) = 1 := by field_simp
          rw [h1, Real.one_rpow]
        linarith
      calc
        ∑ k ∈ Ω_fin, ENNReal.ofReal (|(s • χ) k / C| ^ q k)
          = ENNReal.ofReal (∑ k ∈ Ω_fin, |(s • χ) k / C| ^ q k) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
        _ ≤ ENNReal.ofReal ((Ω_fin.card : ℝ) * ((1 / 2 : ℝ) * (s / K_u) ^ q₀)) :=
              ENNReal.ofReal_le_ofReal hsum_real
        _ ≤ ENNReal.ofReal 1 := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hncard_eq]
              exact (mul_le_mul_of_nonneg_right hOmega_le
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hsK_pos.le _))).trans_eq hprod
        _ = 1 := ENNReal.ofReal_one
    refine ⟨hχ_mem, ?_⟩
    have hnorm_smul : varSeqNorm q hq (s • χ) ≤ C :=
      varSeqNorm_le_of_varSeqModular_le_one hC_pos hmod_le
    rwa [varSeqNorm_smul, abs_of_pos hs] at hnorm_smul

private lemma discreteFracMaximal_le_one_of_varSeqNorm_le_one {α : ℝ} {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p ≤ 1) {b : ℤ → ℝ}
    (hb_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) b)
    (hb_norm : varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) b ≤ 1) (n : ℤ) :
    discreteFracMaximal α b n ≤ 1 := by
  have hp : ∀ k : ℤ, 1 ≤ p k := one_le_p_of_isBoundedExponent hp_bdd
  have hb_abs : ∀ k : ℤ, |b k| ≤ 1 := abs_le_one_of_varSeqNorm_le_one hb_mem hb_norm
  have hb_mod : varSeqModular p hp b ≤ 1 :=
    (varSeqModular_le_varSeqNorm_of_le_one hb_mem hb_norm).trans (ENNReal.ofReal_le_one.mpr hb_norm)
  obtain ⟨hb_sum_p, hb_tsum_p⟩ := (varSeqModular_le_one_iff p hp b).1 hb_mod
  have hsup_ge1 : 1 ≤ varExpSup p := (one_le_varExpInf hp_bdd).trans (varExpInf_le_varExpSup hp_bdd)
  have hsup_pos : 0 < varExpSup p := zero_lt_one.trans_le hsup_ge1
  have hle_pt : ∀ k : ℤ, |b k| ^ varExpSup p ≤ |b k| ^ p k := fun k ↦ by
    rcases eq_or_lt_of_le (abs_nonneg (b k)) with hk0 | hkpos
    · rw [← hk0, Real.zero_rpow hsup_pos.ne', Real.zero_rpow (zero_lt_one.trans_le (hp k)).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hkpos (hb_abs k) (le_varExpSup hp_bdd k)
  have hsum_sup : Summable (fun k : ℤ ↦ |b k| ^ varExpSup p) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg (b k)) _) hle_pt hb_sum_p
  have htsum_sup : ∑' k : ℤ, |b k| ^ varExpSup p ≤ 1 :=
    (hsum_sup.tsum_le_tsum hle_pt hb_sum_p).trans hb_tsum_p
  have hmax := discreteFracMaximal_le_rpow_tsum hsup_ge1 hαp hsum_sup n
  exact hmax.trans (Real.rpow_le_one (tsum_nonneg fun k ↦ Real.rpow_nonneg (abs_nonneg (b k)) _)
    htsum_sup (one_div_nonneg.mpr hsup_pos.le))

private lemma varSeqNorm_indicator_subset_finset_le {q : ℤ → ℝ}
    (hq : ∀ n : ℤ, 1 ≤ q n) {S I₀ : Finset ℤ} (hS : S ⊆ I₀) (hI₀ : I₀.Nonempty) :
    varSeqNorm q hq (Set.indicator (S : Set ℤ) (fun _ ↦ (1 : ℝ))) ≤ (I₀.card : ℝ) := by
  set C : ℝ := (I₀.card : ℝ)
  have hC_ge1 : 1 ≤ C := by dsimp only [C]; exact_mod_cast hI₀.card_pos
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hCinv_pos : 0 < C⁻¹ := inv_pos.mpr hC_pos
  have hCinv_le1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_ge1
  refine varSeqNorm_le_of_varSeqModular_le_one hC_pos ?_
  rw [varSeqModular_eq_tsum]
  have hsupp : ∀ k ∉ S,
      ENNReal.ofReal (|(Set.indicator (S : Set ℤ) (fun _ ↦ (1 : ℝ)) k) / C| ^ q k) = 0 := by
    intro k hk
    have hk_not : k ∉ (S : Set ℤ) := by simpa only [Finset.mem_coe] using hk
    simp [hk_not, Real.zero_rpow (zero_lt_one.trans_le (hq k)).ne']
  rw [tsum_eq_sum hsupp,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine ENNReal.ofReal_le_one.mpr ?_
  have hterm : ∀ k ∈ S,
      |(Set.indicator (S : Set ℤ) (fun _ ↦ (1 : ℝ)) k) / C| ^ q k ≤ C⁻¹ := by
    intro k hk
    have hk_mem : k ∈ (S : Set ℤ) := Finset.mem_coe.mpr hk
    simp only [Set.indicator_of_mem hk_mem, one_div, abs_of_pos hCinv_pos]
    exact (Real.rpow_le_rpow_of_exponent_ge hCinv_pos hCinv_le1 (hq k)).trans_eq (Real.rpow_one _)
  have hcard : (S.card : ℝ) ≤ C := by dsimp only [C]; exact_mod_cast Finset.card_le_card hS
  calc
    ∑ k ∈ S, |(Set.indicator (S : Set ℤ) (fun _ ↦ (1 : ℝ)) k) / C| ^ q k
      ≤ ∑ _k ∈ S, C⁻¹ := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * C⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_right hcard hCinv_pos.le
    _ = 1 := mul_inv_cancel₀ hC_pos.ne'

private lemma exists_shifted_finset_and_exponent {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) {C_p pInf : ℝ}
    (hlh_p : IsLogHolderInftyWith p C_p pInf) (hpInf_gt : 1 < pInf) :
    ∃ I₀ : Finset ℤ, I₀.Nonempty ∧
      let p₂ : ℤ → ℝ := fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k
      IsBoundedExponent p₂ ∧ 1 < varExpInf p₂ ∧ α * varExpSup p₂ < 1 ∧ IsLogHolderInfty p₂ := by
  set pMid : ℝ := (1 + pInf) / 2
  have hpMid_gt1 : 1 < pMid := by dsimp only [pMid]; linarith
  have hpMid_lt : pMid < pInf := by dsimp only [pMid]; linarith
  have hev : ∀ᶠ k : ℤ in Filter.cofinite, pMid ≤ p k :=
    hlh_p.tendsto.eventually (Ici_mem_nhds hpMid_lt)
  rw [Filter.eventually_cofinite] at hev
  set S_bad : Finset ℤ := hev.toFinset
  set N₀ : ℕ := S_bad.sup Int.natAbs
  set I₀ : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  have hI₀_ne : I₀.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hk_not_I₀ : ∀ k : ℤ, k ∉ I₀ → pMid ≤ p k := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or] at hk
    have hnat_gt : N₀ < k.natAbs := by omega
    have hk_not_bad : k ∉ S_bad := fun hmem ↦ by
      have hle : k.natAbs ≤ N₀ := Finset.le_sup (f := Int.natAbs) hmem
      omega
    have hk_not_set : k ∉ {x : ℤ | ¬ pMid ≤ p x} := by
      simpa only [S_bad, Set.Finite.mem_toFinset] using hk_not_bad
    simpa only [Set.mem_ofPred_eq, not_not] using hk_not_set
  refine ⟨I₀, hI₀_ne, ?_⟩
  intro p₂
  have hpInf_le_sup : pInf ≤ varExpSup p := limit_le_varExpSup_of_isLogHolderInftyWith hlh_p
  have hp₂_le_sup : ∀ k : ℤ, p₂ k ≤ varExpSup p := fun k ↦ by
    dsimp only [p₂]
    split_ifs
    · exact hpMid_lt.le.trans hpInf_le_sup
    · exact le_varExpSup hp_bdd k
  have hp₂_ge_mid : ∀ k : ℤ, pMid ≤ p₂ k := fun k ↦ by
    dsimp only [p₂]
    split_ifs with hk
    · exact le_rfl
    · exact hk_not_I₀ k hk
  have hp₂_bdd : IsBoundedExponent p₂ := by
    rw [isBoundedExponent_iff]
    refine ⟨fun k ↦ hpMid_gt1.le.trans (hp₂_ge_mid k), ⟨varExpSup p, fun _ ⟨k, hk⟩ ↦ ?_⟩⟩
    exact hk ▸ hp₂_le_sup k
  have hp₂_inf : 1 < varExpInf p₂ := by
    rw [varExpInf_def]
    exact hpMid_gt1.trans_le (le_csInf (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hp₂_ge_mid k)
  have hαp₂ : α * varExpSup p₂ < 1 := by
    have hsup₂ : varExpSup p₂ ≤ varExpSup p := by
      rw [varExpSup_def]
      exact csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hp₂_le_sup k
    exact (mul_le_mul_of_nonneg_left hsup₂ hα).trans_lt hαp
  have hp₂_lh : IsLogHolderInfty p₂ := by
    set C₂ : ℝ := max C_p (|pMid - pInf| * Real.log (Real.exp 1 + (N₀ : ℝ))) + 1
    have hCp_pos : 0 < C_p := hlh_p.pos_const
    have hC₂_pos : 0 < C₂ :=
      add_pos_of_nonneg_of_pos (le_trans hCp_pos.le (le_max_left _ _)) zero_lt_one
    rw [isLogHolderInfty_iff]
    refine ⟨C₂, pInf, isLogHolderInftyWith_iff.2 ⟨hC₂_pos, zero_lt_one.trans hpInf_gt, fun k ↦ ?_⟩⟩
    have hlog_pos : 0 < Real.log (Real.exp 1 + |(k : ℝ)|) := by
      have h1 : 1 ≤ Real.log (Real.exp 1 + |(k : ℝ)|) := by
        nth_rw 1 [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))
      linarith
    dsimp only [p₂]
    split_ifs with hk
    · rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ (N₀ : ℝ) := by
        exact_mod_cast (abs_le.mpr hk : |k| ≤ (N₀ : ℤ))
      have hlog_le : Real.log (Real.exp 1 + |(k : ℝ)|) ≤ Real.log (Real.exp 1 + (N₀ : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [le_div_iff₀ hlog_pos]
      calc
        |pMid - pInf| * Real.log (Real.exp 1 + |(k : ℝ)|)
          ≤ |pMid - pInf| * Real.log (Real.exp 1 + (N₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
        _ ≤ C₂ := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    · refine (hlh_p.bound k).trans (div_le_div_of_nonneg_right ?_ hlog_pos.le)
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨hp₂_bdd, hp₂_inf, hαp₂, hp₂_lh⟩

private lemma varSeqNorm_indicator_compl_finset_le {q q₂ : ℤ → ℝ}
    {hq : ∀ n : ℤ, 1 ≤ q n} {hq₂ : ∀ n : ℤ, 1 ≤ q₂ n} {I₀ : Finset ℤ}
    (hq_eq : ∀ k ∉ I₀, q k = q₂ k) {Ω₂ : Set ℤ}
    (hχ₂_mem₂ : MemVarSeqSpace q₂ hq₂ (Set.indicator Ω₂ (fun _ ↦ (1 : ℝ)))) :
    MemVarSeqSpace q hq (Set.indicator (Ω₂ \ (I₀ : Set ℤ)) (fun _ ↦ (1 : ℝ))) ∧
      varSeqNorm q hq (Set.indicator (Ω₂ \ (I₀ : Set ℤ)) (fun _ ↦ (1 : ℝ))) ≤
        varSeqNorm q₂ hq₂ (Set.indicator Ω₂ (fun _ ↦ (1 : ℝ))) := by
  set χ₂ : ℤ → ℝ := Set.indicator Ω₂ (fun _ ↦ (1 : ℝ))
  set χ₂_out : ℤ → ℝ := Set.indicator (Ω₂ \ (I₀ : Set ℤ)) (fun _ ↦ (1 : ℝ))
  have hmod_out_eq :
      ∀ ρ > (0 : ℝ),
        varSeqModular q hq (fun k ↦ χ₂_out k / ρ) =
          varSeqModular q₂ hq₂ (fun k ↦ χ₂_out k / ρ) := fun ρ _ ↦ by
    rw [varSeqModular_eq_tsum, varSeqModular_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ I₀
    · have hk_not : k ∉ Ω₂ \ (I₀ : Set ℤ) := fun h ↦ h.2 (Finset.mem_coe.mpr hk)
      simp [χ₂_out, hk_not, Real.zero_rpow (zero_lt_one.trans_le (hq k)).ne',
        Real.zero_rpow (zero_lt_one.trans_le (hq₂ k)).ne']
    · rw [hq_eq k hk]
  have hχ₂_out_dom : ∀ k : ℤ, |χ₂_out k| ≤ |χ₂ k| := fun k ↦ by
    by_cases hk : k ∈ Ω₂ \ (I₀ : Set ℤ)
    · simp [χ₂_out, χ₂, hk, hk.1]
    · simp [χ₂_out, hk]
  have hχ₂_out_mem₂ : MemVarSeqSpace q₂ hq₂ χ₂_out := hχ₂_mem₂.mono_abs hχ₂_out_dom
  have hχ₂_out_mem : MemVarSeqSpace q hq χ₂_out := by
    rw [memVarSeqSpace_iff] at hχ₂_out_mem₂ ⊢
    rcases hχ₂_out_mem₂ with ⟨ρ, hρ, hmod⟩
    exact ⟨ρ, hρ, (hmod_out_eq ρ hρ).symm ▸ hmod⟩
  refine ⟨hχ₂_out_mem, ?_⟩
  have hnorm_eq : varSeqNorm q hq χ₂_out = varSeqNorm q₂ hq₂ χ₂_out := by
    rcases eq_or_lt_of_le (varSeqNorm_nonneg q₂ hq₂ χ₂_out) with h0 | hpos
    · have hzero : χ₂_out = 0 := (varSeqNorm_eq_zero_iff hχ₂_out_mem₂).1 h0.symm
      rw [hzero, varSeqNorm_zero, varSeqNorm_zero]
    · refine le_antisymm ?_ ?_
      · refine (varSeqNorm_le_iff hχ₂_out_mem hpos).2 ?_
        rw [hmod_out_eq _ hpos]
        exact (varSeqNorm_le_iff hχ₂_out_mem₂ hpos).1 le_rfl
      · have hpos_q : 0 < varSeqNorm q hq χ₂_out := by
          rw [varSeqNorm_pos_iff hχ₂_out_mem]
          exact (varSeqNorm_pos_iff hχ₂_out_mem₂).1 hpos
        refine (varSeqNorm_le_iff hχ₂_out_mem₂ hpos_q).2 ?_
        rw [← hmod_out_eq _ hpos_q]
        exact (varSeqNorm_le_iff hχ₂_out_mem hpos_q).1 le_rfl
  exact hnorm_eq.trans_le (varSeqNorm_mono_abs hχ₂_out_dom hχ₂_mem₂)

private lemma weak_varExp_tail_indicator_bound {α s C₂_strong : ℝ} {q₂ : ℤ → ℝ}
    {hq₂ : ∀ n : ℤ, 1 ≤ q₂ n} (hs : 0 < s) {b₂ : ℤ → ℝ}
    (hM₂_mem : MemVarSeqSpace q₂ hq₂ (discreteFracMaximal α b₂))
    (hM₂_norm : varSeqNorm q₂ hq₂ (discreteFracMaximal α b₂) ≤ C₂_strong) :
    MemVarSeqSpace q₂ hq₂
        (Set.indicator {n : ℤ | 9 * (s / 2) < discreteFracMaximal α b₂ n} (fun _ ↦ 1)) ∧
      s * varSeqNorm q₂ hq₂
        (Set.indicator {n : ℤ | 9 * (s / 2) < discreteFracMaximal α b₂ n} (fun _ ↦ 1)) ≤
        (2 / 9 : ℝ) * C₂_strong := by
  set Ω₂ : Set ℤ := {n : ℤ | 9 * (s / 2) < discreteFracMaximal α b₂ n}
  set χ₂ : ℤ → ℝ := Set.indicator Ω₂ (fun _ ↦ (1 : ℝ))
  have hχ₂_dom : ∀ k : ℤ, |χ₂ k| ≤ (9 * (s / 2))⁻¹ * |discreteFracMaximal α b₂ k| := by
    intro k
    rw [abs_of_nonneg (discreteFracMaximal_nonneg α b₂ k)]
    by_cases hk : k ∈ Ω₂
    · have hk' : 9 * (s / 2) < discreteFracMaximal α b₂ k := hk
      have hpos : 0 < 9 * (s / 2) := by positivity
      dsimp only [χ₂]
      rw [Set.indicator_of_mem hk, abs_one, ← div_eq_inv_mul, one_le_div hpos]
      exact hk'.le
    · simp only [χ₂, Set.indicator_of_notMem hk, abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (discreteFracMaximal_nonneg α b₂ k)
  have hχ₂_mem₂ : MemVarSeqSpace q₂ hq₂ χ₂ := memVarSeqSpace_of_abs_le_const_mul hχ₂_dom hM₂_mem
  refine ⟨hχ₂_mem₂, ?_⟩
  have h1 : varSeqNorm q₂ hq₂ χ₂ ≤
      varSeqNorm q₂ hq₂ ((9 * (s / 2))⁻¹ • discreteFracMaximal α b₂) :=
    varSeqNorm_mono_abs (fun k ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 9 * (s / 2)))] using hχ₂_dom k)
      (hM₂_mem.smul _)
  rw [varSeqNorm_smul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 9 * (s / 2)))] at h1
  have h2 : varSeqNorm q₂ hq₂ χ₂ ≤ (9 * (s / 2))⁻¹ * C₂_strong :=
    h1.trans (mul_le_mul_of_nonneg_left hM₂_norm (inv_nonneg.mpr (by positivity)))
  calc
    s * varSeqNorm q₂ hq₂ χ₂ ≤ s * ((9 * (s / 2))⁻¹ * C₂_strong) :=
      mul_le_mul_of_nonneg_left h2 hs.le
    _ = (2 / 9 : ℝ) * C₂_strong := by field_simp

private lemma weak_varExp_small_s_of_one_lt_limit {α pInf C₂_strong : ℝ} (hα : 0 ≤ α)
    {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1)
    {I₀ : Finset ℤ} (hI₀_ne : I₀.Nonempty) (hpInf_gt : 1 < pInf)
    (hp₂_bdd : IsBoundedExponent (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k))
    (hαp₂ : α * varExpSup (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k) < 1)
    (hC₂_pos : 0 < C₂_strong)
    (hStrong₂ : ∀ u : ℤ → ℝ,
      MemVarSeqSpace (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k)
        (one_le_p_of_isBoundedExponent hp₂_bdd) u →
      MemVarSeqSpace (varExpFracConj α (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k))
        (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp₂_bdd hαp₂))
        (discreteFracMaximal α u) ∧
      varSeqNorm (varExpFracConj α (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k))
        (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp₂_bdd hαp₂))
        (discreteFracMaximal α u) ≤
        C₂_strong * varSeqNorm (fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k)
          (one_le_p_of_isBoundedExponent hp₂_bdd) u)
    {b : ℤ → ℝ} (hb_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) b)
    (hb_norm : varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) b ≤ 1)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1 / 9) :
    MemVarSeqSpace (varExpFracConj α p)
      (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
      (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α b n} (fun _ ↦ 1)) ∧
    s * varSeqNorm (varExpFracConj α p)
      (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
      (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α b n} (fun _ ↦ 1)) ≤
      4 * (I₀.card : ℝ) + (1 / 9 : ℝ) * (I₀.card : ℝ) + (2 / 9 : ℝ) * C₂_strong := by
  set p₂ : ℤ → ℝ := fun k ↦ if k ∈ I₀ then (1 + pInf) / 2 else p k
  set q : ℤ → ℝ := varExpFracConj α p
  set q₂ : ℤ → ℝ := varExpFracConj α p₂
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  have hq : ∀ n : ℤ, 1 ≤ q n :=
    one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp)
  have hp₂ : ∀ n : ℤ, 1 ≤ p₂ n := one_le_p_of_isBoundedExponent hp₂_bdd
  have hq₂ : ∀ n : ℤ, 1 ≤ q₂ n :=
    one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp₂_bdd hαp₂)
  set b₁ : ℤ → ℝ := fun k ↦ if k ∈ I₀ then b k else 0
  set b₂ : ℤ → ℝ := fun k ↦ if k ∈ I₀ then 0 else b k
  have hb_split : b = b₁ + b₂ := by
    ext k
    dsimp only [b₁, b₂, Pi.add_apply]
    split_ifs <;> ring
  have hb₁_sum : Summable (fun k : ℤ ↦ |b₁ k|) :=
    summable_of_ne_finset_zero (s := I₀) fun k hk ↦ by simp [b₁, hk]
  have hb₁_tsum : ∑' k : ℤ, |b₁ k| ≤ (I₀.card : ℝ) := by
    rw [tsum_eq_sum (s := I₀) fun k hk ↦ by simp [b₁, hk]]
    have hb_abs := abs_le_one_of_varSeqNorm_le_one hb_mem hb_norm
    calc
      ∑ k ∈ I₀, |b₁ k| = ∑ k ∈ I₀, |b k| := Finset.sum_congr rfl fun k hk ↦ by simp [b₁, hk]
      _ ≤ ∑ _k ∈ I₀, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hb_abs k
      _ = (I₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨hχ₁_mem, hχ₁_bound⟩ := weak_one_varFracConj_of_summable_abs hα hp_bdd hαp hb₁_sum
    (Nat.cast_pos.mpr hI₀_ne.card_pos) hb₁_tsum (half_pos hs_pos)
  set Ω₁ : Set ℤ := {n : ℤ | 9 * (s / 2) < discreteFracMaximal α b₁ n}
  set χ₁ : ℤ → ℝ := Set.indicator Ω₁ (fun _ ↦ (1 : ℝ))
  have hsχ₁_bound : s * varSeqNorm q hq χ₁ ≤ 4 * (I₀.card : ℝ) := by
    change (s / 2) * varSeqNorm q hq χ₁ ≤ 2 * (I₀.card : ℝ) at hχ₁_bound
    linarith
  have hb₂_mem_p : MemVarSeqSpace p hp b₂ :=
    hb_mem.mono_abs fun k ↦ by dsimp only [b₂]; split_ifs <;> simp
  have hb₂_mod_le : varSeqModular p₂ hp₂ b₂ ≤ 1 := by
    have hb_mod_le : varSeqModular p hp b ≤ 1 :=
      (varSeqModular_le_varSeqNorm_of_le_one hb_mem hb_norm).trans
        (ENNReal.ofReal_le_one.mpr hb_norm)
    refine le_trans ?_ hb_mod_le
    rw [varSeqModular_eq_tsum, varSeqModular_eq_tsum]
    refine tsum_le_tsum fun k ↦ ?_
    dsimp only [b₂, p₂]
    split_ifs
    · simp [Real.zero_rpow (by linarith : (1 + pInf) / 2 ≠ 0)]
    · exact le_rfl
  have hb₂_mem₂ : MemVarSeqSpace p₂ hp₂ b₂ :=
    (memVarSeqSpace_iff_exists_le_one p₂ hp₂ b₂).2 ⟨1, zero_lt_one, by simpa using hb₂_mod_le⟩
  have hb₂_norm₂ : varSeqNorm p₂ hp₂ b₂ ≤ 1 :=
    varSeqNorm_le_of_varSeqModular_le_one zero_lt_one (by simpa using hb₂_mod_le)
  obtain ⟨hM₂_mem, hM₂_norm⟩ := hStrong₂ b₂ hb₂_mem₂
  have hM₂_norm_le : varSeqNorm q₂ hq₂ (discreteFracMaximal α b₂) ≤ C₂_strong :=
    hM₂_norm.trans (mul_le_of_le_one_right hC₂_pos.le hb₂_norm₂)
  set Ω₂ : Set ℤ := {n : ℤ | 9 * (s / 2) < discreteFracMaximal α b₂ n}
  obtain ⟨hχ₂_mem₂, hχ₂_norm₂⟩ :=
    weak_varExp_tail_indicator_bound (hq₂ := hq₂) hs_pos hM₂_mem hM₂_norm_le
  set S_in : Finset ℤ := I₀.filter (fun k ↦ k ∈ Ω₂)
  set χ₂_in : ℤ → ℝ := Set.indicator (S_in : Set ℤ) (fun _ ↦ (1 : ℝ))
  set χ₂_out : ℤ → ℝ := Set.indicator (Ω₂ \ (I₀ : Set ℤ)) (fun _ ↦ (1 : ℝ))
  have hχ₂_in_mem : MemVarSeqSpace q hq χ₂_in :=
    memVarSeqSpace_indicator_finset q hq S_in (fun _ ↦ 1)
  have hsχ₂_in : s * varSeqNorm q hq χ₂_in ≤ (1 / 9 : ℝ) * (I₀.card : ℝ) :=
    mul_le_mul hs_lt.le (varSeqNorm_indicator_subset_finset_le hq (Finset.filter_subset _ _) hI₀_ne)
      (varSeqNorm_nonneg q hq _) (by norm_num)
  have hq_eq_out : ∀ k ∉ I₀, q k = q₂ k := fun k hk ↦ by
    simp only [q, q₂, varExpFracConj_def, p₂]
    split_ifs
    rfl
  obtain ⟨hχ₂_out_mem, hχ₂_out_norm⟩ :=
    varSeqNorm_indicator_compl_finset_le (hq := hq) (hq₂ := hq₂) hq_eq_out hχ₂_mem₂
  have hsχ₂_out : s * varSeqNorm q hq χ₂_out ≤ (2 / 9 : ℝ) * C₂_strong :=
    (mul_le_mul_of_nonneg_left hχ₂_out_norm hs_pos.le).trans hχ₂_norm₂
  have hα1 : α < 1 := alpha_lt_one_of_mul_varExpSup_lt_one hα hp_bdd hαp
  have hb₁_fin : ∀ n : ℤ, discreteFracMaximalENorm α b₁ n < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow le_rfl (by linarith)
      (by simpa only [Real.rpow_one] using hb₁_sum)
  have hb₂_fin : ∀ n : ℤ, discreteFracMaximalENorm α b₂ n < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd hαp.le hb₂_mem_p
  set Ω : Set ℤ := {n : ℤ | 9 * s < discreteFracMaximal α b n}
  set χ : ℤ → ℝ := Set.indicator Ω (fun _ ↦ (1 : ℝ))
  have hχ_dom : ∀ n : ℤ, |χ n| ≤ |(χ₁ + (χ₂_in + χ₂_out)) n| := fun n ↦ by
    by_cases hn : n ∈ Ω
    · have hsubadd : discreteFracMaximal α b n ≤
          discreteFracMaximal α b₁ n + discreteFracMaximal α b₂ n := by
        rw [hb_split]
        exact discreteFracMaximal_add_le (hb₁_fin n) (hb₂_fin n)
      have hmem_or : n ∈ Ω₁ ∨ n ∈ Ω₂ := by
        by_contra hnot
        push Not at hnot
        simp only [Ω₁, Ω₂, Set.mem_ofPred_eq, not_lt] at hnot
        simp only [Ω, Set.mem_ofPred_eq] at hn
        linarith
      have hge1 : 1 ≤ χ₁ n + (χ₂_in n + χ₂_out n) := by
        have h10 : 0 ≤ χ₁ n := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
        have h20 : 0 ≤ χ₂_in n := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
        have h30 : 0 ≤ χ₂_out n := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
        rcases hmem_or with h1 | h2
        · have hval : χ₁ n = 1 := Set.indicator_of_mem h1 _
          linarith
        · by_cases hI : n ∈ I₀
          · have hval : χ₂_in n = 1 :=
              Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hI, h2⟩)) _
            linarith
          · have hval : χ₂_out n = 1 :=
              Set.indicator_of_mem (⟨h2, by simpa using hI⟩ : n ∈ Ω₂ \ (I₀ : Set ℤ)) _
            linarith
      have hχn : χ n = 1 := Set.indicator_of_mem hn _
      simp only [Pi.add_apply, hχn, abs_one]
      exact hge1.trans (le_abs_self _)
    · simp [χ, hn]
  have hχ_sum_mem : MemVarSeqSpace q hq (χ₁ + (χ₂_in + χ₂_out)) :=
    hχ₁_mem.add (hχ₂_in_mem.add hχ₂_out_mem)
  have hχ_mem : MemVarSeqSpace q hq χ := hχ_sum_mem.mono_abs hχ_dom
  have hχ_norm : varSeqNorm q hq χ ≤
      varSeqNorm q hq χ₁ + varSeqNorm q hq χ₂_in + varSeqNorm q hq χ₂_out := by
    calc
      varSeqNorm q hq χ
        ≤ varSeqNorm q hq (χ₁ + (χ₂_in + χ₂_out)) := varSeqNorm_mono_abs hχ_dom hχ_sum_mem
      _ ≤ varSeqNorm q hq χ₁ + varSeqNorm q hq (χ₂_in + χ₂_out) :=
          varSeqNorm_add_le hχ₁_mem (hχ₂_in_mem.add hχ₂_out_mem)
      _ ≤ varSeqNorm q hq χ₁ + (varSeqNorm q hq χ₂_in + varSeqNorm q hq χ₂_out) :=
          add_le_add le_rfl (varSeqNorm_add_le hχ₂_in_mem hχ₂_out_mem)
      _ = varSeqNorm q hq χ₁ + varSeqNorm q hq χ₂_in + varSeqNorm q hq χ₂_out := by ring
  refine ⟨hχ_mem, ?_⟩
  calc
    s * varSeqNorm q hq χ
      ≤ s * (varSeqNorm q hq χ₁ + varSeqNorm q hq χ₂_in + varSeqNorm q hq χ₂_out) :=
          mul_le_mul_of_nonneg_left hχ_norm hs_pos.le
    _ = s * varSeqNorm q hq χ₁ + s * varSeqNorm q hq χ₂_in + s * varSeqNorm q hq χ₂_out := by ring
    _ ≤ 4 * (I₀.card : ℝ) + (1 / 9 : ℝ) * (I₀.card : ℝ) + (2 / 9 : ℝ) * C₂_strong :=
          add_le_add (add_le_add hsχ₁_bound hsχ₂_in) hsχ₂_out

private lemma fractionalMaximal_weak_varExp_of_one_lt_limit {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) {C_p pInf : ℝ}
    (hlh_p : IsLogHolderInftyWith p C_p pInf) (hpInf_gt : 1 < pInf) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      ∀ t : ℝ, 0 < t →
        MemVarSeqSpace (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α a n} (fun _ ↦ 1)) ∧
        t * varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α a n} (fun _ ↦ 1)) ≤
          C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨I₀, hI₀_ne, hshifted⟩ :=
    exists_shifted_finset_and_exponent hα hp_bdd hαp hlh_p hpInf_gt
  obtain ⟨hp₂_bdd, hp₂_inf, hαp₂, hp₂_lh⟩ := hshifted
  obtain ⟨C₂_strong, hC₂_pos, hStrong₂⟩ :=
    fractionalMaximal_strong_varExp hα hp₂_bdd hp₂_inf hαp₂ hp₂_lh
  set q : ℤ → ℝ := varExpFracConj α p
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  have hq : ∀ n : ℤ, 1 ≤ q n :=
    one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp)
  set C : ℝ := 4 * (I₀.card : ℝ) + (1 / 9 : ℝ) * (I₀.card : ℝ) + (2 / 9 : ℝ) * C₂_strong
  have hC_pos : 0 < C := by
    have hcard_pos : (0 : ℝ) < (I₀.card : ℝ) := Nat.cast_pos.mpr hI₀_ne.card_pos
    positivity
  refine ⟨C, hC_pos, fun a ha t ht ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    rw [varSeqNorm_zero]
    exact weak_varExp_zero_case ht hq
  · have hN_pos : 0 < varSeqNorm p hp a := (varSeqNorm_pos_iff ha).2 ha0
    set N : ℝ := varSeqNorm p hp a
    set b : ℤ → ℝ := N⁻¹ • a
    set s : ℝ := t / N
    have hs_pos : 0 < s := div_pos ht hN_pos
    have hb_mem : MemVarSeqSpace p hp b := ha.smul N⁻¹
    have hb_norm : varSeqNorm p hp b ≤ 1 := by
      dsimp only [b]
      rw [varSeqNorm_smul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
    have ha_eq : a = N • b := by
      ext k
      simp only [b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    set Ω : Set ℤ := {n : ℤ | 9 * s < discreteFracMaximal α b n}
    set χ : ℤ → ℝ := Set.indicator Ω (fun _ ↦ (1 : ℝ))
    rw [setOf_lt_discreteFracMaximal_smul_eq hN_pos ha_eq]
    by_cases hs_ge : 1 / 9 ≤ s
    · have hΩ_empty : Ω = ∅ := by
        ext n
        simp only [Ω, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hb1 := discreteFracMaximal_le_one_of_varSeqNorm_le_one hp_bdd hαp.le hb_mem hb_norm n
        linarith
      have hχ0 : χ = 0 := by ext n; simp [χ, hΩ_empty]
      change MemVarSeqSpace q hq χ ∧ t * varSeqNorm q hq χ ≤ C * N
      rw [hχ0, varSeqNorm_zero, mul_zero]
      exact ⟨memVarSeqSpace_zero q hq, mul_nonneg hC_pos.le hN_pos.le⟩
    · push Not at hs_ge
      obtain ⟨hχ_mem, hs_bound⟩ := weak_varExp_small_s_of_one_lt_limit hα hp_bdd hαp hI₀_ne hpInf_gt
        hp₂_bdd hαp₂ hC₂_pos (fun u hu ↦ (hStrong₂ u hu).2) hb_mem hb_norm hs_pos hs_ge
      refine ⟨hχ_mem, ?_⟩
      calc
        t * varSeqNorm q hq χ = N * (s * varSeqNorm q hq χ) := by dsimp only [s]; field_simp
        _ ≤ N * C := mul_le_mul_of_nonneg_left hs_bound hN_pos.le
        _ = C * N := mul_comm N C

/-- Weak `(p(·), q(·))` inequality for the uncentered discrete fractional Hardy–Littlewood
maximal operator `M_α` on `ℓ^{p(·)}(ℤ)` for all `0 ≤ α`, `p ∈ 𝒮` (`1 ≤ p_-`), `α * p_+ < 1`,
and `p ∈ LH_∞(ℤ)`. -/
theorem fractionalMaximal_weak_varExp {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      ∀ t : ℝ, 0 < t →
        MemVarSeqSpace (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α a n} (fun _ ↦ 1)) ∧
        t * varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t < discreteFracMaximal α a n} (fun _ ↦ 1)) ≤
          C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C_p, pInf, hlh_p⟩ := isLogHolderInfty_iff.1 hp_lh
  have hpInf_ge1 : 1 ≤ pInf :=
    (one_le_varExpInf hp_bdd).trans (varExpInf_le_limit_of_isLogHolderInftyWith hlh_p)
  rcases eq_or_lt_of_le hpInf_ge1 with hpInf_eq | hpInf_gt
  · obtain ⟨N₁, hN₁_mul, hN₁_sum⟩ := exists_nat_tsum_logHolderDecay_rpow_le_one zero_lt_one
    set K_b : ℝ := 2 * Real.exp ((N₁ : ℝ) * C_p)
    have hKb_pos : 0 < K_b := by positivity
    set q : ℤ → ℝ := varExpFracConj α p
    have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
    have hq : ∀ n : ℤ, 1 ≤ q n :=
      one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp)
    refine ⟨2 * K_b, mul_pos zero_lt_two hKb_pos, fun a ha t ht ↦ ?_⟩
    by_cases ha0 : a = 0
    · subst ha0
      rw [varSeqNorm_zero]
      exact weak_varExp_zero_case ht hq
    · have hN_pos : 0 < varSeqNorm p hp a := (varSeqNorm_pos_iff ha).2 ha0
      set N : ℝ := varSeqNorm p hp a
      set b : ℤ → ℝ := N⁻¹ • a
      set s : ℝ := t / N
      have hs_pos : 0 < s := div_pos ht hN_pos
      have hb_mem : MemVarSeqSpace p hp b := ha.smul N⁻¹
      have hb_norm : varSeqNorm p hp b ≤ 1 := by
        dsimp only [b]
        rw [varSeqNorm_smul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
      have hlh_p1 : IsLogHolderInftyWith p C_p 1 := hpInf_eq ▸ hlh_p
      obtain ⟨hb_sum_p1, hb_tsum_p1⟩ :=
        summable_and_tsum_rpow_limit_of_unit hp_bdd hlh_p1 hN₁_mul hN₁_sum hb_mem hb_norm
      have hb_sum_l1 : Summable (fun k : ℤ ↦ |b k|) := by
        simpa only [Real.rpow_one] using hb_sum_p1
      have hb_tsum_l1 : ∑' k : ℤ, |b k| ≤ K_b := by
        simpa only [Real.rpow_one] using hb_tsum_p1
      obtain ⟨hχ_mem, hχ_bound⟩ := weak_one_varFracConj_of_summable_abs hα hp_bdd hαp hb_sum_l1
        hKb_pos hb_tsum_l1 hs_pos
      have ha_eq : a = N • b := by
        ext k
        simp only [b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      rw [setOf_lt_discreteFracMaximal_smul_eq hN_pos ha_eq]
      refine ⟨hχ_mem, ?_⟩
      calc
        t * varSeqNorm q hq (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α b n} (fun _ ↦ 1))
          = N * (s * varSeqNorm q hq
              (Set.indicator {n : ℤ | 9 * s < discreteFracMaximal α b n} (fun _ ↦ 1))) := by
              dsimp only [s]; field_simp
        _ ≤ N * (2 * K_b) := mul_le_mul_of_nonneg_left hχ_bound hN_pos.le
        _ = 2 * K_b * N := mul_comm N (2 * K_b)
  · exact fractionalMaximal_weak_varExp_of_one_lt_limit hα hp_bdd hαp hlh_p hpInf_gt

/-- Supremum formulation of the weak `(p(·), q(·))` inequality for `M_α`: under `0 ≤ α`,
`p ∈ 𝒮`, `α * p_+ < 1`, and `p ∈ LH_∞(ℤ)`, there exists `C > 0` such that
`⨆ t > 0, t ‖χ_{M_α a > 9t}‖_{ℓ^{q(·)}(ℤ)} ≤ C ‖a‖_{ℓ^{p(·)}(ℤ)}`. -/
theorem fractionalMaximal_weak_varExp_iSup {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      BddAbove (Set.range fun t : {t : ℝ // 0 < t} ↦
        t.1 * varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t.1 < discreteFracMaximal α a n} (fun _ ↦ 1))) ∧
      (⨆ t : {t : ℝ // 0 < t},
        t.1 * varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | 9 * t.1 < discreteFracMaximal α a n} (fun _ ↦ 1))) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C, hC, hweak⟩ := fractionalMaximal_weak_varExp hα hp_bdd hαp hp_lh
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have hbound : ∀ t : {t : ℝ // 0 < t},
      t.1 * varSeqNorm (varExpFracConj α p)
        (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
        (Set.indicator {n : ℤ | 9 * t.1 < discreteFracMaximal α a n} (fun _ ↦ 1)) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a :=
    fun t ↦ (hweak a ha t.1 t.2).2
  exact ⟨⟨C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a,
    fun _ ⟨t, ht⟩ ↦ ht ▸ hbound t⟩, ciSup_le hbound⟩

/-- `ℝ≥0∞`-superlevel form of the weak `(p(·), q(·))` maximal inequality with level sets
`{n : ℤ | ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n}`. -/
theorem fractionalMaximal_weak_varExp_ennreal {α : ℝ} (hα : 0 ≤ α) {p : ℤ → ℝ}
    (hp_bdd : IsBoundedExponent p) (hαp : α * varExpSup p < 1) (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      ∀ t : ℝ, 0 < t →
        MemVarSeqSpace (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n}
            (fun _ ↦ 1)) ∧
        t * varSeqNorm (varExpFracConj α p)
          (one_le_p_of_isBoundedExponent (isBoundedExponent_varExpFracConj hα hp_bdd hαp))
          (Set.indicator {n : ℤ | ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n}
            (fun _ ↦ 1)) ≤
          C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C, hC, hweak⟩ := fractionalMaximal_weak_varExp hα hp_bdd hαp hp_lh
  refine ⟨C, hC, fun a ha t ht ↦ ?_⟩
  rw [setOf_ofReal_lt_discreteFracMaximalENorm_eq hp_bdd hαp.le ha ht.le]
  exact hweak a ha t ht

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness for `fractionalMaximal_strong_varExp`: the non-constant `LH_∞(ℤ)`
exponent `p n = 2 + (log (e + |n|))⁻¹` with `α = 1 / 4` and `a n = (1 + |n|)⁻¹ ≠ 0` satisfies all
hypotheses of the strong fractional maximal inequality. -/
theorem fractionalMaximal_strong_varExp_nonvacuity :
    let p : ℤ → ℝ := fun n ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹
    let α : ℝ := 1 / 4
    let a : ℤ → ℝ := fun n ↦ (1 + |(n : ℝ)|)⁻¹
    (0 ≤ α) ∧ IsBoundedExponent p ∧ 1 < varExpInf p ∧ α * varExpSup p < 1 ∧
      IsLogHolderInfty p ∧
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent isBoundedExponent_two_add_inv_log) a ∧
      a ≠ 0 := by
  intro p α a
  have hp_bdd : IsBoundedExponent p := isBoundedExponent_two_add_inv_log
  have hinf : 1 < varExpInf p := by
    rw [varExpInf_def]
    refine lt_of_lt_of_le one_lt_two (le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_)
    rw [← hn]
    have hlog : 1 ≤ Real.log (Real.exp 1 + |(n : ℝ)|) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))
    have hinv : 0 ≤ (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans hlog)
    dsimp only [p]
    linarith
  have hsup : varExpSup p ≤ 3 := by
    rw [varExpSup_def]
    refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
    rw [← hn]
    have hlog : 1 ≤ Real.log (Real.exp 1 + |(n : ℝ)|) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))
    have hinv : (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
    dsimp only [p]
    linarith
  have hne : a ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [a, Int.cast_zero, abs_zero, add_zero, inv_one, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨by norm_num, hp_bdd, hinf, by dsimp only [α]; linarith, isLogHolderInfty_two_add_inv_log,
    memVarSeqSpace_inv_one_add_abs, hne⟩

/-- Endpoint `p_- = 1` intended-domain witness for `fractionalMaximal_weak_varExp`: the
non-constant `LH_∞(ℤ)` exponent `p n = 1 + (1 + |n|)⁻¹` with `varExpInf p = 1`, `α = 1 / 4`,
and `a = Pi.single 0 1 ≠ 0` satisfies all hypotheses of the weak fractional maximal inequality. -/
theorem fractionalMaximal_weak_varExp_nonvacuity_inf_one :
    let p : ℤ → ℝ := fun n ↦ 1 + (1 + |(n : ℝ)|)⁻¹
    let α : ℝ := 1 / 4
    let a : ℤ → ℝ := Pi.single 0 1
    (0 ≤ α) ∧ IsBoundedExponent p ∧ varExpInf p = 1 ∧ α * varExpSup p < 1 ∧
      IsLogHolderInfty p ∧
      MemVarSeqSpace p
        (one_le_p_of_isBoundedExponent sak_lem_LH_infty_counterexample_inf_one.1) a ∧
      a ≠ 0 := by
  intro p α a
  obtain ⟨hp_bdd, hp_inf, -, hp_lh, -⟩ := sak_lem_LH_infty_counterexample_inf_one
  have hsup : varExpSup p ≤ 2 := by
    rw [varExpSup_def]
    refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
    rw [← hn]
    have hinv : (1 + |(n : ℝ)|)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
    dsimp only [p]
    linarith
  have ha_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a := by
    have hind : a = Set.indicator (({0} : Finset ℤ) : Set ℤ) (fun _ ↦ (1 : ℝ)) := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [a]
      · simp [a, hk]
    rw [hind]
    exact memVarSeqSpace_indicator_finset p (one_le_p_of_isBoundedExponent hp_bdd) {0} _
  have hne : a ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [a] at h0
  exact ⟨by norm_num, hp_bdd, hp_inf, by dsimp only [α]; linarith, hp_lh, ha_mem, hne⟩

end Papers.arxiv_2204_04331
