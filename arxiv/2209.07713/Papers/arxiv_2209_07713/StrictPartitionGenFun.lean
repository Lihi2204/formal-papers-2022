module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2209_07713.BerkovichUncu
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# Univariate Generating Function and Strict-Partition Building Blocks

This module defines the univariate generating function `univariateGenFun` for $\Lambda^{a,m}(n)$
and establishes the finite and infinite generating functions for strict partitions with fixed number
of parts $M$ over any complete nontrivially normed field `𝕜` under standard Lean axioms.

## Main declarations

- `univariateGenFun`, `univariateGenFun_def`, `univariateGenFun_eq_tsum_etLambdaSet`,
  `univariateGenFun_zero_eq_self`: the univariate generating series
  $\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$, its equivalence with the $(2, \mathbf{t})$-restricted
  realization `etLambdaSet`, and boundary symmetry at $a = 0$ vs. $a = m$.
- `strictBounded`, `strictBounded_def`, `mem_strictBounded`: finite sets of strict Young diagrams
  of length $M$ and largest part at most $N$.
- `sum_strictDiagrams_bounded`, `summable_norm_strictDiagrams`, `tsum_card_strictDiagrams_eq`:
  finite $q$-binomial and infinite $q$-Pochhammer generating functions for strict partitions with
  exactly $M$ parts.

## Source correspondence

- `main.tex` Section 5 (`lines 1164–1200`): $\Lambda^{0,m}(n) =
  \Lambda^{m,m}(n)$, strict-partition $q$-binomial generating function (`lines 1189–1192`), and
  unrestricted strict-partition $q$-Pochhammer limit (`lines 1197–1200`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Univariate Generating Function -/

section BasicGenFun

variable {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]

/-- Univariate generating function $\sum_{n \ge 0} |\Lambda^{a,m}(n)| q^n$. -/
noncomputable def univariateGenFun (a m : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, ((lambdaSet a m n).card : 𝕜) * q ^ n

/-- Definitional expansion of `univariateGenFun`. -/
theorem univariateGenFun_def (a m : ℕ) (q : 𝕜) :
    univariateGenFun a m q = ∑' n : ℕ, ((lambdaSet a m n).card : 𝕜) * q ^ n := by rfl

/-- `univariateGenFun` agrees with the generating function of direct $(2, \mathbf{t})$-restricted
multipartitions `etLambdaSet a m n`. -/
theorem univariateGenFun_eq_tsum_etLambdaSet (a m : ℕ) (q : 𝕜) :
    univariateGenFun a m q = ∑' n : ℕ, ((etLambdaSet a m n).card : 𝕜) * q ^ n := by
  simp only [univariateGenFun_def, card_etLambdaSet_eq]

/-- Boundary shift symmetry `univariateGenFun 0 m q = univariateGenFun m m q`. -/
theorem univariateGenFun_zero_eq_self (m : ℕ) (q : 𝕜) :
    univariateGenFun 0 m q = univariateGenFun m m q := by
  simp only [univariateGenFun_def, lambdaSet_zero_eq_self]

end BasicGenFun

/-! ### 2. Strict Partitions with Bounded Parts and Fixed Length -/

section StrictPartitions

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
  rw [Nat.choose_one_right] at h
  omega

/-- Finite set of strict Young diagrams with exactly $M$ parts and largest part at most $N$. -/
def strictBounded (N M : ℕ) : Finset YoungDiagram :=
  (Finset.range (N * (N + 1) / 2 + 1)).biUnion
    fun n ↦ (youngDiagramsOfCard n).filter
      fun π ↦ IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N

/-- Definitional expansion of `strictBounded`. -/
theorem strictBounded_def (N M : ℕ) :
    strictBounded N M =
      (Finset.range (N * (N + 1) / 2 + 1)).biUnion
        fun n ↦ (youngDiagramsOfCard n).filter
          fun π ↦ IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N := by rfl

/-- Membership characterization for `strictBounded`. -/
@[simp, grind =]
theorem mem_strictBounded {N M : ℕ} {π : YoungDiagram} :
    π ∈ strictBounded N M ↔ IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N := by
  simp only [strictBounded_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    mem_youngDiagramsOfCard]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
    fun h ↦ ⟨π.card, Nat.lt_succ_of_le (strict_card_le_tri π h.1 h.2.2), rfl, h⟩⟩

private def consRow (r : ℕ) (π : YoungDiagram) (hπ : π.rowLen 0 ≤ r) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (Fin.cons r fun i : Fin (diagLength π) ↦ π.rowLen i.1)
    (Fin.antitone_iff_succ_le.mpr fun j ↦ by
      rw [Fin.cons_succ]
      rcases j with ⟨_ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin (diagLength π)).castSucc = 0 from Fin.ext (Fin.val_castSucc _),
          Fin.cons_zero]
        exact (π.rowLen_anti 0 0 le_rfl).trans hπ
      · rw [show (⟨k + 1, hk⟩ : Fin (diagLength π)).castSucc =
            Fin.succ ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (Fin.val_castSucc _), Fin.cons_succ]
        exact π.rowLen_anti k (k + 1) (Nat.le_succ k))

private lemma consRow_rowLen_zero (r : ℕ) (π : YoungDiagram) (hπ : π.rowLen 0 ≤ r) :
    (consRow r π hπ).rowLen 0 = r := by
  unfold consRow
  rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, Nat.succ_pos _⟩]
  rfl

private lemma consRow_rowLen_succ (r : ℕ) (π : YoungDiagram) (hπ : π.rowLen 0 ≤ r) (i : ℕ) :
    (consRow r π hπ).rowLen (i + 1) = π.rowLen i := by
  unfold consRow
  by_cases hi : i < diagLength π
  · exact (YoungDiagram.rowLen_ofRowLensFin _ _ (Fin.succ ⟨i, hi⟩)).trans (Fin.cons_succ _ _ _)
  · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)).trans
      (rowLen_eq_zero_iff.mpr (by omega)).symm

private lemma consRow_diagLength {r : ℕ} (hr : 0 < r) (π : YoungDiagram) (hπ : π.rowLen 0 ≤ r) :
    diagLength (consRow r π hπ) = diagLength π + 1 := by
  unfold consRow
  refine diagLength_ofRowLensFin_of_pos _ _ fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simpa using hr
  | succ j => exact lt_diagLength_iff_rowLen_pos.mp j.2

private lemma consRow_card {r : ℕ} (hr : 0 < r) (π : YoungDiagram) (hπ : π.rowLen 0 ≤ r) :
    (consRow r π hπ).card = r + π.card := by
  rw [card_eq_sum_rowLen, consRow_diagLength hr, Finset.sum_range_succ', consRow_rowLen_zero,
    card_eq_sum_rowLen, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ consRow_rowLen_succ r π hπ i

private lemma consRow_isStrict {r : ℕ} (π : YoungDiagram) (hπ : IsStrictDiagram π)
    (hlt : π.rowLen 0 < r) : IsStrictDiagram (consRow r π hlt.le) := by
  rw [isStrictDiagram_iff, consRow_diagLength (by omega)]
  intro i hi
  cases i with
  | zero => rw [consRow_rowLen_zero, consRow_rowLen_succ]; exact hlt
  | succ i =>
    rw [consRow_rowLen_succ, consRow_rowLen_succ]
    exact isStrictDiagram_iff.mp hπ i (by omega)

private def tailRow (π : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (diagLength π - 1) ↦ π.rowLen (i.1 + 1))
    (fun _ _ hij ↦ π.rowLen_anti _ _ (Nat.add_le_add_right hij 1))

private lemma tailRow_rowLen (π : YoungDiagram) (i : ℕ) :
    (tailRow π).rowLen i = π.rowLen (i + 1) := by
  unfold tailRow
  by_cases hi : i < diagLength π - 1
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)).trans
      (rowLen_eq_zero_iff.mpr (by omega)).symm

private lemma tailRow_diagLength (π : YoungDiagram) :
    diagLength (tailRow π) = diagLength π - 1 := by
  unfold tailRow
  refine diagLength_ofRowLensFin_of_pos _ _ fun i ↦ ?_
  have hi : i.1 + 1 < diagLength π := by omega
  exact lt_diagLength_iff_rowLen_pos.mp hi

/-- Generating function for strict partitions with exactly $M$ parts and largest part at most
$N$. -/
theorem sum_strictDiagrams_bounded {R : Type*} [CommRing R] (q : R) (N M : ℕ) :
    (∑ π ∈ strictBounded N M, q ^ π.card) =
      q ^ (M + 1).choose 2 * QAnalogue.qBinom q N M := by
  induction N generalizing M with
  | zero =>
    cases M with
    | zero =>
      have hset : strictBounded 0 0 = {⊥} := by
        ext π
        simp only [mem_strictBounded, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlen, _⟩; exact diagLength_eq_zero_iff.mp hlen
        · rintro rfl; exact ⟨isStrictDiagram_bot, diagLength_bot, by simp⟩
      have h0 : q ^ (⊥ : YoungDiagram).card = 1 := by
        rw [card_eq_sum_rowLen (⊥ : YoungDiagram), diagLength_bot, Finset.range_zero,
          Finset.sum_empty, pow_zero]
      have hc0 : (0 + 1).choose 2 = 0 := by decide
      rw [hset, Finset.sum_singleton, h0, hc0, pow_zero, QAnalogue.qBinom_zero_right, mul_one]
    | succ M =>
      have hset : strictBounded 0 (M + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        rw [mem_strictBounded] at hπ
        have := strict_diagLength_le_rowLen_zero π hπ.1
        omega
      rw [hset, Finset.sum_empty, QAnalogue.qBinom_zero_left_succ, mul_zero]
  | succ N ih =>
    cases M with
    | zero =>
      have hset : strictBounded (N + 1) 0 = {⊥} := by
        ext π
        simp only [mem_strictBounded, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlen, _⟩; exact diagLength_eq_zero_iff.mp hlen
        · rintro rfl; exact ⟨isStrictDiagram_bot, diagLength_bot, by simp⟩
      have h0 : q ^ (⊥ : YoungDiagram).card = 1 := by
        rw [card_eq_sum_rowLen (⊥ : YoungDiagram), diagLength_bot, Finset.range_zero,
          Finset.sum_empty, pow_zero]
      have hc0 : (0 + 1).choose 2 = 0 := by decide
      rw [hset, Finset.sum_singleton, h0, hc0, pow_zero, QAnalogue.qBinom_zero_right, mul_one]
    | succ M =>
      have hsplit : (∑ π ∈ strictBounded (N + 1) (M + 1), q ^ π.card) =
          (∑ π ∈ (strictBounded (N + 1) (M + 1)).filter (fun π ↦ π.rowLen 0 ≤ N), q ^ π.card) +
          ∑ π ∈ (strictBounded (N + 1) (M + 1)).filter (fun π ↦ ¬ π.rowLen 0 ≤ N),
            q ^ π.card :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hpart1 : (strictBounded (N + 1) (M + 1)).filter (fun π ↦ π.rowLen 0 ≤ N) =
          strictBounded N (M + 1) := by
        ext π
        simp only [Finset.mem_filter, mem_strictBounded]
        exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, by omega⟩, h3⟩⟩
      have hpart2 : (∑ π ∈ (strictBounded (N + 1) (M + 1)).filter (fun π ↦ ¬ π.rowLen 0 ≤ N),
            q ^ π.card) =
          q ^ (N + 1) * ∑ π' ∈ strictBounded N M, q ^ π'.card := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun π' hπ' ↦
            consRow (N + 1) π' (Nat.le_succ_of_le (mem_strictBounded.mp hπ').2.2))
          ?_ ?_ ?_ ?_
        · intro π' hπ'
          obtain ⟨hstr, hlen, hrow⟩ := mem_strictBounded.mp hπ'
          rw [Finset.mem_filter, mem_strictBounded]
          refine ⟨⟨consRow_isStrict π' hstr (Nat.lt_succ_of_le hrow),
            by rw [consRow_diagLength (Nat.succ_pos N), hlen],
            by rw [consRow_rowLen_zero]⟩, by rw [consRow_rowLen_zero]; omega⟩
        · intro π₁ _ π₂ _ heq
          apply YoungDiagram.rowLen_injective
          funext i
          have := congrArg (fun d : YoungDiagram ↦ d.rowLen (i + 1)) heq
          rwa [consRow_rowLen_succ, consRow_rowLen_succ] at this
        · intro π hπ
          rw [Finset.mem_filter, mem_strictBounded] at hπ
          obtain ⟨⟨hstr, hlen, hle⟩, hnotle⟩ := hπ
          have hrow0 : π.rowLen 0 = N + 1 := by omega
          have htail_row : (tailRow π).rowLen 0 ≤ N := by
            rw [tailRow_rowLen]
            have := isStrictDiagram_iff.mp hstr 0 (by omega)
            omega
          have htail_mem : tailRow π ∈ strictBounded N M := by
            rw [mem_strictBounded]
            refine ⟨?_, by rw [tailRow_diagLength, hlen]; rfl, htail_row⟩
            rw [isStrictDiagram_iff, tailRow_diagLength]
            intro i hi
            rw [tailRow_rowLen, tailRow_rowLen]
            exact isStrictDiagram_iff.mp hstr (i + 1) (by omega)
          refine ⟨tailRow π, htail_mem, ?_⟩
          apply YoungDiagram.rowLen_injective
          funext i
          cases i with
          | zero => rw [consRow_rowLen_zero, hrow0]
          | succ i => rw [consRow_rowLen_succ, tailRow_rowLen]
        · intro π' _
          rw [consRow_card (Nat.succ_pos N), pow_add, Nat.succ_eq_add_one]
          ring
      rw [hsplit, hpart1, hpart2, ih (M + 1), ih M, QAnalogue.qBinom_succ_succ', mul_add]
      congr 1
      by_cases hMN : M ≤ N
      · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        have hc : (M + 1 + 1).choose 2 = (M + 1).choose 2 + (M + 1) := choose_two_succ (M + 1)
        omega
      · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega)]
        ring

private lemma tendsto_qPochhammer_self {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (TauCeti.qPochhammer q q) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
  have hp : HasProd (fun n : ℕ ↦ 1 - q ^ (n + 1)) (TauCeti.qPochhammerInf q q) := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq]
    exact hm.hasProd
  have ht := hp.tendsto_prod_nat
  refine ht.congr fun n ↦ ?_
  rw [TauCeti.qPochhammer_def]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ']

private lemma tendsto_qBinom_top {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (M : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ QAnalogue.qBinom q N M) Filter.atTop
      (nhds (1 / TauCeti.qPochhammer q q M)) := by
  have hinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hM := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hinf M
  have ht1 := tendsto_qPochhammer_self hq
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer q q (N - M)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) :=
    ht1.comp (Filter.tendsto_sub_atTop_nat M)
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q M * TauCeti.qPochhammer q q (N - M))) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammer q q M * TauCeti.qPochhammerInf q q))) :=
    ht1.div (tendsto_const_nhds.mul ht2) (mul_ne_zero hM hinf)
  rw [show TauCeti.qPochhammerInf q q / (TauCeti.qPochhammer q q M * TauCeti.qPochhammerInf q q) =
      1 / TauCeti.qPochhammer q q M by field_simp [hM, hinf]] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hMN
  exact (QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hMN).symm

private lemma strictBounded_sum_eq_range {R : Type*} [CommRing R] (q : R) (N M : ℕ) :
    (∑ π ∈ strictBounded N M, q ^ π.card) =
      ∑ n ∈ Finset.range (N * (N + 1) / 2 + 1),
        ((((youngDiagramsOfCard n).filter fun π ↦
          IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N).card : R) * q ^ n) := by
  rw [strictBounded_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc (∑ π ∈ (youngDiagramsOfCard n).filter _, q ^ π.card)
        = ∑ _π ∈ (youngDiagramsOfCard n).filter _, q ^ n :=
          Finset.sum_congr rfl fun π hπ ↦ by
            rw [mem_youngDiagramsOfCard.mp (Finset.mem_filter.mp hπ).1]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h₁ h₂
    have c1 := mem_youngDiagramsOfCard.mp (Finset.mem_filter.mp h₁).1
    have c2 := mem_youngDiagramsOfCard.mp (Finset.mem_filter.mp h₂).1
    exact hne (c1.symm.trans c2)

private lemma filter_strict_rowLen_eq_of_le {n N M : ℕ} (hn : n ≤ N) :
    ((youngDiagramsOfCard n).filter fun π ↦
        IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N) =
      ((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M) := by
  ext π
  simp only [Finset.mem_filter, mem_youngDiagramsOfCard]
  refine ⟨fun ⟨hc, h1, h2, _⟩ ↦ ⟨hc, h1, h2⟩, fun ⟨hc, h1, h2⟩ ↦ ⟨hc, h1, h2, ?_⟩⟩
  have hle : π.rowLen 0 ≤ π.card := by
    rw [card_eq_sum_rowLen]
    by_cases h0 : diagLength π = 0
    · rw [rowLen_eq_zero_iff.mpr (by omega)]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  omega

private lemma summable_real_strictDiagrams {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    Summable fun n : ℕ ↦
      (((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : ℝ) *
        r ^ n := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hpos : 0 < TauCeti.qPochhammer r r M :=
    TauCeti.qPochhammer_pos hr1 hr0 hr1.le M
  have hqPoch_anti : ∀ a b : ℕ, a ≤ b →
      TauCeti.qPochhammer r r b ≤ TauCeti.qPochhammer r r a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, TauCeti.qPochhammer_succ]
      have hle1 : 1 - r * r ^ (a + d) ≤ 1 := by
        have : 0 ≤ r * r ^ (a + d) := by positivity
        linarith
      exact (mul_le_of_le_one_right (TauCeti.qPochhammer_pos hr1 hr0 hr1.le _).le
        hle1).trans (ih (Nat.le_add_right a d))
  refine summable_of_sum_range_le (c := r ^ (M + 1).choose 2 / TauCeti.qPochhammer r r M)
    (fun _ ↦ by positivity) fun K ↦ ?_
  have hK_le : K ≤ K * (K + 1) / 2 + 1 := by
    cases K with
    | zero => simp
    | succ k =>
      have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
      nlinarith
  have h1 : (∑ n ∈ Finset.range K,
      ((((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : ℝ) *
        r ^ n)) ≤ ∑ π ∈ strictBounded K M, r ^ π.card := by
    rw [strictBounded_sum_eq_range]
    calc (∑ n ∈ Finset.range K, _)
        = ∑ n ∈ Finset.range K,
            ((((youngDiagramsOfCard n).filter fun π ↦
              IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ K).card : ℝ) * r ^ n) :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [filter_strict_rowLen_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hn))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_le) fun _ _ _ ↦ by
            positivity
  rw [sum_strictDiagrams_bounded] at h1
  refine h1.trans ?_
  by_cases hMK : M ≤ K
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hrnorm hMK, mul_div_assoc']
    have hden := TauCeti.qPochhammer_pos hr1 hr0 hr1.le (K - M)
    have hle := hqPoch_anti (K - M) K (Nat.sub_le K M)
    rw [div_le_div_iff₀ (mul_pos hpos hden) hpos]
    calc r ^ (M + 1).choose 2 * TauCeti.qPochhammer r r K * TauCeti.qPochhammer r r M
        ≤ r ^ (M + 1).choose 2 * TauCeti.qPochhammer r r (K - M) *
            TauCeti.qPochhammer r r M := by gcongr
      _ = _ := by ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero]
    positivity

/-- Norm-summability of the generating series for strict partitions with exactly $M$ parts over
any nontrivially normed field `𝕜` when $\lVert q \rVert < 1$. -/
theorem summable_norm_strictDiagrams {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (M : ℕ) :
    Summable fun n : ℕ ↦
      ‖((((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : 𝕜) *
        q ^ n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_real_strictDiagrams (norm_nonneg q) hq M)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    ((Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one]))
    (pow_nonneg (norm_nonneg q) n)

/-- Generating function for unrestricted strict partitions with exactly $M$ parts when
$\lVert q \rVert < 1$. -/
theorem tsum_card_strictDiagrams_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (M : ℕ) :
    (∑' n : ℕ,
        (((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : 𝕜) *
          q ^ n) =
      q ^ (M + 1).choose 2 / TauCeti.qPochhammer q q M := by
  let f : ℕ → 𝕜 := fun n ↦
    (((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : 𝕜) *
      q ^ n
  let g : ℕ → ℝ := fun n ↦
    (((youngDiagramsOfCard n).filter fun π ↦ IsStrictDiagram π ∧ diagLength π = M).card : ℝ) *
      ‖q‖ ^ n
  have hnorm : Summable fun n ↦ ‖f n‖ := summable_norm_strictDiagrams hq M
  have hg : Summable g := summable_real_strictDiagrams (norm_nonneg q) hq M
  have ht_rhs : Filter.Tendsto (fun N : ℕ ↦ ∑ π ∈ strictBounded N M, q ^ π.card) Filter.atTop
      (nhds (q ^ (M + 1).choose 2 / TauCeti.qPochhammer q q M)) := by
    simp_rw [sum_strictDiagrams_bounded, div_eq_mul_inv, ← one_div]
    exact tendsto_const_nhds.mul (tendsto_qBinom_top hq M)
  have ht_part : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n) Filter.atTop
      (nhds (∑' n : ℕ, f n)) :=
    (hnorm.of_norm.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have ht_diff : Filter.Tendsto (fun N : ℕ ↦
      (∑ π ∈ strictBounded N M, q ^ π.card) - ∑ n ∈ Finset.range (N + 1), f n) Filter.atTop
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htail_zero : Filter.Tendsto (fun N : ℕ ↦
        (∑' n : ℕ, g n) - ∑ n ∈ Finset.range (N + 1), g n) Filter.atTop (nhds 0) := by
      have hts : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), g n) Filter.atTop
          (nhds (∑' n : ℕ, g n)) :=
        (hg.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := ∑' n : ℕ, g n)).sub hts
    refine squeeze_zero_norm' ?_ htail_zero
    filter_upwards [Filter.eventually_ge_atTop 2] with N _
    have hN_le : N + 1 ≤ N * (N + 1) / 2 + 1 := by
      have h2 : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self N))
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), strictBounded_sum_eq_range,
      ← Finset.sum_range_add_sum_Ico _ hN_le]
    have hfirst : (∑ n ∈ Finset.range (N + 1),
        ((((youngDiagramsOfCard n).filter fun π ↦
          IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N).card : 𝕜) * q ^ n)) =
        ∑ n ∈ Finset.range (N + 1), f n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [filter_strict_rowLen_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [hfirst, add_sub_cancel_left]
    calc ‖∑ n ∈ Finset.Ico (N + 1) (N * (N + 1) / 2 + 1),
            ((((youngDiagramsOfCard n).filter fun π ↦
              IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N).card : 𝕜) * q ^ n)‖
        ≤ ∑ n ∈ Finset.Ico (N + 1) (N * (N + 1) / 2 + 1),
            ‖((((youngDiagramsOfCard n).filter fun π ↦
              IsStrictDiagram π ∧ diagLength π = M ∧ π.rowLen 0 ≤ N).card : 𝕜) * q ^ n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (N + 1) (N * (N + 1) / 2 + 1), g n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          dsimp only [g]
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
          refine ((Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one])).trans ?_
          exact_mod_cast Finset.card_le_card fun π hπ ↦ by
            simp only [Finset.mem_filter] at hπ ⊢
            exact ⟨hπ.1, hπ.2.1, hπ.2.2.1⟩
      _ = (∑ n ∈ Finset.range (N * (N + 1) / 2 + 1), g n) -
            ∑ n ∈ Finset.range (N + 1), g n := by
          rw [← Finset.sum_range_add_sum_Ico _ hN_le, add_sub_cancel_left]
      _ ≤ (∑' n : ℕ, g n) - ∑ n ∈ Finset.range (N + 1), g n := by
          gcongr
          exact hg.sum_le_tsum _ (fun _ _ ↦ by dsimp only [g]; positivity)
  have ht_lhs : Filter.Tendsto (fun N : ℕ ↦ ∑ π ∈ strictBounded N M, q ^ π.card) Filter.atTop
      (nhds (∑' n : ℕ, f n)) := by
    have h := ht_diff.add ht_part
    simpa [sub_add_cancel] using h
  exact tendsto_nhds_unique ht_lhs ht_rhs

end StrictPartitions

end Papers.arxiv_2209_07713
