module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SidorenkoConjecture
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2208_02045.Defs
public import Papers.arxiv_2208_02045.SidorenkoUnions

import PaperLib.Combinatorics.DenseGraphLimits.CycleCommonality
import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
import PaperLib.Combinatorics.GirthRamseyTheory.MinimalCycleRigidity
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Multicolour Commonality Results

This module formalizes Section 6 ("More Colours") of Natalie Behague, Natasha Morrison, and
Jonathan A. Noel, *Common Pairs of Graphs* (`arXiv:2208.02045`, Section 6).

## Main declarations

- `Papers.arxiv_2208_02045.not_isCommonTuple_succ_of_not_isCommonTuple`: adding a colour class
  with positive weight `qLast ∈ (0, 1)` and rescaling the remaining weights preserves
  non-commonality (`lem:kCol`).
- `Papers.arxiv_2208_02045.isCommonTuple_of_isSidorenko`: every tuple of nonempty-edge
  Sidorenko graphs is `p`-common for all positive weights summing to `1`.
- `Papers.arxiv_2208_02045.local_odd_girth_three_col_obstruction`: local `L^∞`-bounded
  zero-sum kernel perturbation producing a strictly negative quadratic-and-higher expansion term
  when the minimal girth among three graphs is finite and odd (`rem:localKCol`).
- `Papers.arxiv_2208_02045.not_isCommonTuple_three_of_odd_min_girth`: if three graphs have
  finite odd minimal girth, they are not `(p₀, p₁, p₂)`-common (`th:GirthKCol`).
- `Papers.arxiv_2208_02045.not_isCommonTuple_of_odd_min_girth_prefix`,
  `Papers.arxiv_2208_02045.isCommonTuple_comp_equiv`,
  `Papers.arxiv_2208_02045.not_isCommonTuple_of_odd_min_girth`: general `k ≥ 3`
  necessary condition when the minimal girth is finite and odd.

## Source correspondence

- `common1.tex:1347-1359` ->
  `not_isCommonTuple_succ_of_not_isCommonTuple`.
- `common1.tex:1361` (multicolour Sidorenko observation) -> `isCommonTuple_of_isSidorenko`.
- `common1.tex:1386-1389` ->
  `local_odd_girth_three_col_obstruction`.
- `common1.tex:1365-1384` ->
  `not_isCommonTuple_three_of_odd_min_girth`.
- `common1.tex:1363` (`k ≥ 3` corollary via `lem:kCol`) ->
  `not_isCommonTuple_of_odd_min_girth_prefix`, `not_isCommonTuple_of_odd_min_girth`.

## Formalization Notes

In `common1.tex:1355` (proof of `lem:kCol`), the source prints `$W_{k+1}'=q_k$` for
`$W_{k+1}'=q_{k+1}$`; and in `common1.tex:1375` (proof of `th:GirthKCol`), the source prints
`$W_2=W_3=p_2+U_2$` for `$W_i=p_i+U_i$` (`i ∈ {2, 3}`). Both are harmless proof-prose slips
corrected in the formalization.
-/

public section

namespace Papers.arxiv_2208_02045

open Finset MeasureTheory Set SimpleGraph
open TauCeti.DenseGraphLimits

open scoped unitInterval

section MonotonicityAndSidorenko

private lemma card_edgeFinset_pos_of_ne_bot {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H ≠ ⊥) :
    0 < H.edgeFinset.card :=
  Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hH)

private lemma add_div_edge_mul_pow_le_of_pow_le {p y t : ℝ} {e : ℕ}
    (hp : 0 < p) (hpy : 0 ≤ p + y) (he : 1 ≤ e) (hpow : (p + y) ^ e ≤ t) :
    p / (e : ℝ) + y ≤ t / ((e : ℝ) * p ^ (e - 1)) := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hdiv : 0 ≤ 1 + y / p := by
    have hEq : 1 + y / p = (p + y) / p := by field_simp [hp.ne']
    rw [hEq]
    exact div_nonneg hpy hp.le
  have hbern : 1 + (e : ℝ) * (y / p) ≤ (1 + y / p) ^ e := by
    simpa only [Real.rpow_natCast] using bernoulli_inequality hdiv he1
  have hpow_fac : (p + y) ^ e = p ^ e * (1 + y / p) ^ e := by
    rw [← mul_pow]
    congr 1
    field_simp [hp.ne']
  have hpow_succ : p ^ e = p ^ (e - 1) * p := by
    calc p ^ e = p ^ (e - 1 + 1) := by congr 1; omega
      _ = p ^ (e - 1) * p := pow_succ p (e - 1)
  have hden : 0 < (e : ℝ) * p ^ (e - 1) := by positivity
  have h1 : p / (e : ℝ) + y ≤ (p + y) ^ e / ((e : ℝ) * p ^ (e - 1)) := by
    rw [hpow_fac, hpow_succ]
    have hmul : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) ≤
        (p ^ (e - 1) * p * (1 + y / p) ^ e) / ((e : ℝ) * p ^ (e - 1)) := by
      have hp0 : p ^ (e - 1) ≠ 0 := (pow_pos hp (e - 1)).ne'
      have h1' : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) =
          (p ^ (e - 1) * p * (1 + (e : ℝ) * (y / p))) / ((e : ℝ) * p ^ (e - 1)) := by
        field_simp [hp0, heR.ne']
      rw [h1']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbern (by positivity)) hden.le
    have hLHS : p * (1 + (e : ℝ) * (y / p)) / (e : ℝ) = p / (e : ℝ) + y := by
      field_simp [hp.ne', heR.ne']
    rwa [hLHS] at hmul
  exact h1.trans (div_le_div_of_nonneg_right hpow hden.le)

/-- **Monotonicity of non-commonality in the number of colours (`lem:kCol`)**:
if `k ≥ 2`, `p : Fin k → ℝ` are positive weights summing to `1`, `qLast ∈ (0, 1)`, and
`(H₀, …, Hₖ₋₁)` is not `p`-common, then `(H₀, …, Hₖ)` is not
`((1 - qLast) p₀, …, (1 - qLast) pₖ₋₁, qLast)`-common. -/
theorem not_isCommonTuple_succ_of_not_isCommonTuple
    {k : ℕ} (hk : 2 ≤ k) {V : Fin (k + 1) → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {qLast : ℝ} (hq0 : 0 < qLast) (hq1 : qLast < 1)
    (hnot : ¬ IsCommonTuple (fun i : Fin k ↦ H i.castSucc) p) :
    ¬ IsCommonTuple H (Fin.snoc (fun i ↦ (1 - qLast) * p i) qLast) := by
  intro hcomm
  rw [isCommonTuple_def] at hcomm hnot
  rcases hcomm with ⟨-, -, -, hH_ne, hW_all⟩
  have hH_cast : ∀ i : Fin k, H i.castSucc ≠ ⊥ := fun i ↦ hH_ne i.castSucc
  have hW_exists : ∃ W : Fin k → Graphon I (volume : Measure I),
      (∀ x y : I, ∑ i, W i x y = 1) ∧
      ∑ i : Fin k, homDensity (H i.castSucc) (W i) /
          (((H i.castSucc).edgeFinset.card : ℝ) * p i ^ ((H i.castSucc).edgeFinset.card - 1)) <
        ∑ i : Fin k, p i / ((H i.castSucc).edgeFinset.card : ℝ) := by
    by_contra! hall
    exact hnot ⟨hk, hp_pos, hp_sum, hH_cast, hall⟩
  obtain ⟨W, hWsum, hWlt⟩ := hW_exists
  let qI : I := ⟨qLast, hq0.le, hq1.le⟩
  let scaleW : Fin k → Graphon I (volume : Measure I) := fun i ↦
    Graphon.convexComb qI (W i) (Graphon.const (volume : Measure I) 0)
  have hscale_apply : ∀ i (x y : I), scaleW i x y = (1 - qLast) * W i x y := fun i x y ↦ by
    simp [scaleW, Graphon.convexComb_apply, Graphon.const_apply, qI]
  have hscale_ker : ∀ i, (scaleW i).toSymmKernel = (1 - qLast) • (W i).toSymmKernel := by
    intro i
    ext x y
    simp only [Graphon.coe_toSymmKernel, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hscale_apply i x y
  have hscale_dens : ∀ i : Fin k,
      homDensity (H i.castSucc) (scaleW i) =
        (1 - qLast) ^ (H i.castSucc).edgeFinset.card * homDensity (H i.castSucc) (W i) := by
    intro i
    rw [← kernelHomDensity_toSymmKernel, hscale_ker i, kernelHomDensity_smul,
      kernelHomDensity_toSymmKernel]
  let W' : Fin (k + 1) → Graphon I (volume : Measure I) :=
    Fin.snoc scaleW (Graphon.const (volume : Measure I) qI)
  have hW'sum : ∀ x y : I, ∑ i : Fin (k + 1), W' i x y = 1 := by
    intro x y
    rw [Fin.sum_univ_castSucc]
    simp only [W', Fin.snoc_castSucc, Fin.snoc_last, Graphon.const_apply, qI]
    simp_rw [hscale_apply]
    rw [← Finset.mul_sum, hWsum x y]
    ring
  have hle := hW_all W' hW'sum
  have h1q_pos : 0 < 1 - qLast := sub_pos.mpr hq1
  let q : Fin (k + 1) → ℝ := Fin.snoc (fun j ↦ (1 - qLast) * p j) qLast
  have hLHS : (∑ i : Fin (k + 1), q i / ((H i).edgeFinset.card : ℝ)) =
      (1 - qLast) * (∑ i : Fin k, p i / ((H i.castSucc).edgeFinset.card : ℝ)) +
        qLast / ((H (Fin.last k)).edgeFinset.card : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [q, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hRHS : (∑ i : Fin (k + 1), homDensity (H i) (W' i) /
        (((H i).edgeFinset.card : ℝ) * q i ^ ((H i).edgeFinset.card - 1))) =
      (1 - qLast) * (∑ i : Fin k, homDensity (H i.castSucc) (W i) /
          (((H i.castSucc).edgeFinset.card : ℝ) * p i ^ ((H i.castSucc).edgeFinset.card - 1))) +
        qLast / ((H (Fin.last k)).edgeFinset.card : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [W', q, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast_pos : 0 < (H (Fin.last k)).edgeFinset.card :=
      card_edgeFinset_pos_of_ne_bot (hH_ne (Fin.last k))
    have hlast_R : ((H (Fin.last k)).edgeFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hlast_pos.ne'
    have hlast_term : homDensity (H (Fin.last k)) (Graphon.const (volume : Measure I) qI) /
        (((H (Fin.last k)).edgeFinset.card : ℝ) *
          qLast ^ ((H (Fin.last k)).edgeFinset.card - 1)) =
        qLast / ((H (Fin.last k)).edgeFinset.card : ℝ) := by
      rw [homDensity_const]
      change qLast ^ (H (Fin.last k)).edgeFinset.card /
          (((H (Fin.last k)).edgeFinset.card : ℝ) *
            qLast ^ ((H (Fin.last k)).edgeFinset.card - 1)) =
          qLast / ((H (Fin.last k)).edgeFinset.card : ℝ)
      have hpow : qLast ^ (H (Fin.last k)).edgeFinset.card =
          qLast ^ ((H (Fin.last k)).edgeFinset.card - 1) * qLast := by
        rw [← pow_succ, Nat.sub_add_cancel hlast_pos]
      have hqpow : qLast ^ ((H (Fin.last k)).edgeFinset.card - 1) ≠ 0 :=
        pow_ne_zero _ hq0.ne'
      rw [hpow]
      field_simp [hlast_R, hqpow]
    rw [hlast_term, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_pos : 0 < (H i.castSucc).edgeFinset.card :=
      card_edgeFinset_pos_of_ne_bot (hH_cast i)
    have hi_R : ((H i.castSucc).edgeFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hi_pos.ne'
    have h1q_pow : (1 - qLast) ^ ((H i.castSucc).edgeFinset.card - 1) ≠ 0 :=
      pow_ne_zero _ h1q_pos.ne'
    have hp_pow : p i ^ ((H i.castSucc).edgeFinset.card - 1) ≠ 0 :=
      pow_ne_zero _ (hp_pos i).ne'
    have hpow_1q : (1 - qLast) ^ (H i.castSucc).edgeFinset.card =
        (1 - qLast) ^ ((H i.castSucc).edgeFinset.card - 1) * (1 - qLast) := by
      rw [← pow_succ, Nat.sub_add_cancel hi_pos]
    rw [hscale_dens i, hpow_1q, mul_pow]
    field_simp [hi_R, h1q_pow, hp_pow]
  change (∑ i : Fin (k + 1), q i / ((H i).edgeFinset.card : ℝ)) ≤
    ∑ i : Fin (k + 1), homDensity (H i) (W' i) /
      (((H i).edgeFinset.card : ℝ) * q i ^ ((H i).edgeFinset.card - 1)) at hle
  rw [hLHS, hRHS] at hle
  have hmul_lt := mul_lt_mul_of_pos_left hWlt h1q_pos
  linarith

/-- **Multicolour Sidorenko tuples are common**: if `k ≥ 2`, `p : Fin k → ℝ` are positive
weights summing to `1`, and `H₀, …, Hₖ₋₁` are nonempty-edge Sidorenko graphs, then
`(H₀, …, Hₖ₋₁)` is `p`-common. -/
theorem isCommonTuple_of_isSidorenko
    {k : ℕ} (hk : 2 ≤ k) {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hH : ∀ i, H i ≠ ⊥) (hSid : ∀ i, (H i).IsSidorenko)
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    IsCommonTuple H p := by
  refine (isCommonTuple_def H p).mpr ⟨hk, hp_pos, hp_sum, hH, fun W hWsum ↦ ?_⟩
  let x : Fin k → ℝ := fun i ↦ homDensity (⊤ : SimpleGraph (Fin 2)) (W i) - p i
  have hsum_k2 : ∑ i : Fin k, homDensity (⊤ : SimpleGraph (Fin 2)) (W i) = 1 := by
    simp_rw [homDensity_top_fin_two]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_edge_integrand (W i)]
    have h1 : (fun q : I × I ↦ ∑ i : Fin k, W i q.1 q.2) = fun _ ↦ (1 : ℝ) := by
      ext q
      exact hWsum q.1 q.2
    rw [h1, integral_const, probReal_univ, one_smul]
  have hx_sum : ∑ i : Fin k, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, hsum_k2, hp_sum, sub_self]
  have hterm : ∀ i : Fin k,
      p i / ((H i).edgeFinset.card : ℝ) + x i ≤
        homDensity (H i) (W i) /
          (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1)) := by
    intro i
    have hk2 : homDensity (⊤ : SimpleGraph (Fin 2)) (W i) = p i + x i := by
      simp only [x]
      ring
    have hnonneg : 0 ≤ p i + x i := by
      rw [← hk2]
      exact homDensity_nonneg _ _
    have he : 1 ≤ (H i).edgeFinset.card := card_edgeFinset_pos_of_ne_bot (hH i)
    have hpow : (p i + x i) ^ (H i).edgeFinset.card ≤ homDensity (H i) (W i) := by
      rw [← hk2]
      exact homDensity_top_fin_two_pow_le_of_isSidorenko (H i) (hSid i) (W i)
    exact add_div_edge_mul_pow_le_of_pow_le (hp_pos i) hnonneg he hpow
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, hx_sum, add_zero] at hsum_le
  exact hsum_le

end MonotonicityAndSidorenko

section OddMinGirthObstructions

private lemma powerset_filter_card_eq_one {α : Type*} [DecidableEq α] (s : Finset α) :
    s.powerset.filter (fun E ↦ E.card = 1) = s.image (fun a ↦ ({a} : Finset α)) := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
  constructor
  · rintro ⟨hsub, a, rfl⟩
    exact ⟨a, hsub (Finset.mem_singleton_self a), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr ha, a, rfl⟩

private lemma sum_powerset_filter_le_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {p : ℝ} (hp : p ≠ 0) (hH : H ≠ ⊥)
    (K : SymmKernel I (volume : Measure I)) :
    (∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ E.card ≤ 1),
      p ^ (H.edgeFinset.card - E.card) *
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
          ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))) =
      p / (H.edgeFinset.card : ℝ) + K.meanDegree := by
  classical
  have hepos : 0 < H.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hH
  have heR : (H.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hepos.ne'
  have hp_pow : p ^ (H.edgeFinset.card - 1) ≠ 0 := pow_ne_zero _ hp
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1) (fun E ↦ E.card = 0)
    (fun E ↦ p ^ (H.edgeFinset.card - E.card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)))
  have hf0 : (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1).filter (fun E ↦ E.card = 0) =
      {∅} := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ Finset.empty_subset _, by simp [h]⟩, h⟩⟩
  have hf1 : (H.edgeFinset.powerset.filter fun E ↦ E.card ≤ 1).filter (fun E ↦ ¬ E.card = 0) =
      H.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V))) := by
    rw [Finset.filter_filter, ← powerset_filter_card_eq_one H.edgeFinset]
    congr 1
    ext E
    omega
  rw [hf0, hf1, Finset.sum_singleton] at hsplit
  have hterm0 : p ^ (H.edgeFinset.card - (∅ : Finset (Sym2 V)).card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
      p / (H.edgeFinset.card : ℝ) := by
    simp only [Finset.card_empty, Nat.sub_zero, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
      kernelHomDensity_bot, mul_one]
    have hpow : p ^ H.edgeFinset.card = p ^ (H.edgeFinset.card - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hepos]
    rw [hpow]
    field_simp [heR, hp_pow]
  have hterm1 : (∑ E ∈ H.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V))),
      p ^ (H.edgeFinset.card - E.card) *
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
          ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))) =
      K.meanDegree := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective (α := Sym2 V) h)]
    have hcongr : ∑ e ∈ H.edgeFinset,
        p ^ (H.edgeFinset.card - ({e} : Finset (Sym2 V)).card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 V)) : Set (Sym2 V))) K /
            ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
        ∑ _e ∈ H.edgeFinset, K.meanDegree / (H.edgeFinset.card : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hndiag : ¬ e.IsDiag :=
        SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp he)
      rw [Finset.card_singleton, Finset.coe_singleton,
        DenseGraphLimits.kernelHomDensity_fromEdgeSet_singleton hndiag K]
      field_simp [heR, hp_pow]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    field_simp [heR]
  rw [← hsplit, hterm0, hterm1]

private lemma homDensity_div_eq_add_sum_ge_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {p : ℝ} (hp : p ≠ 0) (hH : H ≠ ⊥)
    (W : Graphon I (volume : Measure I)) (K : SymmKernel I (volume : Measure I))
    (hW : W.toSymmKernel = SymmKernel.const volume p + K) :
    homDensity H W / ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)) =
      p / (H.edgeFinset.card : ℝ) + K.meanDegree +
        ∑ E ∈ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
            ((H.edgeFinset.card : ℝ) * p ^ (E.card - 1)) := by
  classical
  have h1 : homDensity H W =
      ∑ E ∈ H.edgeFinset.powerset,
        p ^ (H.edgeFinset.card - E.card) *
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K := by
    rw [← kernelHomDensity_toSymmKernel, hW]
    exact DenseGraphLimits.kernelHomDensity_const_add H p K
  rw [h1, Finset.sum_div]
  have hsplit := Finset.sum_filter_add_sum_filter_not H.edgeFinset.powerset
    (fun E ↦ E.card ≤ 1)
    (fun E ↦ p ^ (H.edgeFinset.card - E.card) *
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) K /
        ((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1)))
  have hnot : H.edgeFinset.powerset.filter (fun E ↦ ¬ E.card ≤ 1) =
      H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card) := by
    congr 1
    ext E
    omega
  rw [← hsplit, hnot, sum_powerset_filter_le_one H hp hH K]
  congr 1
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  have hcard_le : E.card ≤ H.edgeFinset.card := Finset.card_le_card hE.1
  have hpow : p ^ (H.edgeFinset.card - 1) =
      p ^ (H.edgeFinset.card - E.card) * p ^ (E.card - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hne : p ^ (H.edgeFinset.card - E.card) ≠ 0 := pow_ne_zero _ hp
  rw [hpow]
  field_simp [hne]

private lemma cycleCount_pos_of_egirth_eq {V : Type*} [Fintype V]
    {H : SimpleGraph V} {k : ℕ} (hg : H.egirth = k) :
    0 < H.cycleCount k := by
  have hnot : ¬ H.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top]
    simp [hg]
  obtain ⟨a, w, hw, hwg⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot
  have hlen : w.length = k := Nat.cast_injective (hwg.symm.trans hg)
  rw [SimpleGraph.cycleCount_def, Finset.card_pos]
  refine ⟨SimpleCycle.ofWalk w hw, ?_⟩
  rw [SimpleGraph.mem_cyclesOfLength, SimpleCycle.length_ofWalk, hlen]

private lemma card_nonAcyclicEdgeSubsets_eq_cycleCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth) :
    (H.nonAcyclicEdgeSubsets k).card = H.cycleCount k := by
  classical
  rw [SimpleGraph.nonAcyclicEdgeSubsets_eq_image_cyclesOfLength H hk3 hk,
    Finset.card_image_of_injective _ (fun _ _ h ↦ SimpleCycle.ext h),
    SimpleGraph.cycleCount_def]

private lemma nonAcyclicEdgeSubsets_subset_powerset_ge_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk : (k : ℕ∞) ≤ H.egirth) :
    H.nonAcyclicEdgeSubsets k ⊆ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card) := by
  intro E hE
  rw [SimpleGraph.mem_nonAcyclicEdgeSubsets] at hE
  have hcard : E.card = k :=
    (SimpleGraph.iso_cycleGraph_of_card_support_le_egirth hk3 hk hE.1 hE.2.1 hE.2.2).1
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hE.1, ?_⟩
  omega

private lemma card_support_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (SimpleGraph.cycleGraph k).support = k := by
  have : NeZero k := ⟨by omega⟩
  have huniv : (SimpleGraph.cycleGraph k).support = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
    exact ⟨i + 1, TauCeti.cycleGraph_adj_add_one hk i⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, huniv, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma kernelHomDensity_fromEdgeSet_nonAcyclic {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hk : (k : ℕ∞) ≤ H.egirth) {E : Finset (Sym2 V)} (hE : E ∈ H.nonAcyclicEdgeSubsets k)
    {q : ℝ} (δ : I) :
    E.card = k ∧
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) =
        -(q ^ k * (δ : ℝ) ^ k) := by
  classical
  rw [SimpleGraph.mem_nonAcyclicEdgeSubsets] at hE
  obtain ⟨hEcard, -, ⟨φ⟩⟩ :=
    SimpleGraph.iso_cycleGraph_of_card_support_le_egirth hk3 hk hE.1 hE.2.1 hE.2.2
  refine ⟨hEcard, ?_⟩
  let B := DenseGraphLimits.halfIntervalAlternatingKernel
  let U : SymmKernel I (volume : Measure I) := q • B.scaleDown δ
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have h1 : kernelHomDensity F U = kernelHomDensity (SimpleGraph.cycleGraph k) U := by
    rw [← DenseGraphLimits.kernelHomDensity_induce_support F U]
    exact kernelHomDensity_eq_of_iso φ.symm U
  rw [h1]
  have hU : kernelHomDensity (SimpleGraph.cycleGraph k) U =
      q ^ (SimpleGraph.cycleGraph k).edgeFinset.card *
        ((δ : ℝ) ^ Fintype.card (SimpleGraph.cycleGraph k).support *
          kernelHomDensity (SimpleGraph.cycleGraph k) B) := by
    dsimp only [U]
    rw [kernelHomDensity_smul, DenseGraphLimits.kernelHomDensity_scaleDown]
  rw [hU, SimpleGraph.card_edgeFinset_cycleGraph hk3, card_support_cycleGraph hk3,
    DenseGraphLimits.kernelHomDensity_cycleGraph_halfIntervalAlternatingKernel hk3,
    hk_odd.neg_one_pow]
  ring

private lemma abs_kernelHomDensity_fromEdgeSet_le_of_notMem
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} {E : Finset (Sym2 V)} (hE : E ∈ H.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card))
    (hnot : E ∉ H.nonAcyclicEdgeSubsets k) {q : ℝ} (hq : |q| ≤ 1) (δ : I) :
    |kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
      (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ)| ≤
      (δ : ℝ) ^ (k + 1) := by
  classical
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  let B := DenseGraphLimits.halfIntervalAlternatingKernel
  let U : SymmKernel I (volume : Measure I) := q • B.scaleDown δ
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  by_cases hacyc : F.IsAcyclic
  · have hFbot : F ≠ ⊥ := by
      intro hbot
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      have hndiag : ¬ e.IsDiag :=
        SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hE.1 he))
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.IsDiag] using hndiag
        have hadj : F.Adj a b := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨he, hab⟩
        rw [hbot] at hadj
        exact hadj
    have hUreg : U.IsRegularOf 0 := by
      simpa [U, mul_zero] using
        (DenseGraphLimits.isRegularOf_zero_halfIntervalAlternatingKernel.scaleDown δ).smul q
    have hz : kernelHomDensity F U = 0 :=
      DenseGraphLimits.kernelHomDensity_eq_zero_of_isRegularOf_zero_of_isAcyclic hUreg hacyc hFbot
    rw [hz, abs_zero]
    exact pow_nonneg δ.2.1 _
  · have hlt : k < F.support.ncard := by
      by_contra! hle
      exact hnot ((SimpleGraph.mem_nonAcyclicEdgeSubsets H k E).mpr ⟨hE.1, hle, hacyc⟩)
    have hval : kernelHomDensity F U =
        q ^ F.edgeFinset.card *
          ((δ : ℝ) ^ F.support.ncard * kernelHomDensity F B) := by
      dsimp only [U]
      rw [kernelHomDensity_smul, DenseGraphLimits.kernelHomDensity_scaleDown,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      convert rfl
    rw [hval, abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg δ.2.1 _)]
    have hq_le : |q| ^ F.edgeFinset.card ≤ 1 := pow_le_one₀ (abs_nonneg q) hq
    have hB_le : |kernelHomDensity F B| ≤ 1 :=
      DenseGraphLimits.abs_kernelHomDensity_le_one F
        DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one
    have hδ_le : (δ : ℝ) ^ F.support.ncard ≤ (δ : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one δ.2.1 δ.2.2 hlt
    calc |q| ^ F.edgeFinset.card * ((δ : ℝ) ^ F.support.ncard * |kernelHomDensity F B|)
        ≤ 1 * ((δ : ℝ) ^ (k + 1) * 1) :=
          mul_le_mul hq_le (mul_le_mul hδ_le hB_le (abs_nonneg _) (pow_nonneg δ.2.1 _))
            (mul_nonneg (pow_nonneg δ.2.1 _) (abs_nonneg _)) zero_le_one
      _ = (δ : ℝ) ^ (k + 1) := by ring

private lemma sum_expansion_single_color_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : Odd k)
    (hk : (k : ℕ∞) ≤ G.egirth) {r q : ℝ} (hr : 0 < r) (hq : |q| ≤ 1)
    (hG : G ≠ ⊥) (δ : I) :
    (∑ E ∈ G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))) ≤
      -(G.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
          ((G.edgeFinset.card : ℝ) * r ^ (k - 1)) +
        (δ : ℝ) ^ (k + 1) *
          ∑ E ∈ (G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
              G.nonAcyclicEdgeSubsets k,
            1 / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) := by
  classical
  let S := G.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)
  let N := G.nonAcyclicEdgeSubsets k
  have hsub : N ⊆ S := nonAcyclicEdgeSubsets_subset_powerset_ge_two G hk3 hk
  rw [← Finset.sum_sdiff hsub, add_comm]
  have hepos : 0 < G.edgeFinset.card := card_edgeFinset_pos_of_ne_bot hG
  have hN : (∑ E ∈ N,
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))) =
      -(G.cycleCount k : ℝ) * (q ^ k * (δ : ℝ) ^ k) /
        ((G.edgeFinset.card : ℝ) * r ^ (k - 1)) := by
    have hcongr : ∑ E ∈ N,
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) =
        ∑ _E ∈ N, -(q ^ k * (δ : ℝ) ^ k) / ((G.edgeFinset.card : ℝ) * r ^ (k - 1)) := by
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      obtain ⟨hEc, hdens⟩ := kernelHomDensity_fromEdgeSet_nonAcyclic hk3 hk_odd hk hE δ
      rw [hEc, hdens]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_nonAcyclicEdgeSubsets_eq_cycleCount G hk3 hk]
    ring
  have hrest : (∑ E ∈ S \ N,
      kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
        (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
        ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))) ≤
      (δ : ℝ) ^ (k + 1) * ∑ E ∈ S \ N,
        1 / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun E hE ↦ ?_
    rw [Finset.mem_sdiff] at hE
    have hden : 0 < (G.edgeFinset.card : ℝ) * r ^ (E.card - 1) := by positivity
    have habs := abs_kernelHomDensity_fromEdgeSet_le_of_notMem hE.1 hE.2 hq δ
    have hle := (abs_le.mp habs).2
    calc kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
          (q • DenseGraphLimits.halfIntervalAlternatingKernel.scaleDown δ) /
          ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))
        ≤ (δ : ℝ) ^ (k + 1) / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1)) :=
          div_le_div_of_nonneg_right hle hden.le
      _ = (δ : ℝ) ^ (k + 1) * (1 / ((G.edgeFinset.card : ℝ) * r ^ (E.card - 1))) := by
          ring
  rw [hN]
  exact add_le_add_right hrest _

/-- **Local 3-colour odd-girth obstruction (`rem:localKCol`)**: if `H₀, H₁, H₂` are nonempty-edge
graphs whose minimal extended girth `k` is finite and odd, `p₀, p₁, p₂ > 0` sum to `1`, and
`ε > 0`, then there exist symmetric kernels `U : Fin 3 → SymmKernel I volume` with
`|U i x y| ≤ ε`, `-p i ≤ U i x y ≤ 1 - p i`, `∑ i, U i x y = 0`, and strictly negative
`≥ 2`-edge perturbation sum. -/
theorem local_odd_girth_three_col_obstruction
    {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    (hH : ∀ i, H i ≠ ⊥) {p : Fin 3 → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk_odd : Odd k) (hle : ∀ i, (k : ℕ∞) ≤ (H i).egirth) (hex : ∃ i, (H i).egirth = k) :
    ∃ U : Fin 3 → SymmKernel I (volume : Measure I),
      (∀ i x y, |U i x y| ≤ ε) ∧
      (∀ i x y, -p i ≤ U i x y ∧ U i x y ≤ 1 - p i) ∧
      (∀ x y, ∑ i, U i x y = 0) ∧
      ∑ i : Fin 3, ∑ E ∈ (H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 (V i)))) (U i) /
          (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1)) < 0 := by
  classical
  obtain ⟨i_ex, hi_ex⟩ := hex
  have hk3 : 3 ≤ k := by
    have h3 : (3 : ℕ∞) ≤ (H i_ex).egirth := SimpleGraph.three_le_egirth
    rw [hi_ex] at h3
    exact Nat.cast_le.mp h3
  let score : Fin 3 → ℝ := fun i ↦
    ((H i).cycleCount k : ℝ) / (((H i).edgeFinset.card : ℝ) * p i ^ (k - 1))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hscore_pos : 0 < score i₀ := by
    have hc : 0 < (H i_ex).cycleCount k := cycleCount_pos_of_egirth_eq hi_ex
    have he : 0 < (H i_ex).edgeFinset.card := card_edgeFinset_pos_of_ne_bot (hH i_ex)
    have hp_ex : 0 < p i_ex := hp_pos i_ex
    have hex_pos : 0 < score i_ex :=
      div_pos (Nat.cast_pos.mpr hc) (mul_pos (Nat.cast_pos.mpr he) (pow_pos hp_ex (k - 1)))
    exact hex_pos.trans_le (hi₀ i_ex (Finset.mem_univ _))
  let pMin : ℝ := min (p 0) (min (p 1) (p 2))
  have hpMin_pos : 0 < pMin := lt_min (hp_pos 0) (lt_min (hp_pos 1) (hp_pos 2))
  have hpMin_le : ∀ i : Fin 3, pMin ≤ p i := fun i ↦ by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hp012 : p 0 + p 1 + p 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hp_sum
  have h1p_ge : ∀ i : Fin 3, 2 * pMin ≤ 1 - p i := fun i ↦ by
    fin_cases i
    · change 2 * pMin ≤ 1 - p 0; linarith [hpMin_le 1, hpMin_le 2]
    · change 2 * pMin ≤ 1 - p 1; linarith [hpMin_le 0, hpMin_le 2]
    · change 2 * pMin ≤ 1 - p 2; linarith [hpMin_le 0, hpMin_le 1]
  have hpMin_lt1 : pMin < 1 := by
    linarith [hpMin_le 0, hp_pos 1, hp_pos 2]
  let c : ℝ := min (ε / 2) (pMin / 2)
  have hc_pos : 0 < c := lt_min (half_pos hε) (half_pos hpMin_pos)
  have h2c_eps : 2 * c ≤ ε := by
    have : c ≤ ε / 2 := min_le_left _ _
    linarith only [this]
  have h2c_pMin : 2 * c ≤ pMin := by
    have : c ≤ pMin / 2 := min_le_right _ _
    linarith only [this]
  have h2c_le1 : 2 * c ≤ 1 := h2c_pMin.trans hpMin_lt1.le
  let α : Fin 3 → ℝ := fun i ↦ if i = i₀ then 2 * c else -c
  have hα_sum : ∑ i : Fin 3, α i = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases i₀ <;> simp [α] <;> ring
  have hα_abs_le : ∀ i : Fin 3, |α i| ≤ 2 * c := fun i ↦ by
    dsimp only [α]
    split_ifs
    · rw [abs_of_nonneg (by linarith only [hc_pos])]
    · rw [abs_neg, abs_of_nonneg hc_pos.le]
      linarith only [hc_pos]
  have hα_abs_le1 : ∀ i : Fin 3, |α i| ≤ 1 := fun i ↦ (hα_abs_le i).trans h2c_le1
  let D : ℝ := ((2 : ℝ) ^ k - 2) * score i₀ * c ^ k
  have h2k_gt : (2 : ℝ) < (2 : ℝ) ^ k := by
    have h8 : (2 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
    have hle8 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
    linarith only [h8, hle8]
  have hD_pos : 0 < D := mul_pos (mul_pos (sub_pos.mpr h2k_gt) hscore_pos) (pow_pos hc_pos k)
  let M : ℝ := ∑ i : Fin 3,
    ∑ E ∈ ((H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
        (H i).nonAcyclicEdgeSubsets k,
      1 / (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1))
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun E _ ↦
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp_pos i).le _))
  let δ₀ : ℝ := min (1 / 2) (D / (2 * (M + 1)))
  have hM1_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos hM_nonneg one_pos
  have h2M1_pos : 0 < 2 * (M + 1) := mul_pos two_pos hM1_pos
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hD_pos h2M1_pos)
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let δ : I := ⟨δ₀, hδ₀_pos.le, hδ₀_le1⟩
  let B := DenseGraphLimits.halfIntervalAlternatingKernel
  let U : Fin 3 → SymmKernel I (volume : Measure I) := fun i ↦ α i • B.scaleDown δ
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i x y
    have hB : |B.scaleDown δ x y| ≤ 1 :=
      SymmKernel.abs_scaleDown_le zero_le_one
        DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one δ x y
    calc |U i x y| = |α i| * |B.scaleDown δ x y| := by
          change |α i * B.scaleDown δ x y| = _
          rw [abs_mul]
      _ ≤ |α i| * 1 := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
      _ = |α i| := mul_one _
      _ ≤ 2 * c := hα_abs_le i
      _ ≤ ε := h2c_eps
  · intro i x y
    have hB : |B.scaleDown δ x y| ≤ 1 :=
      SymmKernel.abs_scaleDown_le zero_le_one
        DenseGraphLimits.abs_halfIntervalAlternatingKernel_le_one δ x y
    have hUabs : |U i x y| ≤ 2 * c := by
      calc |U i x y| = |α i| * |B.scaleDown δ x y| := by
            change |α i * B.scaleDown δ x y| = _
            rw [abs_mul]
        _ ≤ |α i| * 1 := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
        _ = |α i| := mul_one _
        _ ≤ 2 * c := hα_abs_le i
    have hU_p : |U i x y| ≤ p i := hUabs.trans (h2c_pMin.trans (hpMin_le i))
    have h2c_1p : 2 * c ≤ 1 - p i :=
      h2c_pMin.trans ((le_mul_of_one_le_left hpMin_pos.le (by norm_num)).trans (h1p_ge i))
    have hU_1p : |U i x y| ≤ 1 - p i := hUabs.trans h2c_1p
    exact ⟨neg_le_of_abs_le hU_p, (abs_le.mp hU_1p).2⟩
  · intro x y
    have hsum_eq : (∑ i : Fin 3, U i x y) = (∑ i : Fin 3, α i) * B.scaleDown δ x y := by
      simp only [U, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [hsum_eq, hα_sum, zero_mul]
  · have hsingle : ∀ i : Fin 3,
        (∑ E ∈ (H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 (V i)))) (U i) /
            (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1))) ≤
          -(score i * (α i) ^ k) * (δ : ℝ) ^ k +
            (δ : ℝ) ^ (k + 1) *
              ∑ E ∈ ((H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card)) \
                  (H i).nonAcyclicEdgeSubsets k,
                1 / (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1)) := by
      intro i
      refine (sum_expansion_single_color_le (H i) hk3 hk_odd (hle i) (hp_pos i)
        (hα_abs_le1 i) (hH i) δ).trans_eq ?_
      dsimp only [score]
      ring
    have hsum_le : (∑ i : Fin 3,
        ∑ E ∈ (H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
          kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 (V i)))) (U i) /
            (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1))) ≤
        (∑ i : Fin 3, -(score i * (α i) ^ k)) * (δ : ℝ) ^ k + M * (δ : ℝ) ^ (k + 1) := by
      refine (Finset.sum_le_sum fun i _ ↦ hsingle i).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      change (δ : ℝ) ^ (k + 1) * M = M * (δ : ℝ) ^ (k + 1)
      ring
    have hcoeff_le : (∑ i : Fin 3, -(score i * (α i) ^ k)) ≤ -D := by
      have hterm_le : ∀ i ∈ Finset.univ.erase i₀,
          -(score i * (α i) ^ k) ≤ score i₀ * c ^ k := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hαi : α i = -c := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
        have hpow : (-c) ^ k = -(c ^ k) := hk_odd.neg_pow c
        have hs : score i ≤ score i₀ := hi₀ i (Finset.mem_univ _)
        have hc_nonneg : 0 ≤ c ^ k := pow_nonneg hc_pos.le k
        rw [hαi, hpow]
        nlinarith only [hs, hc_nonneg]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ -(score i * (α i) ^ k))
        (Finset.mem_univ i₀)
      have hcard : (Finset.univ.erase i₀).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      have hrest_le : ∑ i ∈ Finset.univ.erase i₀, -(score i * (α i) ^ k) ≤
          2 * (score i₀ * c ^ k) := by
        refine (Finset.sum_le_sum hterm_le).trans_eq ?_
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
      have hi₀_val : -(score i₀ * (α i₀) ^ k) = -(score i₀ * (2 * c) ^ k) := by
        simp only [α, ↓reduceIte]
      rw [← hsplit, hi₀_val]
      refine (add_le_add le_rfl hrest_le).trans_eq ?_
      dsimp only [D]
      ring
    have hδ_pow_nonneg : 0 ≤ (δ : ℝ) ^ k := pow_nonneg δ.2.1 _
    have hMδ : M * (δ : ℝ) < D := by
      have hδ_le : (δ : ℝ) ≤ D / (2 * (M + 1)) := min_le_right _ _
      calc M * (δ : ℝ) ≤ M * (D / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hδ_le hM_nonneg
        _ < (M + 1) * (D / (2 * (M + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hD_pos h2M1_pos)
        _ = D / 2 := by field_simp [hM1_pos.ne']
        _ < D := half_lt_self hD_pos
    have hexp_le : (∑ i : Fin 3, -(score i * (α i) ^ k)) * (δ : ℝ) ^ k +
        M * (δ : ℝ) ^ (k + 1) ≤ (δ : ℝ) ^ k * (M * (δ : ℝ) - D) := by
      calc (∑ i : Fin 3, -(score i * (α i) ^ k)) * (δ : ℝ) ^ k + M * (δ : ℝ) ^ (k + 1)
          ≤ -D * (δ : ℝ) ^ k + M * (δ : ℝ) ^ (k + 1) :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff_le hδ_pow_nonneg) le_rfl
        _ = (δ : ℝ) ^ k * (M * (δ : ℝ) - D) := by rw [pow_succ']; ring
    have hneg : (δ : ℝ) ^ k * (M * (δ : ℝ) - D) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hδ₀_pos k) (sub_neg.mpr hMδ)
    exact hsum_le.trans_lt (hexp_le.trans_lt hneg)

/-- **3-colour odd minimal girth obstruction (`th:GirthKCol`)**: if `H₀, H₁, H₂` have finite odd
minimal extended girth `k` and `p₀, p₁, p₂ > 0` satisfy `p₀ + p₁ + p₂ = 1`, then
`(H₀, H₁, H₂)` is not `(p₀, p₁, p₂)`-common. -/
theorem not_isCommonTuple_three_of_odd_min_girth
    {V : Fin 3 → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    {p : Fin 3 → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {k : ℕ} (hk_odd : Odd k) (hle : ∀ i, (k : ℕ∞) ≤ (H i).egirth) (hex : ∃ i, (H i).egirth = k) :
    ¬ IsCommonTuple H p := by
  intro hcomm
  rw [isCommonTuple_def] at hcomm
  rcases hcomm with ⟨-, -, -, hH, hle_comm⟩
  obtain ⟨U, -, hUbdd, hUsum, hUneg⟩ :=
    local_odd_girth_three_col_obstruction H hH hp_pos hp_sum one_pos hk_odd hle hex
  let W : Fin 3 → Graphon I (volume : Measure I) := fun i ↦
    ⟨SymmKernel.const (volume : Measure I) (p i) + U i, fun x y ↦ by
      change (SymmKernel.const (volume : Measure I) (p i) + U i) x y ∈ Set.Icc 0 1
      simp only [SymmKernel.coe_add, Pi.add_apply, SymmKernel.const_apply]
      exact ⟨by linarith [(hUbdd i x y).1], by linarith [(hUbdd i x y).2]⟩⟩
  have hW_eq : ∀ i, (W i).toSymmKernel = SymmKernel.const (volume : Measure I) (p i) + U i :=
    fun _ ↦ rfl
  have hWsum : ∀ x y : I, ∑ i : Fin 3, W i x y = 1 := fun x y ↦ by
    have hpt : (∑ i : Fin 3, W i x y) = (∑ i : Fin 3, p i) + ∑ i : Fin 3, U i x y := by
      simp only [W, Graphon.coe_mk, SymmKernel.coe_add, Pi.add_apply, SymmKernel.const_apply,
        Finset.sum_add_distrib]
    rw [hpt, hp_sum, hUsum x y, add_zero]
  have hle_comm := hle_comm W hWsum
  have hexp : ∀ i : Fin 3,
      homDensity (H i) (W i) / (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1)) =
        p i / ((H i).edgeFinset.card : ℝ) + (U i).meanDegree +
          ∑ E ∈ (H i).edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
            kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 (V i)))) (U i) /
              (((H i).edgeFinset.card : ℝ) * p i ^ (E.card - 1)) :=
    fun i ↦ homDensity_div_eq_add_sum_ge_two (H i) (hp_pos i).ne' (hH i) (W i) (U i) (hW_eq i)
  have hmean_sum : ∑ i : Fin 3, (U i).meanDegree = 0 := by
    simp_rw [SymmKernel.meanDegree_def]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (U i).integrable_degree]
    have hdeg_zero : (fun x : I ↦ ∑ i : Fin 3, (U i).degree x) = fun _ ↦ (0 : ℝ) := by
      ext x
      simp_rw [SymmKernel.degree_def]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (U i).integrable_slice x]
      have hslice : (fun y : I ↦ ∑ i : Fin 3, U i x y) = fun _ ↦ (0 : ℝ) := by
        ext y
        exact hUsum x y
      rw [hslice, integral_zero]
    rw [hdeg_zero, integral_zero]
  simp_rw [hexp, Finset.sum_add_distrib] at hle_comm
  rw [hmean_sum, add_zero] at hle_comm
  linarith only [hle_comm, hUneg]

private lemma not_isCommonTuple_of_odd_min_girth_add_three (m : ℕ)
    {V : Fin (m + 3) → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    {p : Fin (m + 3) → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {g : ℕ} (hg_odd : Odd g)
    (hle : ∀ i : Fin 3, (g : ℕ∞) ≤ (H (Fin.castLE (by omega) i)).egirth)
    (hex : ∃ i : Fin 3, (H (Fin.castLE (by omega) i)).egirth = g) :
    ¬ IsCommonTuple H p := by
  induction m with
  | zero =>
    exact not_isCommonTuple_three_of_odd_min_girth H hp_pos hp_sum hg_odd hle hex
  | succ m ih =>
    let qLast : ℝ := p (Fin.last (m + 3))
    have hq0 : 0 < qLast := hp_pos (Fin.last (m + 3))
    have hsum_split : (∑ i : Fin (m + 3), p i.castSucc) + qLast = 1 := by
      simpa only [Fin.sum_univ_castSucc] using hp_sum
    have hcast_pos : 0 < ∑ i : Fin (m + 3), p i.castSucc :=
      Finset.sum_pos (fun i _ ↦ hp_pos i.castSucc) ⟨0, Finset.mem_univ _⟩
    have h1q_pos : 0 < 1 - qLast := by linarith only [hsum_split, hcast_pos]
    have hq1 : qLast < 1 := sub_pos.mp h1q_pos
    let p' : Fin (m + 3) → ℝ := fun i ↦ p i.castSucc / (1 - qLast)
    have hp'_pos : ∀ i : Fin (m + 3), 0 < p' i := fun i ↦ div_pos (hp_pos i.castSucc) h1q_pos
    have hp'_sum : ∑ i : Fin (m + 3), p' i = 1 := by
      dsimp only [p']
      rw [← Finset.sum_div, show ∑ i : Fin (m + 3), p i.castSucc = 1 - qLast by linarith,
        div_self h1q_pos.ne']
    have hnot_pre : ¬ IsCommonTuple (fun i : Fin (m + 3) ↦ H i.castSucc) p' :=
      ih (fun i ↦ H i.castSucc) hp'_pos hp'_sum hle hex
    have hp_snoc : p = Fin.snoc (fun i ↦ (1 - qLast) * p' i) qLast := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [qLast]
      · simp only [Fin.snoc_castSucc, p']
        field_simp [h1q_pos.ne']
    rw [hp_snoc]
    exact not_isCommonTuple_succ_of_not_isCommonTuple (by omega : 2 ≤ m + 3) H hp'_pos hp'_sum
      hq0 hq1 hnot_pre

/-- **General `k`-colour odd minimal girth obstruction (`common1.tex:1363`)**: if `3 ≤ k`,
`p : Fin k → ℝ` are positive weights summing to `1`, and the first three graphs `H 0, H 1, H 2`
have finite odd minimal extended girth `g`, then `H` is not `p`-common. -/
theorem not_isCommonTuple_of_odd_min_girth_prefix
    {k : ℕ} (hk : 3 ≤ k) {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {g : ℕ} (hg_odd : Odd g)
    (hle : ∀ i : Fin 3, (g : ℕ∞) ≤ (H (Fin.castLE hk i)).egirth)
    (hex : ∃ i : Fin 3, (H (Fin.castLE hk i)).egirth = g) :
    ¬ IsCommonTuple H p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact not_isCommonTuple_of_odd_min_girth_add_three m H hp_pos hp_sum hg_odd hle hex

/-- Reindexing colours by a permutation preserves `IsCommonTuple`. -/
theorem isCommonTuple_comp_equiv {k : ℕ} (e : Fin k ≃ Fin k)
    {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj] (p : Fin k → ℝ) :
    IsCommonTuple (fun i ↦ H (e i)) (fun i ↦ p (e i)) ↔ IsCommonTuple H p := by
  rw [isCommonTuple_def, isCommonTuple_def]
  have hpos : (∀ i, 0 < p (e i)) ↔ ∀ i, 0 < p i := e.forall_congr_right (q := fun i ↦ 0 < p i)
  have hsum : (∑ i, p (e i)) = ∑ i, p i := Equiv.sum_comp e p
  have hbot : (∀ i, H (e i) ≠ ⊥) ↔ ∀ i, H i ≠ ⊥ := e.forall_congr_right (q := fun i ↦ H i ≠ ⊥)
  have hLHS : (∑ i, p (e i) / ((H (e i)).edgeFinset.card : ℝ)) =
      ∑ i, p i / ((H i).edgeFinset.card : ℝ) :=
    Equiv.sum_comp e fun i ↦ p i / ((H i).edgeFinset.card : ℝ)
  constructor
  · rintro ⟨hk, hp, hs, hb, hW⟩
    refine ⟨hk, hpos.mp hp, hsum ▸ hs, hbot.mp hb, fun W hWsum ↦ ?_⟩
    have hWsum' : ∀ x y : I, ∑ i : Fin k, W (e i) x y = 1 := fun x y ↦
      (Equiv.sum_comp e fun i ↦ W i x y).trans (hWsum x y)
    have hle := hW (fun i ↦ W (e i)) hWsum'
    have hRHS : (∑ i, homDensity (H (e i)) (W (e i)) /
          (((H (e i)).edgeFinset.card : ℝ) * p (e i) ^ ((H (e i)).edgeFinset.card - 1))) =
        ∑ i, homDensity (H i) (W i) /
          (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1)) :=
      Equiv.sum_comp e fun i ↦ homDensity (H i) (W i) /
        (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1))
    rwa [hLHS, hRHS] at hle
  · rintro ⟨hk, hp, hs, hb, hW⟩
    refine ⟨hk, hpos.mpr hp, hsum.symm ▸ hs, hbot.mpr hb, fun W hWsum ↦ ?_⟩
    have hWsum' : ∀ x y : I, ∑ i : Fin k, W (e.symm i) x y = 1 := fun x y ↦ by
      have hcomp := Equiv.sum_comp e (fun i ↦ W (e.symm i) x y)
      simp only [Equiv.symm_apply_apply] at hcomp
      exact hcomp.symm.trans (hWsum x y)
    have hle := hW (fun i ↦ W (e.symm i)) hWsum'
    have hRHS : (∑ i, homDensity (H (e i)) (W i) /
          (((H (e i)).edgeFinset.card : ℝ) * p (e i) ^ ((H (e i)).edgeFinset.card - 1))) =
        ∑ i, homDensity (H i) (W (e.symm i)) /
          (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1)) := by
      have hcomp := Equiv.sum_comp e fun i ↦ homDensity (H i) (W (e.symm i)) /
        (((H i).edgeFinset.card : ℝ) * p i ^ ((H i).edgeFinset.card - 1))
      simp only [Equiv.symm_apply_apply] at hcomp
      exact hcomp
    rwa [← hLHS, ← hRHS] at hle

/-- **General `k`-colour odd minimal girth obstruction (`common1.tex:1363`)**: if `3 ≤ k`,
`p : Fin k → ℝ` are positive weights summing to `1`, and `H₀, …, Hₖ₋₁` have finite odd minimal
extended girth `g`, then `H` is not `p`-common. -/
theorem not_isCommonTuple_of_odd_min_girth
    {k : ℕ} (hk : 3 ≤ k) {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {g : ℕ} (hg_odd : Odd g) (hle : ∀ i, (g : ℕ∞) ≤ (H i).egirth) (hex : ∃ i, (H i).egirth = g) :
    ¬ IsCommonTuple H p := by
  obtain ⟨i_ex, hi_ex⟩ := hex
  let z : Fin k := ⟨0, by omega⟩
  let e : Fin k ≃ Fin k := Equiv.swap z i_ex
  have hnot : ¬ IsCommonTuple (fun i ↦ H (e i)) (fun i ↦ p (e i)) :=
    not_isCommonTuple_of_odd_min_girth_prefix hk (fun i ↦ H (e i))
      (fun i ↦ hp_pos (e i)) ((Equiv.sum_comp e p).trans hp_sum) hg_odd
      (fun i ↦ hle (e (Fin.castLE hk i)))
      ⟨0, by
        have h0 : Fin.castLE hk 0 = z := rfl
        have hswap : e z = i_ex := Equiv.swap_apply_left z i_ex
        rw [h0, hswap, hi_ex]⟩
  rwa [isCommonTuple_comp_equiv e H p] at hnot

end OddMinGirthObstructions

end Papers.arxiv_2208_02045
