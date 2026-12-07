module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06101.DualSzemerediTrotter
public import Papers.arxiv_2204_06101.SweepEquivalence

import PaperLib.Data.Set.DoubleCounting
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Proof of the Dirac–Goodman–Pollack Conjecture and Bounded-Multiplicity Extension

This module formalizes Section 1 (Statement `\mathrm{B}'`), Section 2 (Conjecture 2,
Theorems 8 and 9), and Section 3 of Adrian Dumitrescu, *"The Dirac–Goodman–Pollack Conjecture"*
(`arXiv:2204.06101v3`, *Discrete & Computational Geometry*, 2023):

- **Vertex-incidence handshake and quadratic pair-switch identities**:
  `Papers.arxiv_2204_06101.sum_ncard_vertices_inter_eq_sum_multiplicity` and
  `Papers.arxiv_2204_06101.choose_two_eq_sum_choose_two_multiplicity`.
- **Dyadic high-multiplicity switch bound**:
  `Papers.arxiv_2204_06101.dyadic_high_multiplicity_switches_le`, bounding the total number of
  pair switches at vertices of multiplicity at least $2^B$ using the dual Szemerédi–Trotter
  estimate (`Papers.arxiv_2204_06101.dual_szemeredi_trotter` /
  `Papers.arxiv_2204_06101.dual_szemeredi_trotter_sharp`).
- **Theorem 8, Conjecture 2, and Statement `\mathrm{B}'`**:
  - `Papers.arxiv_2204_06101.dirac_goodman_pollack_bound` and
    `Papers.arxiv_2204_06101.dirac_goodman_pollack_sequence_bound`: unconditional linear
    lower bounds with explicit constant $c = 1 / 4092$ under standard Lean axioms (`propext`,
    `Classical.choice`, `Quot.sound`).
  - `Papers.arxiv_2204_06101.dirac_goodman_pollack_sharp_845` and
    `Papers.arxiv_2204_06101.dirac_goodman_pollack_sequence_sharp_845`: headline sharp constant
    $c = 1 / 845$ for $n \ge 32000$ via Ackerman's $1 / 29$ Crossing Lemma bound
    (`PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber`).
  - `Papers.arxiv_2204_06101.DiracGoodmanPollackPseudolineConjecture`,
    `Papers.arxiv_2204_06101.diracGoodmanPollackPseudolineConjecture_holds`,
    `Papers.arxiv_2204_06101.DiracGoodmanPollackSequenceConjecture`, and
    `Papers.arxiv_2204_06101.diracGoodmanPollackSequenceConjecture_holds`.
- **Theorem 9**:
  `Papers.arxiv_2204_06101.dirac_goodman_pollack_extension` and
  `Papers.arxiv_2204_06101.dirac_goodman_pollack_sequence_extension`, proving unconditionally
  under standard Lean axioms that when every crossing involves at most $\delta n$ pseudolines
  ($0 < \delta < 1$), $\Omega(n)$ pseudolines / elements have $\Omega(n)$ crossings / local
  half-period.
-/

public section

namespace Papers.arxiv_2204_06101

/-! ### 1. Incidence Handshake and Quadratic Pair-Switch Identities -/

section IncidenceIdentities

private lemma ncard_pseudolineGraph_eq_multiplicity {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (p : EuclideanSpace ℝ (Fin 2)) :
    {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard =
      LineArrangement.multiplicity (pseudolineFamily f) p := by
  have himg : (fun i : Fin n ↦ pseudolineGraph (f i)) ''
      {i : Fin n | p ∈ pseudolineGraph (f i)} = {L ∈ pseudolineFamily f | p ∈ L} := by
    ext L
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_pseudolineFamily_iff]
    exact ⟨fun ⟨i, hpi, hL⟩ ↦ ⟨⟨i, hL⟩, hL ▸ hpi⟩, fun ⟨⟨i, hL⟩, hpL⟩ ↦ ⟨i, hL.symm ▸ hpL, hL⟩⟩
  rw [LineArrangement.multiplicity_def, ← himg,
    Set.ncard_image_of_injective _ hf.injective_pseudolineGraph]

/-- **Vertex-incidence handshake identity**: summing the number of crossing vertices along each
pseudoline `i : Fin n` equals the sum of vertex multiplicities across all vertices of
`pseudolineFamily f`. -/
theorem sum_ncard_vertices_inter_eq_sum_multiplicity
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    ∑ i : Fin n, (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard =
      ∑ p ∈ (hf.finite_vertices).toFinset, LineArrangement.multiplicity (pseudolineFamily f) p := by
  have hV := hf.finite_vertices
  have hdc := PaperLib.Set.finsum_ncard_rel_eq_finsum_ncard_rel hV (Set.finite_univ (α := Fin n))
    (fun p (i : Fin n) ↦ p ∈ pseudolineGraph (f i))
  have hdc' : (∑ᶠ p ∈ LineArrangement.vertices (pseudolineFamily f),
      {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard) =
      ∑ᶠ i ∈ (Set.univ : Set (Fin n)),
        {p ∈ LineArrangement.vertices (pseudolineFamily f) | p ∈ pseudolineGraph (f i)}.ncard := by
    simpa only [Set.mem_univ, true_and] using hdc
  have hlhs : (∑ᶠ p ∈ LineArrangement.vertices (pseudolineFamily f),
      {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard) =
      ∑ p ∈ hV.toFinset, LineArrangement.multiplicity (pseudolineFamily f) p := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hV]
    exact Finset.sum_congr rfl fun p _ ↦ ncard_pseudolineGraph_eq_multiplicity hf p
  have hrhs : (∑ᶠ i ∈ (Set.univ : Set (Fin n)),
      {p ∈ LineArrangement.vertices (pseudolineFamily f) | p ∈ pseudolineGraph (f i)}.ncard) =
      ∑ i : Fin n,
        (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.finite_univ (α := Fin n)),
      Set.Finite.toFinset_univ]
    rfl
  rw [← hlhs, ← hrhs, hdc']

/-- **Quadratic pair-switch identity**: since every pair of distinct pseudolines crosses at a
unique vertex, $\binom{n}{2}$ equals the sum of $\binom{\mathrm{mult}(p)}{2}$ over all crossing
vertices `p`. -/
theorem choose_two_eq_sum_choose_two_multiplicity
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) :
    n.choose 2 =
      ∑ p ∈ (hf.finite_vertices).toFinset,
        (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 := by
  have hid := LineArrangement.choose_two_ncard_eq_finsum_choose_two_multiplicity
    (finite_pseudolineFamily f) hf.isLineArrangement
  rwa [hf.ncard_pseudolineFamily, finsum_mem_eq_finite_toFinset_sum _ hf.finite_vertices] at hid

end IncidenceIdentities

/-! ### 2. Dyadic High-Multiplicity Switch Bound -/

section DyadicBound

private lemma sum_range_two_pow_eq (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 : ℝ) ^ j = (2 : ℝ) ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_Icc_two_pow_le (B M : ℕ) :
    ∑ j ∈ Finset.Icc B M, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ M := by
  have hsub : Finset.Icc B M ⊆ Finset.range (M + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  have hle : ∑ j ∈ Finset.Icc B M, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [sum_range_two_pow_eq, pow_succ] at hle
  linarith

private lemma sum_range_half_pow_le (K : ℕ) :
    ∑ d ∈ Finset.range K, (1 / 2 : ℝ) ^ d ≤ 2 := by
  suffices h : ∑ d ∈ Finset.range K, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ K by
    have hnonneg : 0 ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
    linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_Icc_half_pow_le {B M : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M) :
    ∑ j ∈ Finset.Icc B M, (1 / 2 : ℝ) ^ j ≤ 1 / (2 : ℝ) ^ (B - 1) := by
  have himg : Finset.Icc B M = (Finset.range (M + 1 - B)).image (fun d ↦ B + d) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j - B, by omega, by omega⟩, ?_⟩
    rintro ⟨d, hd, rfl⟩
    omega
  rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hfactor : ∀ d ∈ Finset.range (M + 1 - B),
      (1 / 2 : ℝ) ^ (B + d) = (1 / 2 : ℝ) ^ B * (1 / 2 : ℝ) ^ d := fun d _ ↦ pow_add _ B d
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have h1 : (1 / 2 : ℝ) ^ B * ∑ d ∈ Finset.range (M + 1 - B), (1 / 2 : ℝ) ^ d ≤
      (1 / 2 : ℝ) ^ B * 2 :=
    mul_le_mul_of_nonneg_left (sum_range_half_pow_le _) (by positivity)
  have h2 : (1 / 2 : ℝ) ^ B * 2 = 1 / (2 : ℝ) ^ (B - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0) with ⟨B', rfl⟩
    simp only [Nat.succ_sub_one, pow_succ, one_div, inv_pow]
    have hne : (2 : ℝ) ^ B' ≠ 0 := pow_ne_zero B' (by norm_num)
    field_simp [hne]
  linarith

private lemma choose_two_real_le_two_mul_sq {m j : ℕ} (hm : m < 2 ^ (j + 1)) :
    ((m.choose 2 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ j) ^ 2 := by
  have hnat : m * (m - 1) ≤ 2 * (2 * (2 ^ j) ^ 2) := by
    have hm1 : m ≤ 2 ^ (j + 1) := le_of_lt hm
    have hm2 : m - 1 ≤ 2 ^ (j + 1) := by omega
    calc m * (m - 1) ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := Nat.mul_le_mul hm1 hm2
      _ = 2 * (2 * (2 ^ j) ^ 2) := by rw [pow_succ]; ring
  have hdiv : m.choose 2 ≤ 2 * (2 ^ j) ^ 2 := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_of_le_mul hnat
  exact_mod_cast hdiv

private lemma choose_two_le_pred_mul_of_le {m K : ℕ} (hm : m ≤ 2 * K + 1) :
    m.choose 2 ≤ K * m := by
  rw [Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ?_
  calc m * (m - 1) ≤ m * (2 * K) := Nat.mul_le_mul_left m (by omega)
    _ = 2 * (K * m) := by ring

/-- **Dyadic bucket switch bound**: for `3 ≤ B`, `0 ≤ c₁`, `0 ≤ c₂`, `0 < C`, if every vertex has
multiplicity at most `n - 1` and strictly less than `C * n`, and every `2 ^ B ≤ k ≤ n - 1` satisfies
the dual Szemerédi–Trotter bound `(richVertexCount f k : ℝ) ≤ c₁ * n / k + c₂ * n^2 / k^3`, then
the total number of pair switches at vertices of multiplicity `≥ 2 ^ B` is at most
`(4 * c₁ * C + 2 * c₂ / 2 ^ (B - 1)) * n ^ 2`. -/
theorem dyadic_high_multiplicity_switches_le
    {n B : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f)
    {c₁ c₂ C : ℝ} (hB : 3 ≤ B) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hC : 0 < C)
    (hnot_all : ∀ p ∈ LineArrangement.vertices (pseudolineFamily f),
      LineArrangement.multiplicity (pseudolineFamily f) p ≤ n - 1)
    (hrich : ∀ k : ℕ, 2 ^ B ≤ k → k ≤ n - 1 →
      (richVertexCount f k : ℝ) ≤ c₁ * (n : ℝ) / (k : ℝ) + c₂ * (n : ℝ) ^ 2 / (k : ℝ) ^ 3)
    (hmax : ∀ p ∈ LineArrangement.vertices (pseudolineFamily f),
      (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) < C * (n : ℝ)) :
    ((∑ p ∈ (hf.finite_vertices).toFinset.filter
        (fun p ↦ 2 ^ B ≤ LineArrangement.multiplicity (pseudolineFamily f) p),
      (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
      (4 * c₁ * C + 2 * c₂ / (2 : ℝ) ^ (B - 1)) * (n : ℝ) ^ 2 := by
  classical
  let S := (hf.finite_vertices).toFinset.filter
    (fun p ↦ 2 ^ B ≤ LineArrangement.multiplicity (pseudolineFamily f) p)
  by_cases hS : S.Nonempty
  · set M : ℕ := S.sup (fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p))
    obtain ⟨p_max, hp_max_mem, hM_eq⟩ := Finset.exists_max_image S
      (fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p)) hS
    have hM_val : M = Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p_max) := by
      refine le_antisymm ?_
        (Finset.le_sup
          (f := fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p))
          hp_max_mem)
      exact Finset.sup_le fun p hp ↦ hM_eq p hp
    have hp_max_V : p_max ∈ LineArrangement.vertices (pseudolineFamily f) :=
      (hf.finite_vertices).mem_toFinset.mp (Finset.mem_filter.mp hp_max_mem).1
    have hp_max_ge : 2 ^ B ≤ LineArrangement.multiplicity (pseudolineFamily f) p_max :=
      (Finset.mem_filter.mp hp_max_mem).2
    have hBM : B ≤ M := by
      rw [hM_val]
      exact Nat.le_log_of_pow_le (by norm_num) hp_max_ge
    have hp_max_ne0 : LineArrangement.multiplicity (pseudolineFamily f) p_max ≠ 0 := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      omega
    have hpowM_le_max : 2 ^ M ≤ LineArrangement.multiplicity (pseudolineFamily f) p_max := by
      rw [hM_val]
      exact Nat.pow_log_le_self 2 hp_max_ne0
    have hpowM_lt_Cn : (2 : ℝ) ^ M < C * (n : ℝ) := by
      have h1 : ((2 ^ M : ℕ) : ℝ) ≤ (LineArrangement.multiplicity (pseudolineFamily f) p_max : ℝ) :=
        by exact_mod_cast hpowM_le_max
      push_cast at h1
      exact h1.trans_lt (hmax p_max hp_max_V)
    have hmaps : ∀ p ∈ S,
        Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p) ∈ Finset.Icc B M := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨Nat.le_log_of_pow_le (by norm_num) (Finset.mem_filter.mp hp).2,
        Finset.le_sup
          (f := fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p)) hp⟩
    have hpart : ∑ p ∈ S, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 =
        ∑ j ∈ Finset.Icc B M,
          ∑ p ∈ S.filter
            (fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p) = j),
            (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hbucket : ∀ j ∈ Finset.Icc B M,
        ((∑ p ∈ S.filter
            (fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p) = j),
          (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          2 * c₁ * (n : ℝ) * (2 : ℝ) ^ j + 2 * c₂ * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      let Sj := S.filter
        (fun p ↦ Nat.log 2 (LineArrangement.multiplicity (pseudolineFamily f) p) = j)
      have hSj_sub : Sj ⊆ (hf.finite_richVertices (2 ^ j)).toFinset := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hlog := (Finset.mem_filter.mp hp).2
        have hpV : p ∈ LineArrangement.vertices (pseudolineFamily f) :=
          (hf.finite_vertices).mem_toFinset.mp (Finset.mem_filter.mp hpS).1
        have hne0 : LineArrangement.multiplicity (pseudolineFamily f) p ≠ 0 := by
          have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
          have := (Finset.mem_filter.mp hpS).2
          omega
        rw [(hf.finite_richVertices (2 ^ j)).mem_toFinset, mem_richVertices_iff]
        refine ⟨hpV, ?_⟩
        rw [← hlog]
        exact Nat.pow_log_le_self 2 hne0
      have hcard_le : (Sj.card : ℝ) ≤ (richVertexCount f (2 ^ j) : ℝ) := by
        have hc : Sj.card ≤ richVertexCount f (2 ^ j) := by
          rw [richVertexCount_def, Set.ncard_eq_toFinset_card _ (hf.finite_richVertices (2 ^ j))]
          exact Finset.card_le_card hSj_sub
        exact_mod_cast hc
      have hterm_le : ∀ p ∈ Sj,
          ((LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℝ) ≤
            2 * ((2 : ℝ) ^ j) ^ 2 := by
        intro p hp
        have hlog := (Finset.mem_filter.mp hp).2
        have hlt : LineArrangement.multiplicity (pseudolineFamily f) p < 2 ^ (j + 1) := by
          rw [← hlog]
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        exact choose_two_real_le_two_mul_sq hlt
      have hsum_j :
          ((∑ p ∈ Sj, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
            (Sj.card : ℝ) * (2 * ((2 : ℝ) ^ j) ^ 2) := by
        push_cast
        calc ∑ p ∈ Sj, ((LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℝ) ≤
              ∑ _ ∈ Sj, (2 * ((2 : ℝ) ^ j) ^ 2) := Finset.sum_le_sum hterm_le
          _ = (Sj.card : ℝ) * (2 * ((2 : ℝ) ^ j) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h2j_ge : 2 ^ B ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
      have h2j_le : 2 ^ j ≤ n - 1 := by
        have hpow_le : 2 ^ j ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hj.2
        exact hpow_le.trans (hpowM_le_max.trans (hnot_all p_max hp_max_V))
      have hst := hrich (2 ^ j) h2j_ge h2j_le
      push_cast at hst
      have hmul := mul_le_mul_of_nonneg_right (hcard_le.trans hst)
        (show 0 ≤ 2 * ((2 : ℝ) ^ j) ^ 2 by positivity)
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have halg : (c₁ * (n : ℝ) / (2 : ℝ) ^ j + c₂ * (n : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 3) *
          (2 * ((2 : ℝ) ^ j) ^ 2) =
          2 * c₁ * (n : ℝ) * (2 : ℝ) ^ j + 2 * c₂ * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]
        field_simp [h2j_ne]
      linarith
    have htotal :
        ((∑ p ∈ S, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.Icc B M,
            (2 * c₁ * (n : ℝ) * (2 : ℝ) ^ j + 2 * c₂ * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) := by
      rw [hpart, Nat.cast_sum]
      exact Finset.sum_le_sum hbucket
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htotal
    have hsum1 : 2 * c₁ * (n : ℝ) * ∑ j ∈ Finset.Icc B M, (2 : ℝ) ^ j ≤
        4 * c₁ * C * (n : ℝ) ^ 2 := by
      have h1 : 2 * c₁ * (n : ℝ) * ∑ j ∈ Finset.Icc B M, (2 : ℝ) ^ j ≤
          2 * c₁ * (n : ℝ) * (2 * (2 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left (sum_Icc_two_pow_le B M) (by positivity)
      have h2 : 2 * c₁ * (n : ℝ) * (2 * (2 : ℝ) ^ M) ≤
          2 * c₁ * (n : ℝ) * (2 * (C * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpowM_lt_Cn.le (by norm_num)) (by positivity)
      linarith [show 2 * c₁ * (n : ℝ) * (2 * (C * (n : ℝ))) = 4 * c₁ * C * (n : ℝ) ^ 2 by ring]
    have hsum2 : 2 * c₂ * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Icc B M, (1 / 2 : ℝ) ^ j ≤
        (2 * c₂ / (2 : ℝ) ^ (B - 1)) * (n : ℝ) ^ 2 := by
      have h1 : 2 * c₂ * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Icc B M, (1 / 2 : ℝ) ^ j ≤
          2 * c₂ * (n : ℝ) ^ 2 * (1 / (2 : ℝ) ^ (B - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le (by omega) hBM) (by positivity)
      linarith [show 2 * c₂ * (n : ℝ) ^ 2 * (1 / (2 : ℝ) ^ (B - 1)) =
        (2 * c₂ / (2 : ℝ) ^ (B - 1)) * (n : ℝ) ^ 2 by ring]
    linarith [show (4 * c₁ * C + 2 * c₂ / (2 : ℝ) ^ (B - 1)) * (n : ℝ) ^ 2 =
      4 * c₁ * C * (n : ℝ) ^ 2 + (2 * c₂ / (2 : ℝ) ^ (B - 1)) * (n : ℝ) ^ 2 by ring]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change ((∑ p ∈ S, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤ _
    rw [hS]
    simp only [Finset.sum_empty, Nat.cast_zero]
    positivity

end DyadicBound

/-! ### 3. Theorem 8, Conjecture 2, and Statement `\mathrm{B}'` -/

section MainTheorem

private lemma exists_notMem_pseudolineGraph_of_not_isPencil
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin n, p ∉ pseudolineGraph (f i) := by
  by_contra hall
  push Not at hall
  apply hf.not_isPencil
  rw [LineArrangement.isPencil_iff]
  refine ⟨p, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hall i

private lemma choose_two_real_ge_seven_sixteenths_sq {n : ℕ} (hn : 8 ≤ n) :
    (7 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) := by
  have hnat : 7 * n ^ 2 ≤ 16 * n.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 7 * n ^ 2 ≤ 8 * (n * (n - 1)) := by
      zify [show 1 ≤ n by omega]
      nlinarith
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    omega
  have hreal : (7 : ℝ) * (n : ℝ) ^ 2 ≤ 16 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

private lemma choose_two_real_ge_sharp_sq {n : ℕ} (hn : 32000 ≤ n) :
    (31999 / 64000 : ℝ) * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) := by
  have hnat : 31999 * n ^ 2 ≤ 64000 * n.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 31999 * n ^ 2 ≤ 32000 * (n * (n - 1)) := by
      zify [show 1 ≤ n by omega]
      nlinarith
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    omega
  have hreal : (31999 : ℝ) * (n : ℝ) ^ 2 ≤ 64000 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Theorem 8 (unconditional bound)**: for every nontrivial Euclidean
pseudoline arrangement `f` of `n` curves, there exists `i : Fin n` such that `pseudolineGraph (f i)`
contains at least `(1 / 4092) * n` crossing vertices, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem dirac_goodman_pollack_bound
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsNontrivialEuclideanArrangement f) :
    ∃ i : Fin n,
      (1 / 4092 : ℝ) * (n : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
  have hn3 := hf.three_le
  by_cases hn8 : n < 8
  · let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨i₀, ?_⟩
    have h2 : (2 : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i₀)).ncard : ℝ) := by
      exact_mod_cast hf.two_le_ncard_vertices_inter i₀
    have hn_le : (n : ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
    linarith
  · push Not at hn8
    by_cases hhigh : ∃ p ∈ LineArrangement.vertices (pseudolineFamily f),
        (1 / 3200 : ℝ) * (n : ℝ) ≤ (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ)
    · rcases hhigh with ⟨p, hpV, hpm⟩
      obtain ⟨i, hi⟩ := exists_notMem_pseudolineGraph_of_not_isPencil hf p
      refine ⟨i, ?_⟩
      have hobs : (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) ≤
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
        exact_mod_cast hf.1.multiplicity_le_ncard_vertices_inter hpV hi
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · push Not at hhigh
      classical
      let Vfin := (hf.1.finite_vertices).toFinset
      let Vhi := Vfin.filter
        (fun p ↦ 2 ^ 11 ≤ LineArrangement.multiplicity (pseudolineFamily f) p)
      let Vlo := Vfin.filter
        (fun p ↦ ¬ (2 ^ 11 ≤ LineArrangement.multiplicity (pseudolineFamily f) p))
      have hsplit_sw :
          ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) +
          ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) =
            (n.choose 2 : ℝ) := by
        norm_cast
        rw [Finset.sum_filter_add_sum_filter_not, ← choose_two_eq_sum_choose_two_multiplicity hf.1]
      have hhi_le :
          ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
            (4 * 5 * (1 / 3200 : ℝ) + 2 * (125 / 2) / (2 : ℝ) ^ (11 - 1)) * (n : ℝ) ^ 2 :=
        dyadic_high_multiplicity_switches_le hf.1 (B := 11) (c₁ := 5)
          (c₂ := 125 / 2) (C := 1 / 3200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun p _ ↦ by have := hf.multiplicity_add_one_le p; omega)
          (fun k hk hkn ↦ dual_szemeredi_trotter (by norm_num at hk; omega) hkn hf.1) hhigh
      have hlo_le :
          ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
            1023 * ∑ i : Fin n,
              ((LineArrangement.vertices (pseudolineFamily f) ∩
                pseudolineGraph (f i)).ncard : ℝ) := by
        have hnat1 :
            ∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 ≤
              ∑ p ∈ Vlo, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlt := (Finset.mem_filter.mp hp).2
          exact choose_two_le_pred_mul_of_le (by norm_num at hlt; omega)
        have hnat2 :
            ∑ p ∈ Vlo, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p ≤
              ∑ p ∈ Vfin, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hnat3 :
            ∑ p ∈ Vfin, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p =
              1023 * ∑ i : Fin n,
                (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
          rw [← Finset.mul_sum, sum_ncard_vertices_inter_eq_sum_multiplicity hf.1]
        have hnat := hnat1.trans (hnat2.trans_eq hnat3)
        exact_mod_cast hnat
      have hcho := choose_two_real_ge_seven_sixteenths_sq hn8
      have hsum_ge : (1583 / 5120 : ℝ) * (n : ℝ) ^ 2 ≤
          1023 * ∑ i : Fin n,
            ((LineArrangement.vertices (pseudolineFamily f) ∩
              pseudolineGraph (f i)).ncard : ℝ) := by
        rw [show (4 * 5 * (1 / 3200 : ℝ) + 2 * (125 / 2) / (2 : ℝ) ^ (11 - 1)) = 657 / 5120 by
          norm_num] at hhi_le
        linarith
      by_contra hall
      push Not at hall
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hlt_sum :
          ∑ i : Fin n,
            ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) <
            ∑ _ : Fin n, (1 / 4092 : ℝ) * (n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ hall i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
      have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      nlinarith

/-- **Statement $\mathrm{B}'$ (unconditional bound for allowable sequences)**: every nontrivial
allowable $n$-sequence `seq` has some element `i : Fin n` whose local sequence has half-period at
least `(1 / 4092) * n`, proved unconditionally under standard Lean axioms. -/
theorem dirac_goodman_pollack_sequence_bound
    {n : ℕ} {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (hnt : IsNontrivialSequence seq) :
    ∃ i : Fin n, (1 / 4092 : ℝ) * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ) :=
  dirac_goodman_pollack_sequence_of_pseudoline
    (fun _ hf ↦ dirac_goodman_pollack_bound hf) seq hseq hnt

/-- **Theorem 8 (sharp constant `1 / 845`)**: for every nontrivial Euclidean
pseudoline arrangement `f` of `n ≥ 32000` curves, there exists `i : Fin n` such that
`pseudolineGraph (f i)` contains at least `(1 / 845) * n` crossing vertices. -/
theorem dirac_goodman_pollack_sharp_845
    {n : ℕ} (hn : 32000 ≤ n) {f : Fin n → ℝ → ℝ}
    (hf : IsNontrivialEuclideanArrangement f) :
    ∃ i : Fin n,
      (1 / 845 : ℝ) * (n : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
  by_cases hhigh : ∃ p ∈ LineArrangement.vertices (pseudolineFamily f),
      (1 / 845 : ℝ) * (n : ℝ) ≤ (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ)
  · rcases hhigh with ⟨p, hpV, hpm⟩
    obtain ⟨i, hi⟩ := exists_notMem_pseudolineGraph_of_not_isPencil hf p
    refine ⟨i, ?_⟩
    have hobs : (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
      exact_mod_cast hf.1.multiplicity_le_ncard_vertices_inter hpV hi
    exact hpm.trans hobs
  · push Not at hhigh
    classical
    let Vfin := (hf.1.finite_vertices).toFinset
    let Vhi := Vfin.filter
      (fun p ↦ 2 ^ 8 ≤ LineArrangement.multiplicity (pseudolineFamily f) p)
    let Vlo := Vfin.filter
      (fun p ↦ ¬ (2 ^ 8 ≤ LineArrangement.multiplicity (pseudolineFamily f) p))
    have hsplit_sw :
        ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) +
        ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) =
          (n.choose 2 : ℝ) := by
      norm_cast
      rw [Finset.sum_filter_add_sum_filter_not, ← choose_two_eq_sum_choose_two_multiplicity hf.1]
    have hhi_le :
        ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          (4 * 14 * (1 / 845 : ℝ) + 2 * (1812 / 100) / (2 : ℝ) ^ (8 - 1)) * (n : ℝ) ^ 2 :=
      dyadic_high_multiplicity_switches_le hf.1 (B := 8) (c₁ := 14)
        (c₂ := 1812 / 100) (C := 1 / 845) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun p _ ↦ by have := hf.multiplicity_add_one_le p; omega)
        (fun k hk hkn ↦ dual_szemeredi_trotter_sharp (by norm_num at hk; omega) hkn hf.1) hhigh
    rw [show (4 * 14 * (1 / 845 : ℝ) + 2 * (1812 / 100) / (2 : ℝ) ^ (8 - 1)) = 94477 / 270400 by
      norm_num] at hhi_le
    have hlo_le :
        ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          127 * ∑ i : Fin n,
            ((LineArrangement.vertices (pseudolineFamily f) ∩
              pseudolineGraph (f i)).ncard : ℝ) := by
      have hnat1 :
          ∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 ≤
            ∑ p ∈ Vlo, 127 * LineArrangement.multiplicity (pseudolineFamily f) p := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlt := (Finset.mem_filter.mp hp).2
        exact choose_two_le_pred_mul_of_le (by norm_num at hlt; omega)
      have hnat2 :
          ∑ p ∈ Vlo, 127 * LineArrangement.multiplicity (pseudolineFamily f) p ≤
            ∑ p ∈ Vfin, 127 * LineArrangement.multiplicity (pseudolineFamily f) p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hnat3 :
          ∑ p ∈ Vfin, 127 * LineArrangement.multiplicity (pseudolineFamily f) p =
            127 * ∑ i : Fin n,
              (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
        rw [← Finset.mul_sum, sum_ncard_vertices_inter_eq_sum_multiplicity hf.1]
      have hnat := hnat1.trans (hnat2.trans_eq hnat3)
      exact_mod_cast hnat
    have hcho := choose_two_real_ge_sharp_sq hn
    by_contra hall
    push Not at hall
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt_sum :
        ∑ i : Fin n,
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) <
          ∑ _ : Fin n, (1 / 845 : ℝ) * (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ hall i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    nlinarith

/-- **Statement $\mathrm{B}'$ (sharp constant `1 / 845` for allowable sequences)**: for every
nontrivial allowable $n$-sequence `seq` with `32000 ≤ n`, there exists `i : Fin n` such that
`(1 / 845) * n ≤ localHalfPeriod seq i`. -/
theorem dirac_goodman_pollack_sequence_sharp_845
    {n : ℕ} (hn : 32000 ≤ n) {seq : List (Equiv.Perm (Fin n))}
    (hseq : IsAllowableSequence seq) (hnt : IsNontrivialSequence seq) :
    ∃ i : Fin n, (1 / 845 : ℝ) * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ) := by
  obtain ⟨i, hi⟩ := dirac_goodman_pollack_sharp_845 hn
    (isNontrivialEuclideanArrangement_wiringDiagram hseq hnt)
  rw [ncard_vertices_inter_wiringDiagram hseq i] at hi
  exact ⟨i, hi⟩

/-- **Conjecture 2 (Dirac–Goodman–Pollack conjecture for pseudolines)**:
there exists a universal constant $c > 0$ such that every nontrivial Euclidean arrangement of $n$
pseudolines contains a pseudoline incident to at least $c n$ crossing vertices. -/
@[expose] def DiracGoodmanPollackPseudolineConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (f : Fin n → ℝ → ℝ),
    IsNontrivialEuclideanArrangement f →
    ∃ i : Fin n,
      c * (n : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ)

/-- Definitional unfolding of `DiracGoodmanPollackPseudolineConjecture`. -/
lemma diracGoodmanPollackPseudolineConjecture_def :
    DiracGoodmanPollackPseudolineConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (f : Fin n → ℝ → ℝ),
        IsNontrivialEuclideanArrangement f →
        ∃ i : Fin n,
          c * (n : ℝ) ≤
            ((LineArrangement.vertices (pseudolineFamily f) ∩
              pseudolineGraph (f i)).ncard : ℝ)) := rfl

/-- Logical characterization of `DiracGoodmanPollackPseudolineConjecture`. -/
@[simp, grind =]
lemma diracGoodmanPollackPseudolineConjecture_iff :
    DiracGoodmanPollackPseudolineConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (f : Fin n → ℝ → ℝ),
        IsNontrivialEuclideanArrangement f →
        ∃ i : Fin n,
          c * (n : ℝ) ≤
            ((LineArrangement.vertices (pseudolineFamily f) ∩
              pseudolineGraph (f i)).ncard : ℝ) := Iff.rfl

/-- **Confirmation of Conjecture 2**:
`DiracGoodmanPollackPseudolineConjecture` holds unconditionally under standard Lean axioms (with
explicit constant $c = 1 / 4092$). -/
theorem diracGoodmanPollackPseudolineConjecture_holds :
    DiracGoodmanPollackPseudolineConjecture :=
  ⟨1 / 4092, by norm_num, fun _ hf ↦ dirac_goodman_pollack_bound hf⟩

/-- **Statement $\mathrm{B}'$ (Goodman–Pollack combinatorial Dirac conjecture for allowable
sequences)**: there exists a universal constant $c > 0$ such that every nontrivial allowable
$n$-sequence `seq` has some element `i : Fin n` whose local sequence has half-period at least
$c n$. -/
@[expose] def DiracGoodmanPollackSequenceConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (seq : List (Equiv.Perm (Fin n))),
    IsAllowableSequence seq → IsNontrivialSequence seq →
    ∃ i : Fin n, c * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ)

/-- Definitional unfolding of `DiracGoodmanPollackSequenceConjecture`. -/
lemma diracGoodmanPollackSequenceConjecture_def :
    DiracGoodmanPollackSequenceConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (seq : List (Equiv.Perm (Fin n))),
        IsAllowableSequence seq → IsNontrivialSequence seq →
        ∃ i : Fin n, c * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ)) := rfl

/-- Logical characterization of `DiracGoodmanPollackSequenceConjecture`. -/
@[simp, grind =]
lemma diracGoodmanPollackSequenceConjecture_iff :
    DiracGoodmanPollackSequenceConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (seq : List (Equiv.Perm (Fin n))),
        IsAllowableSequence seq → IsNontrivialSequence seq →
        ∃ i : Fin n, c * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ) := Iff.rfl

/-- **Confirmation of Statement $\mathrm{B}'$**: `DiracGoodmanPollackSequenceConjecture` holds
unconditionally under standard Lean axioms (with explicit constant $c = 1 / 4092$). -/
theorem diracGoodmanPollackSequenceConjecture_holds :
    DiracGoodmanPollackSequenceConjecture :=
  ⟨1 / 4092, by norm_num, fun _ hseq hnt ↦ dirac_goodman_pollack_sequence_bound hseq hnt⟩

end MainTheorem

/-! ### 4. Theorem 9 for Bounded-Multiplicity Arrangements and Sequences
-/

section BoundedMultiplicityExtension

/-- **Theorem 9 (pseudoline formulation)**: for every constant
`0 < δ < 1`, there exist positive constants `c₁, c₂ > 0` and `N₀ : ℕ` such that for every `n ≥ N₀`
and every Euclidean pseudoline arrangement `f` of `n` curves in which every crossing vertex has
multiplicity at most `δ * n`, at least `c₁ * n` pseudolines are each incident to at least `c₂ * n`
crossing vertices, proved unconditionally under standard Lean axioms. -/
theorem dirac_goodman_pollack_extension {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {f : Fin n → ℝ → ℝ},
        IsEuclideanPseudolineArrangement f →
        (∀ p ∈ LineArrangement.vertices (pseudolineFamily f),
          (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) ≤ δ * (n : ℝ)) →
        c₁ * (n : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦
            c₂ * (n : ℝ) ≤
              ((LineArrangement.vertices (pseudolineFamily f) ∩
                pseudolineGraph (f i)).ncard : ℝ)).card : ℝ) := by
  let c : ℝ := min δ (1 / 160)
  let c₂ : ℝ := min c (1 / 10912)
  let c₁ : ℝ := min (1 - δ) (1 / 10912)
  have hc_pos : 0 < c := lt_min hδ0 (by norm_num)
  have hc_le_δ : c ≤ δ := min_le_left _ _
  have hc_le_160 : c ≤ 1 / 160 := min_le_right _ _
  have hc₂_pos : 0 < c₂ := lt_min hc_pos (by norm_num)
  have hc₂_le_c : c₂ ≤ c := min_le_left _ _
  have hc₂_le_const : c₂ ≤ 1 / 10912 := min_le_right _ _
  have hc₁_pos : 0 < c₁ := lt_min (by linarith) (by norm_num)
  have hc₁_le_δ : c₁ ≤ 1 - δ := min_le_left _ _
  have hc₁_le_const : c₁ ≤ 1 / 10912 := min_le_right _ _
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, 8, fun {n} hn {f} hf hδ ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let G := Finset.univ.filter fun i : Fin n ↦
    c₂ * (n : ℝ) ≤
      ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ)
  change c₁ * (n : ℝ) ≤ (G.card : ℝ)
  by_cases hhigh : ∃ p ∈ LineArrangement.vertices (pseudolineFamily f),
      c * (n : ℝ) ≤ (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ)
  · rcases hhigh with ⟨p, hpV, hpm⟩
    let Snon := Finset.univ.filter fun i : Fin n ↦ p ∉ pseudolineGraph (f i)
    let Sinc := Finset.univ.filter fun i : Fin n ↦ p ∈ pseudolineGraph (f i)
    have hsub : Snon ⊆ G := by
      intro i hi
      have hnot : p ∉ pseudolineGraph (f i) := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hobs : (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) ≤
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
        exact_mod_cast hf.multiplicity_le_ncard_vertices_inter hpV hnot
      have hc₂_mul : c₂ * (n : ℝ) ≤ c * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc₂_le_c hn_pos.le
      linarith
    have hSinc_card : Sinc.card = LineArrangement.multiplicity (pseudolineFamily f) p := by
      rw [← ncard_pseudolineGraph_eq_multiplicity hf p,
        Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext i
      simp [Sinc]
    have hsum_card : Sinc.card + Snon.card = n := by
      have hfc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ p ∈ pseudolineGraph (f i))
      simpa [Sinc, Snon] using hfc
    have hSnon_real : (1 - δ) * (n : ℝ) ≤ (Snon.card : ℝ) := by
      have hsum_real : (Sinc.card : ℝ) + (Snon.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
      have hSinc_le : (Sinc.card : ℝ) ≤ δ * (n : ℝ) := by
        rw [hSinc_card]
        exact hδ p hpV
      linarith
    have hG_ge : (Snon.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hc₁_mul : c₁ * (n : ℝ) ≤ (1 - δ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc₁_le_δ hn_pos.le
    linarith
  · push Not at hhigh
    have hnot_all : ∀ p ∈ LineArrangement.vertices (pseudolineFamily f),
        LineArrangement.multiplicity (pseudolineFamily f) p ≤ n - 1 := by
      intro p hpV
      have hlt1 : (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) < 1 * (n : ℝ) := by
        have hltc := hhigh p hpV
        have hc1 : c < 1 := lt_of_le_of_lt hc_le_δ hδ1
        nlinarith
      have hlt_nat : LineArrangement.multiplicity (pseudolineFamily f) p < n := by
        exact_mod_cast (by linarith :
          (LineArrangement.multiplicity (pseudolineFamily f) p : ℝ) < (n : ℝ))
      omega
    let Vfin := (hf.finite_vertices).toFinset
    let Vhi := Vfin.filter
      (fun p ↦ 2 ^ 11 ≤ LineArrangement.multiplicity (pseudolineFamily f) p)
    let Vlo := Vfin.filter
      (fun p ↦ ¬ (2 ^ 11 ≤ LineArrangement.multiplicity (pseudolineFamily f) p))
    have hsplit_sw :
        ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) +
        ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) =
          (n.choose 2 : ℝ) := by
      norm_cast
      rw [Finset.sum_filter_add_sum_filter_not, ← choose_two_eq_sum_choose_two_multiplicity hf]
    have hhi_le :
        ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          (4 * 5 * c + 2 * (125 / 2 : ℝ) / (2 : ℝ) ^ (11 - 1)) * (n : ℝ) ^ 2 :=
      dyadic_high_multiplicity_switches_le hf (B := 11) (c₁ := 5)
        (c₂ := 125 / 2) (C := c) (by norm_num) (by norm_num) (by norm_num) hc_pos
        hnot_all (fun k hk hkn ↦ dual_szemeredi_trotter (by norm_num at hk; omega) hkn hf) hhigh
    have hhi_quarter :
        ((∑ p ∈ Vhi, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
      have hconst_le : 4 * 5 * c + 2 * (125 / 2 : ℝ) / (2 : ℝ) ^ (11 - 1) ≤ 1 / 4 := by linarith
      have hsq_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hlo_le :
        ((∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 : ℕ) : ℝ) ≤
          1023 * ∑ i : Fin n,
            ((LineArrangement.vertices (pseudolineFamily f) ∩
              pseudolineGraph (f i)).ncard : ℝ) := by
      have hnat1 :
          ∑ p ∈ Vlo, (LineArrangement.multiplicity (pseudolineFamily f) p).choose 2 ≤
            ∑ p ∈ Vlo, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlt := (Finset.mem_filter.mp hp).2
        exact choose_two_le_pred_mul_of_le (by norm_num at hlt; omega)
      have hnat2 :
          ∑ p ∈ Vlo, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p ≤
            ∑ p ∈ Vfin, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hnat3 :
          ∑ p ∈ Vfin, 1023 * LineArrangement.multiplicity (pseudolineFamily f) p =
            1023 * ∑ i : Fin n,
              (LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard := by
        rw [← Finset.mul_sum, sum_ncard_vertices_inter_eq_sum_multiplicity hf]
      have hnat := hnat1.trans (hnat2.trans_eq hnat3)
      exact_mod_cast hnat
    have hcho := choose_two_real_ge_seven_sixteenths_sq hn
    have hsum_ge : (3 / 16 : ℝ) * (n : ℝ) ^ 2 ≤
        1023 * ∑ i : Fin n,
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) := by
      linarith
    let Gc := Finset.univ.filter fun i : Fin n ↦
      ¬ (c₂ * (n : ℝ) ≤
        ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ))
    have hsum_split :
        ∑ i : Fin n,
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) ≤
          (G.card : ℝ) * (n : ℝ) + (n : ℝ) * (c₂ * (n : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin n ↦ c₂ * (n : ℝ) ≤
          ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ))]
      have hG_part :
          ∑ i ∈ G,
            ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) ≤
            (G.card : ℝ) * (n : ℝ) := by
        calc ∑ i ∈ G,
              ((LineArrangement.vertices (pseudolineFamily f) ∩
                pseudolineGraph (f i)).ncard : ℝ) ≤
              ∑ _ ∈ G, (n : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle : (LineArrangement.vertices (pseudolineFamily f) ∩
                    pseudolineGraph (f i)).ncard ≤ n :=
                  (hf.ncard_vertices_inter_le i).trans (Nat.sub_le n 1)
                exact_mod_cast hle
          _ = (G.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hGc_part :
          ∑ i ∈ Gc,
            ((LineArrangement.vertices (pseudolineFamily f) ∩ pseudolineGraph (f i)).ncard : ℝ) ≤
            (n : ℝ) * (c₂ * (n : ℝ)) := by
        have h1 :
            ∑ i ∈ Gc,
              ((LineArrangement.vertices (pseudolineFamily f) ∩
                pseudolineGraph (f i)).ncard : ℝ) ≤
              ∑ _ ∈ Gc, (c₂ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot := (Finset.mem_filter.mp hi).2
          linarith
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hGc_le_n : (Gc.card : ℝ) ≤ (n : ℝ) := by
          have hc : Gc.card ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
          exact_mod_cast hc
        exact h1.trans (mul_le_mul_of_nonneg_right hGc_le_n (by positivity))
      exact add_le_add hG_part hGc_part
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hG_final : (1 / 10912 : ℝ) * (n : ℝ) ≤ (G.card : ℝ) := by
      nlinarith
    have hc₁_mul : c₁ * (n : ℝ) ≤ (1 / 10912 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc₁_le_const hn_pos.le
    linarith

private lemma multiplicity_wiringDiagram_le_of_stepBlock_le
    {n : ℕ} {seq : List (Equiv.Perm (Fin n))} (hseq : IsAllowableSequence seq)
    {B : ℝ} (hB : ∀ p ∈ stepPairs seq, ∀ i : Fin n, ((stepBlock p.1 p.2 i).length : ℝ) ≤ B)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ LineArrangement.vertices (pseudolineFamily (wiringDiagram seq))) :
    (LineArrangement.multiplicity (pseudolineFamily (wiringDiagram seq)) ξ : ℝ) ≤ B := by
  classical
  let hf := isEuclideanPseudolineArrangement_wiringDiagram hseq
  rw [LineArrangement.mem_vertices_iff] at hξ
  rcases hξ with ⟨L₁, ⟨i, rfl⟩, L₂, ⟨j, rfl⟩, hne_L, hξi, hξj⟩
  have hij : i ≠ j :=
    fun h ↦ hne_L (congrArg (fun idx ↦ pseudolineGraph (wiringDiagram seq idx)) h)
  obtain ⟨k, ⟨hk1, hsw⟩, _⟩ := exists_unique_switch hseq hij
  have hξ_eq : ξ = hf.crossingPoint hij := hf.eq_crossingPoint_of_mem hij hξi hξj
  have hx_eq : ξ 0 = (k.1 : ℝ) + 1 / 2 := by
    rw [hξ_eq]
    exact crossingX_wiringDiagram_eq hseq hij k hsw
  have hsub : {r : Fin n | ξ ∈ pseudolineGraph (wiringDiagram seq r)} ⊆
      ↑(stepBlock seq[k.1] seq[k.1 + 1] i).toFinset := by
    intro r hξr
    rw [Finset.mem_coe, List.mem_toFinset, mem_stepBlock_iff]
    by_cases hri : r = i
    · exact Or.inl hri
    · refine Or.inr ?_
      have hir : i ≠ r := Ne.symm hri
      obtain ⟨k', ⟨_, hsw'⟩, huniq'⟩ := exists_unique_switch hseq hir
      have hx_eq' : ξ 0 = (k'.1 : ℝ) + 1 / 2 := by
        rw [hf.eq_crossingPoint_of_mem hir hξi hξr]
        exact crossingX_wiringDiagram_eq hseq hir k' hsw'
      have hk_eq : k' = k := by
        ext
        have hcast : (k'.1 : ℝ) = (k.1 : ℝ) := by linarith
        exact Nat.cast_injective hcast
      subst hk_eq
      exact hsw'
  have hpair_mem : (seq[k.1], seq[k.1 + 1]) ∈ stepPairs seq := by
    have hk_lt : k.1 < (seq.zip seq.tail).length := by
      have hk_hp : k.1 < seq.length - 1 := k.2
      simp only [List.length_zip, List.length_tail]
      omega
    have hget : (seq.zip seq.tail)[k.1]'hk_lt = (seq[k.1], seq[k.1 + 1]) := by
      simp [List.getElem_zip, List.getElem_tail]
    change (seq[k.1], seq[k.1 + 1]) ∈ seq.zip seq.tail
    rw [← hget]
    exact List.getElem_mem hk_lt
  have hcard_le : LineArrangement.multiplicity (pseudolineFamily (wiringDiagram seq)) ξ ≤
      (stepBlock seq[k.1] seq[k.1 + 1] i).length := by
    rw [← ncard_pseudolineGraph_eq_multiplicity hf ξ, Set.ncard_eq_toFinset_card']
    exact (Finset.card_le_card fun r hr ↦ by
      simpa using hsub ((Set.mem_toFinset).mp hr)).trans (List.toFinset_card_le _)
  exact (Nat.cast_le.mpr hcard_le).trans (hB _ hpair_mem i)

/-- **Theorem 9 (allowable-sequence formulation)**: for every constant
`0 < δ < 1`, there exist positive constants `c₁, c₂ > 0` and `N₀ : ℕ` such that for every `n ≥ N₀`
and every allowable $n$-sequence `seq` in which every reversed block has length at most `δ * n`, at
least `c₁ * n` elements `i : Fin n` satisfy `c₂ * n ≤ localHalfPeriod seq i`, proved
unconditionally under standard Lean axioms. -/
theorem dirac_goodman_pollack_sequence_extension {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ,
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {seq : List (Equiv.Perm (Fin n))},
        IsAllowableSequence seq →
        (∀ p ∈ stepPairs seq, ∀ i : Fin n, ((stepBlock p.1 p.2 i).length : ℝ) ≤ δ * (n : ℝ)) →
        c₁ * (n : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦
            c₂ * (n : ℝ) ≤ (localHalfPeriod seq i : ℝ)).card : ℝ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, N₀, hext⟩ := dirac_goodman_pollack_extension hδ0 hδ1
  refine ⟨c₁, c₂, hc₁, hc₂, N₀, fun {n} hn {seq} hseq hδ ↦ ?_⟩
  have hres := hext hn (isEuclideanPseudolineArrangement_wiringDiagram hseq)
    (fun ξ hξ ↦ multiplicity_wiringDiagram_le_of_stepBlock_le hseq hδ hξ)
  simpa only [ncard_vertices_inter_wiringDiagram hseq] using hres

end BoundedMultiplicityExtension

end Papers.arxiv_2204_06101

end
