module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021v2,
   https://arxiv.org/abs/2206.04021v2, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04021.AlgorithmInvariants
public import Papers.arxiv_2206_04021.Examples

/-!
# Fixed-Point Peeling Algorithm Characterization and Sum-of-Divisors Verification

This module formalizes the main characterization theorems and the sum-of-divisors concrete
verification from Section 3 (`main.tex`, lines 657–788) of
Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*
(`arXiv:2206.04021v2`), building on the peeling definitions in
`Papers.arxiv_2206_04021.PeelingDefs`, the observations and structural invariants in
`Papers.arxiv_2206_04021.AlgorithmInvariants`, and the Section 1–2 examples in
`Papers.arxiv_2206_04021.Examples`:

1. **Characterization, finite termination, and infinite continuation**: nonnegativity along every
   realizable sequence (`Papers.arxiv_2206_04021.algoSeq_nonneg_of_realizable`), impossibility of
   realizing `-1`-terminating sequences
   (`Papers.arxiv_2206_04021.not_realizable_of_algoSeq_eq_neg_one`), finite-set realization upon
   termination (`Papers.arxiv_2206_04021.algoSeq_finite_termination`) with its converses for
   cycle-bounded and finite-set permutations
   (`Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isCycleBounded`,
   `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isFiniteType_of_isCycleBounded`,
   `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_finite`), countably infinite realization on
   `ℕ+` upon non-termination (`Papers.arxiv_2206_04021.algoSeq_infinite_continuation`), and the
   full realization equivalence
   (`Papers.arxiv_2206_04021.algoSeq_never_neg_one_iff_realizable`).
2. **Sum-of-divisors concrete verification**: closed form
   `Papers.arxiv_2206_04021.algoSeq_sigma_one_eq` for `ArithmeticFunction.sigma 1`,
   non-termination `Papers.arxiv_2206_04021.algoSeq_sigma_one_ne_zero_ne_neg_one`, and
   identification with `Papers.arxiv_2206_04021.nathansonSigma0` from
   `Papers.arxiv_2206_04021.Examples`
   (`Papers.arxiv_2206_04021.nathansonSigma0_cycle_properties`,
   `Papers.arxiv_2206_04021.nathansonSigma0_fixedPointEncard`).

## Main declarations

- `Papers.arxiv_2206_04021.algoSeq_nonneg_of_realizable`,
  `Papers.arxiv_2206_04021.not_realizable_of_algoSeq_eq_neg_one`,
  `Papers.arxiv_2206_04021.algoSeq_finite_termination`,
  `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isCycleBounded`,
  `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isFiniteType_of_isCycleBounded`,
  `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_finite`,
  `Papers.arxiv_2206_04021.algoSeq_infinite_continuation`,
  `Papers.arxiv_2206_04021.algoSeq_never_neg_one_iff_realizable`: main Section 3 characterization
  theorems for `Papers.arxiv_2206_04021.algoSeq`.
- `Papers.arxiv_2206_04021.algoSeq_sigma_one_eq`,
  `Papers.arxiv_2206_04021.algoSeq_sigma_one_ne_zero_ne_neg_one`,
  `Papers.arxiv_2206_04021.nathansonSigma0_cycle_properties`,
  `Papers.arxiv_2206_04021.nathansonSigma0_fixedPointEncard`: concrete evaluation on
  `ArithmeticFunction.sigma 1` and `Papers.arxiv_2206_04021.nathansonSigma0`.

## Source correspondence

- `main.tex`:
  - Section 3 (`lines 758–759`): `Papers.arxiv_2206_04021.algoSeq_nonneg_of_realizable`,
    `Papers.arxiv_2206_04021.not_realizable_of_algoSeq_eq_neg_one`.
  - Section 3 (`lines 761–769`): `Papers.arxiv_2206_04021.algoSeq_finite_termination`,
    `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isCycleBounded`,
    `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_isFiniteType_of_isCycleBounded`,
    `Papers.arxiv_2206_04021.exists_algoSeq_eq_zero_of_finite`.
  - Section 3 (`lines 771–787`): `Papers.arxiv_2206_04021.algoSeq_infinite_continuation`,
    `Papers.arxiv_2206_04021.algoSeq_never_neg_one_iff_realizable`,
    `Papers.arxiv_2206_04021.algoSeq_sigma_one_eq`,
    `Papers.arxiv_2206_04021.algoSeq_sigma_one_ne_zero_ne_neg_one`,
    `Papers.arxiv_2206_04021.nathansonSigma0_cycle_properties`,
    `Papers.arxiv_2206_04021.nathansonSigma0_fixedPointEncard`.
  - See `Papers/arxiv_2206_04021/README.md` (`## Formalization Notes`) for details of the
    Section 3 indexing and non-terminating carrier/multiplicity refinements.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section MainAlgorithmTheorems

private lemma algoSeq_perm_state.{u} {α : Type u} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) {f : ℕ+ → ℤ}
    (hf : ∀ k : ℕ+, f k = (σ.fixedPointNatCount k : ℤ)) (m : ℕ) :
    ∃ (β : Type u) (τ : Perm β),
      τ.HasFiniteMultiplicity ∧
      (∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = 0 → τ.cycleEncard (some ℓ) = 0) ∧
      (σ.IsFiniteType → τ.IsFiniteType) ∧
      (∀ k : ℕ+, algoSeq f m.succPNat k = (τ.fixedPointNatCount k : ℤ)) := by
  induction m with
  | zero =>
    refine ⟨α, σ, hmult, fun _ h ↦ h, fun h ↦ h, fun k ↦ ?_⟩
    change algoSeq f 1 k = (σ.fixedPointNatCount k : ℤ)
    rw [algoSeq_one, hf k]
  | succ m ih =>
    obtain ⟨β, τ, hτ_mult, hτ_zero, hτ_ft, hτ_eq⟩ := ih
    have hsucc : (m + 1).succPNat = m.succPNat + 1 := rfl
    rw [hsucc, algoSeq_add_one]
    have hfun : algoSeq f m.succPNat = fun k ↦ (τ.fixedPointNatCount k : ℤ) := funext hτ_eq
    rw [hfun]
    by_cases hne : ∃ k : ℕ+, 0 < τ.fixedPointNatCount k
    · have hg := algoActive_of_perm hne
      set ℓ := algoEll (fun k : ℕ+ ↦ (τ.fixedPointNatCount k : ℤ)) hg
      refine ⟨τ.omitCycleLengthSet ℓ, τ.omitCycleLength ℓ,
        hasFiniteMultiplicity_omitCycleLength hτ_mult ℓ, fun L hL ↦ ?_, fun hft ↦ ?_, fun k ↦ ?_⟩
      · by_cases hLℓ : L = ℓ
        · rw [hLℓ]
          exact cycleEncard_omitCycleLength_self τ ℓ
        · rw [cycleEncard_omitCycleLength_ne τ ℓ (fun h ↦ hLℓ (Option.some.inj h))]
          exact hτ_zero L hL
      · exact isFiniteType_omitCycleLength (hτ_ft hft) ℓ
      · rw [algoStep_fixedPointNatCount_eq_omitCycleLength hτ_mult hg]
    · push Not at hne
      have h0 : ∀ k : ℕ+, (τ.fixedPointNatCount k : ℤ) = 0 := fun k ↦ by
        rw [Nat.eq_zero_of_le_zero (hne k), Nat.cast_zero]
      refine ⟨β, τ, hτ_mult, hτ_zero, hτ_ft, fun k ↦ ?_⟩
      rw [algoStep_of_eq_zero h0, h0 k]

private lemma fixedPointEncard_eq_sum_finset_of_cycleEncard {ι α : Type*} (s : Finset ι)
    {σ : Perm α} {f : ℕ+ → ℤ} {ℓ q : ι → ℕ+} {k : ℕ+}
    (hdiv : ∀ d : ℕ+, (d : ℕ) ∣ (k : ℕ) →
      σ.cycleEncard (some d) = ∑ i ∈ s, if ℓ i = d then (q i : ℕ∞) else 0)
    (hf_eq : f k =
      ∑ i ∈ s, if (ℓ i : ℕ) ∣ (k : ℕ) then ((q i : ℕ) : ℤ) * ((ℓ i : ℕ) : ℤ) else 0) :
    0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞) := by
  have hfk_nonneg : 0 ≤ f k := by
    rw [hf_eq]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  refine ⟨hfk_nonneg, ?_⟩
  have hfk_coe : ((f k).toNat : ℕ∞) =
      ∑ i ∈ s, if (ℓ i : ℕ) ∣ (k : ℕ) then (q i : ℕ∞) * (ℓ i : ℕ∞) else 0 := by
    have hnat : ((f k).toNat : ℤ) = f k := Int.toNat_of_nonneg hfk_nonneg
    have hz : ((f k).toNat : ℤ) =
        ((∑ i ∈ s, if (ℓ i : ℕ) ∣ (k : ℕ) then (q i : ℕ) * (ℓ i : ℕ) else 0 : ℕ) : ℤ) := by
      rw [hnat, hf_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [Int.ofNat.inj hz, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [Nat.cast_mul]
  rw [hfk_coe, fixedPointEncard_eq_sum_divisors]
  have hdiv_eq :
      (∑ d ∈ (k : ℕ).divisors,
        if hd : 0 < d then (d : ℕ∞) * σ.cycleEncard (some (⟨d, hd⟩ : ℕ+)) else 0) =
      ∑ d ∈ (k : ℕ).divisors,
        ∑ i ∈ s, if d = (ℓ i : ℕ) then (q i : ℕ∞) * (ℓ i : ℕ∞) else 0 := by
    refine Finset.sum_congr rfl fun d hdmem ↦ ?_
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    rw [dite_eq_left hd, hdiv ⟨d, hd⟩ (Nat.mem_divisors.mp hdmem).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hid : ℓ i = ⟨d, hd⟩
    · have hdi : d = (ℓ i : ℕ) := (congrArg PNat.val hid).symm
      rw [ite_eq_left hid, ite_eq_left hdi, hdi, mul_comm]
    · have hdi : d ≠ (ℓ i : ℕ) := fun h ↦ hid (PNat.coe_inj.mp h.symm)
      rw [ite_eq_right hid, ite_eq_right hdi, mul_zero]
  rw [hdiv_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq']
  by_cases hdvd : (ℓ i : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd, ite_eq_left (Nat.mem_divisors.mpr ⟨hdvd, k.ne_zero⟩)]
  · rw [ite_eq_right hdvd, ite_eq_right fun h ↦ hdvd (Nat.mem_divisors.mp h).1]

/-- For every arithmetic function `f : ℕ+ → ℤ` realized by a permutation `σ : Perm α`, every
iterate `Papers.arxiv_2206_04021.algoSeq f j` is everywhere nonnegative. -/
theorem algoSeq_nonneg_of_realizable {α : Type*} {σ : Perm α} {f : ℕ+ → ℤ}
    (hf : ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) (j k : ℕ+) :
    0 ≤ algoSeq f j k := by
  have hmult : σ.HasFiniteMultiplicity :=
    (hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ).mpr fun m ↦ by
      rw [(hf m).2]
      exact ENat.natCast_lt_top _
  have hf_nat : ∀ m : ℕ+, f m = (σ.fixedPointNatCount m : ℤ) := fun m ↦ by
    have hnat : σ.fixedPointNatCount m = (f m).toNat := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [coe_fixedPointNatCount hmult m, (hf m).2]
    rw [hnat, Int.toNat_of_nonneg (hf m).1]
  obtain ⟨β, τ, _, _, _, hτ_eq⟩ := algoSeq_perm_state hmult hf_nat j.natPred
  rw [← PNat.succPNat_natPred j, hτ_eq k]
  exact Int.natCast_nonneg _

/-- If the peeling algorithm `Papers.arxiv_2206_04021.algoSeq` reaches the constant `-1` function
at some step `j`, then `f` is not the fixed-point counting function of any permutation in any
universe `Type u`. -/
theorem not_realizable_of_algoSeq_eq_neg_one.{u} {f : ℕ+ → ℤ}
    (hneg : ∃ j : ℕ+, algoSeq f j = fun _ ↦ -1) :
    ¬ ∃ (α : Type u) (σ : Perm α),
      ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞) := by
  rintro ⟨α, σ, hf⟩
  obtain ⟨j, hj⟩ := hneg
  have h0 := algoSeq_nonneg_of_realizable hf j 1
  rw [hj] at h0
  dsimp only at h0
  omega

private lemma exists_fin_perm_of_strictMono_cycleCounts {m : ℕ} (hm : 0 < m)
    {ℓ q : Fin m → ℕ+} (hℓ_strict : StrictMono ℓ) :
    ∃ σ : Perm (Fin (∑ j : Fin m, (q j : ℕ) * (ℓ j : ℕ))),
      (∀ j : Fin m, σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞)) ∧
      (∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0) ∧
      (∀ d : ℕ+, σ.cycleEncard (some d) = ∑ j : Fin m, if ℓ j = d then (q j : ℕ∞) else 0) := by
  let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
    | none => 0
    | some k => ∑ j : Fin m, if ℓ j = k then (q j : ℕ∞) else 0
  have hC_ell : ∀ j : Fin m, C (some (ℓ j)) = (q j : ℕ∞) := fun j ↦ by
    dsimp only [C]
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left rfl
    · intro b _ hne_b
      exact ite_eq_right (fun h ↦ hne_b (hℓ_strict.injective h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  have hC_not_range : ∀ k : ℕ+, k ∉ _root_.Set.range ℓ → C (some k) = 0 := fun k hk ↦ by
    dsimp only [C]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right fun h ↦ hk ⟨j, h⟩
  have hfin : C none = 0 ∧ (∀ k : ℕ+, C (some k) < ⊤) ∧
      ∃ lStar : ℕ+, ∀ k : ℕ+, lStar < k → C (some k) = 0 := by
    refine ⟨rfl, fun k ↦ ?_, ℓ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, fun k hk ↦ ?_⟩
    · by_cases hmem : k ∈ _root_.Set.range ℓ
      · obtain ⟨j, rfl⟩ := hmem
        rw [hC_ell j]
        exact ENat.natCast_lt_top _
      · rw [hC_not_range k hmem]
        exact ENat.natCast_lt_top 0
    · refine hC_not_range k ?_
      rintro ⟨j, rfl⟩
      have hle : j ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
        Fin.le_def.mpr (Nat.le_pred_of_lt j.2)
      exact hk.not_ge (hℓ_strict.monotone hle)
  obtain ⟨n', σ', hn'_card, hσ'⟩ := exists_fin_perm_cycleEncard_eq C hfin
  have htsum_eq :
      (∑' k : ℕ+, (k : ℕ∞) * C (some k)) =
        ((∑ j : Fin m, (q j : ℕ) * (ℓ j : ℕ) : ℕ) : ℕ∞) := by
    let S : Finset ℕ+ := Finset.univ.image ℓ
    have hts : (∑' k : ℕ+, (k : ℕ∞) * C (some k)) = ∑ k ∈ S, (k : ℕ∞) * C (some k) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hnot : k ∉ _root_.Set.range ℓ := by
        rintro ⟨j, rfl⟩
        exact hk (Finset.mem_image_of_mem ℓ (Finset.mem_univ j))
      rw [hC_not_range k hnot, mul_zero]
    rw [hts, Finset.sum_image (fun a _ b _ hab ↦ hℓ_strict.injective hab), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC_ell j, Nat.cast_mul, mul_comm]
  have hn_eq : n' = ∑ j : Fin m, (q j : ℕ) * (ℓ j : ℕ) :=
    Nat.cast_injective (R := ℕ∞) (hn'_card.trans htsum_eq)
  subst hn_eq
  exact ⟨σ', fun j ↦ (hσ' (some (ℓ j))).trans (hC_ell j),
    fun k hk ↦ (hσ' (some k)).trans (hC_not_range k hk), fun d ↦ hσ' (some d)⟩

/-- Finite termination of the peeling algorithm: if `f` is nonzero and `r : ℕ+` is the smallest
index with `Papers.arxiv_2206_04021.algoSeq f r = fun _ ↦ 0`, then `2 ≤ r` and there exist
strictly increasing cycle lengths `ℓ : Fin ((r : ℕ) - 1) → ℕ+`, positive multiplicities
`q : Fin ((r : ℕ) - 1) → ℕ+`, and a permutation `σ` on the nonempty finite set `Fin n` with
`n = ∑ j, (q j : ℕ) * (ℓ j : ℕ)` realizing `f` and having cycle counts `q j` at `ℓ j` and `0`
outside `Set.range ℓ`. -/
theorem algoSeq_finite_termination {f : ℕ+ → ℤ} (hne : ∃ k : ℕ+, f k ≠ 0)
    {r : ℕ+} (hr : algoSeq f r = fun _ ↦ 0)
    (hr_min : ∀ i : ℕ+, i < r → algoSeq f i ≠ fun _ ↦ 0) :
    2 ≤ r ∧
      ∃ (ℓ q : Fin ((r : ℕ) - 1) → ℕ+) (n : ℕ) (σ : Perm (Fin n)),
        StrictMono ℓ ∧
        n = ∑ j, (q j : ℕ) * (ℓ j : ℕ) ∧
        0 < n ∧
        (∀ j : Fin ((r : ℕ) - 1), σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞)) ∧
        (∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0) ∧
        (∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) := by
  have hr_ne_one : r ≠ 1 := by
    intro h1
    subst h1
    rw [algoSeq_one] at hr
    obtain ⟨k, hk⟩ := hne
    exact hk (congrFun hr k)
  have hr_two : (2 : ℕ+) ≤ r := by
    refine (PNat.coe_le_coe 2 r).mp ?_
    have hr_pos := r.pos
    have hr_ne : (r : ℕ) ≠ 1 := fun h ↦ hr_ne_one (PNat.coe_inj.mp h)
    change 2 ≤ (r : ℕ)
    omega
  refine ⟨hr_two, ?_⟩
  set m : ℕ := (r : ℕ) - 1
  have hm_pos : 0 < m := by
    have hr2 : 2 ≤ (r : ℕ) := hr_two
    omega
  have hpeel : ∀ i : ℕ+, i < r → algoPeelReady (algoSeq f i) := by
    intro i hi
    refine algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one (hr_min i hi) fun hneg ↦ ?_
    have hle : i + 1 ≤ r := PNat.add_one_le_iff.mpr hi
    have hbot := algoSeq_neg_one_absorb hle hneg
    rw [hr] at hbot
    have h01 := congrFun hbot 1
    change (0 : ℤ) = -1 at h01
    omega
  let step : Fin m → ℕ+ := fun j ↦ j.1.succPNat
  have hstep_lt : ∀ j : Fin m, step j < r := fun j ↦
    (PNat.coe_lt_coe (step j) r).mp (by
      change j.1 + 1 < (r : ℕ)
      omega)
  let ℓ : Fin m → ℕ+ := fun j ↦ algoEll (algoSeq f (step j)) (hpeel (step j) (hstep_lt j)).active
  let q : Fin m → ℕ+ := fun j ↦ algoMult (algoSeq f (step j)) (hpeel (step j) (hstep_lt j))
  have hℓ_strict : StrictMono ℓ := by
    intro a b hab
    have hstep_lt_ab : step a < step b := (PNat.coe_lt_coe (step a) (step b)).mp (by
      change a.1 + 1 < b.1 + 1
      exact Nat.add_lt_add_right hab 1)
    have hstep_b_le : step b ≤ ⟨m, hm_pos⟩ := (PNat.coe_le_coe (step b) ⟨m, hm_pos⟩).mp (by
      change b.1 + 1 ≤ m
      exact b.2)
    have hm_lt_r : (⟨m, hm_pos⟩ : ℕ+) < r := (PNat.coe_lt_coe ⟨m, hm_pos⟩ r).mp (by
      change m < (r : ℕ)
      omega)
    exact algoSeq_strictMono_ell_of_lt
      (fun i hi ↦ hpeel i (hi.trans hm_lt_r)) hstep_lt_ab hstep_b_le
  let n : ℕ := ∑ j : Fin m, (q j : ℕ) * (ℓ j : ℕ)
  have hn_pos : 0 < n := by
    have hmem : (⟨0, hm_pos⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun j : Fin m ↦ (q j : ℕ) * (ℓ j : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hmem
    have h0_pos : 0 < (q ⟨0, hm_pos⟩ : ℕ) * (ℓ ⟨0, hm_pos⟩ : ℕ) :=
      Nat.mul_pos (q ⟨0, hm_pos⟩).pos (ℓ ⟨0, hm_pos⟩).pos
    exact lt_of_lt_of_le h0_pos hle
  obtain ⟨σ, hσ_ell, hσ_not, hσ_sum⟩ :=
    exists_fin_perm_of_strictMono_cycleCounts hm_pos (q := q) hℓ_strict
  refine ⟨ℓ, q, n, σ, hℓ_strict, rfl, hn_pos, hσ_ell, hσ_not, fun k ↦ ?_⟩
  let mP : ℕ+ := ⟨m, hm_pos⟩
  have hmP_add : mP + 1 = r := PNat.coe_inj.mp (by
    rw [PNat.add_coe, PNat.one_coe]
    change m + 1 = (r : ℕ)
    omega)
  have hpeel_le : ∀ i : ℕ+, i ≤ mP → algoPeelReady (algoSeq f i) := fun i hi ↦
    hpeel i (lt_of_le_of_lt hi (hmP_add ▸ PNat.lt_add_right mP 1))
  let ℓ_ext : ℕ+ → ℕ+ := fun i ↦ if hi : (i : ℕ) - 1 < m then ℓ ⟨(i : ℕ) - 1, hi⟩ else 1
  let q_ext : ℕ+ → ℕ+ := fun i ↦ if hi : (i : ℕ) - 1 < m then q ⟨(i : ℕ) - 1, hi⟩ else 1
  have hell_congr : ∀ {a b : ℕ+} (_ : a = b)
      (ha : algoPeelReady (algoSeq f a)) (hb : algoPeelReady (algoSeq f b)),
      algoEll (algoSeq f a) ha.active = algoEll (algoSeq f b) hb.active := by
    rintro a b rfl _ _
    rfl
  have hmult_congr : ∀ {a b : ℕ+} (_ : a = b)
      (ha : algoPeelReady (algoSeq f a)) (hb : algoPeelReady (algoSeq f b)),
      algoMult (algoSeq f a) ha = algoMult (algoSeq f b) hb := by
    rintro a b rfl _ _
    rfl
  have hℓ_ext : ∀ i : ℕ+, ∀ hi : i ≤ mP,
      ℓ_ext i = algoEll (algoSeq f i) (hpeel_le i hi).active := fun i hi ↦ by
    have hi_lt : (i : ℕ) - 1 < m := by
      have hi_le : (i : ℕ) ≤ m := hi
      have hi_pos := i.pos
      omega
    have hstep_eq : step ⟨(i : ℕ) - 1, hi_lt⟩ = i :=
      PNat.coe_inj.mp (by change ((i : ℕ) - 1) + 1 = (i : ℕ); have := i.pos; omega)
    dsimp only [ℓ_ext]
    rw [dite_eq_left hi_lt]
    exact hell_congr hstep_eq (hpeel (step ⟨(i : ℕ) - 1, hi_lt⟩) (hstep_lt _)) (hpeel_le i hi)
  have hq_ext : ∀ i : ℕ+, ∀ hi : i ≤ mP,
      q_ext i = algoMult (algoSeq f i) (hpeel_le i hi) := fun i hi ↦ by
    have hi_lt : (i : ℕ) - 1 < m := by
      have hi_le : (i : ℕ) ≤ m := hi
      have hi_pos := i.pos
      omega
    have hstep_eq : step ⟨(i : ℕ) - 1, hi_lt⟩ = i :=
      PNat.coe_inj.mp (by change ((i : ℕ) - 1) + 1 = (i : ℕ); have := i.pos; omega)
    dsimp only [q_ext]
    rw [dite_eq_left hi_lt]
    exact hmult_congr hstep_eq (hpeel (step ⟨(i : ℕ) - 1, hi_lt⟩) (hstep_lt _)) (hpeel_le i hi)
  have htel := algoSeq_telescope_of_seq hpeel_le hℓ_ext hq_ext k
  rw [hmP_add, hr] at htel
  change f k = 0 + _ at htel
  rw [zero_add] at htel
  let e : Fin m ≃ Finset.Icc (1 : ℕ+) mP :=
    { toFun := fun j ↦ ⟨step j, Finset.mem_Icc.mpr ⟨bot_le,
        (PNat.coe_le_coe (step j) mP).mp (by
          change j.1 + 1 ≤ m
          exact Nat.succ_le_of_lt j.2)⟩⟩
      invFun := fun i ↦ ⟨(i.1 : ℕ) - 1, by
        have h2 := (Finset.mem_Icc.mp i.2).2
        change (i.1 : ℕ) ≤ m at h2
        have := i.1.pos
        omega⟩
      left_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by change (j + 1) - 1 = j; omega)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (PNat.coe_inj.mp (by
        change ((i : ℕ) - 1) + 1 = (i : ℕ); have := i.pos; omega)) }
  have hfk_fin : f k =
      ∑ j : Fin m, if (ℓ j : ℕ) ∣ (k : ℕ) then ((q j : ℕ) : ℤ) * ((ℓ j : ℕ) : ℤ) else 0 := by
    rw [htel, ← Finset.sum_coe_sort (Finset.Icc (1 : ℕ+) mP)]
    let g_ext : Finset.Icc (1 : ℕ+) mP → ℤ := fun i ↦
      if (ℓ_ext i.1 : ℕ) ∣ (k : ℕ) then ((q_ext i.1 : ℕ) : ℤ) * ((ℓ_ext i.1 : ℕ) : ℤ) else 0
    refine (Equiv.sum_comp e g_ext).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hj_lt : ((step j : ℕ+) : ℕ) - 1 < m := by change (j.1 + 1) - 1 < m; omega
    have hstep_coe : ((step j : ℕ+) : ℕ) - 1 = j.1 := by change (j.1 + 1) - 1 = j.1; omega
    have hej : (e j).1 = step j := rfl
    have h1 : ℓ_ext (step j) = ℓ j := by
      dsimp only [ℓ_ext]
      rw [dite_eq_left hj_lt]
      simp only [Fin.eta, hstep_coe]
    have h2 : q_ext (step j) = q j := by
      dsimp only [q_ext]
      rw [dite_eq_left hj_lt]
      simp only [Fin.eta, hstep_coe]
    dsimp only [g_ext]
    rw [hej]
    simp only [h1, h2]
  exact fixedPointEncard_eq_sum_finset_of_cycleEncard Finset.univ
    (fun d _ ↦ hσ_sum d) hfk_fin

/-- Converse for finite-type bounded permutations: if `σ : Perm α` has finite multiplicity and
bounded finite cycle length (`σ.IsCycleBounded`), then `Papers.arxiv_2206_04021.algoSeq` reaches
the zero function in finitely many steps. -/
theorem exists_algoSeq_eq_zero_of_isCycleBounded {α : Type*} {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) (hb : σ.IsCycleBounded) {f : ℕ+ → ℤ}
    (hf : ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) :
    ∃ r : ℕ+, algoSeq f r = fun _ ↦ 0 := by
  obtain ⟨lStar, hlStar⟩ := (isCycleBounded_iff).mp hb
  refine ⟨lStar + 1, ?_⟩
  by_contra hne0
  have hf_nat : ∀ k : ℕ+, f k = (σ.fixedPointNatCount k : ℤ) := fun k ↦ by
    have hnat : σ.fixedPointNatCount k = (f k).toNat := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [coe_fixedPointNatCount hmult k, (hf k).2]
    rw [hnat, Int.toNat_of_nonneg (hf k).1]
  have hne_all : ∀ i : ℕ+, i ≤ lStar + 1 → algoSeq f i ≠ fun _ ↦ 0 := by
    intro i hi h0
    exact hne0 (algoSeq_zero_absorb hi h0)
  have hneg_all : ∀ i : ℕ+, algoSeq f i ≠ fun _ ↦ -1 := fun i heq ↦ by
    have h0 := algoSeq_nonneg_of_realizable hf i 1
    rw [heq] at h0
    dsimp only at h0
    omega
  have hpeel : ∀ i : ℕ+, i ≤ lStar → algoPeelReady (algoSeq f i) := fun i hi ↦
    algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one
      (hne_all i (hi.trans (PNat.lt_add_right lStar 1).le)) (hneg_all (i + 1))
  have hzero_le : ∀ k : ℕ+, k ≤ lStar → algoSeq f (lStar + 1) k = 0 := fun k hk ↦
    algoSeq_add_one_eq_zero_of_le_index hpeel hk
  obtain ⟨β, τ, hτ_mult, hτ_zero, _, hτ_eq⟩ := algoSeq_perm_state hmult hf_nat (lStar : ℕ)
  have hlStar_succ : (lStar : ℕ).succPNat = lStar + 1 := PNat.coe_inj.mp (by
    rw [Nat.succPNat_coe, PNat.add_coe, PNat.one_coe])
  rw [hlStar_succ] at hτ_eq
  have hτ_cycle0 : ∀ ℓ : ℕ+, τ.cycleEncard (some ℓ) = 0 := by
    intro ℓ
    by_cases hle : ℓ ≤ lStar
    · have h0_nat : τ.fixedPointNatCount ℓ = 0 := by
        have h0_int := hzero_le ℓ hle
        rw [hτ_eq ℓ] at h0_int
        exact Int.ofNat.inj h0_int
      have h0_enc : τ.fixedPointEncard ℓ = 0 := by
        rw [← coe_fixedPointNatCount hτ_mult ℓ, h0_nat, Nat.cast_zero]
      exact (fixedPointEncard_eq_zero_iff τ ℓ).mp h0_enc ℓ dvd_rfl
    · have hgt : lStar < ℓ := lt_of_not_ge hle
      exact hτ_zero ℓ (hlStar ℓ hgt)
  have hτ_fp0 : ∀ k : ℕ+, τ.fixedPointEncard k = 0 :=
    (fixedPointEncard_eq_zero_forall_iff τ).mpr hτ_cycle0
  have hfinal : algoSeq f (lStar + 1) = fun _ ↦ 0 := by
    ext k
    rw [hτ_eq k]
    have hnat : τ.fixedPointNatCount k = 0 := by
      rw [fixedPointNatCount_def, hτ_fp0 k, ENat.toNat_zero]
    rw [hnat, Nat.cast_zero]
  exact hne0 hfinal

/-- Converse for nonempty finite-type, finite-multiplicity, cycle-bounded permutations: `f` is
nonzero and `Papers.arxiv_2206_04021.algoSeq` reaches the zero function in finitely many steps.
-/
theorem exists_algoSeq_eq_zero_of_isFiniteType_of_isCycleBounded {α : Type*} [Nonempty α]
    {σ : Perm α} (hft : σ.IsFiniteType) (hmult : σ.HasFiniteMultiplicity)
    (hb : σ.IsCycleBounded) {f : ℕ+ → ℤ}
    (hf : ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) :
    (∃ k : ℕ+, f k ≠ 0) ∧ ∃ r : ℕ+, algoSeq f r = fun _ ↦ 0 := by
  refine ⟨?_, exists_algoSeq_eq_zero_of_isCycleBounded hmult hb hf⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hper_pos : 0 < Function.minimalPeriod σ x :=
    (isFiniteType_iff_forall_minimalPeriod_pos σ).mp hft x
  let k : ℕ+ := ⟨Function.minimalPeriod σ x, hper_pos⟩
  have hfix : x ∈ σ.fixedPointSet k := by
    rw [mem_fixedPointSet_iff]
    exact pow_minimalPeriod σ x
  have hpos_enc : 0 < σ.fixedPointEncard k := by
    rw [fixedPointEncard_def, _root_.Set.encard_pos]
    exact ⟨x, hfix⟩
  rw [(hf k).2, Nat.cast_pos] at hpos_enc
  exact ⟨k, fun hk0 ↦ by rw [hk0, Int.toNat_zero] at hpos_enc; exact lt_irrefl 0 hpos_enc⟩

/-- Converse for permutations on nonempty finite sets `[Finite α] [Nonempty α]`: `f` is nonzero
and `Papers.arxiv_2206_04021.algoSeq` terminates at the zero function in finitely many steps. -/
theorem exists_algoSeq_eq_zero_of_finite {α : Type*} [Finite α] [Nonempty α]
    (σ : Perm α) {f : ℕ+ → ℤ}
    (hf : ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) :
    (∃ k : ℕ+, f k ≠ 0) ∧ ∃ r : ℕ+, algoSeq f r = fun _ ↦ 0 := by
  have hall := (finite_iff_forall_perm_finiteType_finiteMult_bounded α).mp inferInstance σ
  exact exists_algoSeq_eq_zero_of_isFiniteType_of_isCycleBounded hall.1 hall.2.1 hall.2.2 hf

/-- Infinite continuation of the peeling algorithm: if `Papers.arxiv_2206_04021.algoSeq f j` is
neither `fun _ ↦ 0` nor `fun _ ↦ -1` for all `j : ℕ+`, then there exist strictly increasing cycle
lengths `ℓ : ℕ+ → ℕ+`, multiplicities `q : ℕ+ → ℕ+`, and a finite-type finite-multiplicity
permutation `σ : Perm ℕ+` on the countably infinite carrier `ℕ+` realizing `f`, with
`σ.cycleEncard (some (ℓ j)) = q j` and `σ.cycleEncard (some k) = 0` for `k ∉ Set.range ℓ`. -/
theorem algoSeq_infinite_continuation {f : ℕ+ → ℤ}
    (hzero : ∀ j : ℕ+, algoSeq f j ≠ fun _ ↦ 0)
    (hneg : ∀ j : ℕ+, algoSeq f j ≠ fun _ ↦ -1) :
    ∃ (ℓ q : ℕ+ → ℕ+) (σ : Perm ℕ+),
      StrictMono ℓ ∧
      σ.IsFiniteType ∧
      σ.HasFiniteMultiplicity ∧
      (∀ j : ℕ+, σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞)) ∧
      (∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0) ∧
      (∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞)) := by
  have hpeel : ∀ j : ℕ+, algoPeelReady (algoSeq f j) := fun j ↦
    algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one (hzero j) (hneg (j + 1))
  let ℓ : ℕ+ → ℕ+ := fun j ↦ algoEll (algoSeq f j) (hpeel j).active
  let q : ℕ+ → ℕ+ := fun j ↦ algoMult (algoSeq f j) (hpeel j)
  have hℓ_strict : StrictMono ℓ := fun a b hab ↦
    algoSeq_strictMono_ell_of_lt (fun i _ ↦ hpeel i) hab le_rfl
  have hle_ell : ∀ j : ℕ+, j ≤ ℓ j := fun j ↦
    le_algoEll_of_algoPeelReady (fun i _ ↦ hpeel i) (hpeel j).active
  let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
    | none => 0
    | some k => ∑ j ∈ Finset.Icc (1 : ℕ+) k, if ℓ j = k then (q j : ℕ∞) else 0
  have hC_ext : ∀ k m : ℕ+, k ≤ m →
      C (some k) = ∑ j ∈ Finset.Icc (1 : ℕ+) m, if ℓ j = k then (q j : ℕ∞) else 0 := by
    intro k m hkm
    dsimp only [C]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkm) fun j _ hj_not ↦ ?_
    rw [Finset.mem_Icc] at hj_not
    push Not at hj_not
    have hkj : k < j := hj_not bot_le
    have hlt : k < ℓ j := lt_of_lt_of_le hkj (hle_ell j)
    exact ite_eq_right hlt.ne'
  have hC_ell : ∀ j : ℕ+, C (some (ℓ j)) = (q j : ℕ∞) := fun j ↦ by
    dsimp only [C]
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left rfl
    · intro b _ hne_b
      exact ite_eq_right fun h ↦ hne_b (hℓ_strict.injective h)
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨bot_le, hle_ell j⟩))
  have hC_not_range : ∀ k : ℕ+, k ∉ _root_.Set.range ℓ → C (some k) = 0 := fun k hk ↦ by
    dsimp only [C]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right fun h ↦ hk ⟨j, h⟩
  have hinf : 0 < C none ∨ (∃ k : ℕ+, C (some k) = ⊤) ∨
      ∀ lStar : ℕ+, ∃ k : ℕ+, lStar < k ∧ 0 < C (some k) := by
    right; right
    intro lStar
    refine ⟨ℓ (lStar + 1), lt_of_lt_of_le (PNat.lt_add_right lStar 1) (hle_ell (lStar + 1)), ?_⟩
    rw [hC_ell (lStar + 1)]
    exact Nat.cast_pos.mpr (q (lStar + 1)).pos
  obtain ⟨σ, hσ⟩ := exists_pnat_perm_cycleEncard_eq C hinf
  have hft : σ.IsFiniteType := (isFiniteType_iff).mpr (hσ none)
  have hmult : σ.HasFiniteMultiplicity := (hasFiniteMultiplicity_iff).mpr fun k ↦ by
    rw [hσ (some k)]
    by_cases hmem : k ∈ _root_.Set.range ℓ
    · obtain ⟨j, rfl⟩ := hmem
      rw [hC_ell j]
      exact ENat.natCast_lt_top _
    · rw [hC_not_range k hmem]
      exact ENat.natCast_lt_top 0
  refine ⟨ℓ, q, σ, hℓ_strict, hft, hmult, fun j ↦ (hσ (some (ℓ j))).trans (hC_ell j),
    fun k hk ↦ (hσ (some k)).trans (hC_not_range k hk), fun k ↦ ?_⟩
  have htel := algoSeq_telescope_of_seq (fun i _ ↦ hpeel i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k
    (n := k)
  rw [algoSeq_add_one_eq_zero_of_le_index (fun i _ ↦ hpeel i) le_rfl, zero_add] at htel
  refine fixedPointEncard_eq_sum_finset_of_cycleEncard (Finset.Icc (1 : ℕ+) k) (fun d hdvd ↦ ?_)
    htel
  have hdk : d ≤ k := (PNat.coe_le_coe d k).mp (Nat.le_of_dvd k.pos hdvd)
  rw [hσ (some d), hC_ext d k hdk]

/-- Completeness and soundness of the peeling algorithm: a nonzero integer-valued arithmetic
function `f : ℕ+ → ℤ` avoids the `-1` failure branch in `Papers.arxiv_2206_04021.algoSeq` at
every step if and only if it is the fixed-point counting function of a finite-type,
finite-multiplicity permutation on a nonempty countable set. -/
theorem algoSeq_never_neg_one_iff_realizable {f : ℕ+ → ℤ} (hne : ∃ k : ℕ+, f k ≠ 0) :
    (∀ j : ℕ+, algoSeq f j ≠ fun _ ↦ -1) ↔
      ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧
          ∀ k : ℕ+, 0 ≤ f k ∧ σ.fixedPointEncard k = ((f k).toNat : ℕ∞) := by
  constructor
  · intro hneg
    by_cases hzero_ex : ∃ j : ℕ+, algoSeq f j = fun _ ↦ 0
    · have hex : ∃ n : ℕ, 0 < n ∧ ∃ hn : 0 < n, algoSeq f ⟨n, hn⟩ = fun _ ↦ 0 := by
        obtain ⟨j, hj⟩ := hzero_ex
        exact ⟨j, j.pos, j.pos, hj⟩
      classical
      let rNat := Nat.find hex
      have hrNat_spec := Nat.find_spec hex
      let r : ℕ+ := ⟨rNat, hrNat_spec.1⟩
      have hr : algoSeq f r = fun _ ↦ 0 := hrNat_spec.2.2
      have hr_min : ∀ i : ℕ+, i < r → algoSeq f i ≠ fun _ ↦ 0 := fun i hi hi0 ↦
        Nat.find_min hex hi ⟨i.pos, i.pos, hi0⟩
      obtain ⟨_, _, _, n, σ, _, _, hn_pos, _, _, hf_eq⟩ :=
        algoSeq_finite_termination hne hr hr_min
      have hall := (finite_iff_forall_perm_finiteType_finiteMult_bounded (Fin n)).mp
        inferInstance σ
      exact ⟨Fin n, inferInstance, ⟨⟨0, hn_pos⟩⟩, σ, hall.1, hall.2.1, hf_eq⟩
    · push Not at hzero_ex
      obtain ⟨_, _, σ, _, hft, hmult, _, _, hf_eq⟩ := algoSeq_infinite_continuation hzero_ex hneg
      exact ⟨ℕ+, inferInstance, inferInstance, σ, hft, hmult, hf_eq⟩
  · rintro ⟨α, _, _, σ, _, _, hf_eq⟩ j hj
    exact not_realizable_of_algoSeq_eq_neg_one.{0} ⟨j, hj⟩ ⟨α, σ, hf_eq⟩

end MainAlgorithmTheorems

section SigmaOneExample

private lemma divisors_filter_ge_self (n : ℕ+) :
    (n : ℕ).divisors.filter (fun d ↦ (n : ℕ) ≤ d) = {(n : ℕ)} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hnd⟩
    exact le_antisymm (Nat.le_of_dvd n.pos hd) hnd
  · rintro rfl
    exact ⟨⟨dvd_rfl, n.ne_zero⟩, le_rfl⟩

/-- Exact closed form for the peeling algorithm `Papers.arxiv_2206_04021.algoSeq` applied to the
sum-of-divisors function `s(m) = ArithmeticFunction.sigma 1 m`: at step `n`, `algoSeq s n k` is the
sum of divisors `d ∣ k` satisfying `n ≤ d`. -/
theorem algoSeq_sigma_one_eq (n k : ℕ+) :
    algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) n k =
      ∑ d ∈ (k : ℕ).divisors with (n : ℕ) ≤ d, (d : ℤ) := by
  set s : ℕ+ → ℤ := fun m ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)
  induction n using PNat.recOn generalizing k with
  | one =>
    rw [algoSeq_one]
    change (ArithmeticFunction.sigma 1 (k : ℕ) : ℤ) = _
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hfilt : (k : ℕ).divisors.filter (fun d ↦ ((1 : ℕ+) : ℕ) ≤ d) = (k : ℕ).divisors := by
      rw [Finset.filter_eq_self]
      intro d hd
      exact Nat.pos_of_mem_divisors hd
    rw [hfilt]
  | succ n ih =>
    rw [algoSeq_add_one]
    set g : ℕ+ → ℤ := algoSeq s n
    have hg_eq : ∀ m : ℕ+, g m = ∑ d ∈ (m : ℕ).divisors with (n : ℕ) ≤ d, (d : ℤ) := ih
    have hg_n : g n = (n : ℤ) := by
      rw [hg_eq n, divisors_filter_ge_self n, Finset.sum_singleton]
    have hnonneg : ∀ m : ℕ+, 0 ≤ g m := fun m ↦ by
      rw [hg_eq m]
      exact Finset.sum_nonneg fun d _ ↦ Int.natCast_nonneg d
    have hg_active : algoActive g := (algoActive_iff).mpr
      ⟨hnonneg, n, by rw [hg_n]; exact Int.natCast_pos.mpr n.pos⟩
    have hell : algoEll g hg_active = n := by
      rw [algoEll_eq_iff]
      refine ⟨by rw [hg_n]; exact Int.natCast_pos.mpr n.pos, fun m hm ↦ ?_⟩
      rw [hg_eq m]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      exfalso
      have hd_mem := (Finset.mem_filter.mp hd).1
      have hle : d ≤ (m : ℕ) := Nat.divisor_le hd_mem
      have hge := (Finset.mem_filter.mp hd).2
      have hmn : (m : ℕ) < (n : ℕ) := hm
      omega
    have hpeel : algoPeelReady g := by
      refine (algoPeelReady_iff).mpr ⟨hg_active, ?_, fun d ↦ ?_⟩
      · rw [hell, hg_n]
      · rw [hell, hg_n, hg_eq (d * n)]
        have hmem : (n : ℕ) ∈ ((d * n : ℕ+) : ℕ).divisors.filter (fun x ↦ (n : ℕ) ≤ x) := by
          rw [Finset.mem_filter, Nat.mem_divisors, PNat.mul_coe]
          exact ⟨⟨dvd_mul_left _ _, (d * n).ne_zero⟩, le_rfl⟩
        have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x : ℤ))
          (fun x _ ↦ Int.natCast_nonneg x) hmem
        omega
    rw [algoStep_of_algoPeelReady hpeel hg_active k, hell, hg_n, hg_eq k]
    by_cases hdvd : (n : ℕ) ∣ (k : ℕ)
    · rw [ite_eq_left hdvd]
      have hsplit : (k : ℕ).divisors.filter (fun d ↦ (n : ℕ) ≤ d) =
          insert (n : ℕ) ((k : ℕ).divisors.filter (fun d ↦ ((n + 1 : ℕ+) : ℕ) ≤ d)) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, PNat.add_coe, PNat.one_coe]
        constructor
        · rintro ⟨hd_mem, hnd⟩
          rcases eq_or_lt_of_le hnd with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hd_mem, hlt⟩
        · rintro (rfl | ⟨hd_mem, hlt⟩)
          · exact ⟨Nat.mem_divisors.mpr ⟨hdvd, k.ne_zero⟩, le_rfl⟩
          · exact ⟨hd_mem, by omega⟩
      have hnot : (n : ℕ) ∉ (k : ℕ).divisors.filter (fun d ↦ ((n + 1 : ℕ+) : ℕ) ≤ d) := by
        rw [Finset.mem_filter, PNat.add_coe, PNat.one_coe]
        rintro ⟨_, hle⟩
        omega
      rw [hsplit, Finset.sum_insert hnot]
      ring
    · rw [ite_eq_right hdvd]
      congr 1
      ext d
      rw [Finset.mem_filter, Finset.mem_filter, PNat.add_coe, PNat.one_coe]
      constructor
      · rintro ⟨hd_mem, hnd⟩
        refine ⟨hd_mem, ?_⟩
        rcases eq_or_lt_of_le hnd with rfl | hlt
        · exact False.elim (hdvd (Nat.mem_divisors.mp hd_mem).1)
        · exact hlt
      · rintro ⟨hd_mem, hlt⟩
        exact ⟨hd_mem, by omega⟩

/-- The peeling algorithm `Papers.arxiv_2206_04021.algoSeq` applied to
`ArithmeticFunction.sigma 1` never reaches `0` or `-1` at any step `n : ℕ+`, providing a concrete
non-terminating witness for `Papers.arxiv_2206_04021.algoSeq_infinite_continuation`. -/
theorem algoSeq_sigma_one_ne_zero_ne_neg_one (n : ℕ+) :
    algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) n ≠ (fun _ ↦ 0) ∧
      algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) n ≠ (fun _ ↦ -1) := by
  have hval : algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) n n = (n : ℤ) := by
    rw [algoSeq_sigma_one_eq, divisors_filter_ge_self n, Finset.sum_singleton]
  have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr n.pos
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have := congrFun h0 n
    omega
  · have := congrFun h1 n
    omega

/-- `Papers.arxiv_2206_04021.nathansonSigma0` (from `Papers.arxiv_2206_04021.Examples`) has
finite type, finite multiplicity, and exactly one cycle of each finite length `ℓ : ℕ+`. -/
theorem nathansonSigma0_cycle_properties (ℓ : ℕ+) :
    nathansonSigma0.IsFiniteType ∧ nathansonSigma0.HasFiniteMultiplicity ∧
      nathansonSigma0.cycleEncard (some ℓ) = 1 :=
  ⟨sigma0_isFiniteType, sigma0_hasFiniteMultiplicity, sigma0_cycleEncard_some ℓ⟩

/-- The fixed-point counting function of `Papers.arxiv_2206_04021.nathansonSigma0` equals the
sum-of-divisors function `ArithmeticFunction.sigma 1` (by
`Papers.arxiv_2206_04021.sigma0_fixedPointEncard_eq_sigma` in
`Papers.arxiv_2206_04021.Examples`). -/
theorem nathansonSigma0_fixedPointEncard (k : ℕ+) :
    nathansonSigma0.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞) :=
  sigma0_fixedPointEncard_eq_sigma k

end SigmaOneExample

end Papers.arxiv_2206_04021
