module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04021.Algorithm
public import Papers.arxiv_2206_04021.Inversion
public import Papers.arxiv_2206_04021.Periodic

/-!
# Source Statement Discrepancies and Repaired Counterparts for `arXiv:2206.04021`

This module formalizes counterexamples to four statement discrepancies in the compiled text of
Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*
(`arXiv:2206.04021`, `main.tex`, lines 183–890), together with formal
contrasts against the repaired theorems in `Papers.arxiv_2206_04021.Inversion`,
`Papers.arxiv_2206_04021.Algorithm`, and `Papers.arxiv_2206_04021.Periodic`:

1. **Section 2 arithmetic-function characterization (`main.tex:622–634`)**:
   Under the standing nonempty-carrier convention (`main.tex:203`), the zero function
   `fun _ : ℕ+ ↦ (0 : ℕ)` satisfies both Möbius nonnegativity and divisibility for every `ℓ : ℕ+`,
   yet has no finite-type permutation realization on any nonempty type `α : Type u`, even without
   countability or finite multiplicity
   (`Papers.arxiv_2206_04021.erratum_theorem3_zero_counterexample`). The repaired
   characterization `Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization` adds the
   nonvanishing condition `∃ k₀ : ℕ+, 0 < f k₀`
   (`Papers.arxiv_2206_04021.erratum_theorem3_repaired_contrast`).
2. **Section 3 finite-termination upper index (`main.tex:761–769`)**:
   For a nonzero arithmetic function reaching `0` with least zero index `r`, necessarily `2 ≤ r`
   and only steps `1 ≤ j ≤ r - 1` peel cycles. For `f := fun _ : ℕ+ ↦ (1 : ℤ)`, `r = 2` is
   the smallest positive zero index, yet no `Fin 2`-indexed cycle data `(ℓ, q)` can realize `f`
   (`Papers.arxiv_2206_04021.erratum_algo_finite_termination_index_counterexample`), whereas
   `Papers.arxiv_2206_04021.algoSeq_finite_termination` with `Fin ((r : ℕ) - 1)` produces the
   `Fin 1` realization
   (`Papers.arxiv_2206_04021.erratum_algo_finite_termination_repaired_const_one`).
3. **Section 3 non-terminating carrier finiteness and cycle multiplicity (`main.tex:771–784`)**:
   For the sum-of-divisors function `s(m) = (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)`, the peeling
   algorithm never terminates at `0` or `-1` (`Papers.arxiv_2206_04021.algoPeelReady` holds at
   every `j : ℕ+` with `Papers.arxiv_2206_04021.algoEll = j` and
   `Papers.arxiv_2206_04021.algoMult = 1`). Contrary to `main.tex:777`, `s` cannot be realized on
   any nonempty finite carrier `α : Type u`
   (`Papers.arxiv_2206_04021.erratum_algo_infinite_not_finite_counterexample`), and contrary to
   `main.tex:779`, no strictly increasing `ℓ : ℕ+ → ℕ+`, multiplicities `q : ℕ+ → ℕ+`, type
   `α : Type u`, and permutation `σ : Equiv.Perm α` satisfy `C_σ(ℓ_j) = q_j ℓ_j`,
   `C_σ(k) = 0` outside `Set.range ℓ`, and `F_X(σ^k) = s(k)`
   (`Papers.arxiv_2206_04021.erratum_algo_infinite_cycleCount_counterexample`). The repaired
   result `Papers.arxiv_2206_04021.algoSeq_infinite_continuation` produces a finite-type,
   finite-multiplicity permutation on `ℕ+` with `C_σ(ℓ_j) = q_j`, concretely witnessed by
   `Papers.arxiv_2206_04021.nathansonSigma0`
   (`Papers.arxiv_2206_04021.erratum_algo_infinite_repaired_sigma_one`).
4. **Section 4 periodicity converse without finite multiplicity (`main.tex:806–810, 835–859`)**:
   Without `Equiv.Perm.HasFiniteMultiplicity`, a finite-type permutation on `ℕ+` can have unbounded
   finite cycle lengths while having periodic `Equiv.Perm.fixedPointEncard` — both identically `⊤`
   (`Papers.arxiv_2206_04021.erratum_theorem4_const_top_counterexample`) and strictly `2`-periodic
   taking finite value `0` at odd `k` and `⊤` at even `k`
   (`Papers.arxiv_2206_04021.erratum_theorem4_period_two_counterexample`). Under
   `Equiv.Perm.HasFiniteMultiplicity`,
   `Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`
   restores the equivalence (`Papers.arxiv_2206_04021.erratum_theorem4_repaired_contrast`).

## Main declarations

- `Papers.arxiv_2206_04021.erratum_theorem3_zero_counterexample`,
  `Papers.arxiv_2206_04021.erratum_theorem3_repaired_contrast`
- `Papers.arxiv_2206_04021.erratum_algo_finite_termination_index_counterexample`,
  `Papers.arxiv_2206_04021.erratum_algo_finite_termination_repaired_const_one`
- `Papers.arxiv_2206_04021.erratum_algo_infinite_not_finite_counterexample`,
  `Papers.arxiv_2206_04021.erratum_algo_infinite_cycleCount_counterexample`,
  `Papers.arxiv_2206_04021.erratum_algo_infinite_repaired_sigma_one`
- `Papers.arxiv_2206_04021.erratum_theorem4_const_top_counterexample`,
  `Papers.arxiv_2206_04021.erratum_theorem4_period_two_counterexample`,
  `Papers.arxiv_2206_04021.erratum_theorem4_repaired_contrast`

## Source correspondence

- `main.tex`:
  - Section 2 (`lines 622–634`): `Papers.arxiv_2206_04021.erratum_theorem3_zero_counterexample`,
    `Papers.arxiv_2206_04021.erratum_theorem3_repaired_contrast`.
  - Section 3 (`lines 761–769`):
    `Papers.arxiv_2206_04021.erratum_algo_finite_termination_index_counterexample`,
    `Papers.arxiv_2206_04021.erratum_algo_finite_termination_repaired_const_one`.
  - Section 3 (`lines 771–784`):
    `Papers.arxiv_2206_04021.erratum_algo_infinite_not_finite_counterexample`,
    `Papers.arxiv_2206_04021.erratum_algo_infinite_cycleCount_counterexample`,
    `Papers.arxiv_2206_04021.erratum_algo_infinite_repaired_sigma_one`.
  - Section 4 (`\label{FixedPoint:theorem:periodic}`, `lines 806–810, 835–859`):
    `Papers.arxiv_2206_04021.erratum_theorem4_const_top_counterexample`,
    `Papers.arxiv_2206_04021.erratum_theorem4_period_two_counterexample`,
    `Papers.arxiv_2206_04021.erratum_theorem4_repaired_contrast`.

## Formalization Notes

This module is dedicated to formalizing the four statement discrepancies above (and their repaired
counterparts) from `main.tex` (`lines 622–634`, `761–769`,
`771–784`, and `806–859`). Additional minor typographical notes in the source (such as `s(k)` for
`s(ℓ)` at `line 606` and `f(ℓ_j)` for `f_j(ℓ_j)` at `line 729`) are documented in
`Papers.arxiv_2206_04021.Defs`, `Papers.arxiv_2206_04021.Inversion`, and
`Papers.arxiv_2206_04021.Algorithm`.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section Helpers

private lemma divisors_filter_ge_self_err (j : ℕ+) :
    (j : ℕ).divisors.filter (fun d ↦ (j : ℕ) ≤ d) = {(j : ℕ)} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hjd⟩
    exact le_antisymm (Nat.le_of_dvd j.pos hd) hjd
  · rintro rfl
    exact ⟨⟨dvd_rfl, j.ne_zero⟩, le_rfl⟩

private lemma algoSeq_sigma_one_self (j : ℕ+) :
    algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j j = (j : ℤ) := by
  rw [algoSeq_sigma_one_eq, divisors_filter_ge_self_err j, Finset.sum_singleton]

private lemma algoSeq_sigma_one_of_lt {m j : ℕ+} (hm : m < j) :
    algoSeq (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 (n : ℕ) : ℤ)) j m = 0 := by
  rw [algoSeq_sigma_one_eq]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  exfalso
  have hd_mem := (Finset.mem_filter.mp hd).1
  have hle : d ≤ (m : ℕ) := Nat.divisor_le hd_mem
  have hge := (Finset.mem_filter.mp hd).2
  have hmj : (m : ℕ) < (j : ℕ) := hm
  omega

private lemma strictMono_pnat_le_self {ℓ : ℕ+ → ℕ+} (hmono : StrictMono ℓ) (j : ℕ+) :
    j ≤ ℓ j := by
  induction j using PNat.recOn with
  | one => exact one_le
  | succ m ih => exact PNat.add_one_le_iff.mpr (lt_of_le_of_lt ih (hmono (PNat.lt_add_right m 1)))

private lemma strictMono_surjective_pnat_eq_id {ℓ : ℕ+ → ℕ+}
    (hmono : StrictMono ℓ) (hsurj : Function.Surjective ℓ) (j : ℕ+) : ℓ j = j := by
  have hle : ∀ n : ℕ, ∀ k : ℕ+, (k : ℕ) ≤ n → ℓ k = k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hkpos := k.pos
      omega
    | succ n ih =>
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | heq
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · obtain ⟨i, hi⟩ := hsurj k
        have hi_le : (i : ℕ) ≤ n + 1 := by
          rw [← heq, ← hi]
          exact (PNat.coe_le_coe i (ℓ i)).mpr (strictMono_pnat_le_self hmono i)
        rcases lt_or_eq_of_le hi_le with hilt | hieq
        · have hi_eq : ℓ i = i := ih i (Nat.lt_succ_iff.mp hilt)
          rw [hi_eq] at hi
          have hik : (i : ℕ) = (k : ℕ) := congrArg PNat.val hi
          omega
        · have hik : i = k := PNat.coe_inj.mp (hieq.trans heq.symm)
          exact hik ▸ hi
  exact hle (j : ℕ) j le_rfl

end Helpers

section DiscrepancyOne

/-- Counterexample to the unguarded arithmetic-function characterization in Section 2
(`main.tex:622–634`): the zero function `fun _ ↦ 0` satisfies both Möbius nonnegativity and
divisibility conditions for every `ℓ : ℕ+`, yet has no finite-type permutation realization on any
nonempty type `α : Type u` (even without assuming countability or finite multiplicity). See
`Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization` for the repaired statement
including `∃ k₀ : ℕ+, 0 < f k₀`. -/
theorem erratum_theorem3_zero_counterexample.{u} :
    (∀ ℓ : ℕ+,
      0 ≤ moebiusCycleSum (fun _ ↦ 0) ℓ ∧
        ((ℓ : ℕ) : ℤ) ∣ moebiusCycleSum (fun _ ↦ 0) ℓ) ∧
      ¬ ∃ (α : Type u) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ ∀ k : ℕ+, σ.fixedPointEncard k = 0 := by
  refine ⟨fun ℓ ↦ ?_, fun h ↦ ?_⟩
  · rw [moebiusCycleSum_zero]
    exact ⟨le_rfl, dvd_zero _⟩
  · obtain ⟨α, ⟨x⟩, σ, hft, hfix⟩ := h
    have hper_pos : 0 < Function.minimalPeriod σ x :=
      (isFiniteType_iff_forall_minimalPeriod_pos σ).mp hft x
    let k : ℕ+ := ⟨Function.minimalPeriod σ x, hper_pos⟩
    have hmem : x ∈ σ.fixedPointSet k := by
      rw [mem_fixedPointSet_iff]
      exact pow_minimalPeriod σ x
    have hpos : 0 < σ.fixedPointEncard k := by
      rw [fixedPointEncard_def, _root_.Set.encard_pos]
      exact ⟨x, hmem⟩
    rw [hfix k] at hpos
    exact lt_irrefl 0 hpos

/-- Contrast with the repaired characterization
`Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization` (`main.tex:622–634`): on the
empty type `Empty`, `1 : Equiv.Perm Empty` realizes the zero function; on nonempty countable types,
`Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization` refutes the zero function via
the omitted nonvanishing condition `∃ k₀ : ℕ+, 0 < f k₀` and yields realizations for nonzero
functions such as `fun _ ↦ 1`. -/
theorem erratum_theorem3_repaired_contrast :
    (∃ σ : Perm Empty,
      σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = 0) ∧
    (¬ ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
      σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = 0) ∧
    (∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
      σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧
        ∀ k : ℕ+, σ.fixedPointEncard k = ((1 : ℕ) : ℕ∞)) := by
  refine ⟨⟨(1 : Perm Empty), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [isFiniteType_iff_forall_minimalPeriod_pos]
    intro x
    exact Empty.elim x
  · rw [hasFiniteMultiplicity_iff]
    intro ℓ
    by_cases h1 : ℓ = 1
    · subst h1
      rw [cycleEncard_one_some_one]
      simp
    · rw [cycleEncard_one_eq_zero (fun h ↦ h1 (Option.some.inj h))]
      exact ENat.natCast_lt_top 0
  · intro k
    rw [fixedPointEncard_one]
    simp
  · intro h
    have h' : ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧
          ∀ k : ℕ+, σ.fixedPointEncard k = ((0 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_zero] using h
    obtain ⟨k₀, hk₀⟩ := ((arithFunction_fixedPoint_characterization (fun _ ↦ 0)).mp h').1
    exact lt_irrefl 0 hk₀
  · have h1_real : ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧
          ∀ k : ℕ+, σ.fixedPointEncard k = ((1 : ℕ) : ℕ∞) := by
      have hall := (finite_iff_forall_perm_finiteType_finiteMult_bounded (Fin 1)).mp inferInstance 1
      refine ⟨Fin 1, inferInstance, ⟨0⟩, 1, hall.1, hall.2.1, fun k ↦ ?_⟩
      rw [fixedPointEncard_one, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact (arithFunction_fixedPoint_characterization (fun _ ↦ 1)).mpr
      ((arithFunction_fixedPoint_characterization (fun _ ↦ 1)).mp h1_real)

end DiscrepancyOne

section DiscrepancyTwo

/-- Counterexample to the finite-termination upper index `r` in Section 3 (`main.tex:761–769`):
for `f := fun _ : ℕ+ ↦ (1 : ℤ)` (which satisfies `f 1 ≠ 0`), `r = 2` is the smallest positive
index where `Papers.arxiv_2206_04021.algoSeq f r = fun _ ↦ 0`, yet there exist no strictly
increasing `ℓ : Fin 2 → ℕ+`, multiplicities `q : Fin 2 → ℕ+`, `n = ∑ j : Fin 2, q j * ℓ j`, and
`σ : Equiv.Perm (Fin n)` with `σ.cycleEncard (some (ℓ j)) = q j` and
`σ.fixedPointEncard k = 1` (`= ((f k).toNat : ℕ∞)`). In
`Papers.arxiv_2206_04021.algoSeq_finite_termination`, the index type is corrected to
`Fin ((r : ℕ) - 1)`. -/
theorem erratum_algo_finite_termination_index_counterexample :
    (∃ k : ℕ+, (fun _ : ℕ+ ↦ (1 : ℤ)) k ≠ 0) ∧
    algoSeq (fun _ : ℕ+ ↦ (1 : ℤ)) 2 = (fun _ ↦ 0) ∧
    (∀ i : ℕ+, i < 2 → algoSeq (fun _ : ℕ+ ↦ (1 : ℤ)) i ≠ (fun _ ↦ 0)) ∧
    ¬ ∃ (ℓ q : Fin 2 → ℕ+) (n : ℕ) (σ : Perm (Fin n)),
      StrictMono ℓ ∧
      n = ∑ j : Fin 2, (q j : ℕ) * (ℓ j : ℕ) ∧
      (∀ j : Fin 2, σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞)) ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = 1) := by
  let f : ℕ+ → ℤ := fun _ ↦ 1
  have hact : algoActive f := (algoActive_iff).mpr ⟨fun _ ↦ zero_le_one, 1, zero_lt_one⟩
  have hell : algoEll f hact = 1 :=
    (algoEll_eq_iff f hact 1).mpr ⟨zero_lt_one, fun _ hk ↦ False.elim (not_lt_of_ge one_le hk)⟩
  have hpeel : algoPeelReady f := (algoPeelReady_iff).mpr ⟨hact,
    by rw [hell]; exact one_dvd _, fun d ↦ by rw [hell]; exact le_rfl⟩
  have h2 : algoSeq f 2 = fun _ ↦ 0 := by
    rw [show (2 : ℕ+) = 1 + 1 from rfl, algoSeq_add_one, algoSeq_one]
    ext k
    rw [algoStep_of_algoPeelReady hpeel hact k, hell, PNat.one_coe, ite_eq_left (one_dvd _)]
    rfl
  have hmin : ∀ i : ℕ+, i < 2 → algoSeq f i ≠ fun _ ↦ 0 := by
    intro i hi h0
    have hi1 : i = 1 := PNat.coe_inj.mp (by
      have hip : 1 ≤ (i : ℕ) := i.pos
      have hilt : (i : ℕ) < 2 := (PNat.coe_lt_coe i 2).mp hi
      rw [PNat.one_coe]
      omega)
    rw [hi1, algoSeq_one] at h0
    exact one_ne_zero (congrFun h0 1)
  refine ⟨⟨1, one_ne_zero⟩, h2, hmin, ?_⟩
  rintro ⟨ℓ, q, n, σ, hmono, _, hC, hF⟩
  let k : ℕ+ := ℓ 0 * ℓ 1
  have hlt : ℓ 0 < ℓ 1 := hmono (by decide : (0 : Fin 2) < 1)
  have hne : (ℓ 0 : ℕ) ≠ (ℓ 1 : ℕ) := ((PNat.coe_lt_coe _ _).mpr hlt).ne
  have hmem0 : (ℓ 0 : ℕ) ∈ (k : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [PNat.mul_coe]; exact dvd_mul_right _ _, k.ne_zero⟩
  have hmem1 : (ℓ 1 : ℕ) ∈ (k : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨by rw [PNat.mul_coe]; exact dvd_mul_left _ _, k.ne_zero⟩
  let g : ℕ → ℕ∞ := fun d ↦ if hd : 0 < d then (d : ℕ∞) * σ.cycleEncard (some ⟨d, hd⟩) else 0
  have hsub : ({(ℓ 0 : ℕ), (ℓ 1 : ℕ)} : Finset ℕ) ⊆ (k : ℕ).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem0
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact hmem1
  have hsum_le : g (ℓ 0 : ℕ) + g (ℓ 1 : ℕ) ≤ ∑ d ∈ (k : ℕ).divisors, g d := by
    simpa only [Finset.sum_pair hne] using Finset.sum_le_sum_of_subset (f := g) hsub
  have hg0 : g (ℓ 0 : ℕ) = (ℓ 0 : ℕ∞) * (q 0 : ℕ∞) := by
    dsimp only [g]
    rw [dite_eq_left (ℓ 0).pos, show (⟨(ℓ 0 : ℕ), (ℓ 0).pos⟩ : ℕ+) = ℓ 0 from rfl, hC 0]
  have hg1 : g (ℓ 1 : ℕ) = (ℓ 1 : ℕ∞) * (q 1 : ℕ∞) := by
    dsimp only [g]
    rw [dite_eq_left (ℓ 1).pos, show (⟨(ℓ 1 : ℕ), (ℓ 1).pos⟩ : ℕ+) = ℓ 1 from rfl, hC 1]
  have hsum_eq : ∑ d ∈ (k : ℕ).divisors, g d = 1 := by
    rw [← fixedPointEncard_eq_sum_divisors σ k, hF k]
  rw [hg0, hg1, hsum_eq] at hsum_le
  have hnat_le : (ℓ 0 : ℕ) * (q 0 : ℕ) + (ℓ 1 : ℕ) * (q 1 : ℕ) ≤ 1 := by
    apply Nat.cast_le (α := ℕ∞).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hsum_le
  have hl0 : 1 ≤ (ℓ 0 : ℕ) := (ℓ 0).pos
  have hl1 : 2 ≤ (ℓ 1 : ℕ) := by
    have hlt_nat : (ℓ 0 : ℕ) < (ℓ 1 : ℕ) := hlt
    omega
  have hq0 : 1 ≤ (q 0 : ℕ) := (q 0).pos
  have hq1 : 1 ≤ (q 1 : ℕ) := (q 1).pos
  nlinarith

/-- Repaired finite-termination output from `Papers.arxiv_2206_04021.algoSeq_finite_termination`
on `f := fun _ : ℕ+ ↦ (1 : ℤ)` at `r = 2`: using index type `Fin ((2 : ℕ) - 1) = Fin 1`,
`Papers.arxiv_2206_04021.algoSeq_finite_termination` yields `ℓ 0 = 1`, `q 0 = 1`, `n = 1`, and a
permutation on `Fin 1` realizing `f`. -/
theorem erratum_algo_finite_termination_repaired_const_one :
    ∃ (ℓ q : Fin 1 → ℕ+) (n : ℕ) (σ : Perm (Fin n)),
      StrictMono ℓ ∧
      n = ∑ j, (q j : ℕ) * (ℓ j : ℕ) ∧
      n = 1 ∧
      ℓ 0 = 1 ∧
      q 0 = 1 ∧
      (∀ j, σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞)) ∧
      (∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0) ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = 1) := by
  have hex := erratum_algo_finite_termination_index_counterexample
  obtain ⟨_, ℓ₀, q₀, n, σ, hmono₀, hn₀, _, hC₀, hnot₀, hF⟩ :=
    algoSeq_finite_termination hex.1 hex.2.1 hex.2.2.1
  have hr_eq : ((2 : ℕ+) : ℕ) - 1 = 1 := rfl
  let e : Fin 1 ≃ Fin (((2 : ℕ+) : ℕ) - 1) := _root_.finCongr hr_eq.symm
  let ℓ : Fin 1 → ℕ+ := ℓ₀ ∘ e
  let q : Fin 1 → ℕ+ := q₀ ∘ e
  have hmono : StrictMono ℓ := fun a b hab ↦ hmono₀ (by exact hab)
  have hC : ∀ j : Fin 1, σ.cycleEncard (some (ℓ j)) = (q j : ℕ∞) := fun j ↦ hC₀ (e j)
  have hnot : ∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0 := fun k hk ↦
    hnot₀ k fun ⟨j, hj⟩ ↦ hk ⟨e.symm j, by
      dsimp only [ℓ, Function.comp_apply]; rw [e.apply_symm_apply, hj]⟩
  have hn : n = ∑ j : Fin 1, (q j : ℕ) * (ℓ j : ℕ) :=
    hn₀.trans (Equiv.sum_comp e (fun j ↦ (q₀ j : ℕ) * (ℓ₀ j : ℕ))).symm
  have hF1 : ∀ k : ℕ+, σ.fixedPointEncard k = 1 := fun k ↦ (hF k).2
  let g : ℕ → ℕ∞ := fun d ↦ if hd : 0 < d then (d : ℕ∞) * σ.cycleEncard (some ⟨d, hd⟩) else 0
  have hmem : (ℓ 0 : ℕ) ∈ (ℓ 0 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (ℓ 0).ne_zero⟩
  have hle_enc : g (ℓ 0 : ℕ) ≤ ∑ d ∈ (ℓ 0 : ℕ).divisors, g d :=
    Finset.single_le_sum (f := g) (fun _ _ ↦ bot_le) hmem
  have hg : g (ℓ 0 : ℕ) = (ℓ 0 : ℕ∞) * (q 0 : ℕ∞) := by
    dsimp only [g]
    rw [dite_eq_left (ℓ 0).pos, show (⟨(ℓ 0 : ℕ), (ℓ 0).pos⟩ : ℕ+) = ℓ 0 from rfl, hC 0]
  rw [hg, ← fixedPointEncard_eq_sum_divisors σ (ℓ 0), hF1 (ℓ 0)] at hle_enc
  have hle_nat : (ℓ 0 : ℕ) * (q 0 : ℕ) ≤ 1 := by
    apply Nat.cast_le (α := ℕ∞).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using hle_enc
  have hl0 : 1 ≤ (ℓ 0 : ℕ) := (ℓ 0).pos
  have hq0 : 1 ≤ (q 0 : ℕ) := (q 0).pos
  have hℓ0 : ℓ 0 = 1 := PNat.coe_inj.mp (by nlinarith)
  have hq0_eq : q 0 = 1 := PNat.coe_inj.mp (by nlinarith)
  have hn1 : n = 1 := by
    rw [hn, show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Finset.sum_singleton, hℓ0, hq0_eq]
    rfl
  exact ⟨ℓ, q, n, σ, hmono, hn, hn1, hℓ0, hq0_eq, hC, hnot, hF1⟩

end DiscrepancyTwo

section DiscrepancyThree

/-- Counterexample to carrier finiteness in the non-terminating branch of Section 3
(`main.tex:771–784`): the sum-of-divisors function `s(m) = ArithmeticFunction.sigma 1 m` is nonzero
and its peeling sequence `Papers.arxiv_2206_04021.algoSeq s j` never hits `0` or `-1`, yet `s`
cannot be realized as `σ.fixedPointEncard` on any nonempty finite type `α : Type u`. See
`Papers.arxiv_2206_04021.algoSeq_infinite_continuation` for the repaired countably infinite
realization on `ℕ+`. -/
theorem erratum_algo_infinite_not_finite_counterexample.{u} :
    (∃ k : ℕ+, (ArithmeticFunction.sigma 1 (k : ℕ) : ℤ) ≠ 0) ∧
    (∀ j : ℕ+,
      algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j ≠ (fun _ ↦ 0) ∧
      algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j ≠ (fun _ ↦ -1)) ∧
    ¬ ∃ (α : Type u) (_ : Finite α) (_ : Nonempty α) (σ : Perm α),
      ∀ k : ℕ+, σ.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞) := by
  refine ⟨⟨1, by simp⟩, algoSeq_sigma_one_ne_zero_ne_neg_one, ?_⟩
  rintro ⟨α, _, _, σ, hF⟩
  have hf : ∀ k : ℕ+, 0 ≤ (ArithmeticFunction.sigma 1 (k : ℕ) : ℤ) ∧
      σ.fixedPointEncard k = (((ArithmeticFunction.sigma 1 (k : ℕ) : ℤ).toNat) : ℕ∞) :=
    fun k ↦ ⟨Int.natCast_nonneg _, by rw [Int.toNat_natCast, hF k]⟩
  obtain ⟨_, r, hr⟩ := exists_algoSeq_eq_zero_of_finite σ hf
  exact (algoSeq_sigma_one_ne_zero_ne_neg_one r).1 hr

/-- Counterexample to the cycle-count formula `C_σ(ℓ_j) = q_j ℓ_j` in the non-terminating branch
of Section 3 (`main.tex:771–784`): for `s(m) = ArithmeticFunction.sigma 1 m`, every step `j : ℕ+`
is peel-ready with `ℓ_j = Papers.arxiv_2206_04021.algoEll (algoSeq s j) ... = j` and
`q_j = Papers.arxiv_2206_04021.algoMult (algoSeq s j) ... = 1`, yet there exist no strictly
increasing `ℓ : ℕ+ → ℕ+`, multiplicities `q : ℕ+ → ℕ+`, type `α : Type u`, and permutation
`σ : Equiv.Perm α` satisfying `σ.cycleEncard (some (ℓ j)) = q j * ℓ j`,
`σ.cycleEncard (some k) = 0` for `k ∉ Set.range ℓ`, and `σ.fixedPointEncard k = s(k)` (since
`σ.fixedPointEncard k = s(k)` forces `σ.cycleEncard (some k) = 1` for all `k : ℕ+`, so
`2 ∈ Set.range ℓ` and `1 = q j * 2 ≥ 2`). See
`Papers.arxiv_2206_04021.algoSeq_infinite_continuation` for the repaired statement with
`C_σ(ℓ_j) = q_j`. -/
theorem erratum_algo_infinite_cycleCount_counterexample.{u} :
    (∀ j : ℕ+, algoPeelReady
      (algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j)) ∧
    (∀ (j : ℕ+)
      (hg : algoActive
        (algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j)),
      algoEll
        (algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j) hg = j) ∧
    (∀ (j : ℕ+)
      (hp : algoPeelReady
        (algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j)),
      algoMult
        (algoSeq (fun m : ℕ+ ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)) j) hp = 1) ∧
    ¬ ∃ (α : Type u) (ℓ q : ℕ+ → ℕ+) (σ : Perm α),
      StrictMono ℓ ∧
      (∀ j : ℕ+, σ.cycleEncard (some (ℓ j)) = (((q j : ℕ) * (ℓ j : ℕ) : ℕ) : ℕ∞)) ∧
      (∀ k : ℕ+, k ∉ _root_.Set.range ℓ → σ.cycleEncard (some k) = 0) ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞)) := by
  let s : ℕ+ → ℤ := fun m ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)
  have hpeel : ∀ j : ℕ+, algoPeelReady (algoSeq s j) := fun j ↦
    algoPeelReady_of_algoSeq_ne_zero_of_ne_neg_one
      (algoSeq_sigma_one_ne_zero_ne_neg_one j).1
      (algoSeq_sigma_one_ne_zero_ne_neg_one (j + 1)).2
  have hell : ∀ (j : ℕ+) (hg : algoActive (algoSeq s j)), algoEll (algoSeq s j) hg = j :=
    fun j hg ↦ (algoEll_eq_iff (algoSeq s j) hg j).mpr
      ⟨by rw [algoSeq_sigma_one_self j]; exact Int.natCast_pos.mpr j.pos,
       fun m hm ↦ algoSeq_sigma_one_of_lt hm⟩
  have hmult : ∀ (j : ℕ+) (hp : algoPeelReady (algoSeq s j)), algoMult (algoSeq s j) hp = 1 := by
    intro j hp
    have hmul := algoMult_mul_algoEll_eq (algoSeq s j) hp hp.active
    rw [hell j hp.active, algoSeq_sigma_one_self j] at hmul
    have hj_ne : ((j : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr j.ne_zero
    have hmul' : ((algoMult (algoSeq s j) hp : ℕ) : ℤ) * ((j : ℕ) : ℤ) =
        (1 : ℤ) * ((j : ℕ) : ℤ) := by
      simpa only [one_mul] using hmul
    exact PNat.coe_inj.mp (Int.ofNat.inj (mul_right_cancel₀ hj_ne hmul'))
  refine ⟨hpeel, hell, hmult, ?_⟩
  rintro ⟨α, ℓ, q, σ, _, hC, hnot, hF⟩
  have hm : σ.HasFiniteMultiplicity :=
    (hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ).mpr fun k ↦ by
      rw [hF k]
      exact ENat.natCast_lt_top _
  have hC_one : ∀ k : ℕ+, σ.cycleEncard (some k) = 1 := fun k ↦ by
    rw [cycleEncard_eq_of_fixedPointEncard_eq hm sigma0_hasFiniteMultiplicity
      (fun m ↦ (hF m).trans (nathansonSigma0_fixedPointEncard m).symm) k]
    exact sigma0_cycleEncard_some k
  have h2_mem : (2 : ℕ+) ∈ _root_.Set.range ℓ := by
    by_contra h2_not
    have h0 := hnot 2 h2_not
    rw [hC_one 2] at h0
    exact one_ne_zero h0
  obtain ⟨j, hj⟩ := h2_mem
  have h2_eq := hC j
  rw [hj, hC_one 2] at h2_eq
  have h2_nat : 1 = (q j : ℕ) * 2 := Nat.cast_injective (R := ℕ∞) h2_eq
  have hq_pos : 1 ≤ (q j : ℕ) := (q j).pos
  omega

/-- Repaired non-terminating realization from
`Papers.arxiv_2206_04021.algoSeq_infinite_continuation` on
`s(m) = ArithmeticFunction.sigma 1 m`: the algorithm yields `ℓ j = j`, `q j = 1`, and a
finite-type, finite-multiplicity permutation `σ : Equiv.Perm ℕ+` (explicitly witnessed by
`Papers.arxiv_2206_04021.nathansonSigma0`) with `σ.cycleEncard (some j) = 1` and
`σ.fixedPointEncard k = ArithmeticFunction.sigma 1 k`. -/
theorem erratum_algo_infinite_repaired_sigma_one :
    (∃ (ℓ q : ℕ+ → ℕ+) (σ : Perm ℕ+),
      StrictMono ℓ ∧
      σ.IsFiniteType ∧
      σ.HasFiniteMultiplicity ∧
      (∀ j : ℕ+, ℓ j = j ∧ q j = 1 ∧ σ.cycleEncard (some j) = 1) ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞))) ∧
    (nathansonSigma0.IsFiniteType ∧ nathansonSigma0.HasFiniteMultiplicity ∧
      (∀ j : ℕ+, nathansonSigma0.cycleEncard (some j) = 1) ∧
      (∀ k : ℕ+,
        nathansonSigma0.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞))) := by
  let s : ℕ+ → ℤ := fun m ↦ (ArithmeticFunction.sigma 1 (m : ℕ) : ℤ)
  obtain ⟨ℓ, q, σ, hmono, hft, hm, hC, hnot, hF⟩ := algoSeq_infinite_continuation
    (fun j ↦ (algoSeq_sigma_one_ne_zero_ne_neg_one j).1)
    (fun j ↦ (algoSeq_sigma_one_ne_zero_ne_neg_one j).2)
  have hF_sigma : ∀ k : ℕ+, σ.fixedPointEncard k = (ArithmeticFunction.sigma 1 (k : ℕ) : ℕ∞) :=
    fun k ↦ by simpa [s, Int.toNat_natCast] using (hF k).2
  have hC_one : ∀ j : ℕ+, σ.cycleEncard (some j) = 1 := fun j ↦ by
    rw [cycleEncard_eq_of_fixedPointEncard_eq hm sigma0_hasFiniteMultiplicity
      (fun k ↦ (hF_sigma k).trans (nathansonSigma0_fixedPointEncard k).symm) j]
    exact (nathansonSigma0_cycle_properties j).2.2
  have hsurj : Function.Surjective ℓ := fun j ↦ by
    by_contra hnot_mem
    have h0 := hnot j hnot_mem
    rw [hC_one j] at h0
    exact one_ne_zero h0
  have hℓ_id : ∀ j : ℕ+, ℓ j = j := strictMono_surjective_pnat_eq_id hmono hsurj
  have hq_one : ∀ j : ℕ+, q j = 1 := fun j ↦ by
    have hq_enc : (q j : ℕ∞) = 1 := by
      rw [← hC j, hℓ_id j, hC_one j]
    exact PNat.coe_inj.mp (Nat.cast_injective (R := ℕ∞) hq_enc)
  refine ⟨⟨ℓ, q, σ, hmono, hft, hm, fun j ↦ ⟨hℓ_id j, hq_one j, hC_one j⟩, hF_sigma⟩,
    ⟨(nathansonSigma0_cycle_properties 1).1, (nathansonSigma0_cycle_properties 1).2.1,
      fun j ↦ (nathansonSigma0_cycle_properties j).2.2, nathansonSigma0_fixedPointEncard⟩⟩

end DiscrepancyThree

section DiscrepancyFour

/-- Counterexample to the unguarded periodicity converse in Section 4
(`main.tex:806–810, 835–859`): without finite multiplicity, there exists a finite-type
permutation `σ : Equiv.Perm ℕ+` with unbounded finite cycle lengths whose fixed-point counting
function is identically `⊤` (hence `1`-periodic). See
`Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`
for the repaired characterization under `Equiv.Perm.HasFiniteMultiplicity`. -/
theorem erratum_theorem4_const_top_counterexample :
    ∃ σ : Perm ℕ+,
      σ.IsFiniteType ∧
      ¬ σ.IsCycleBounded ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = ⊤) ∧
      (∀ k : ℕ+, σ.fixedPointEncard (k + 1) = σ.fixedPointEncard k) := by
  let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
    | none => 0
    | some ℓ => if ℓ = 1 then ⊤ else 1
  obtain ⟨σ, hσ⟩ := exists_pnat_perm_cycleEncard_eq C (Or.inr (Or.inl ⟨1, ite_eq_left rfl⟩))
  have hft : σ.IsFiniteType := isFiniteType_iff.mpr (hσ none)
  have hnb : ¬ σ.IsCycleBounded := by
    rintro ⟨lStar, hlStar⟩
    have hlt : lStar < lStar + 1 :=
      (PNat.coe_lt_coe lStar (lStar + 1)).mp (by rw [PNat.add_coe, PNat.one_coe]; omega)
    have hne : lStar + 1 ≠ 1 := fun heq ↦ by
      have hval := congrArg PNat.val heq
      rw [PNat.add_coe, PNat.one_coe] at hval
      have hpos : 1 ≤ (lStar : ℕ) := lStar.pos
      omega
    have h0 := hlStar (lStar + 1) hlt
    rw [hσ (some (lStar + 1))] at h0
    dsimp only [C] at h0
    rw [ite_eq_right hne] at h0
    exact one_ne_zero h0
  have htop : ∀ k : ℕ+, σ.fixedPointEncard k = ⊤ := fun k ↦
    (fixedPointEncard_eq_top_iff σ k).mpr ⟨1, one_dvd _, by
      rw [hσ (some 1)]
      dsimp only [C]
      exact ite_eq_left rfl⟩
  exact ⟨σ, hft, hnb, htop, fun k ↦ (htop (k + 1)).trans (htop k).symm⟩

/-- Refined counterexample to the unguarded periodicity converse in Section 4
(`main.tex:806–810, 835–859`): taking `C_σ(2) = ⊤`, `C_σ(2(n + 2)) = 1` for all `n : ℕ`, and
`C_σ = 0` otherwise produces a finite-type permutation `σ : Equiv.Perm ℕ+` with unbounded finite
cycle lengths whose fixed-point counting function takes finite value `0` at odd `k` and `⊤` at
even `k`, and is strictly `2`-periodic. See
`Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`
for the repaired characterization under `Equiv.Perm.HasFiniteMultiplicity`. -/
theorem erratum_theorem4_period_two_counterexample :
    ∃ σ : Perm ℕ+,
      σ.IsFiniteType ∧
      σ.cycleEncard (some 2) = ⊤ ∧
      (∀ n : ℕ, σ.cycleEncard (some ⟨2 * (n + 2), Nat.mul_pos Nat.two_pos (Nat.succ_pos _)⟩) = 1) ∧
      ¬ σ.IsCycleBounded ∧
      (∀ k : ℕ+, σ.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0) ∧
      (∀ k : ℕ+, σ.fixedPointEncard (k + 2) = σ.fixedPointEncard k) := by
  let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
    | none => 0
    | some ℓ => if (ℓ : ℕ) = 2 then ⊤ else if Even (ℓ : ℕ) then 1 else 0
  obtain ⟨σ, hσ⟩ :=
    exists_pnat_perm_cycleEncard_eq C (Or.inr (Or.inl ⟨2, ite_eq_left rfl⟩))
  have hft : σ.IsFiniteType := isFiniteType_iff.mpr (hσ none)
  have h2 : σ.cycleEncard (some 2) = ⊤ := by
    rw [hσ (some 2)]
    exact ite_eq_left rfl
  have heven_big :
      ∀ n : ℕ,
        σ.cycleEncard (some ⟨2 * (n + 2), Nat.mul_pos Nat.two_pos (Nat.succ_pos _)⟩) = 1 := by
    intro n
    let ℓ : ℕ+ := ⟨2 * (n + 2), Nat.mul_pos Nat.two_pos (Nat.succ_pos _)⟩
    rw [hσ (some ℓ)]
    dsimp only [C]
    have hne2 : (ℓ : ℕ) ≠ 2 := by change 2 * (n + 2) ≠ 2; omega
    have hev : Even (ℓ : ℕ) := ⟨n + 2, by change 2 * (n + 2) = (n + 2) + (n + 2); omega⟩
    rw [ite_eq_right hne2, ite_eq_left hev]
  have hnb : ¬ σ.IsCycleBounded := by
    rintro ⟨lStar, hlStar⟩
    let ℓ : ℕ+ := ⟨2 * ((lStar : ℕ) + 2), Nat.mul_pos Nat.two_pos (Nat.succ_pos _)⟩
    have hlt : lStar < ℓ :=
      (PNat.coe_lt_coe lStar ℓ).mp (by change (lStar : ℕ) < 2 * ((lStar : ℕ) + 2); omega)
    have h0 := hlStar ℓ hlt
    rw [heven_big (lStar : ℕ)] at h0
    exact one_ne_zero h0
  have hfix : ∀ k : ℕ+, σ.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 := by
    intro k
    by_cases hk : Even (k : ℕ)
    · rw [ite_eq_left hk, fixedPointEncard_eq_top_iff]
      exact ⟨2, even_iff_two_dvd.mp hk, h2⟩
    · rw [ite_eq_right hk, fixedPointEncard_eq_zero_iff]
      intro d hdvd
      have hd_odd : ¬ Even (d : ℕ) := fun hd_even ↦
        hk (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hd_even).trans hdvd))
      have hd_ne2 : (d : ℕ) ≠ 2 := fun h ↦ hd_odd (h ▸ even_two)
      rw [hσ (some d)]
      dsimp only [C]
      rw [ite_eq_right hd_ne2, ite_eq_right hd_odd]
  have hper : ∀ k : ℕ+, σ.fixedPointEncard (k + 2) = σ.fixedPointEncard k := by
    intro k
    rw [hfix (k + 2), hfix k]
    simp [PNat.add_coe, Nat.even_add]
  exact ⟨σ, hft, h2, heven_big, hnb, hfix, hper⟩

/-- Contrast with
`Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`
(`main.tex:806–810, 835–859`): any unbounded permutation with periodic `Equiv.Perm.fixedPointEncard`
must fail `Equiv.Perm.HasFiniteMultiplicity`, while under `Equiv.Perm.HasFiniteMultiplicity`,
`Papers.arxiv_2206_04021.nathansonSigma0` is unbounded and hence has non-periodic
`Equiv.Perm.fixedPointEncard`. -/
theorem erratum_theorem4_repaired_contrast.{u} :
    (∀ {α : Type u} {σ : Perm α}, ¬ σ.IsCycleBounded →
      (∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k) →
        ¬ σ.HasFiniteMultiplicity) ∧
    (nathansonSigma0.HasFiniteMultiplicity ∧ ¬ nathansonSigma0.IsCycleBounded ∧
      ¬ ∃ m : ℕ+, ∀ k : ℕ+,
        nathansonSigma0.fixedPointEncard (k + m) = nathansonSigma0.fixedPointEncard k) :=
  ⟨fun hnb hper hm ↦
      hnb ((periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity hm).mp hper),
    sigma0_hasFiniteMultiplicity, sigma0_not_isCycleBounded,
    not_periodic_fixedPointEncard_sigma0⟩

end DiscrepancyFour

end Papers.arxiv_2206_04021
