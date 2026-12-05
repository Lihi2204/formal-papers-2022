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

public import Papers.arxiv_2206_04021.Examples

/-!
# Periodicity of Fixed-Point Counting Functions

This module formalizes Section 4 of Melvyn B. Nathanson, *Arithmetic functions and fixed points of
powers of permutations* (`arXiv:2206.04021`, `main.tex`),
characterizing permutations whose fixed-point counting functions are periodic:

1. **Finite-order and finite-carrier periodicity**: every permutation `σ` of finite order has
   periodic `Equiv.Perm.zpowFixedPointEncard` on `ℤ` and periodic `Equiv.Perm.fixedPointEncard` on
   `ℕ+` with period `orderOf σ`, and in particular every permutation on a finite type has periodic
   `Equiv.Perm.fixedPointEncard`.
2. **Bounded cycle lengths and periodicity**: every cycle-bounded permutation `σ` (with explicit
   witness `m = (Finset.Icc 1 ℓ*).lcm id` when all finite cycles have length at most `ℓ*`) has a
   periodic `Equiv.Perm.fixedPointEncard` on `ℕ+`; conversely, under
   `Equiv.Perm.HasFiniteMultiplicity`, periodicity of `Equiv.Perm.fixedPointEncard` characterizes
   `Equiv.Perm.IsCycleBounded`.
3. **Unbounded counterexample**: Nathanson's triangular-block permutation
   `Papers.arxiv_2206_04021.nathansonSigma0` has `Equiv.Perm.cycleEncard (some ℓ) = 1` for every
   `ℓ : ℕ+`, finite multiplicity, and fixed-point counts equal to the sum-of-divisors function
   `ArithmeticFunction.sigma 1`, hence does not have a periodic fixed-point counting function.

## Main declarations

- `Papers.arxiv_2206_04021.zpowFixedPointEncard_periodic_of_isOfFinOrder`,
  `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isOfFinOrder`,
  `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_finite`: periodicity of
  `Equiv.Perm.zpowFixedPointEncard` and `Equiv.Perm.fixedPointEncard` with period `orderOf σ` for
  finite-order permutations and permutations of finite types.
- `Papers.arxiv_2206_04021.fixedPointEncard_periodic_lcm_of_isCycleBounded`,
  `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isCycleBounded_general`,
  `Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`:
  explicit `lcm`-period witness for cycle-bounded permutations and equivalence between periodicity
  of `Equiv.Perm.fixedPointEncard` and `Equiv.Perm.IsCycleBounded` under
  `Equiv.Perm.HasFiniteMultiplicity`.
- `Papers.arxiv_2206_04021.le_fixedPointNatCount_nathansonSigma0`,
  `Papers.arxiv_2206_04021.not_periodic_fixedPointEncard_sigma0`: lower bound and non-periodicity
  of `Equiv.Perm.fixedPointEncard` for `Papers.arxiv_2206_04021.nathansonSigma0`, deduced from
  `Papers.arxiv_2206_04021.sigma0_fixedPointNatCount_eq_sigma`,
  `Papers.arxiv_2206_04021.sigma0_hasFiniteMultiplicity`, and
  `Papers.arxiv_2206_04021.sigma0_not_isCycleBounded`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{FixedPoint:order=period}`, lines 795–802):
    `Papers.arxiv_2206_04021.zpowFixedPointEncard_periodic_of_isOfFinOrder`,
    `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isOfFinOrder`,
    `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_finite`.
  - Section 4 (`\label{FixedPoint:theorem:periodic}`, lines 806–861):
    `Papers.arxiv_2206_04021.fixedPointEncard_periodic_lcm_of_isCycleBounded`,
    `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isCycleBounded_general`,
    `Papers.arxiv_2206_04021.not_periodic_fixedPointEncard_sigma0`, and
  `Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`.
  - Section 2 (`lines 600–608`) and Section 4 (`lines 856–861`):
    `Papers.arxiv_2206_04021.le_fixedPointNatCount_nathansonSigma0`.

## Formalization Notes

- In `main.tex` (Section 4,
  lines 806–861), the converse direction states that periodicity of $F_X(\sigma^k)$ implies
  boundedness of $\sigma$ without an explicit finite-multiplicity hypothesis. Without
  `Equiv.Perm.HasFiniteMultiplicity`, a permutation with infinitely many `1`-cycles and cycles of
  arbitrarily large finite length has $F_X(\sigma^k) = \infty$ for all $k \ge 1$ (hence
  `1`-periodic) while failing `Equiv.Perm.IsCycleBounded`, as shown by
  `Equiv.Perm.exists_not_isCycleBounded_periodic_fixedPointEncard`. Accordingly,
  `Papers.arxiv_2206_04021.periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity`
  includes `σ.HasFiniteMultiplicity` (while the forward direction
  `Papers.arxiv_2206_04021.fixedPointEncard_periodic_of_isCycleBounded_general` holds
  unconditionally).
- Additionally, the proof of `\label{FixedPoint:theorem:periodic}` (`lines 829–833`) asserts that
  `F_X(\sigma^{k+m}) = F_X(\sigma^k)` for all $k \in \mathbb{Z}$ after passing to the finite part;
  on the ambient set $X$, `Equiv.Perm.zpowFixedPointEncard` satisfies $m$-periodicity on all of
  $\mathbb{Z}$ when $\sigma$ has finite order (no infinite cycles), whereas if $\sigma$ contains
  infinite cycles then `zpowFixedPointEncard 0 = ENat.card α` differs from
  `zpowFixedPointEncard m` when `σ.fixedPointEncard m` is smaller than `ENat.card α`. On `ℕ+`,
  `Equiv.Perm.fixedPointEncard` depends only on `σ.finitePart` and is periodic whenever
  `σ.IsCycleBounded`.
- Elsewhere in the formalization scope of this module: None.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section FiniteOrderAndFiniteCarrier

variable {α : Type*}

/-- If `σ : Equiv.Perm α` has finite order, then `0 < orderOf σ` and
`Equiv.Perm.zpowFixedPointEncard σ` is `orderOf σ`-periodic on `ℤ`. -/
theorem zpowFixedPointEncard_periodic_of_isOfFinOrder {σ : Perm α} (hfin : IsOfFinOrder σ) :
    0 < orderOf σ ∧
      ∀ k : ℤ, σ.zpowFixedPointEncard (k + (orderOf σ : ℤ)) = σ.zpowFixedPointEncard k :=
  ⟨hfin.orderOf_pos,
    zpowFixedPointEncard_add_of_pow_eq_one (m := ⟨orderOf σ, hfin.orderOf_pos⟩)
      (pow_orderOf_eq_one σ)⟩

/-- If `σ : Equiv.Perm α` has finite order, then `Equiv.Perm.fixedPointEncard σ` is periodic on
`ℕ+` with period `⟨orderOf σ, hfin.orderOf_pos⟩`. -/
theorem fixedPointEncard_periodic_of_isOfFinOrder {σ : Perm α} (hfin : IsOfFinOrder σ) :
    ∀ k : ℕ+,
      σ.fixedPointEncard (k + ⟨orderOf σ, hfin.orderOf_pos⟩) = σ.fixedPointEncard k :=
  fixedPointEncard_add_of_pow_eq_one (m := ⟨orderOf σ, hfin.orderOf_pos⟩) (pow_orderOf_eq_one σ)

/-- Every permutation `σ` on a finite type `α` has periodic `Equiv.Perm.fixedPointEncard` with
period `⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos⟩`. -/
theorem fixedPointEncard_periodic_of_finite [Finite α] (σ : Perm α) :
    ∀ k : ℕ+,
      σ.fixedPointEncard (k + ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos⟩) =
        σ.fixedPointEncard k :=
  fixedPointEncard_periodic_of_isOfFinOrder (isOfFinOrder_of_finite σ)

end FiniteOrderAndFiniteCarrier

section CycleBoundedPeriodicity

variable {α : Type*}

/-- If every finite cycle of `σ : Equiv.Perm α` has length at most `lStar : ℕ+`, then
`m = (Finset.Icc 1 (lStar : ℕ)).lcm id` is a positive period for `Equiv.Perm.fixedPointEncard σ`
on `ℕ+`. -/
theorem fixedPointEncard_periodic_lcm_of_isCycleBounded {σ : Perm α} {lStar : ℕ+}
    (hlStar : ∀ ℓ : ℕ+, lStar < ℓ → σ.cycleEncard (some ℓ) = 0) :
    ∃ m : ℕ+, (m : ℕ) = (Finset.Icc 1 (lStar : ℕ)).lcm id ∧
      ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k := by
  let M : ℕ := (Finset.Icc 1 (lStar : ℕ)).lcm id
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun hzero ↦ by
    rw [Finset.lcm_eq_zero_iff] at hzero
    rcases hzero with ⟨d, hd, hdz⟩
    simp only [Finset.mem_Icc, id_eq] at hd hdz
    omega
  have hpow : σ.finitePart ^ M = 1 := by
    apply Perm.ext
    intro x
    have hpos : 0 < Function.minimalPeriod σ.finitePart x :=
      (isFiniteType_iff_forall_minimalPeriod_pos σ.finitePart).mp (isFiniteType_finitePart σ) x
    set ℓ : ℕ+ := ⟨Function.minimalPeriod σ.finitePart x, hpos⟩
    have hle : ℓ ≤ lStar := by
      by_contra hlt
      push Not at hlt
      have hzero : σ.finitePart.cycleEncard (some ℓ) = 0 := by
        rw [cycleEncard_finitePart_some]
        exact hlStar ℓ hlt
      rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
        at hzero
      exact hzero (mkOrbitQuotient σ.finitePart x) (orbitLength_mkOrbitQuotient_eq_some_iff.mpr rfl)
    have hdvd : (ℓ : ℕ) ∣ M := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ℓ.pos, hle⟩)
    obtain ⟨q, hq⟩ := hdvd
    rw [one_apply, hq, pow_mul, coe_pow]
    have hbase : Function.IsFixedPt (σ.finitePart ^ (ℓ : ℕ)) x := pow_minimalPeriod σ.finitePart x
    exact hbase.iterate q
  let m : ℕ+ := ⟨M, hMpos⟩
  refine ⟨m, rfl, fun k ↦ ?_⟩
  rw [fixedPointEncard_eq_finitePart σ (k + m), fixedPointEncard_eq_finitePart σ k]
  exact fixedPointEncard_add_of_pow_eq_one hpow k

/-- Every cycle-bounded permutation `σ : Equiv.Perm α` (generalizing the nonempty-carrier
convention) unconditionally has a periodic fixed-point counting function
`k ↦ Equiv.Perm.fixedPointEncard σ k`. -/
theorem fixedPointEncard_periodic_of_isCycleBounded_general {σ : Perm α}
    (hb : σ.IsCycleBounded) :
    ∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k := by
  rw [isCycleBounded_iff] at hb
  obtain ⟨lStar, hlStar⟩ := hb
  obtain ⟨m, _, hm⟩ := fixedPointEncard_periodic_lcm_of_isCycleBounded hlStar
  exact ⟨m, hm⟩

/-- Under finite multiplicity `Equiv.Perm.HasFiniteMultiplicity σ`, periodicity of
`k ↦ Equiv.Perm.fixedPointEncard σ k` on `ℕ+` is equivalent to `Equiv.Perm.IsCycleBounded σ`. -/
theorem periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) :
    (∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k) ↔
      σ.IsCycleBounded :=
  ⟨isCycleBounded_of_periodic_fixedPointEncard hmult,
    fixedPointEncard_periodic_of_isCycleBounded_general⟩

end CycleBoundedPeriodicity

section Sigma0Counterexample

/-- Lower bound `k ≤ Equiv.Perm.fixedPointNatCount Papers.arxiv_2206_04021.nathansonSigma0 k`
for every `k : ℕ+`. -/
theorem le_fixedPointNatCount_nathansonSigma0 (k : ℕ+) :
    (k : ℕ) ≤ nathansonSigma0.fixedPointNatCount k := by
  rw [sigma0_fixedPointNatCount_eq_sigma, ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, k.ne_zero⟩)

/-- `Papers.arxiv_2206_04021.nathansonSigma0` has finite multiplicity and unbounded cycle
lengths, so its `Equiv.Perm.fixedPointEncard` counting function is not periodic on `ℕ+`. -/
theorem not_periodic_fixedPointEncard_sigma0 :
    ¬ ∃ m : ℕ+, ∀ k : ℕ+,
      nathansonSigma0.fixedPointEncard (k + m) = nathansonSigma0.fixedPointEncard k := by
  rw [periodic_fixedPointEncard_iff_isCycleBounded_of_hasFiniteMultiplicity
    sigma0_hasFiniteMultiplicity]
  exact sigma0_not_isCycleBounded

end Sigma0Counterexample

end Papers.arxiv_2206_04021
