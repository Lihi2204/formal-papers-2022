module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.Computability.TuringDegree.EffectiveHindman
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.Delta03Approximations
public import Papers.arxiv_2206_06859.Delta03Unsolvability
public import Papers.arxiv_2206_06859.Pi03Approximations
public import Papers.arxiv_2206_06859.Pi03Priority
public import Papers.arxiv_2206_06859.Pi03WeakApartness
public import Papers.arxiv_2206_06859.UnsolvabilityWithoutApartness
public import TauCeti.Computability.Hierarchy.Basic

import TauCeti.Computability.Hierarchy.Closure

/-!
# Introduction: Hindman's Theorem, Reverse-Mathematics Bounds, and Main Results

This module formalizes Section 1 of Yuke Liao's paper (`arXiv:2206.06859v1`,
`mypaper_test.tex:80–158`), collecting the background theorems of Hindman and of Blass, Hirst, and
Simpson, the restricted Hindman theorems $\mathrm{HT}^{\le k}_r$ and $\mathrm{HT}^{\le k}$, the
paper's main $\Delta^0_2$- and $\Pi^0_3$-unsolvability statements, and joint non-vacuity
witnesses on concrete infinite sets:

- `thm_hindman`: Hindman's Finite Sums Theorem for arbitrary `r : ℕ` (covering and generalizing
  the `r ≥ 2` hypothesis), proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- `thm_bhs_upper` and `thm_bhs_upper_computable`: the Blass–Hirst–Simpson $(\omega + 1)$-jump
  upper bound for `Fin r`-colorings and computable colorings, derived from the allowlisted
  published `megatheorem` `PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound`.
- `thm_bhs_lower` and `thm_bhs_lower_relativized`: the Blass–Hirst–Simpson Turing-jump lower
  bound and its relativization to arbitrary sets `Z : Set ℕ`, proved under standard Lean axioms.
- `lem_ch1s1_improvement`: Blass–Hirst–Simpson $\Delta^0_2$-unsolvability of Hindman's theorem,
  derived unconditionally under standard Lean axioms from `delta03_unsolvability`.
- `thm_pi03_unsolvability`: the paper's main $\Pi^0_3$-unsolvability theorem for Hindman's
  theorem (`r = 8`), proved unconditionally under standard Lean axioms from
  `pi03_ht_unsolvability_fin`.
- `thm_restricted_hindman_r_k` and `thm_restricted_hindman_k`: restricted Hindman's theorems
  $\mathrm{HT}^{\le k}_r$ and $\mathrm{HT}^{\le k}$ (for any finite palette `κ`), proved under
  standard Lean axioms.
- `nonvacuity_delta03_weakApartness`, `nonvacuity_pi03_weakApartness`, and
  `nonvacuity_not_hasWeakApartness`: joint non-vacuity and satisfiability theorems on the genuine
  infinite sets `{2 ^ (2 * k) | k : ℕ}` (having apartness and weak apartness) and
  `{x : ℕ | 0 < x}` (lacking weak apartness), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_06859.thm_hindman`: Hindman's Finite Sums Theorem for `Fin r`-colorings.
- `Papers.arxiv_2206_06859.thm_bhs_upper`,
  `Papers.arxiv_2206_06859.thm_bhs_upper_computable`: Blass–Hirst–Simpson $(\omega + 1)$-jump
  upper bounds (using `PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound`).
- `Papers.arxiv_2206_06859.thm_bhs_lower`,
  `Papers.arxiv_2206_06859.thm_bhs_lower_relativized`: Blass–Hirst–Simpson jump lower bounds.
- `Papers.arxiv_2206_06859.lem_ch1s1_improvement`: $\Delta^0_2$-unsolvability of Hindman's
  theorem.
- `Papers.arxiv_2206_06859.thm_pi03_unsolvability`: $\Pi^0_3$-unsolvability of Hindman's
  theorem with `r = 8` colors.
- `Papers.arxiv_2206_06859.thm_restricted_hindman_r_k`,
  `Papers.arxiv_2206_06859.thm_restricted_hindman_k`: restricted Hindman theorems
  $\mathrm{HT}^{\le k}_r$ and $\mathrm{HT}^{\le k}$.
- `Papers.arxiv_2206_06859.nonvacuity_delta03_weakApartness`,
  `Papers.arxiv_2206_06859.nonvacuity_pi03_weakApartness`,
  `Papers.arxiv_2206_06859.nonvacuity_not_hasWeakApartness`: joint non-vacuity checks on
  genuine infinite sets.

## Source correspondence

- Theorem 1.1 (`mypaper_test.tex:95–101`, `arXiv:2206.06859v1`): `thm_hindman` (generalizing the
  printed `r ≥ 2` restriction to all `r : ℕ`).
- Theorem 1.2(1) (`mypaper_test.tex:110–111`, `arXiv:2206.06859v1`): `thm_bhs_upper`,
  `thm_bhs_upper_computable`.
- Theorem 1.2(2) (`mypaper_test.tex:113`, `arXiv:2206.06859v1`): `thm_bhs_lower`,
  `thm_bhs_lower_relativized`.
- Theorem 1.3 (`mypaper_test.tex:121–123`, `arXiv:2206.06859v1`):
  `lem_ch1s1_improvement`.
- Theorem 1.4 (`mypaper_test.tex:129–131`, `arXiv:2206.06859v1`): `thm_pi03_unsolvability`.
- Theorem 1.5 (`mypaper_test.tex:136–141`, `arXiv:2206.06859v1`): `thm_restricted_hindman_r_k`.
- Theorem 1.6 (`mypaper_test.tex:152–154`, `arXiv:2206.06859v1`): `thm_restricted_hindman_k`
  (stated for any finite palette `κ`, covering `Fin r` for all `r ≥ 2`).
- Section 1 paper roadmap (`mypaper_test.tex:157`, `arXiv:2206.06859v1`): Sections 2, 3, and 4 are
  formalized in `Delta03Unsolvability`, `Pi03WeakApartness`, and `UnsolvabilityWithoutApartness`.
-/

public section

namespace Papers.arxiv_2206_06859

open scoped Computability

/-! ### Section 1 background theorems and main results -/

/-- **Hindman's Finite Sums Theorem**: for every `r : ℕ` and every coloring `c : ℕ → Fin r`,
there exists an infinite subset `H ⊆ ℕ` of strictly positive integers whose finite-sums set
`H.finiteSums` is monochromatic under `c`. This generalizes the `r ≥ 2` non-degeneracy assumption
of the source statement to all `r : ℕ` (covering `r = 0` vacuously and `r = 1` trivially). -/
theorem thm_hindman (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H :=
  Combinatorics.exists_isHindmanSolution_fin r c

/-- **Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound**: every `Fin r`-coloring
`c : ℕ → Fin r` admits an infinite positive Hindman solution Turing reducible to the
$(\omega + 1)$-th Turing jump of `c`. Derived directly from the allowlisted published
`megatheorem` `PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound`. -/
theorem thm_bhs_upper (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).1).omegaJump.jump.oracle :=
  PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound r c

/-- **Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound (computable colorings)**: every
computable coloring `c : ℕ → Fin r` admits an infinite positive Hindman solution Turing reducible
to `(∅ : Set ℕ).omegaJump.jump`. Depends on the allowlisted published `megatheorem`
`PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound` via
`PaperLib.Computability.exists_isHindmanSolution_turingReducible_omegaJump_jump_computable`. -/
theorem thm_bhs_upper_computable {r : ℕ} {c : ℕ → Fin r} (hc : Computable c) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (∅ : Set ℕ).omegaJump.jump.oracle :=
  PaperLib.Computability.exists_isHindmanSolution_turingReducible_omegaJump_jump_computable hc

/-- **Blass–Hirst–Simpson Turing-Jump Lower Bound**: there exists a computable `2`-coloring
`c : ℕ → Fin 2` such that every Hindman solution `H` for `c` computes both `(∅ : Set ℕ).jump` and
the jump of `c`. Proved under standard Lean axioms. -/
theorem thm_bhs_lower :
    ∃ c : ℕ → Fin 2, Computable c ∧ ∀ H : Set ℕ, Combinatorics.IsHindmanSolution c H →
      (∅ : Set ℕ).jump.oracle ≤ᵀ H.oracle ∧
        (Set.funGraph fun n ↦ (c n).1).jump.oracle ≤ᵀ H.oracle :=
  PaperLib.Computability.exists_computable_isHindmanSolution_jump_le

/-- **Relativized Blass–Hirst–Simpson Turing-Jump Lower Bound**: for every oracle `Z : Set ℕ`,
there exists a `Z`-computable `2`-coloring `c : ℕ → Fin 2` such that every Hindman solution `H`
for `c` satisfies `Z.jump.oracle ≤ᵀ (Z.join H).oracle`. Proved under standard Lean axioms. -/
theorem thm_bhs_lower_relativized (Z : Set ℕ) :
    ∃ c : ℕ → Fin 2, ComputableIn {Z.oracle} c ∧
      ∀ H : Set ℕ, Combinatorics.IsHindmanSolution c H →
        Z.jump.oracle ≤ᵀ (Z.join H).oracle :=
  PaperLib.Computability.exists_computableIn_isHindmanSolution_jump_le Z

/-- **$\Delta^0_2$-Unsolvability of Hindman's Theorem** (Blass, Hirst, and Simpson 1987): there
exists a computable `2`-coloring `c : ℕ → Fin 2` without any $\Delta^0_2$ Hindman solution.
Derived unconditionally under standard Lean axioms from `delta03_unsolvability` via upward
closure `IsDelta.of_le` (`2 ≤ 3`). -/
theorem lem_ch1s1_improvement :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ A) →
        ¬ Combinatorics.IsHindmanSolution c A := by
  obtain ⟨c, hc, hno⟩ := delta03_unsolvability
  exact ⟨c, hc, fun A hA ↦
    hno A (TauCeti.ArithmeticalHierarchy.IsDelta.of_le hA (by decide : 2 ≤ 3))⟩

/-- **$\Pi^0_3$-Unsolvability of Hindman's Theorem**: there exists a finite palette size `r ≥ 2`
(witnessed by `r = 8`) and a computable coloring `c : ℕ → Fin r` admitting no $\Pi^0_3$ Hindman
solution. Proved unconditionally under standard Lean axioms from `pi03_ht_unsolvability_fin`. -/
theorem thm_pi03_unsolvability :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ c : ℕ → Fin r, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsHindmanSolution c A := by
  obtain ⟨c, hc, hno⟩ := pi03_ht_unsolvability_fin
  exact ⟨8, by decide, c, hc, hno⟩

/-- **Restricted Hindman's Theorem $\mathrm{HT}^{\le k}_r$**: for all `r k : ℕ` and every coloring
`c : ℕ → Fin r`, there exists an infinite positive `k`-restricted Hindman solution `H` on whose
bounded finite-sums set `H.finiteSumsLe k` the coloring `c` is constant. -/
theorem thm_restricted_hindman_r_k (r k : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsRestrictedHindmanSolution k c H :=
  Combinatorics.exists_isRestrictedHindmanSolution_fin r k c

/-- **Restricted Hindman's Theorem $\mathrm{HT}^{\le k}$**: for every finite palette type `κ`,
every sum-length bound `k : ℕ`, and every coloring `c : ℕ → κ`, there exists an infinite positive
`k`-restricted Hindman solution for `c`. In particular, taking `κ = Fin r` covers every `r ≥ 2`
and generalizes the non-degeneracy assumption `r ≥ 2` to arbitrary finite palettes. -/
theorem thm_restricted_hindman_k {κ : Type*} [Finite κ] (k : ℕ) (c : ℕ → κ) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsRestrictedHindmanSolution k c H :=
  Combinatorics.exists_isRestrictedHindmanSolution k c

/-! ### Private witnesses for genuine-carrier joint non-vacuity checks -/

private theorem sparseTwoPow_infinite :
    ({x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)} : Set ℕ).Infinite := by
  let g : ℕ → ℕ := fun k ↦ 2 ^ (2 * k)
  have hg : StrictMono g := fun k₁ k₂ hlt ↦
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hsub : Set.range g ⊆ {x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)} :=
    fun _ ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩
  exact (Set.infinite_range_of_injective hg.injective).mono hsub

private theorem sparseTwoPow_hasApartness :
    HasApartness {x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)} := by
  rw [hasApartness_iff]
  refine ⟨?_, ?_⟩
  · rintro x ⟨k, rfl⟩
    positivity
  · rintro x ⟨k₁, rfl⟩ y ⟨k₂, rfl⟩ hlt
    have hk : k₁ < k₂ := by
      by_contra! hle
      exact absurd hlt (not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [binaryApart_iff]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [mu_two_pow, lam_two_pow]
    omega

private theorem sparseTwoPow_isDelta_three :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3
      (· ∈ ({x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)} : Set ℕ)) := by
  let R : ℕ → ℕ → Prop := fun k x ↦ x = 2 ^ (2 * k)
  have hR : PrimrecRel R :=
    PrimrecPred.comp Primrec.eq
      (Primrec.snd.pair
        (Primrec.nat_pow.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)))
  let b : ℕ → Bool := fun x ↦ (List.range (x + 1)).any fun k ↦ decide (x = 2 ^ (2 * k))
  have hb_prim : Primrec b := by
    have hp : PrimrecPred fun x : ℕ ↦ ∃ k ∈ List.range (x + 1), R k x :=
      hR.exists_mem_list.comp (Primrec.list_range.comp Primrec.succ) Primrec.id
    exact hp.decide.of_eq fun x ↦
      Bool.eq_iff_iff.2 (by simp [b, R])
  have hSigma0 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 0
      (· ∈ ({x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)} : Set ℕ)) := by
    rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
    refine ⟨b, hb_prim.to_comp.computableIn, fun x ↦ ?_⟩
    simp only [b, List.any_eq_true, List.mem_range, decide_eq_true_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      have hpow : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
      exact ⟨k, by omega, rfl⟩
  exact (TauCeti.ArithmeticalHierarchy.isDelta_zero_iff.2 hSigma0).of_le (by decide : 0 ≤ 3)

private theorem posNat_isDelta_three :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ ({x : ℕ | 0 < x} : Set ℕ)) := by
  let b : ℕ → Bool := fun x ↦ decide (0 < x)
  have hb_prim : Primrec b :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) Primrec.id).decide
  have hSigma0 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 0
      (· ∈ ({x : ℕ | 0 < x} : Set ℕ)) := by
    rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
    exact ⟨b, hb_prim.to_comp.computableIn, fun x ↦ by simp [b]⟩
  exact (TauCeti.ArithmeticalHierarchy.isDelta_zero_iff.2 hSigma0).of_le (by decide : 0 ≤ 3)

/-! ### Joint non-vacuity checks on genuine infinite sets -/

/-- Joint non-vacuity and satisfiability witness for the $\Delta^0_3$ weak-apartness results:
the sparse computable set `A = {2 ^ (2 * k) | k : ℕ}` is infinite, satisfies `HasApartness` and
`HasWeakApartness`, belongs to $\Delta^0_3$, is represented in `delta03Approx`, and jointly
realizes the separation witness and `3`-restricted unsolvability conclusions of
`delta03Coloring_separates`, `not_isRestrictedHindmanSolution_delta03Coloring`, `prop_result0`,
and `not_isRestrictedHindmanSolution_delta03RestrictedColoring`. -/
theorem nonvacuity_delta03_weakApartness :
    let A : Set ℕ := {x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)}
    A.Infinite ∧
      HasApartness A ∧
      HasWeakApartness A ∧
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) ∧
      (∃ i : ℕ, RepresentsDelta03 i A) ∧
      (∃ x w₁ w₂ : ℕ, x ∈ A ∧ w₁ ∈ A ∧ w₂ ∈ A ∧
        BinaryApart x w₁ ∧ BinaryApart w₁ w₂ ∧
        delta03Coloring (w₁ + w₂) ≠ delta03Coloring (x + w₁ + w₂)) ∧
      ¬ Combinatorics.IsRestrictedHindmanSolution 3 delta03Coloring A ∧
      ¬ Combinatorics.IsRestrictedHindmanSolution 3 delta03RestrictedColoring A := by
  intro A
  have hinf : A.Infinite := sparseTwoPow_infinite
  have hap : HasApartness A := sparseTwoPow_hasApartness
  have hw : HasWeakApartness A := hap.hasWeakApartness
  have hdelta : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) := sparseTwoPow_isDelta_three
  exact ⟨hinf, hap, hw, hdelta, prop_limit1 hdelta,
    delta03Coloring_separates hdelta hinf hw,
    not_isRestrictedHindmanSolution_delta03Coloring hdelta hw,
    not_isRestrictedHindmanSolution_delta03RestrictedColoring hdelta⟩

/-- Joint non-vacuity and satisfiability witness for the $\Pi^0_3$ weak-apartness priority
pipeline: the sparse computable set `A = {2 ^ (2 * k) | k : ℕ}` appears in the $\Pi^0_3$
enumeration as `pi03Set i` and is selected at some block `n` with `pi03ChoiceLim n = (i : ℕ∞)`
(ensuring `1 < 2 ^ n`), where the joint conclusions of `lem_final1`, `lem_final3`, `lem_final4`,
`thm_c2s3_main1`, and `not_isHindmanSolution_pi03FullColoring` hold simultaneously on
`pi03Set i`. -/
theorem nonvacuity_pi03_weakApartness :
    let A : Set ℕ := {x : ℕ | ∃ k : ℕ, x = 2 ^ (2 * k)}
    ∃ i n : ℕ,
      A = pi03Set i ∧
      (pi03Set i).Infinite ∧
      TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ pi03Set i) ∧
      HasWeakApartness (pi03Set i) ∧
      pi03ChoiceLim n = (i : ℕ∞) ∧
      1 < 2 ^ n ∧
      (∀ (r Y : ℕ) (hr : 1 < r),
        ∃ x : Fin r → ℕ,
          (∀ g : Fin r, x g ∈ pi03Set i) ∧
          (∀ g₁ g₂ : Fin r, g₁ < g₂ → BinaryApart (x g₁) (x g₂)) ∧
          Y < lam (x ⟨0, Nat.zero_lt_of_lt hr⟩) ∧
          ∀ (g : ℕ) (hg : g + 1 < r), ∃ s₀ : ℕ, ∀ s > s₀,
            pi03Request3 n (mu (x ⟨g, Nat.lt_of_succ_lt hg⟩)) (lam (x ⟨g + 1, hg⟩)) s =
              x ⟨g, Nat.lt_of_succ_lt hg⟩) ∧
      (∀ r : ℕ, 1 < r → r ≤ 2 ^ n →
        ∃ w : Fin r → ℕ,
          (∀ j : Fin r, w j ∈ {y ∈ pi03Set i | n < lam y}.finiteSums) ∧
          (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → pi03R n (w j₁) ≠ pi03R n (w j₂))) ∧
      (∃ n' x w : ℕ,
        x ∈ (bitBlock n' : Set ℕ) ∩ pi03Set i ∧
        w ∈ {y ∈ pi03Set i | BinaryApart x y}.finiteSums ∧
        w ∈ (pi03Set i).finiteSums ∧
        n' < lam w ∧
        pi03R n' w = x) ∧
      ¬ Combinatorics.IsHindmanSolution pi03Coloring (pi03Set i) ∧
      ¬ Combinatorics.IsHindmanSolution pi03FullColoring (pi03Set i) := by
  intro A
  have hpi : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) :=
    (TauCeti.ArithmeticalHierarchy.isDelta_iff.1 sparseTwoPow_isDelta_three).2
  obtain ⟨i, hi_eq⟩ := exists_eq_pi03Set hpi
  have hinf : (pi03Set i).Infinite := hi_eq ▸ sparseTwoPow_infinite
  have hw : HasWeakApartness (pi03Set i) := hi_eq ▸ sparseTwoPow_hasApartness.hasWeakApartness
  obtain ⟨n, hn⟩ := lem_lim2 i hinf
  have hn_pos : 0 < n := (pi03ChoiceLim_eq_coe_imp hn).2.2.1
  exact ⟨i, n, hi_eq, hinf, isPi_three_pi03Set i, hw, hn, Nat.one_lt_two_pow hn_pos.ne',
    fun r Y hr ↦ lem_final1 hinf hw hn hr,
    fun r hr hr_le ↦ lem_final3 hinf hw hn hr hr_le,
    lem_final4 hinf hw,
    thm_c2s3_main1 i hinf hw,
    not_isHindmanSolution_pi03FullColoring (isPi_three_pi03Set i)⟩

/-- Joint non-vacuity witness on a concrete infinite arithmetical set lacking weak apartness:
`A = {x : ℕ | 0 < x}` is infinite, fails `HasWeakApartness` (as `2, 3 ∈ bitBlock 1 ∩ A`), lies
in both $\Delta^0_3$ and $\Pi^0_3$, and jointly exercises `lem_remove`, `lem_remove_fin`,
`delta03_ht_le_three_unsolvability_fin`, and `pi03_ht_unsolvability_fin`. -/
theorem nonvacuity_not_hasWeakApartness :
    let A : Set ℕ := {x : ℕ | 0 < x}
    A.Infinite ∧
      ¬ HasWeakApartness A ∧
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) ∧
      TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) ∧
      ¬ Combinatorics.IsRestrictedHindmanSolution 2 removeWeakApartnessColoring A ∧
      (∃ c₀ : ℕ → Fin 4, Computable c₀ ∧
        ¬ Combinatorics.IsRestrictedHindmanSolution 2 c₀ A) ∧
      (∃ c₁ : ℕ → Fin 8, Computable c₁ ∧
        ¬ Combinatorics.IsRestrictedHindmanSolution 3 c₁ A) ∧
      (∃ c₂ : ℕ → Fin 8, Computable c₂ ∧
        ¬ Combinatorics.IsHindmanSolution c₂ A) := by
  intro A
  have hinf : A.Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, Nat.succ_pos n, Nat.lt_succ_self n⟩
  have hnotWeak : ¬ HasWeakApartness A :=
    not_hasWeakApartness_iff.2 (Or.inl ⟨1, 2, 3,
      mem_bitBlock_iff_Ico.2 (by decide), by decide,
      mem_bitBlock_iff_Ico.2 (by decide), by decide, by decide⟩)
  have hdelta : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) := posNat_isDelta_three
  have hpi : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) :=
    (TauCeti.ArithmeticalHierarchy.isDelta_iff.1 hdelta).2
  obtain ⟨c₀, hc₀, hno₀⟩ := lem_remove_fin
  obtain ⟨c₁, hc₁, hno₁⟩ := delta03_ht_le_three_unsolvability_fin
  obtain ⟨c₂, hc₂, hno₂⟩ := pi03_ht_unsolvability_fin
  exact ⟨hinf, hnotWeak, hdelta, hpi, lem_remove hnotWeak,
    ⟨c₀, hc₀, hno₀ A hnotWeak⟩,
    ⟨c₁, hc₁, hno₁ A hdelta⟩,
    ⟨c₂, hc₂, hno₂ A hpi⟩⟩

end Papers.arxiv_2206_06859
