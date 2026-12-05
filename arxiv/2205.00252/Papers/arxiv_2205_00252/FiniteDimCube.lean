module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00252.WeightedShift

/-!
# Finite-Dimensional $(T^\dagger)^3$ Cyclicity Bounds, Splitting Helpers, and Clause 1

This module formalizes under standard Lean axioms the cyclicity index bounds, equivariant
nilpotent splitting and modular basis-extraction infrastructure, and the sharp conditional first
structural form for finite-dimensional subspaces invariant under the cube $(T^\dagger)^3$ of a
unicellular forward weighted shift $T$ on a complex Hilbert space $H$ with orthonormal basis
$\{e_n\}_{n \in \mathbb{N}}$. (The remaining structural clauses, unconditional three-form
classification, and Donoghue counterexample live in `FiniteDimCubeClassification`.)

For an $n$-dimensional $(T^\dagger)^3$-invariant subspace $M \subseteq H$ ($n \ge 1$) with minimal
index $k \in \mathbb{N}$ satisfying $M \subseteq M_k$, we establish the exact cyclicity index
bounds: $M$ is non-cyclic if and only if $n - 1 \le k \le 3n - 4$, and cyclic if and only if
$3n - 3 \le k \le 3n - 1$. We then prove the equivariant nilpotent complement lemma, two- and
three-chain orbit linear independence, modular basis extraction into $M_{3m+2}$ and $M_{3m+3}$,
diagonal weight-scaling conjugation for three-part spans, and
`nonCyclic_invt_adjoint_cube_clause_one`.

## Main declarations

- `Papers.arxiv_2205_00252.existsUnique_minimal_initialSubspace_adjoint_cube`: existence and
  uniqueness of the minimal index $k$ with $M \subseteq M_k$ for nonzero finite-dimensional
  $(T^\dagger)^3$-invariant subspaces when $T$ is unicellular.
- `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_cube_iff_of_minimal`,
  `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_cube_iff`,
  `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace`,
  `Papers.arxiv_2205_00252.isCyclicSubspace_adjoint_cube_iff_of_minimal`,
  `Papers.arxiv_2205_00252.isCyclicSubspace_adjoint_cube_iff`,
  `Papers.arxiv_2205_00252.counterexample_unguarded_isCyclicSubspace_adjoint_cube`: minimal and
  existential $M_k$ index bounds characterizing non-cyclic and cyclic finite-dimensional
  $(T^\dagger)^3$-invariant subspaces, plus Donoghue counterexample without minimal $k$.
- `Papers.arxiv_2205_00252.exists_invt_compl_of_pow_succ_eq_zero`,
  `Papers.arxiv_2205_00252.linearIndependent_sum_pow_of_pow_succ_eq_zero`,
  `Papers.arxiv_2205_00252.pow_apply_eq_zero_of_le_clm`,
  `Papers.arxiv_2205_00252.exists_cyclic_third_summand`: equivariant nilpotent complement
  splitting, nilpotence monotonicity, and cyclic third-summand extraction.
- `Papers.arxiv_2205_00252.unitWeight_initialSubspace_two_mod_three_le`,
  `Papers.arxiv_2205_00252.unitWeight_initialSubspace_three_mod_three_le`,
  `Papers.arxiv_2205_00252.map_three_part_span_weightScalingCLE_symm`: inductive basis
  extraction and diagonal weight-scaling transport for three-part spans.
- `Papers.arxiv_2205_00252.nonCyclic_invt_adjoint_cube_clause_one`: sharp conditional structural
  theorem for the first spanning form in Theorem 2.8.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 2,
lines 335–484):
- $(T^\dagger)^3$ cyclicity index bounds (lines 336–341):
  `existsUnique_minimal_initialSubspace_adjoint_cube`,
  `not_isCyclicSubspace_adjoint_cube_iff_of_minimal`, `not_isCyclicSubspace_adjoint_cube_iff`,
  `not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace`,
  `isCyclicSubspace_adjoint_cube_iff_of_minimal`, `isCyclicSubspace_adjoint_cube_iff`,
  `counterexample_unguarded_isCyclicSubspace_adjoint_cube`.
- Theorem 2.8 (`\label{ thm 2.8}`, first possibility and splitting/basis-extraction machinery,
  lines 343–483): `nonCyclic_invt_adjoint_cube_clause_one`,
  `exists_invt_compl_of_pow_succ_eq_zero`, `exists_cyclic_third_summand`,
  `unitWeight_initialSubspace_two_mod_three_le`, `unitWeight_initialSubspace_three_mod_three_le`,
  `map_three_part_span_weightScalingCLE_symm`.

## Formalization Notes

In `arXiv:2205.00252v1`: (1) the $(T^*)^3$ cyclicity bound `(ii)` (line 340) requires $k$ to be
minimal (`isCyclicSubspace_adjoint_cube_iff`, refuted without minimality on Donoghue's shift by
`counterexample_unguarded_isCyclicSubspace_adjoint_cube`, whereas `(i)` holds verbatim via
`not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace`); and (2) Theorem 2.8(1)
(`\label{ thm 2.8}`, lines 346–350) implicitly uses $((T^\dagger)^3)^{n - j - 1} y = 0$ on an
invariant complement $\mathcal{W}$ (verified unconditionally in `FiniteDimCubeClassification`,
with unguarded Clause (1) refuted by `counterexample_unguarded_adjoint_cube_clause_one`; note also
the sign typo $\frac{2n-p-6-t}{3}$ on line 386 in place of $\frac{2n-p-6+t}{3} = n - j - 2$).
-/

public section

open scoped InnerProductSpace InnerProduct BigOperators ENNReal

namespace Papers.arxiv_2205_00252

/-! ### 1. Minimal $M_k$ Index and $(T^\dagger)^3$ Cyclicity Bounds -/

section CyclicityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem minimal_initialSubspace_iff_exists_inner_ne_zero (e : HilbertBasis ℕ ℂ H)
    {M : Submodule ℂ H} (hM_ne : M ≠ ⊥) {k : ℕ} (hMk : M ≤ initialSubspace e k) :
    (∀ k' : ℕ, k' < k → ¬ M ≤ initialSubspace e k') ↔ ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨x, hxM, hne⟩ k' hk' hle ↦
    hne ((mem_initialSubspace_iff e k' x).mp (hle hxM) k hk')⟩
  rcases k with _ | k'
  · obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
    refine ⟨x, hxM, fun h0 ↦ hx0 ?_⟩
    have hsum := sum_range_inner_eq_of_mem_initialSubspace e (hMk hxM)
    simpa [h0] using hsum.symm
  · have hnot : ¬ M ≤ initialSubspace e k' := hmin k' (Nat.lt_succ_self k')
    obtain ⟨x, hxM, hxk'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨x, hxM, fun h0 ↦ hxk' ((mem_initialSubspace_iff e k' x).mpr fun m hm ↦ ?_)⟩
    rcases eq_or_lt_of_le (show k' + 1 ≤ m by omega) with rfl | hgt
    · exact h0
    · exact (mem_initialSubspace_iff e (k' + 1) x).mp (hMk hxM) m hgt

theorem isLeast_offset_iff_exists_inner_ne_zero (e : HilbertBasis ℕ ℂ H)
    {M : Submodule ℂ H} (hM_ne : M ≠ ⊥) {n : ℕ} {p : ℤ} :
    IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p ↔
      0 ≤ (n : ℤ) + p ∧ M ≤ initialSubspace e ((n : ℤ) + p).toNat ∧
        ∃ x ∈ M, ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0 := by
  refine ⟨fun ⟨⟨hp0, hMp⟩, hleast⟩ ↦ ⟨hp0, hMp, ?_⟩, fun ⟨hp0, hMp, hx⟩ ↦ ⟨⟨hp0, hMp⟩, ?_⟩⟩
  · refine (minimal_initialSubspace_iff_exists_inner_ne_zero e hM_ne hMp).mp fun k' hk' hle ↦ ?_
    have hq : (k' : ℤ) - (n : ℤ) ∈
        {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} := by
      refine ⟨by omega, ?_⟩
      have heq : ((n : ℤ) + ((k' : ℤ) - (n : ℤ))).toNat = k' := by omega
      rwa [heq]
    have hple : p ≤ (k' : ℤ) - (n : ℤ) := hleast hq
    omega
  · rintro q ⟨hq0, hMq⟩
    by_contra hlt
    have hk' : ((n : ℤ) + q).toNat < ((n : ℤ) + p).toNat := by omega
    exact (minimal_initialSubspace_iff_exists_inner_ne_zero e hM_ne hMp).mpr hx
      ((n : ℤ) + q).toNat hk' hMq

section Complete

variable [CompleteSpace H]

/-- For a unicellular forward weighted shift `T`, every nonzero finite-dimensional
`((T†) ^ 3)`-invariant subspace `M` admits a unique minimal index `k : ℕ` with
`M ≤ initialSubspace e k`, characterized by `∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0`. -/
theorem existsUnique_minimal_initialSubspace_adjoint_cube {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] (hM_ne : M ≠ ⊥)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ∃! k : ℕ, M ≤ initialSubspace e k ∧ ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0 := by
  classical
  have hex := exists_le_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 3) hM
  let k := Nat.find hex
  have hk_le : M ≤ initialSubspace e k := Nat.find_spec hex
  have hk_min : ∀ k' < k, ¬ M ≤ initialSubspace e k' := fun k' hk' ↦ Nat.find_min hex hk'
  refine ⟨k, ⟨hk_le, (minimal_initialSubspace_iff_exists_inner_ne_zero e hM_ne hk_le).mp hk_min⟩,
    fun k₁ ⟨hk₁_le, hk₁_ex⟩ ↦ ?_⟩
  have hk₁_min := (minimal_initialSubspace_iff_exists_inner_ne_zero e hM_ne hk₁_le).mpr hk₁_ex
  rcases lt_trichotomy k₁ k with hlt | rfl | hgt
  · exact False.elim (hk_min k₁ hlt hk₁_le)
  · rfl
  · exact False.elim (hk₁_min k hgt hk_le)

theorem minimal_index_bounds_adjoint_cube {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n k : ℕ}
    (hdim : Module.finrank ℂ M = n) (hMk : M ≤ initialSubspace e k)
    (hmin : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    1 ≤ n ∧ n ≤ k + 1 ∧ k / 3 + 1 ≤ n ∧ k ≤ 3 * n - 1 := by
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  obtain ⟨x, hxM, hx_ne⟩ := hmin
  have hx0 : x ≠ 0 := fun h0 ↦ hx_ne (by rw [h0, inner_zero_right])
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hx0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hxM))
  have _ : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
  have hn1 : 1 ≤ n := by have := Module.finrank_pos (R := ℂ) (M := M); omega
  have hnk : n ≤ k + 1 := by
    have hle := Submodule.finrank_mono hMk
    rw [hdim, finrank_initialSubspace] at hle
    exact hle
  have hcyc_le : cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x ≤ M :=
    cyclicSpan_le_of_mem_of_invt hxM hM
  have hcyc_dim := (finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw
    (by decide : 1 ≤ 3) (hMk hxM) hx_ne).2.2.2
  have hdiv : k / 3 + 1 ≤ n := by
    have hle := Submodule.finrank_mono hcyc_le
    rw [hcyc_dim, hdim] at hle
    exact hle
  exact ⟨hn1, hnk, hdiv, by omega⟩

/-- For an `n`-dimensional `((T†) ^ 3)`-invariant subspace `M` with minimal containing index `k`
(`M ≤ initialSubspace e k` and `∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0`), `M` is cyclic under `(T†) ^ 3` if and
only if `3 * n - 3 ≤ k ≤ 3 * n - 1`. -/
theorem isCyclicSubspace_adjoint_cube_iff_of_minimal {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n k : ℕ}
    (hdim : Module.finrank ℂ M = n) (hMk : M ≤ initialSubspace e k)
    (hmin : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M ↔
      3 * n - 3 ≤ k ∧ k ≤ 3 * n - 1 := by
  let A : H →L[ℂ] H := ((forwardWeightedShift e w hw)†) ^ 3
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  obtain ⟨hn1, _, _, hk_hi⟩ := minimal_index_bounds_adjoint_cube hw hdim hMk hmin hM
  rw [isCyclicSubspace_iff]
  refine ⟨fun ⟨z, hzM, hz_span⟩ ↦ ⟨?_, hk_hi⟩, fun ⟨hk_lo, _⟩ ↦ ?_⟩
  · by_contra hlt
    have hn2 : 2 ≤ n := by omega
    have hlt_pow : k < 3 * ((n - 2) + 1) := by omega
    have hzero : (A ^ ((n - 2) + 1)) z = 0 := by
      change ((((forwardWeightedShift e w hw)†) ^ 3) ^ ((n - 2) + 1)) z = 0
      rw [← pow_mul]
      exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw hlt_pow (hMk hzM)
    have hspan_eq : M = Submodule.span ℂ (Set.range fun j : Fin (n - 1) ↦ (A ^ (j : ℕ)) z) := by
      rw [← hz_span, cyclicSpan_eq_span_le_of_pow_succ_eq_zero A hzero]
      congr 1; ext v
      exact ⟨fun ⟨j, hj, hjv⟩ ↦ ⟨⟨j, by omega⟩, hjv⟩,
        fun ⟨j, hjv⟩ ↦ ⟨j, by omega, hjv⟩⟩
    let Φ : (Fin (n - 1) → ℂ) →ₗ[ℂ] H :=
      Fintype.linearCombination ℂ fun j : Fin (n - 1) ↦ (A ^ (j : ℕ)) z
    have hle := Φ.finrank_range_le
    rw [Fintype.range_linearCombination ℂ (fun j : Fin (n - 1) ↦ (A ^ (j : ℕ)) z),
      ← hspan_eq, hdim, Module.finrank_fin_fun] at hle
    omega
  · obtain ⟨x, hxM, hx_ne⟩ := hmin
    have hcyc_le : cyclicSpan A x ≤ M := cyclicSpan_le_of_mem_of_invt hxM hM
    have hcyc_dim := (finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw
      (by decide : 1 ≤ 3) (hMk hxM) hx_ne).2.2.2
    refine ⟨x, hxM, Submodule.eq_of_le_of_finrank_eq hcyc_le ?_⟩
    change Module.finrank ℂ (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x) =
      Module.finrank ℂ M
    rw [hcyc_dim, hdim]; omega

/-- For an `n`-dimensional `((T†) ^ 3)`-invariant subspace `M` with minimal containing index `k`
(`M ≤ initialSubspace e k` and `∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0`), `M` is non-cyclic under `(T†) ^ 3` if
and only if `(n : ℤ) - 1 ≤ (k : ℤ) ≤ 3 * (n : ℤ) - 4`. -/
theorem not_isCyclicSubspace_adjoint_cube_iff_of_minimal {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n k : ℕ}
    (hdim : Module.finrank ℂ M = n) (hMk : M ≤ initialSubspace e k)
    (hmin : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M ↔
      (n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (n : ℤ) - 4 := by
  obtain ⟨hn1, hnk, _, hk_hi⟩ := minimal_index_bounds_adjoint_cube hw hdim hMk hmin hM
  rw [isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hMk hmin hM]
  omega

/-- For a unicellular forward weighted shift `T` and an `n`-dimensional (`1 ≤ n`)
`((T†) ^ 3)`-invariant subspace `M`, `M` is non-cyclic under `(T†) ^ 3` if and only if its minimal
containing `initialSubspace e k` satisfies `(n : ℤ) - 1 ≤ (k : ℤ) ≤ 3 * (n : ℤ) - 4`. -/
theorem not_isCyclicSubspace_adjoint_cube_iff {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ} (hn_pos : 1 ≤ n)
    (hdim : Module.finrank ℂ M = n)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M ↔
      ∃ k : ℕ, M ≤ initialSubspace e k ∧ (∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0) ∧
        (n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (n : ℤ) - 4 := by
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨k, ⟨hk_le, hk_ex⟩, _⟩ :=
    existsUnique_minimal_initialSubspace_adjoint_cube huni hM_ne hM
  refine ⟨fun hnc ↦ ⟨k, hk_le, hk_ex,
    (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hk_le hk_ex hM).mp hnc⟩,
    fun ⟨k', hk'_le, hk'_ex, hlo, hhi⟩ ↦
      (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hk'_le hk'_ex hM).mpr ⟨hlo, hhi⟩⟩

/-- For a unicellular forward weighted shift `T` and an `n`-dimensional (`1 ≤ n`)
`((T†) ^ 3)`-invariant subspace `M`, `M` is cyclic under `(T†) ^ 3` if and only if its minimal
containing `initialSubspace e k` satisfies `3 * n - 3 ≤ k ≤ 3 * n - 1`. -/
theorem isCyclicSubspace_adjoint_cube_iff {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ} (hn_pos : 1 ≤ n)
    (hdim : Module.finrank ℂ M = n)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M ↔
      ∃ k : ℕ, M ≤ initialSubspace e k ∧ (∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0) ∧
        3 * n - 3 ≤ k ∧ k ≤ 3 * n - 1 := by
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨k, ⟨hk_le, hk_ex⟩, _⟩ :=
    existsUnique_minimal_initialSubspace_adjoint_cube huni hM_ne hM
  refine ⟨fun hc ↦ ⟨k, hk_le, hk_ex,
    (isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hk_le hk_ex hM).mp hc⟩,
    fun ⟨k', hk'_le, hk'_ex, hlo, hhi⟩ ↦
      (isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hk'_le hk'_ex hM).mpr ⟨hlo, hhi⟩⟩

/-- For a unicellular forward weighted shift `T`, an `n`-dimensional (`1 ≤ n`)
`((T†) ^ 3)`-invariant subspace `M` is non-cyclic iff `M ≤ initialSubspace e k` for some `k : ℕ`
satisfying `(n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (n : ℤ) - 4`. -/
theorem not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ} (hn_pos : 1 ≤ n)
    (hdim : Module.finrank ℂ M = n)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M ↔
      ∃ k : ℕ, (n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (n : ℤ) - 4 ∧
        M ≤ initialSubspace e k := by
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨kmin, ⟨hkmin_le, hkmin_wit⟩, _⟩ :=
    existsUnique_minimal_initialSubspace_adjoint_cube huni hM_ne hM
  rw [not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hkmin_le hkmin_wit hM]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨kmin, hlo, hhi, hkmin_le⟩, fun ⟨k, _, hhi, hMk⟩ ↦ ?_⟩
  have hk_lower : n ≤ kmin + 1 := by
    have hmono := Submodule.finrank_mono hkmin_le
    rwa [hdim, finrank_initialSubspace e kmin] at hmono
  have hkmin_le_k : kmin ≤ k := by
    by_contra hgt; obtain ⟨x₀, hx₀M, hx₀_ne⟩ := hkmin_wit
    exact hx₀_ne ((mem_initialSubspace_iff e k x₀).mp (hMk hx₀M) kmin (by omega))
  omega

/-- Counterexample on Donoghue's shift (`donoghueWeight`) showing that the unguarded existential
cyclicity bound `∃ k, 3n - 3 ≤ k ≤ 3n - 1 ∧ M ≤ initialSubspace e k` fails without requiring `k`
to be minimal: for `n = 2`, `M = initialSubspace e 1` (`span {e 0, e 1}`) is 2-dimensional,
`((T†) ^ 3)`-invariant, and contained in `initialSubspace e 3` (`3 * 2 - 3 = 3`), yet is non-cyclic
because `(T†) ^ 3` vanishes on `M`. -/
theorem counterexample_unguarded_isCyclicSubspace_adjoint_cube (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    let M : Submodule ℂ H := initialSubspace e 1
    Module.finrank ℂ M = 2 ∧
      (∀ v ∈ M, ((T†) ^ 3) v ∈ M) ∧
      (∃ k : ℕ, 3 * 2 - 3 ≤ k ∧ k ≤ 3 * 2 - 1 ∧ M ≤ initialSubspace e k) ∧
      ¬ IsCyclicSubspace ((T†) ^ 3) M := by
  let hw := isPosBoundedWeight_donoghueWeight
  let M : Submodule ℂ H := initialSubspace e 1
  have hdim : Module.finrank ℂ M = 2 := finrank_initialSubspace e 1
  have hM : ∀ v ∈ M, (((forwardWeightedShift e donoghueWeight hw)†) ^ 3) v ∈ M := fun v hv ↦ by
    rw [adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw (by decide : 1 < 3) hv]
    exact M.zero_mem
  have hex : ∃ k : ℕ, 3 * 2 - 3 ≤ k ∧ k ≤ 3 * 2 - 1 ∧ M ≤ initialSubspace e k :=
    ⟨3, by decide, by decide, initialSubspace_mono e (by decide : 1 ≤ 3)⟩
  have hmin : ∃ x ∈ M, ⟪e 1, x⟫_ℂ ≠ 0 :=
    ⟨e 1, basis_mem_initialSubspace e le_rfl, by
      rw [orthonormal_iff_ite.mp e.orthonormal]; simp⟩
  have hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e donoghueWeight hw)†) ^ 3) M :=
    (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim le_rfl hmin hM).mpr (by decide)
  exact ⟨hdim, hM, hex, hnc⟩

end Complete
end CyclicityBounds

/-! ### 2. Equivariant Nilpotent Splitting, Orbit Independence, and Modular Basis Extraction -/

section NilpotentSplittingAndBasisHelpers

theorem linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (u v : V) :
    LinearIndependent ℂ ![u, v] ↔ ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc := h ![a, b] (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨hc 0, hc 1⟩
  · rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := h (c 0) (c 1) hc
    exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

theorem linearIndependent_pair_of_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U W : Submodule ℂ V} (hdisj : Disjoint U W) {u w : V} (hu : u ∈ U) (hu0 : u ≠ 0)
    (hw : w ∈ W) (hw0 : w ≠ 0) : LinearIndependent ℂ ![u, w] := by
  rw [linearIndependent_pair_iff]
  intro a b hab
  have hmem : a • u ∈ W := by
    rw [eq_neg_of_add_eq_zero_left hab]
    exact neg_mem (Submodule.smul_mem W b hw)
  have ha0 : a • u = 0 := hdisj.le_bot ⟨Submodule.smul_mem U a hu, hmem⟩
  have ha : a = 0 := (smul_eq_zero.mp ha0).resolve_right hu0
  rw [ha, zero_smul, zero_add] at hab
  exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hw0⟩

theorem pow_apply_eq_zero_of_le_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {x : H} {n k : ℕ} (hnk : n ≤ k)
    (hx : (A ^ n) x = 0) : (A ^ k) x = 0 := by
  rw [show k = (k - n) + n by omega, pow_add, mul_apply_eq_comp, hx, map_zero]

theorem pow_mem_of_invt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {M : Submodule ℂ H} (hM : ∀ v ∈ M, A v ∈ M) {x : H} (hx : x ∈ M) (m : ℕ) :
    (A ^ m) x ∈ M := by
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih

private lemma restrict_pow_coe_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {N : Submodule ℂ H} (hN : ∀ v ∈ N, A v ∈ N) (k : ℕ) (v : N) :
    (((A.toLinearMap.restrict hN) ^ k) v : H) = (A ^ k) (v : H) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

theorem exists_invt_compl_of_pow_succ_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {N : Submodule ℂ H} [FiniteDimensional ℂ N]
    (hN : ∀ v ∈ N, A v ∈ N) {d : ℕ} (hN_nil : ∀ v ∈ N, (A ^ (d + 1)) v = 0)
    {u : H} (huN : u ∈ N) (hu_ne : (A ^ d) u ≠ 0) :
    ∃ W : Submodule ℂ H,
      W ≤ N ∧
      (∀ v ∈ W, A v ∈ W) ∧
      cyclicSpan A u ⊔ W = N ∧
      Disjoint (cyclicSpan A u) W ∧
      Module.finrank ℂ W = Module.finrank ℂ N - (d + 1) := by
  let S : Module.End ℂ N := A.toLinearMap.restrict hN
  let u₀ : N := ⟨u, huN⟩
  have hS_nil : S ^ (d + 1) = 0 := by
    ext v; rw [restrict_pow_coe_clm hN (d + 1) v, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    exact hN_nil v.1 v.2
  have hu₀_ne : (S ^ d) u₀ ≠ 0 := fun h0 ↦
    hu_ne (by rw [← restrict_pow_coe_clm hN d u₀, h0, ZeroMemClass.coe_zero])
  have hu_li : LinearIndependent ℂ (fun m : Fin (d + 1) ↦ (S ^ (m : ℕ)) u₀) :=
    linearIndependent_pow_of_pow_pred_ne_zero S (Nat.le_add_left 1 d)
      (by simpa using hu₀_ne) (by rw [hS_nil, LinearMap.zero_apply])
  let orb : Fin (d + 1) → N := fun m ↦ (S ^ (m : ℕ)) u₀
  let U : Submodule ℂ N := Submodule.span ℂ (Set.range orb)
  let b : Module.Basis (Fin (d + 1)) ℂ U := Module.Basis.span hu_li
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let ψ₀ : U →ₗ[ℂ] ℂ := b.constr ℂ fun m : Fin (d + 1) ↦ if (m : ℕ) = d then (1 : ℂ) else 0
  let ψ : N →ₗ[ℂ] ℂ := ψ₀.comp (U.projectionOnto U' hU')
  have hψ_orb : ∀ m : Fin (d + 1), ψ (orb m) = if (m : ℕ) = d then 1 else 0 := fun m ↦ by
    have hbm : (b m : N) = orb m := congrArg Subtype.val (Module.Basis.span_apply hu_li m)
    change ψ₀ (U.projectionOnto U' hU' (orb m)) = _
    rw [← hbm, Submodule.projectionOnto_apply_left hU', Module.Basis.constr_basis]
  let P : N →ₗ[ℂ] N :=
    ∑ m : Fin (d + 1), (ψ.comp (S ^ (d - (m : ℕ)))).smulRight (orb m)
  have hP_apply : ∀ v : N, P v = ∑ m : Fin (d + 1), ψ ((S ^ (d - (m : ℕ))) v) • orb m := by
    intro v; simp [P]
  have hP_orb : ∀ r : Fin (d + 1), P (orb r) = orb r := fun r ↦ by
    rw [hP_apply, Finset.sum_eq_single r]
    · dsimp only [orb]
      rw [← mul_apply_eq_comp, ← pow_add, show d - (r : ℕ) + (r : ℕ) = d by omega]
      have h1 : ψ ((S ^ d) u₀) = 1 := by simpa [orb] using hψ_orb ⟨d, Nat.lt_succ_self d⟩
      rw [h1, one_smul]
    · intro m _ hmr
      dsimp only [orb]
      rw [← mul_apply_eq_comp, ← pow_add]
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hmr) with hlt | hgt
      · have hzero : (S ^ (d - (m : ℕ) + (r : ℕ))) u₀ = 0 := by
          rw [show d - (m : ℕ) + (r : ℕ) = (d - (m : ℕ) + (r : ℕ) - (d + 1)) + (d + 1) by omega,
            pow_add, hS_nil, mul_zero, LinearMap.zero_apply]
        rw [hzero, map_zero, zero_smul]
      · have hlt' : d - (m : ℕ) + (r : ℕ) < d := by omega
        have hval := hψ_orb ⟨d - (m : ℕ) + (r : ℕ), by omega⟩
        simp only [hlt'.ne, ↓reduceIte] at hval
        change ψ (orb ⟨d - (m : ℕ) + (r : ℕ), by omega⟩) • _ = 0
        rw [hval, zero_smul]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  have hP_mem_U : ∀ v : N, P v ∈ U := fun v ↦ by
    rw [hP_apply]
    exact Submodule.sum_mem U fun m _ ↦ Submodule.smul_mem U _ (Submodule.subset_span ⟨m, rfl⟩)
  have hP_id_U : ∀ v ∈ U, P v = v := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem w hw => obtain ⟨r, rfl⟩ := hw; exact hP_orb r
    | zero => exact map_zero P
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
    | smul c x _ ihx => rw [map_smul, ihx]
  have hPS : ∀ v : N, P (S v) = S (P v) := fun v ↦ by
    rw [hP_apply, hP_apply, map_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : ψ ((S ^ (d - (0 : Fin (d + 1)))) (S v)) • orb 0 = 0 := by
      simp only [Fin.val_zero, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ, hS_nil,
        LinearMap.zero_apply, map_zero, zero_smul]
    have hlast : S (ψ ((S ^ (d - (Fin.last d : ℕ))) v) • orb (Fin.last d)) = 0 := by
      simp only [Fin.val_last, map_smul, orb, ← mul_apply_eq_comp, ← pow_succ', hS_nil,
        LinearMap.zero_apply, smul_zero]
    rw [h0, zero_add, hlast, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Fin.val_succ, Fin.val_castSucc, map_smul, orb, ← mul_apply_eq_comp,
      ← pow_succ, ← pow_succ']
    have hsub : d - ((m : ℕ) + 1) + 1 = d - (m : ℕ) := by have := m.2; omega
    rw [hsub]
  let W₀ : Submodule ℂ N := LinearMap.ker P
  have hW₀_inv : ∀ v ∈ W₀, S v ∈ W₀ := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢; rw [hPS, hv, map_zero]
  have hUW₀_disj : Disjoint U W₀ := by
    rw [Submodule.disjoint_def]
    intro v hvU hvW
    rw [← hP_id_U v hvU]
    exact LinearMap.mem_ker.mp hvW
  have hUW₀_sup : U ⊔ W₀ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hsub : v - P v ∈ W₀ := by
      rw [LinearMap.mem_ker, map_sub, hP_id_U (P v) (hP_mem_U v), sub_self]
    rw [show v = P v + (v - P v) by abel]
    exact Submodule.add_mem_sup (hP_mem_U v) hsub
  have hU_dim : Module.finrank ℂ U = d + 1 := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hW₀_dim : Module.finrank ℂ W₀ = Module.finrank ℂ N - (d + 1) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W₀
    rw [hUW₀_sup, hUW₀_disj.eq_bot, finrank_top, finrank_bot, add_zero, hU_dim] at hadd
    omega
  have hU_map : U.map N.subtype = cyclicSpan A u := by
    rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A (hN_nil u huN), Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, orb,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, Nat.le_of_lt_succ m.2, ?_⟩,
      fun ⟨m, hm, hmy⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩⟩
    · rwa [← restrict_pow_coe_clm hN (m : ℕ) u₀]
    · change (((S ^ m) u₀ : N) : H) = y
      rwa [restrict_pow_coe_clm hN m u₀]
  let W : Submodule ℂ H := W₀.map N.subtype
  refine ⟨W, Submodule.map_subtype_le N W₀, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨S v, hW₀_inv v hv, rfl⟩
  · rw [← hU_map, ← Submodule.map_sup, hUW₀_sup, Submodule.map_subtype_top]
  · rw [← hU_map, disjoint_iff, ← Submodule.map_inf N.subtype N.injective_subtype,
      hUW₀_disj.eq_bot, Submodule.map_bot]
  · rw [← (Submodule.equivMapOfInjective N.subtype N.injective_subtype W₀).finrank_eq, hW₀_dim]

theorem linearIndependent_sum_pow_of_pow_succ_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {x y : H} {j s : ℕ}
    (hx_nil : (A ^ (j + 1)) x = 0) (hy_nil : (A ^ (s + 1)) y = 0)
    (hli : LinearIndependent ℂ ![(A ^ j) x, (A ^ s) y]) :
    LinearIndependent ℂ (Sum.elim (fun m : Fin (j + 1) ↦ (A ^ (m : ℕ)) x)
      (fun m : Fin (s + 1) ↦ (A ^ (m : ℕ)) y)) := by
  have hpair := (linearIndependent_pair_iff ((A ^ j) x) ((A ^ s) y)).mp hli
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  let K := max j s
  suffices ∀ u : ℕ,
      (∀ m : Fin (j + 1), K - (j - (m : ℕ)) = u → c (Sum.inl m) = 0) ∧
      (∀ m : Fin (s + 1), K - (s - (m : ℕ)) = u → c (Sum.inr m) = 0) by
    rintro (m | m)
    · exact (this (K - (j - (m : ℕ)))).1 m rfl
    · exact (this (K - (s - (m : ℕ)))).2 m rfl
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases huK : u ≤ K
    · let d := K - u
      have happly : (A ^ d) (∑ m : Fin (j + 1), c (Sum.inl m) • (A ^ (m : ℕ)) x +
          ∑ m : Fin (s + 1), c (Sum.inr m) • (A ^ (m : ℕ)) y) = 0 := by
        rw [hc, map_zero]
      rw [map_add, map_sum, map_sum] at happly
      simp_rw [map_smul] at happly
      have hsum_x : (∑ m : Fin (j + 1), c (Sum.inl m) • (A ^ d) ((A ^ (m : ℕ)) x)) =
          (if hdj : d ≤ j then c (Sum.inl ⟨j - d, by omega⟩) else 0) • (A ^ j) x := by
        split_ifs with hdj
        · rw [Finset.sum_eq_single ⟨j - d, by omega⟩]
          · simp only [← mul_apply_eq_comp, ← pow_add, show d + (j - d) = j by omega]
          · intro m _ hm
            have hm_ne : (m : ℕ) ≠ j - d := fun heq ↦ hm (Fin.ext heq)
            rw [← mul_apply_eq_comp, ← pow_add]
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hlt_u : K - (j - (m : ℕ)) < u := by omega
              rw [(ih _ hlt_u).1 m rfl, zero_smul]
            · rw [pow_apply_eq_zero_of_le_clm A (n := j + 1) (by omega) hx_nil, smul_zero]
          · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
        · rw [zero_smul]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [← mul_apply_eq_comp, ← pow_add,
            pow_apply_eq_zero_of_le_clm A (n := j + 1) (by omega) hx_nil, smul_zero]
      have hsum_y : (∑ m : Fin (s + 1), c (Sum.inr m) • (A ^ d) ((A ^ (m : ℕ)) y)) =
          (if hds : d ≤ s then c (Sum.inr ⟨s - d, by omega⟩) else 0) • (A ^ s) y := by
        split_ifs with hds
        · rw [Finset.sum_eq_single ⟨s - d, by omega⟩]
          · simp only [← mul_apply_eq_comp, ← pow_add, show d + (s - d) = s by omega]
          · intro m _ hm
            have hm_ne : (m : ℕ) ≠ s - d := fun heq ↦ hm (Fin.ext heq)
            rw [← mul_apply_eq_comp, ← pow_add]
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hlt_u : K - (s - (m : ℕ)) < u := by omega
              rw [(ih _ hlt_u).2 m rfl, zero_smul]
            · rw [pow_apply_eq_zero_of_le_clm A (n := s + 1) (by omega) hy_nil, smul_zero]
          · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
        · rw [zero_smul]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [← mul_apply_eq_comp, ← pow_add,
            pow_apply_eq_zero_of_le_clm A (n := s + 1) (by omega) hy_nil, smul_zero]
      rw [hsum_x, hsum_y] at happly
      obtain ⟨hx0, hy0⟩ := hpair _ _ happly
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have hdj : d ≤ j := by have := m.2; omega
        simp only [hdj] at hx0
        have hm_val : (m : ℕ) = j - d := by have := m.2; omega
        have hmeq : m = ⟨j - d, by omega⟩ := Fin.ext hm_val
        rwa [hmeq]
      · have hds : d ≤ s := by have := m.2; omega
        simp only [hds] at hy0
        have hm_val : (m : ℕ) = s - d := by have := m.2; omega
        have hmeq : m = ⟨s - d, by omega⟩ := Fin.ext hm_val
        rwa [hmeq]
    · exact ⟨fun m hm ↦ by omega, fun m hm ↦ by omega⟩

theorem initialSubspace_add_le_of_li_mod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {M : Submodule ℂ H} {a d : ℕ}
    (ha : initialSubspace e a ≤ M) {u : Fin d → H}
    (huM : ∀ l, u l ∈ M) (hu_init : ∀ l, u l ∈ initialSubspace e (a + d))
    (hmod : ∀ c : Fin d → ℂ, (∑ l, c l • u l) ∈ initialSubspace e a → ∀ l, c l = 0) :
    initialSubspace e (a + d) ≤ M := by
  let N : Submodule ℂ H := M ⊓ initialSubspace e (a + d)
  have hN_le : N ≤ initialSubspace e (a + d) := inf_le_right
  have _ : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hN_le
  let v : Fin (a + 1) ⊕ Fin d → N :=
    Sum.elim (fun i ↦ ⟨e i, ha (basis_mem_initialSubspace e (by omega)),
        basis_mem_initialSubspace e (by omega)⟩)
      (fun l ↦ ⟨u l, huM l, hu_init l⟩)
  have hv_li : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp N.subtype
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    have hmem_a : (∑ l : Fin d, c (Sum.inr l) • u l) ∈ initialSubspace e a := by
      have heq : ∑ l : Fin d, c (Sum.inr l) • u l =
          - ∑ i : Fin (a + 1), c (Sum.inl i) • e (i : ℕ) :=
        eq_neg_of_add_eq_zero_right (by simpa [v] using hc)
      rw [heq]
      exact neg_mem (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (basis_mem_initialSubspace e (by omega)))
    have hcr : ∀ l : Fin d, c (Sum.inr l) = 0 := hmod (fun l ↦ c (Sum.inr l)) hmem_a
    have hcl_sum : ∑ i : Fin (a + 1), c (Sum.inl i) • e (i : ℕ) = 0 := by
      have h0 : ∑ l : Fin d, c (Sum.inr l) • u l = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hcr l, zero_smul]
      have hc' : (∑ i : Fin (a + 1), c (Sum.inl i) • e (i : ℕ)) +
          (∑ l : Fin d, c (Sum.inr l) • u l) = 0 := by simpa [v] using hc
      rwa [h0, add_zero] at hc'
    have hbasis_li : LinearIndependent ℂ (fun i : Fin (a + 1) ↦ e (i : ℕ)) :=
      e.orthonormal.linearIndependent.comp _ Fin.val_injective
    have hcl : ∀ i : Fin (a + 1), c (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp hbasis_li (fun i ↦ c (Sum.inl i)) hcl_sum
    rintro (i | l)
    · exact hcl i
    · exact hcr l
  have hcard := hv_li.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  have hN_eq : N = initialSubspace e (a + d) :=
    Submodule.eq_of_le_of_finrank_eq hN_le
      (le_antisymm (by simpa [finrank_initialSubspace] using Submodule.finrank_mono hN_le)
        (by rw [finrank_initialSubspace]; omega))
  exact fun x hx ↦ (hN_eq ▸ hx).1

theorem initialSubspace_le_of_li {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {M : Submodule ℂ H} {d : ℕ}
    {u : Fin (d + 1) → H} (huM : ∀ l, u l ∈ M) (hu_init : ∀ l, u l ∈ initialSubspace e d)
    (hli : LinearIndependent ℂ u) :
    initialSubspace e d ≤ M := by
  let N : Submodule ℂ H := M ⊓ initialSubspace e d
  have hN_le : N ≤ initialSubspace e d := inf_le_right
  have _ : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hN_le
  let v : Fin (d + 1) → N := fun l ↦ ⟨u l, huM l, hu_init l⟩
  have hv_li : LinearIndependent ℂ v := LinearIndependent.of_comp N.subtype hli
  have hcard := hv_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have hN_eq : N = initialSubspace e d :=
    Submodule.eq_of_le_of_finrank_eq hN_le
      (le_antisymm (by simpa [finrank_initialSubspace] using Submodule.finrank_mono hN_le)
        (by rw [finrank_initialSubspace]; omega))
  exact fun x hx ↦ (hN_eq ▸ hx).1

end NilpotentSplittingAndBasisHelpers

/-! ### 3. Clause 1 and Classification Infrastructure -/

section ClassificationComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sharp conditional theorem for the first structural form: if `M` is an `n`-dimensional
non-cyclic `((T†) ^ 3)`-invariant subspace with least offset `p : ℤ` (`M ≤ M_{n+p}`),
`x ∈ M` satisfies `⟪e (n + p).toNat, x⟫_ℂ ≠ 0`, and `y ∈ M` satisfies the nilpotency bound
`(((T†) ^ 3) ^ (n - j - 1)) y = 0` together with linear independence of
`![(((T†) ^ 3) ^ j) x, (((T†) ^ 3) ^ (n - j - 2)) y]` (`j = (n + p).toNat / 3`), then `M` is
spanned by the truncated `(T†) ^ 3`-orbits of `x` (up to `j`) and `y` (up to `n - j - 2`). -/
theorem nonCyclic_invt_adjoint_cube_clause_one {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    {x y : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0) (hy : y ∈ M)
    (hy_nil : ((((forwardWeightedShift e w hw)†) ^ 3) ^
      (n - ((n : ℤ) + p).toNat / 3 - 1)) y = 0)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e w hw)†) ^ 3) ^
          (n - ((n : ℤ) + p).toNat / 3 - 2)) y]) :
    M = Submodule.span ℂ
      ({((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x |
          (m : ℕ) (_ : m ≤ ((n : ℤ) + p).toNat / 3)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : m ≤ n - ((n : ℤ) + p).toNat / 3 - 2)}) := by
  let A : H →L[ℂ] H := ((forwardWeightedShift e w hw)†) ^ 3
  let k : ℕ := ((n : ℤ) + p).toNat
  let j : ℕ := k / 3
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  obtain ⟨_, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hMk
    ⟨x, hx, hx_ne⟩ hM).mp hnc
  have hj2 : j + 2 ≤ n := by omega
  have hx_nil : (A ^ (j + 1)) x = 0 := by
    change ((((forwardWeightedShift e w hw)†) ^ 3) ^ (j + 1)) x = 0
    rw [← pow_mul]
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw
      (by omega) (hMk hx)
  have hy_nil' : (A ^ ((n - j - 2) + 1)) y = 0 := by
    rwa [show (n - j - 2) + 1 = n - j - 1 by omega]
  have hf_li := linearIndependent_sum_pow_of_pow_succ_eq_zero A hx_nil hy_nil' hli
  let S : Submodule ℂ H := Submodule.span ℂ
    ({(A ^ m) x | (m : ℕ) (_ : m ≤ j)} ∪ {(A ^ m) y | (m : ℕ) (_ : m ≤ n - j - 2)})
  have hS_eq_range : S = Submodule.span ℂ
      (Set.range (Sum.elim (fun m : Fin (j + 1) ↦ (A ^ (m : ℕ)) x)
        (fun m : Fin (n - j - 2 + 1) ↦ (A ^ (m : ℕ)) y))) := by
    dsimp only [S]
    congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Sum.exists, Sum.elim_inl,
      Sum.elim_inr]
    refine ⟨?_, ?_⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact Or.inl ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
      · exact Or.inr ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact Or.inl ⟨m, Nat.le_of_lt_succ m.2, rfl⟩
      · exact Or.inr ⟨m, Nat.le_of_lt_succ m.2, rfl⟩
  have hS_le : S ≤ M := by
    rw [Submodule.span_le]
    rintro _ (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩)
    · exact pow_mem_of_invt hM hx m
    · exact pow_mem_of_invt hM hy m
  have hS_dim : Module.finrank ℂ S = n := by
    rw [hS_eq_range, finrank_span_eq_card hf_li, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hS_le (by rw [hS_dim, hdim])).symm

theorem exists_cyclic_third_summand {e : HilbertBasis ℕ ℂ H} {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {M W Z : Submodule ℂ H} {k j my : ℕ}
    (hMk : M ≤ initialSubspace e k) (hWM : W ≤ M) (hZW : Z ≤ W) (hZ_ne : Z ≠ ⊥)
    (hW_inv : ∀ v ∈ W, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ W)
    (hZ_inv : ∀ v ∈ Z, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ Z)
    {x y : H} (hx_ne : ((((forwardWeightedShift e w hw)†) ^ 3) ^ j) x ≠ 0)
    (hx_nil : ((((forwardWeightedShift e w hw)†) ^ 3) ^ (j + 1)) x = 0)
    (hW_disj : Disjoint (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x) W)
    (hyW : y ∈ W) (hy_ne : ((((forwardWeightedShift e w hw)†) ^ 3) ^ my) y ≠ 0)
    (hW_nil : ∀ v ∈ W, ((((forwardWeightedShift e w hw)†) ^ 3) ^ (my + 1)) v = 0)
    (hZ_disj : Disjoint (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) y) Z) :
    ∃ z ∈ Z,
      Z = cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) z ∧
      ((((forwardWeightedShift e w hw)†) ^ 3) ^ (Module.finrank ℂ Z - 1)) z ≠ 0 ∧
      ((((forwardWeightedShift e w hw)†) ^ 3) ^ (Module.finrank ℂ Z)) z = 0 ∧
      Module.finrank ℂ Z - 1 ≤ my ∧
      LinearIndependent ℂ
        ![((((forwardWeightedShift e w hw)†) ^ 3) ^ j) x,
          ((((forwardWeightedShift e w hw)†) ^ 3) ^ my) y,
          ((((forwardWeightedShift e w hw)†) ^ 3) ^ (Module.finrank ℂ Z - 1)) z] := by
  let A : H →L[ℂ] H := ((forwardWeightedShift e w hw)†) ^ 3
  obtain ⟨kz, hkz1, _, zf, mf, hzfZ, hindep, hsup, _, hpow, hdimZ⟩ :=
    exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace hw (by decide : 1 ≤ 3)
      (hZW.trans (hWM.trans hMk)) hZ_ne hZ_inv
  have hkz_eq : kz = 1 := by
    by_contra hne
    have hkz2 : 2 ≤ kz := by omega
    let i0 : Fin kz := ⟨0, by omega⟩
    let i1 : Fin kz := ⟨1, by omega⟩
    let q : Fin 4 → H := ![(A ^ j) x, (A ^ my) y, (A ^ (mf i0)) (zf i0), (A ^ (mf i1)) (zf i1)]
    have hq_mem : ∀ l : Fin 4, q l ∈ initialSubspace e 2 := fun l ↦ by
      rw [show (2 : ℕ) = 3 - 1 by rfl, ← ker_adjoint_forwardWeightedShift_pow e hw (by decide),
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change A (q l) = 0
      fin_cases l
      · change A ((A ^ j) x) = 0; rw [← mul_apply_eq_comp, ← pow_succ', hx_nil]
      · change A ((A ^ my) y) = 0; rw [← mul_apply_eq_comp, ← pow_succ', hW_nil y hyW]
      · change A ((A ^ (mf i0)) (zf i0)) = 0; rw [← mul_apply_eq_comp, ← pow_succ', (hpow i0).2]
      · change A ((A ^ (mf i1)) (zf i1)) = 0; rw [← mul_apply_eq_comp, ← pow_succ', (hpow i1).2]
    have hq_li : LinearIndependent ℂ q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_four] at hc
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      have hW_part : c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) +
          c 3 • (A ^ (mf i1)) (zf i1) ∈ W :=
        add_mem (add_mem (Submodule.smul_mem W _ (pow_mem_of_invt hW_inv hyW my))
          (Submodule.smul_mem W _ (hZW (pow_mem_of_invt hZ_inv (hzfZ i0) (mf i0)))))
          (Submodule.smul_mem W _ (hZW (pow_mem_of_invt hZ_inv (hzfZ i1) (mf i1))))
      have hc0_mem : c 0 • (A ^ j) x ∈ W := by
        have heq : c 0 • (A ^ j) x =
            -(c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) + c 3 • (A ^ (mf i1)) (zf i1)) := by
          calc c 0 • (A ^ j) x
              = (c 0 • (A ^ j) x + c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) +
                  c 3 • (A ^ (mf i1)) (zf i1)) -
                (c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) +
                  c 3 • (A ^ (mf i1)) (zf i1)) := by abel
            _ = -(c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) +
                  c 3 • (A ^ (mf i1)) (zf i1)) := by rw [hc, zero_sub]
        rw [heq]; exact neg_mem hW_part
      have hc0 : c 0 = 0 := (smul_eq_zero.mp (hW_disj.le_bot
        ⟨Submodule.smul_mem _ _ (pow_apply_mem_cyclicSpan A x j), hc0_mem⟩)).resolve_right hx_ne
      rw [hc0, zero_smul, zero_add] at hc
      have hZ_part : c 2 • (A ^ (mf i0)) (zf i0) + c 3 • (A ^ (mf i1)) (zf i1) ∈ Z :=
        add_mem (Submodule.smul_mem Z _ (pow_mem_of_invt hZ_inv (hzfZ i0) (mf i0)))
          (Submodule.smul_mem Z _ (pow_mem_of_invt hZ_inv (hzfZ i1) (mf i1)))
      have hc1_mem : c 1 • (A ^ my) y ∈ Z := by
        have heq : c 1 • (A ^ my) y =
            -(c 2 • (A ^ (mf i0)) (zf i0) + c 3 • (A ^ (mf i1)) (zf i1)) := by
          calc c 1 • (A ^ my) y
              = (c 1 • (A ^ my) y + c 2 • (A ^ (mf i0)) (zf i0) +
                  c 3 • (A ^ (mf i1)) (zf i1)) -
                (c 2 • (A ^ (mf i0)) (zf i0) + c 3 • (A ^ (mf i1)) (zf i1)) := by abel
            _ = -(c 2 • (A ^ (mf i0)) (zf i0) + c 3 • (A ^ (mf i1)) (zf i1)) := by
                rw [hc, zero_sub]
        rw [heq]; exact neg_mem hZ_part
      have hc1 : c 1 = 0 := (smul_eq_zero.mp (hZ_disj.le_bot
        ⟨Submodule.smul_mem _ _ (pow_apply_mem_cyclicSpan A y my), hc1_mem⟩)).resolve_right hy_ne
      rw [hc1, zero_smul, zero_add] at hc
      have hdisj01 : Disjoint (cyclicSpan A (zf i0)) (cyclicSpan A (zf i1)) :=
        hindep.pairwiseDisjoint (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))
      obtain ⟨hc2, hc3⟩ := (linearIndependent_pair_iff _ _).mp
        (linearIndependent_pair_of_disjoint hdisj01
          (pow_apply_mem_cyclicSpan A (zf i0) (mf i0)) (hpow i0).1
          (pow_apply_mem_cyclicSpan A (zf i1) (mf i1)) (hpow i1).1) (c 2) (c 3) hc
      intro l; fin_cases l <;> assumption
    let q' : Fin 4 → initialSubspace e 2 := fun l ↦ ⟨q l, hq_mem l⟩
    have hq'_li : LinearIndependent ℂ q' :=
      LinearIndependent.of_comp (initialSubspace e 2).subtype hq_li
    have hcard := hq'_li.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_initialSubspace] at hcard
    omega
  subst hkz_eq
  let z := zf 0
  have hzZ : z ∈ Z := hzfZ 0
  have hZ_eq : Z = cyclicSpan A z := by
    rw [← hsup, ciSup_unique]; rfl
  have hdim1 : Module.finrank ℂ Z = mf 0 + 1 := by
    simpa using hdimZ
  have hmz_eq : Module.finrank ℂ Z - 1 = mf 0 := by omega
  have hmz_succ : Module.finrank ℂ Z = mf 0 + 1 := hdim1
  have hz_ne : (A ^ (Module.finrank ℂ Z - 1)) z ≠ 0 := by rw [hmz_eq]; exact (hpow 0).1
  have hz_nil : (A ^ (Module.finrank ℂ Z)) z = 0 := by rw [hmz_succ]; exact (hpow 0).2
  have hmz_le : Module.finrank ℂ Z - 1 ≤ my := by
    by_contra hgt
    exact hz_ne (pow_apply_eq_zero_of_le_clm A (n := my + 1) (by omega) (hW_nil z (hZW hzZ)))
  have htri_li : LinearIndependent ℂ
      ![(A ^ j) x, (A ^ my) y, (A ^ (Module.finrank ℂ Z - 1)) z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hW_part : c 1 • (A ^ my) y + c 2 • (A ^ (Module.finrank ℂ Z - 1)) z ∈ W :=
      add_mem (Submodule.smul_mem W _ (pow_mem_of_invt hW_inv hyW my))
        (Submodule.smul_mem W _ (hZW (pow_mem_of_invt hZ_inv hzZ _)))
    have hc0_mem : c 0 • (A ^ j) x ∈ W := by
      have heq : c 0 • (A ^ j) x =
          -(c 1 • (A ^ my) y + c 2 • (A ^ (Module.finrank ℂ Z - 1)) z) := by
        calc c 0 • (A ^ j) x
            = (c 0 • (A ^ j) x + c 1 • (A ^ my) y + c 2 • (A ^ (Module.finrank ℂ Z - 1)) z) -
              (c 1 • (A ^ my) y + c 2 • (A ^ (Module.finrank ℂ Z - 1)) z) := by abel
          _ = -(c 1 • (A ^ my) y + c 2 • (A ^ (Module.finrank ℂ Z - 1)) z) := by
              rw [hc, zero_sub]
      rw [heq]; exact neg_mem hW_part
    have hc0 : c 0 = 0 := (smul_eq_zero.mp (hW_disj.le_bot
      ⟨Submodule.smul_mem _ _ (pow_apply_mem_cyclicSpan A x j), hc0_mem⟩)).resolve_right hx_ne
    rw [hc0, zero_smul, zero_add] at hc
    obtain ⟨hc1, hc2⟩ := (linearIndependent_pair_iff _ _).mp
      (linearIndependent_pair_of_disjoint hZ_disj
        (pow_apply_mem_cyclicSpan A y my) hy_ne
        (pow_mem_of_invt hZ_inv hzZ _) hz_ne) (c 1) (c 2) hc
    intro l; fin_cases l <;> assumption
  exact ⟨z, hzZ, hZ_eq, hz_ne, hz_nil, hmz_le, htri_li⟩

theorem mem_initialSubspace_three_mul_add_two_of_cube_nil {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {m : ℕ} {v : H}
    (hv : ((((forwardWeightedShift e w hw)†) ^ 3) ^ (m + 1)) v = 0) :
    v ∈ initialSubspace e (3 * m + 2) := by
  rw [show 3 * m + 2 = 3 * (m + 1) - 1 by omega,
    ← ker_adjoint_forwardWeightedShift_pow e hw (by omega), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, pow_mul]
  exact hv

theorem unitWeight_initialSubspace_two_mod_three_le (e : HilbertBasis ℕ ℂ H)
    {M : Submodule ℂ H} {j my mz : ℕ} (hmz_le : mz ≤ my) (hmy_le : my ≤ j)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ M)
    {x y z : H} (hxM : x ∈ M) (hx_init : x ∈ initialSubspace e (3 * j + 2))
    (hyM : y ∈ M)
    (hy_nil : ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
      (my + 1)) y = 0)
    (hzM : z ∈ M)
    (hz_nil : ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
      (mz + 1)) z = 0)
    (htri : LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ j) x,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ my) y,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ mz) z]) :
    initialSubspace e (3 * mz + 2) ≤ M := by
  let B := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 3
  have hy_init : y ∈ initialSubspace e (3 * my + 2) :=
    mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hy_nil
  have hz_init : z ∈ initialSubspace e (3 * mz + 2) :=
    mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hz_nil
  suffices ∀ s ≤ mz, initialSubspace e (3 * s + 2) ≤ M from this mz le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    refine initialSubspace_le_of_li e (d := 2)
      (u := ![(A ^ j) x, (A ^ my) y, (A ^ mz) z]) ?_ ?_ htri
    · intro l; fin_cases l
      · exact pow_mem_of_invt hM hxM j
      · exact pow_mem_of_invt hM hyM my
      · exact pow_mem_of_invt hM hzM mz
    · intro l; fin_cases l
      · dsimp only; change ((B ^ 3) ^ j) x ∈ initialSubspace e 2
        rw [← pow_mul, show (2 : ℕ) = (3 * j + 2) - 3 * j by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hx_init
      · dsimp only; change ((B ^ 3) ^ my) y ∈ initialSubspace e 2
        rw [← pow_mul, show (2 : ℕ) = (3 * my + 2) - 3 * my by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hy_init
      · dsimp only; change ((B ^ 3) ^ mz) z ∈ initialSubspace e 2
        rw [← pow_mul, show (2 : ℕ) = (3 * mz + 2) - 3 * mz by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hz_init
  | succ s ih =>
    intro hs
    have hprev : initialSubspace e (3 * s + 2) ≤ M := ih (by omega)
    let u : Fin 3 → H := ![(A ^ (j - (s + 1))) x, (A ^ (my - (s + 1))) y, (A ^ (mz - (s + 1))) z]
    have hstep := initialSubspace_add_le_of_li_mod e (a := 3 * s + 2) (d := 3) hprev (u := u)
      (fun l ↦ by
        fin_cases l
        · exact pow_mem_of_invt hM hxM _
        · exact pow_mem_of_invt hM hyM _
        · exact pow_mem_of_invt hM hzM _)
      (fun l ↦ by
        fin_cases l
        · dsimp only; change ((B ^ 3) ^ (j - (s + 1))) x ∈ initialSubspace e ((3 * s + 2) + 3)
          rw [← pow_mul, show (3 * s + 2) + 3 = (3 * j + 2) - 3 * (j - (s + 1)) by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hx_init
        · dsimp only; change ((B ^ 3) ^ (my - (s + 1))) y ∈ initialSubspace e ((3 * s + 2) + 3)
          rw [← pow_mul, show (3 * s + 2) + 3 = (3 * my + 2) - 3 * (my - (s + 1)) by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hy_init
        · dsimp only; change ((B ^ 3) ^ (mz - (s + 1))) z ∈ initialSubspace e ((3 * s + 2) + 3)
          rw [← pow_mul, show (3 * s + 2) + 3 = (3 * mz + 2) - 3 * (mz - (s + 1)) by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hz_init)
      (fun c hc ↦ by
        have hkill : (A ^ (s + 1)) (∑ l : Fin 3, c l • u l) = 0 := by
          change ((B ^ 3) ^ (s + 1)) (∑ l : Fin 3, c l • u l) = 0
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
            isPosBoundedWeight_unitWeight (by omega) hc
        rw [map_sum, Fin.sum_univ_three] at hkill
        simp only [map_smul, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ← mul_apply_eq_comp, ← pow_add, show (s + 1) + (j - (s + 1)) = j by omega,
          show (s + 1) + (my - (s + 1)) = my by omega,
          show (s + 1) + (mz - (s + 1)) = mz by omega] at hkill
        exact Fintype.linearIndependent_iff.mp htri c
          (by simpa [Fin.sum_univ_three] using hkill))
    simpa [show (3 * s + 2) + 3 = 3 * (s + 1) + 2 by omega] using hstep

theorem unitWeight_initialSubspace_three_mod_three_le (e : HilbertBasis ℕ ℂ H)
    {M : Submodule ℂ H} {j my mz : ℕ} (hmz_le : mz ≤ my) (hmy_lt : my + 1 ≤ j)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ M)
    {x y z : H} (hxM : x ∈ M) (hx_init : x ∈ initialSubspace e (3 * j))
    (hyM : y ∈ M)
    (hy_nil : ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
      (my + 1)) y = 0)
    (hzM : z ∈ M)
    (hz_nil : ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
      (mz + 1)) z = 0)
    (htri : LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ j) x,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ my) y,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ mz) z]) :
    initialSubspace e (3 * mz + 3) ≤ M := by
  let B := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 3
  have hy_init : y ∈ initialSubspace e (3 * my + 2) :=
    mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hy_nil
  have hz_init : z ∈ initialSubspace e (3 * mz + 2) :=
    mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hz_nil
  have hx_top_init : (A ^ j) x ∈ initialSubspace e 0 := by
    change ((B ^ 3) ^ j) x ∈ initialSubspace e 0
    rw [← pow_mul, show (0 : ℕ) = 3 * j - 3 * j by omega]
    exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
      isPosBoundedWeight_unitWeight le_rfl hx_init
  have hx_top_ne : (A ^ j) x ≠ 0 := fun h0 ↦ by
    dsimp only [A, B] at h0
    have hc := Fintype.linearIndependent_iff.mp htri ![1, 0, 0]
      (by simp [Fin.sum_univ_three, h0]) 0
    exact one_ne_zero hc
  have hbase0 : initialSubspace e 0 ≤ M := by
    refine initialSubspace_le_of_li e (d := 0) (u := ![(A ^ j) x])
      (fun l ↦ by fin_cases l; exact pow_mem_of_invt hM hxM j)
      (fun l ↦ by fin_cases l; exact hx_top_init) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc; rw [Fin.sum_univ_one] at hc
    intro l; fin_cases l; exact (smul_eq_zero.mp hc).resolve_right hx_top_ne
  suffices ∀ t ≤ mz + 1, initialSubspace e (3 * t) ≤ M by
    simpa [Nat.mul_add] using this (mz + 1) le_rfl
  intro t
  induction t with
  | zero => intro _; simpa using hbase0
  | succ s ih =>
    intro hs
    have hprev : initialSubspace e (3 * s) ≤ M := ih (by omega)
    let u : Fin 3 → H := ![(A ^ (j - 1 - s)) x, (A ^ (my - s)) y, (A ^ (mz - s)) z]
    have hstep := initialSubspace_add_le_of_li_mod e (a := 3 * s) (d := 3) hprev (u := u)
      (fun l ↦ by
        fin_cases l
        · exact pow_mem_of_invt hM hxM _
        · exact pow_mem_of_invt hM hyM _
        · exact pow_mem_of_invt hM hzM _)
      (fun l ↦ by
        fin_cases l
        · dsimp only; change ((B ^ 3) ^ (j - 1 - s)) x ∈ initialSubspace e (3 * s + 3)
          rw [← pow_mul, show 3 * s + 3 = 3 * j - 3 * (j - 1 - s) by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hx_init
        · dsimp only; change ((B ^ 3) ^ (my - s)) y ∈ initialSubspace e (3 * s + 3)
          refine initialSubspace_mono e (show (3 * my + 2) - 3 * (my - s) ≤ 3 * s + 3 by omega) ?_
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hy_init
        · dsimp only; change ((B ^ 3) ^ (mz - s)) z ∈ initialSubspace e (3 * s + 3)
          refine initialSubspace_mono e (show (3 * mz + 2) - 3 * (mz - s) ≤ 3 * s + 3 by omega) ?_
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hz_init)
      (fun c hc ↦ by
        have hkill1 : (A ^ (s + 1)) (∑ l : Fin 3, c l • u l) = 0 := by
          change ((B ^ 3) ^ (s + 1)) (∑ l : Fin 3, c l • u l) = 0
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
            isPosBoundedWeight_unitWeight (by omega) hc
        have hy_nil' : (A ^ (my + 1)) y = 0 := hy_nil
        have hz_nil' : (A ^ (mz + 1)) z = 0 := hz_nil
        rw [map_sum, Fin.sum_univ_three] at hkill1
        simp only [map_smul, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ← mul_apply_eq_comp, ← pow_add, show (s + 1) + (j - 1 - s) = j by omega,
          show (s + 1) + (my - s) = my + 1 by omega,
          show (s + 1) + (mz - s) = mz + 1 by omega,
          hy_nil', hz_nil', smul_zero, add_zero] at hkill1
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hkill1).resolve_right hx_top_ne
        have hc_yz : c 1 • u 1 + c 2 • u 2 ∈ initialSubspace e (3 * s) := by
          simpa [Fin.sum_univ_three, hc0] using hc
        have hmem0 : (A ^ s) (c 1 • u 1 + c 2 • u 2) ∈ initialSubspace e 0 := by
          change ((B ^ 3) ^ s) (c 1 • u 1 + c 2 • u 2) ∈ initialSubspace e 0
          rw [← pow_mul, show (0 : ℕ) = 3 * s - 3 * s by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight le_rfl hc_yz
        have hsum_top : (A ^ s) (c 1 • u 1 + c 2 • u 2) =
            c 1 • (A ^ my) y + c 2 • (A ^ mz) z := by
          simp only [map_add, map_smul, u, Matrix.cons_val_one, Matrix.cons_val,
            ← mul_apply_eq_comp, ← pow_add, show s + (my - s) = my by omega,
            show s + (mz - s) = mz by omega]
        have hx0_sum := sum_range_inner_eq_of_mem_initialSubspace e hx_top_init
        simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hx0_sum
        have hx0_coeff : ⟪e 0, (A ^ j) x⟫_ℂ ≠ 0 := fun h0 ↦
          hx_top_ne (by rw [← hx0_sum, h0, zero_smul])
        have hw0_sum := sum_range_inner_eq_of_mem_initialSubspace e hmem0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton] at hw0_sum
        let α : ℂ := ⟪e 0, (A ^ s) (c 1 • u 1 + c 2 • u 2)⟫_ℂ / ⟪e 0, (A ^ j) x⟫_ℂ
        have hα_eq : (-α) • (A ^ j) x + c 1 • (A ^ my) y + c 2 • (A ^ mz) z = 0 := by
          rw [add_assoc, ← hsum_top, ← hw0_sum, ← hx0_sum,
            smul_smul, neg_mul, div_mul_cancel₀ _ hx0_coeff, neg_smul, neg_add_cancel]
        have htri_c := Fintype.linearIndependent_iff.mp htri ![-α, c 1, c 2]
          (by simpa [Fin.sum_univ_three, add_assoc] using hα_eq)
        have hc1 : c 1 = 0 := htri_c 1
        have hc2 : c 2 = 0 := htri_c 2
        intro l; fin_cases l <;> assumption)
    simpa [Nat.mul_succ] using hstep

omit [CompleteSpace H] in
theorem three_part_span_eq_of_bounds (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H}
    {M Z : Submodule ℂ H} {x y : H} {j my : ℕ} {B Px Py : ℤ}
    (hM : ∀ v ∈ M, A v ∈ M) (hxM : x ∈ M) (hyM : y ∈ M)
    (hx_nil : (A ^ (j + 1)) x = 0) (hy_nil : (A ^ (my + 1)) y = 0)
    (hsup : cyclicSpan A x ⊔ (cyclicSpan A y ⊔ Z) = M)
    (hB_le : ∀ i : ℕ, (i : ℤ) ≤ B → e i ∈ M)
    (hZ_sub : Z ≤ Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)})
    (hx_tail : ∀ m ≤ j, ¬ ((m : ℤ) ≤ Px) →
      (A ^ m) x ∈ Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)})
    (hy_tail : ∀ m ≤ my, ¬ ((m : ℤ) ≤ Py) →
      (A ^ m) y ∈ Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)}) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
        {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
        {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ Py)}) := by
  let S := Submodule.span ℂ
    ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
      {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
      {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ Py)})
  have hSe_le : Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ≤ S :=
    Submodule.span_mono fun _ hv ↦ Or.inl (Or.inl hv)
  apply le_antisymm
  · rw [← hsup, sup_le_iff, sup_le_iff]
    refine ⟨?_, ?_, hZ_sub.trans hSe_le⟩
    · rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A hx_nil, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      by_cases hmP : (m : ℤ) ≤ Px
      · exact Submodule.subset_span (Or.inl (Or.inr ⟨m, hmP, rfl⟩))
      · exact hSe_le (hx_tail m hm hmP)
    · rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A hy_nil, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      by_cases hmP : (m : ℤ) ≤ Py
      · exact Submodule.subset_span (Or.inr ⟨m, hmP, rfl⟩)
      · exact hSe_le (hy_tail m hm hmP)
  · rw [Submodule.span_le]
    rintro _ ((⟨i, hi, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩)
    · exact hB_le i hi
    · exact pow_mem_of_invt hM hxM m
    · exact pow_mem_of_invt hM hyM m

omit [CompleteSpace H] in
theorem initialSubspace_eq_span_int_le (e : HilbertBasis ℕ ℂ H) {B : ℤ} (hB : 0 ≤ B) :
    initialSubspace e B.toNat = Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} := by
  rw [initialSubspace_def]; congr 1; ext v
  exact ⟨fun ⟨i, hi, hiv⟩ ↦ ⟨i, by omega, hiv⟩, fun ⟨i, hi, hiv⟩ ↦ ⟨i, by omega, hiv⟩⟩

theorem map_three_part_span_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {x y : H}
    (hxk : x ∈ initialSubspace e k) (hyk : y ∈ initialSubspace e k) (B Px Py : ℤ) :
    (Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m)
            (weightScalingCLE e w hw k x) | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m)
            (weightScalingCLE e w hw k y) | (m : ℕ) (_ : (m : ℤ) ≤ Py)})).map
        (weightScalingCLE e w hw k).symm.toLinearMap =
    Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ Py)}) := by
  let X := weightScalingCLE e w hw k
  rw [Submodule.span_union, Submodule.span_union, Submodule.map_sup, Submodule.map_sup]
  have h1 : (Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)}).map X.symm.toLinearMap =
      Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} := by
    have hset : {e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} = e '' {i : ℕ | (i : ℤ) ≤ B} := by
      ext v; simp
    rw [hset, map_span_basis_weightScalingCLE_symm]
  have h2 : ∀ z (hz : z ∈ initialSubspace e k) (P : ℤ),
      (Submodule.span ℂ
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) (X z) |
          (m : ℕ) (_ : (m : ℤ) ≤ P)}).map X.symm.toLinearMap =
      Submodule.span ℂ
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) z | (m : ℕ) (_ : (m : ℤ) ≤ P)} := by
    intro z hz P
    rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, ⟨m, hm, hmu⟩, huv⟩ ↦ ⟨m, hm, ?_⟩, fun ⟨m, hm, hmv⟩ ↦ ?_⟩
    · rw [← huv, ← hmu]; dsimp only [X]
      rw [← pow_mul, ← pow_mul]
      exact (weightScalingCLE_conj_adjoint_pow e hw hz (3 * m)).symm
    · refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
      rw [← hmv]; dsimp only [X]
      rw [← pow_mul, ← pow_mul]
      exact weightScalingCLE_conj_adjoint_pow e hw hz (3 * m)
  rw [h1, h2 x hxk Px, h2 y hyk Py, ← Submodule.span_union, ← Submodule.span_union]

end ClassificationComplete

end Papers.arxiv_2205_00252
