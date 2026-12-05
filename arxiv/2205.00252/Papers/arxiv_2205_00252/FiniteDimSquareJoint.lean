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
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Projection

/-!
# Finite-Dimensional $(T^\dagger)^2$- & Joint $(T^\dagger)^2$/$(T^\dagger)^3$-Invariant Subspaces

This module formalizes under standard Lean axioms the complete classification of
finite-dimensional subspaces invariant under $(T^\dagger)^2$ and jointly invariant under
$(T^\dagger)^2$ and $(T^\dagger)^3$ for unicellular forward weighted shifts $T$ on a complex
Hilbert space $H$, together with cyclic examples containing no basis vectors and the two-chain
truncated-orbit linear independence criterion.

## Main declarations

- `Papers.arxiv_2205_00252.existsUnique_min_initialSubspace_of_isUnicellular`,
  `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_sq_iff_min_index`,
  `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_sq_iff_exists_le_initialSubspace`,
  `Papers.arxiv_2205_00252.isCyclicSubspace_adjoint_sq_iff_min_index`,
  `Papers.arxiv_2205_00252.counterexample_unguarded_isCyclicSubspace_adjoint_sq`: minimal $M_k$
  index, $(T^\dagger)^2$ cyclicity bounds, and Donoghue counterexample without minimal $k$.
- `Papers.arxiv_2205_00252.basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq_of_le`,
  `Papers.arxiv_2205_00252.basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq`: every
  finite-dimensional non-cyclic $(T^\dagger)^2$-invariant subspace contains $e_0$ and $e_1$.
- `Papers.arxiv_2205_00252.eq_span_of_not_isCyclicSubspace_adjoint_sq_unitWeight`,
  `Papers.arxiv_2205_00252.eq_span_of_not_isCyclicSubspace_adjoint_sq_of_le`,
  `Papers.arxiv_2205_00252.eq_span_of_not_isCyclicSubspace_adjoint_sq`,
  `Papers.arxiv_2205_00252.nonCyclicAdjointSqSpan_properties`,
  `Papers.arxiv_2205_00252.not_isCyclicSubspace_adjoint_sq_iff_eq_span`: classification of
  $n$-dimensional non-cyclic $(T^\dagger)^2$-invariant subspaces for unit and general weights.
- `Papers.arxiv_2205_00252.cyclic_three_dim_adjoint_sq_no_basis`,
  `Papers.arxiv_2205_00252.cyclic_three_dim_adjoint_cube_no_basis`: 3-dimensional cyclic
  $(T_1^\dagger)^2$- and $(T_1^\dagger)^3$-invariant subspaces containing no basis vector $e_i$.
- `Papers.arxiv_2205_00252.linearIndependent_sumElim_pow_iff`,
  `Papers.arxiv_2205_00252.linearIndependent_sumElim_adjoint_pow_iff`,
  `Papers.arxiv_2205_00252.linearIndependent_union_adjoint_pow_iff`,
  `Papers.arxiv_2205_00252.counterexample_unguarded_two_orbit_donoghue`: two-orbit linear
  independence equivalence and Donoghue counterexample without nilpotency bounds.
- `Papers.arxiv_2205_00252.eq_span_of_joint_invt_adjoint_sq_cube`,
  `Papers.arxiv_2205_00252.joint_invt_adjoint_sq_cube_span_properties`,
  `Papers.arxiv_2205_00252.joint_invt_adjoint_sq_cube_iff_eq_span`,
  `Papers.arxiv_2205_00252.counterexample_joint_invt_adjoint_sq_cube_zero_dim`: classification of
  finite-dimensional subspaces jointly invariant under $(T^\dagger)^2$ and $(T^\dagger)^3$ and
  $n = 0$ boundary counterexample.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 2): $(T^\dagger)^2$ cyclicity bounds
(lines 212–217), Lemma 2.4 (`\label{lem 2.4}`,
lines 219–236), Theorem 2.5 & Remark 2.6 (`\label{thm 2.5}`, lines 239–332),
Unnumbered Remark on cyclic subspaces without basis vectors (lines 609–614), Proposition 2.9
(`\label{pro 2.9}`, lines 620–663), and Theorem 2.10 (`\label{thm 2.10}`, lines 667–680).

## Formalization Notes

In `main.tex` (arXiv:2205.00252v1): (1) the $(T^*)^2$ cyclicity
bound `(ii)` (line 216) requires $k$ to be minimal (`isCyclicSubspace_adjoint_sq_iff_min_index`,
refuted without minimality by `counterexample_unguarded_isCyclicSubspace_adjoint_sq`); (2)
Proposition 2.9 (`\label{pro 2.9}`, lines 620–622) omits the nilpotency hypotheses
$T^{*l(r+1)}x = 0$ and $T^{*l(s+1)}y = 0$ from its proof (line 624) and distinctness for set
unions (`linearIndependent_sumElim_adjoint_pow_iff`, `linearIndependent_union_adjoint_pow_iff`,
`counterexample_unguarded_two_orbit_donoghue`); and (3) Theorem 2.10 (`\label{thm 2.10}`,
lines 667–669) requires $1 \le n$ since at $n = 0$ ($\mathbb{N} = \{0, 1, \dots\}$), $M = \{0\}$
whereas $e_{-1}$ is undefined and any nonzero $(\alpha, \beta)$ (or $\beta e_0$ for $\beta \neq 0$)
spans a nonzero subspace (`counterexample_joint_invt_adjoint_sq_cube_zero_dim`).
-/

public section

open scoped InnerProductSpace InnerProduct BigOperators

namespace Papers.arxiv_2205_00252

/-! ### 1. Minimal $M_k$ Index, $(T^\dagger)^2$ Cyclicity Bounds, and Lemma 2.4 -/

section CyclicityBoundsAndLemma24

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isCyclicSubspace_bot (S : H →L[ℂ] H) : IsCyclicSubspace S ⊥ := by
  rw [isCyclicSubspace_iff]
  refine ⟨0, Submodule.zero_mem ⊥, le_antisymm ?_ bot_le⟩
  rw [cyclicSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; simp

private lemma ne_bot_of_not_isCyclicSubspace {S : H →L[ℂ] H} {M : Submodule ℂ H}
    (hnc : ¬ IsCyclicSubspace S M) : M ≠ ⊥ :=
  fun hbot ↦ hnc (hbot ▸ isCyclicSubspace_bot S)

private lemma sub_sum_range_inner_eq_smul (e : HilbertBasis ℕ ℂ H) {m : ℕ} {z : H}
    (hz : z ∈ initialSubspace e m) :
    z - ∑ r ∈ Finset.range m, ⟪e r, z⟫_ℂ • e r = ⟪e m, z⟫_ℂ • e m := by
  have hexp := (sum_range_inner_eq_of_mem_initialSubspace e hz).symm
  rw [Finset.sum_range_succ] at hexp; nth_rw 1 [hexp]; exact add_sub_cancel_left _ _

private lemma sub_sum_range_inner_eq_add_smul (e : HilbertBasis ℕ ℂ H) {m : ℕ} {z : H}
    (hz : z ∈ initialSubspace e (m + 1)) :
    z - ∑ r ∈ Finset.range m, ⟪e r, z⟫_ℂ • e r =
      ⟪e m, z⟫_ℂ • e m + ⟪e (m + 1), z⟫_ℂ • e (m + 1) := by
  have hexp := (sum_range_inner_eq_of_mem_initialSubspace e hz).symm
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hexp; nth_rw 1 [hexp]; abel_nf

private lemma basis_mem_of_mem_of_lt_mem (e : HilbertBasis ℕ ℂ H) {M : Submodule ℂ H} {m : ℕ}
    {z : H} (hzM : z ∈ M) (hz : z ∈ initialSubspace e m) (hne : ⟪e m, z⟫_ℂ ≠ 0)
    (hlow : ∀ r < m, e r ∈ M) : e m ∈ M := by
  have hlow_M : (∑ r ∈ Finset.range m, ⟪e r, z⟫_ℂ • e r) ∈ M :=
    Submodule.sum_mem M fun r hr ↦ Submodule.smul_mem M _ (hlow r (Finset.mem_range.mp hr))
  have hinv := Submodule.smul_mem M (⟪e m, z⟫_ℂ)⁻¹
    (sub_sum_range_inner_eq_smul e hz ▸ sub_mem hzM hlow_M)
  rwa [inv_smul_smul₀ hne] at hinv

private lemma exists_max_coord_of_ne_zero (e : HilbertBasis ℕ ℂ H) {k₀ : ℕ} {x : H}
    (hx : x ∈ initialSubspace e k₀) (hne : x ≠ 0) :
    ∃ m ≤ k₀, x ∈ initialSubspace e m ∧ ⟪e m, x⟫_ℂ ≠ 0 := by
  classical
  let S : Finset ℕ := (Finset.range (k₀ + 1)).filter fun i ↦ ⟪e i, x⟫_ℂ ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne <| (sum_range_inner_eq_of_mem_initialSubspace e hx).symm.trans
      (Finset.sum_eq_zero fun i hi ↦ by
        by_contra h0; exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr
          ⟨hi, fun hi0 ↦ h0 (by rw [hi0, zero_smul])⟩))
  rcases Finset.mem_filter.mp (S.max'_mem hSne) with ⟨hm_range, hm_ne⟩
  refine ⟨S.max' hSne, Nat.le_of_lt_succ (Finset.mem_range.mp hm_range), ?_, hm_ne⟩
  rw [mem_initialSubspace_iff]; intro n hmn
  by_cases hnk₀ : n ≤ k₀
  · by_contra hne_n; exact Nat.not_le.mpr hmn (S.le_max' n
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnk₀), hne_n⟩))
  · exact (mem_initialSubspace_iff e k₀ x).mp hx n (by omega)

private lemma linearIndependent_of_strictMono_top_coord (e : HilbertBasis ℕ ℂ H) {m : ℕ}
    {v : Fin m → H} {idx : Fin m → ℕ} (hmono : StrictMono idx)
    (hmem : ∀ r, v r ∈ initialSubspace e (idx r)) (hne : ∀ r, ⟪e (idx r), v r⟫_ℂ ≠ 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  suffices ∀ u : ℕ, ∀ r : Fin m, m - 1 - (r : ℕ) = u → c r = 0 from fun r ↦ this _ r rfl
  intro u; induction u using Nat.strong_induction_on with
  | _ u ih =>
    rintro r rfl
    have h0 : ⟪e (idx r), ∑ i : Fin m, c i • v i⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single r] at h0
    · rw [inner_smul_right] at h0; exact (mul_eq_zero.mp h0).resolve_right (hne r)
    · intro i _ hir; rw [inner_smul_right]
      rcases lt_or_gt_of_ne hir with hlt | hgt
      · rw [(mem_initialSubspace_iff e (idx i) (v i)).mp (hmem i) (idx r) (hmono hlt), mul_zero]
      · have : (r : ℕ) < (i : ℕ) := hgt; rw [ih (m - 1 - (i : ℕ)) (by omega) i rfl, zero_mul]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- Every nonzero subspace `M` contained in some `initialSubspace e k₀` admits a unique minimal
index `k : ℕ` characterized by `M ≤ initialSubspace e k` and `∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0`. -/
theorem existsUnique_min_initialSubspace_of_le (e : HilbertBasis ℕ ℂ H) {k₀ : ℕ}
    {M : Submodule ℂ H} (hMk₀ : M ≤ initialSubspace e k₀) (hM_ne : M ≠ ⊥) :
    ∃! k : ℕ, M ≤ initialSubspace e k ∧ ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, M ≤ initialSubspace e k := ⟨k₀, hMk₀⟩
  let k := Nat.find hex; have hk_le : M ≤ initialSubspace e k := Nat.find_spec hex
  have hk_witness : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0 := by
    rcases hk_eq : k with _ | k'
    · obtain ⟨x, hxM, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
      obtain ⟨m, hm0, _, hm_ne⟩ := exists_max_coord_of_ne_zero e ((hk_eq ▸ hk_le) hxM) hx_ne
      exact ⟨x, hxM, (show m = 0 by omega) ▸ hm_ne⟩
    · by_contra hno; push Not at hno
      refine Nat.find_min hex (show k' < k by omega) fun x hxM ↦ ?_
      rw [mem_initialSubspace_iff]; intro n hnk'
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnk') with rfl | hgt
      exacts [hno x hxM, (mem_initialSubspace_iff e (k' + 1) x).mp (hk_eq ▸ hk_le hxM) n hgt]
  refine ⟨k, ⟨hk_le, hk_witness⟩, fun k' ⟨hk'_le, ⟨y, hyM, hy_ne⟩⟩ ↦ ?_⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · obtain ⟨x, hxM, hx_ne⟩ := hk_witness
    exact absurd ((mem_initialSubspace_iff e k' x).mp (hk'_le hxM) k hlt) hx_ne
  · rfl
  · exact absurd ((mem_initialSubspace_iff e k y).mp (hk_le hyM) k' hgt) hy_ne

section Complete

variable [CompleteSpace H]

/-- For a unicellular forward weighted shift `T` and any nonzero finite-dimensional
`((T†) ^ l)`-invariant subspace `M` (`1 ≤ l`), there exists a unique minimal `k : ℕ` with
`M ≤ initialSubspace e k` and `∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0`. -/
theorem existsUnique_min_initialSubspace_of_isUnicellular {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {l : ℕ} (hl : 1 ≤ l)
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] (hM_ne : M ≠ ⊥)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ l) x ∈ M) :
    ∃! k : ℕ, M ≤ initialSubspace e k ∧ ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni hl hM
  exact existsUnique_min_initialSubspace_of_le e hk₀ hM_ne

private lemma finrank_cyclicSpan_adjoint_sq_le_of_le_initialSubspace (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {k : ℕ} {y : H} (hy : y ∈ initialSubspace e k) :
    Module.finrank ℂ (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 2) y) ≤ k / 2 + 1 := by
  by_cases hy0 : y = 0
  · subst hy0
    have hbot : cyclicSpan (((forwardWeightedShift e w hw)†) ^ 2) 0 = ⊥ :=
      le_antisymm (by rw [cyclicSpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; simp) bot_le
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  · obtain ⟨m, hmk, hym, hm_ne⟩ := exists_max_coord_of_ne_zero e hy hy0
    rw [(finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw
      (by decide : 1 ≤ 2) hym hm_ne).2.2.2]; omega

/-- Cyclicity characterization for an `n`-dimensional `((T†) ^ 2)`-invariant subspace `M` in terms
of its minimal `initialSubspace e k` index: `M` is cyclic under `((T†) ^ 2)` if and only if
`2 * n - 2 ≤ k ∧ k ≤ 2 * n - 1`. -/
theorem isCyclicSubspace_adjoint_sq_iff_min_index (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n k : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℂ M = n)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M)
    (hMk : M ≤ initialSubspace e k) (hk_min : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0) :
    IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M ↔
      2 * n - 2 ≤ k ∧ k ≤ 2 * n - 1 := by
  rw [isCyclicSubspace_iff]
  obtain ⟨x₀, hx₀M, hx₀_ne⟩ := hk_min
  have hx₀_dim := (finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw (by decide : 1 ≤ 2)
    (hMk hx₀M) hx₀_ne).2.2.2
  have hx₀_le := cyclicSpan_le_of_mem_of_invt hx₀M hM
  have hk_upper : k ≤ 2 * n - 1 := by
    have hmono := Submodule.finrank_mono hx₀_le; rw [hx₀_dim, hdim] at hmono; omega
  refine ⟨fun ⟨y, hyM, hspan⟩ ↦ ⟨?_, hk_upper⟩, fun ⟨hk_low, _⟩ ↦ ?_⟩
  · have hle := finrank_cyclicSpan_adjoint_sq_le_of_le_initialSubspace e hw (hMk hyM)
    rw [hspan, hdim] at hle; omega
  · exact ⟨x₀, hx₀M, Submodule.eq_of_le_of_finrank_le hx₀_le (by rw [hdim, hx₀_dim]; omega)⟩

/-- Non-cyclicity characterization for an `n`-dimensional `((T†) ^ 2)`-invariant subspace `M` in
terms of its minimal `initialSubspace e k` index: `M` is non-cyclic under `((T†) ^ 2)` if and only
if `(n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 * (n : ℤ) - 3`. -/
theorem not_isCyclicSubspace_adjoint_sq_iff_min_index (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n k : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℂ M = n)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M)
    (hMk : M ≤ initialSubspace e k) (hk_min : ∃ x ∈ M, ⟪e k, x⟫_ℂ ≠ 0) :
    ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M ↔
      (n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 * (n : ℤ) - 3 := by
  rw [isCyclicSubspace_adjoint_sq_iff_min_index e hw hn hdim hM hMk hk_min]
  obtain ⟨x₀, hx₀M, hx₀_ne⟩ := hk_min
  have hk_lower : n ≤ k + 1 := by
    have hmono := Submodule.finrank_mono hMk; rwa [hdim, finrank_initialSubspace e k] at hmono
  have hk_upper : k ≤ 2 * n - 1 := by
    have hmono := Submodule.finrank_mono (cyclicSpan_le_of_mem_of_invt hx₀M hM)
    rw [(finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw (by decide : 1 ≤ 2)
      (hMk hx₀M) hx₀_ne).2.2.2, hdim] at hmono; omega
  omega

/-- For a unicellular forward weighted shift `T`, an `n`-dimensional (`1 ≤ n`)
`((T†) ^ 2)`-invariant subspace `M` is non-cyclic iff `M ≤ initialSubspace e k` for some `k : ℕ`
satisfying `(n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 * (n : ℤ) - 3`. -/
theorem not_isCyclicSubspace_adjoint_sq_iff_exists_le_initialSubspace {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {M : Submodule ℂ H}
    [FiniteDimensional ℂ M] {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℂ M = n)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M) :
    ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M ↔
      ∃ k : ℕ, (n : ℤ) - 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 * (n : ℤ) - 3 ∧
        M ≤ initialSubspace e k := by
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨kmin, ⟨hkmin_le, hkmin_wit⟩, _⟩ :=
    existsUnique_min_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 2) hM_ne hM
  rw [not_isCyclicSubspace_adjoint_sq_iff_min_index e hw hn hdim hM hkmin_le hkmin_wit]
  refine ⟨fun ⟨hlow, hhigh⟩ ↦ ⟨kmin, hlow, hhigh, hkmin_le⟩, fun ⟨k, _, hhigh, hMk⟩ ↦ ?_⟩
  have hk_lower : n ≤ kmin + 1 := by
    have hmono := Submodule.finrank_mono hkmin_le
    rwa [hdim, finrank_initialSubspace e kmin] at hmono
  have hkmin_le_k : kmin ≤ k := by
    by_contra hgt; obtain ⟨x₀, hx₀M, hx₀_ne⟩ := hkmin_wit
    exact hx₀_ne ((mem_initialSubspace_iff e k x₀).mp (hMk hx₀M) kmin (by omega))
  omega

/-- Counterexample on Donoghue's shift (`donoghueWeight`) showing that the unguarded existential
cyclicity bound `∃ k, 2n - 2 ≤ k ≤ 2n - 1 ∧ M ≤ initialSubspace e k` fails without requiring `k`
to be minimal: for `n = 2`, `M = initialSubspace e 1` (`span {e 0, e 1}`) is 2-dimensional,
`((T†) ^ 2)`-invariant, and contained in `initialSubspace e 2` (`2 * 2 - 2 = 2`), yet is non-cyclic
because `(T†) ^ 2` vanishes on `M`. -/
theorem counterexample_unguarded_isCyclicSubspace_adjoint_sq (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    let M : Submodule ℂ H := initialSubspace e 1
    Module.finrank ℂ M = 2 ∧ (∀ v ∈ M, ((T†) ^ 2) v ∈ M) ∧
      (∃ k : ℕ, 2 * 2 - 2 ≤ k ∧ k ≤ 2 * 2 - 1 ∧ M ≤ initialSubspace e k) ∧
      ¬ IsCyclicSubspace ((T†) ^ 2) M := by
  let hw := isPosBoundedWeight_donoghueWeight
  let M : Submodule ℂ H := initialSubspace e 1
  have hdim : Module.finrank ℂ M = 2 := finrank_initialSubspace e 1
  have hM : ∀ v ∈ M, (((forwardWeightedShift e donoghueWeight hw)†) ^ 2) v ∈ M := fun v hv ↦ by
    rw [adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw (by decide : 1 < 2) hv]
    exact M.zero_mem
  have hmin : ∃ x ∈ M, ⟪e 1, x⟫_ℂ ≠ 0 :=
    ⟨e 1, basis_mem_initialSubspace e le_rfl, by rw [orthonormal_iff_ite.mp e.orthonormal]; simp⟩
  exact ⟨hdim, hM, ⟨2, by decide, by decide, initialSubspace_mono e (by decide : 1 ≤ 2)⟩,
    (not_isCyclicSubspace_adjoint_sq_iff_min_index e hw (by decide) hdim hM le_rfl hmin).mpr
      (by decide)⟩

/-- Every non-cyclic `((T†) ^ 2)`-invariant subspace `M` contained in some `initialSubspace e k₀`
contains both `e 0` and `e 1` (valid for any positive bounded weights `w`). -/
theorem basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq_of_le (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {k₀ : ℕ} {M : Submodule ℂ H}
    (hMk₀ : M ≤ initialSubspace e k₀)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M) :
    e 0 ∈ M ∧ e 1 ∈ M := by
  let A : H →L[ℂ] H := ((forwardWeightedShift e w hw)†) ^ 2
  obtain ⟨k, hk1, hk2, x, m, hxM, hindep, hsup, _, hpow, _⟩ :=
    exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace hw (by decide : 1 ≤ 2)
      hMk₀ (ne_bot_of_not_isCyclicSubspace hnc) hM
  have hk_eq : k = 2 := by
    rcases eq_or_lt_of_le hk1 with h1 | hgt
    · exfalso; subst h1; apply hnc; rw [isCyclicSubspace_iff]
      refine ⟨x 0, hxM 0, le_antisymm ?_ ?_⟩
      · rw [← hsup]; exact le_iSup (fun i : Fin 1 ↦ cyclicSpan A (x i)) 0
      · rw [← hsup]; exact iSup_le fun i ↦ by rw [Fin.eq_zero i]
    · omega
  subst hk_eq
  let u : Fin 2 → H := fun i ↦ (A ^ (m i)) (x i)
  have hu_li := hindep.linearIndependent _ (fun i ↦ pow_apply_mem_cyclicSpan A (x i) (m i))
    (fun i ↦ (hpow i).1)
  have hle_M1 : Submodule.span ℂ (Set.range u) ≤ initialSubspace e 1 := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [← ker_adjoint_forwardWeightedShift_pow e hw (by decide : 1 ≤ 2), SetLike.mem_coe,
      LinearMap.mem_ker]
    change A ((A ^ (m i)) (x i)) = 0; rw [← mul_apply_eq_comp, ← pow_succ', (hpow i).2]
  have hle_M : Submodule.span ℂ (Set.range u) ≤ M := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact (cyclicSpan_le_of_mem_of_invt (hxM i) hM) (pow_apply_mem_cyclicSpan A (x i) (m i))
  have hM1_le : initialSubspace e 1 ≤ M := (Submodule.eq_of_le_of_finrank_eq hle_M1
    (by rw [finrank_span_eq_card hu_li, Fintype.card_fin, finrank_initialSubspace])) ▸ hle_M
  exact ⟨hM1_le (basis_mem_initialSubspace e (Nat.zero_le 1)),
    hM1_le (basis_mem_initialSubspace e le_rfl)⟩

/-- If `T = forwardWeightedShift e w hw` is unicellular, then every finite-dimensional non-cyclic
`((T†) ^ 2)`-invariant subspace `M` contains both `e 0` and `e 1`. -/
theorem basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {M : Submodule ℂ H}
    [FiniteDimensional ℂ M]
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M) :
    e 0 ∈ M ∧ e 1 ∈ M := by
  obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 2) hM
  exact basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq_of_le e hw hk₀ hnc hM

end Complete
end CyclicityBoundsAndLemma24

/-! ### 2. Non-Cyclic $(T^\dagger)^2$-Invariant Subspaces (Theorem 2.5 & Remark 2.6) -/

section NonCyclicAdjointSq

private lemma exists_invt_compl_cyclicSubmodule_of_pow_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {S : Module.End K V} {j : ℕ} (hS0 : S ^ (j + 1) = 0)
    {x : V} (hx_ne : (S ^ j) x ≠ 0) :
    ∃ W : Submodule K V, (∀ w ∈ W, S w ∈ W) ∧ IsCompl (cyclicSubmodule S x) W := by
  let b : Fin (j + 1) → V := fun m ↦ (S ^ (m : ℕ)) x
  have hxj0 : (S ^ (j + 1)) x = 0 := by rw [hS0]; rfl
  have hb_li : LinearIndependent K b :=
    linearIndependent_pow_of_pow_pred_ne_zero S (Nat.le_add_left 1 j) (by simpa using hx_ne) hxj0
  let U : Submodule K V := Submodule.span K (Set.range b)
  have hU_eq : cyclicSubmodule S x = U := by
    rw [cyclicSubmodule_eq_span_le_of_pow_succ_eq_zero S hxj0]; congr 1; ext v
    exact ⟨fun ⟨m, hm, hmv⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, hmv⟩,
      fun ⟨m, hmv⟩ ↦ ⟨m, Nat.le_of_lt_succ m.2, hmv⟩⟩
  obtain ⟨C, hUC⟩ := U.exists_isCompl
  let j_fin : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
  let ψ : V →ₗ[K] K := LinearMap.ofIsCompl hUC ((Module.Basis.span hb_li).coord j_fin) 0
  have hψ_b : ∀ m : Fin (j + 1), ψ (b m) = if (m : ℕ) = j then 1 else 0 := fun m ↦ by
    have hmU : b m ∈ U := Submodule.subset_span ⟨m, rfl⟩
    change LinearMap.ofIsCompl hUC _ 0 (⟨b m, hmU⟩ : U) = _
    rw [LinearMap.ofIsCompl_apply_left]
    change (Module.Basis.span hb_li).repr ⟨b m, hmU⟩ j_fin = _
    rw [Module.Basis.span_repr_eq_single, Finsupp.single_apply]
    by_cases hmj : m = j_fin
    · subst hmj; simp [j_fin]
    · simp [hmj, show (m : ℕ) ≠ j from fun hval ↦ hmj (Fin.ext hval)]
  let P : V →ₗ[K] V := ∑ m : Fin (j + 1), LinearMap.smulRight (ψ.comp (S ^ (j - (m : ℕ)))) (b m)
  have hP_apply : ∀ v : V, P v = ∑ m : Fin (j + 1), ψ ((S ^ (j - (m : ℕ))) v) • b m :=
    fun v ↦ by simp [P]
  have hP_x : P x = x := by
    rw [hP_apply, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ j⟩]
    · simp only [Nat.sub_zero]; change ψ (b j_fin) • b ⟨0, Nat.zero_lt_succ j⟩ = x
      rw [hψ_b j_fin]; simp [b, j_fin]
    · intro m _ hm0
      have hm_pos : 0 < (m : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
      have hm_lt : (m : ℕ) < j + 1 := m.2
      change ψ (b ⟨j - (m : ℕ), by omega⟩) • b m = 0
      rw [hψ_b ⟨j - (m : ℕ), by omega⟩]; dsimp only
      split_ifs with hlt <;> [omega; exact zero_smul K _]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hPS_comm : ∀ v : V, P (S v) = S (P v) := fun v ↦ by
    rw [hP_apply, hP_apply, map_sum]
    rcases j with _ | j'
    · rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hSv : S v = 0 := by simpa using LinearMap.congr_fun hS0 v
      have hSx : S x = 0 := by simpa using hxj0
      simp [b, hSv, hSx]
    · conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_zero]
      have hhead : ψ ((S ^ (j' + 1 - 0)) (S v)) • b 0 = 0 := by
        have hpow : (S ^ (j' + 1 - 0)) (S v) = 0 := by
          rw [Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ, hS0]; rfl
        rw [hpow, map_zero, zero_smul]
      have hlast : S (ψ ((S ^ (j' + 1 - (Fin.last (j' + 1) : ℕ))) v) •
          b (Fin.last (j' + 1))) = 0 := by
        rw [map_smul]; have hbx : S (b (Fin.last (j' + 1))) = 0 := by
          change S ((S ^ (j' + 1)) x) = 0; rw [← mul_apply_eq_comp, ← pow_succ', hxj0]
        rw [hbx, smul_zero]
      rw [hhead, zero_add, hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show (S ^ (j' + 1 - (i.succ : ℕ))) (S v) =
          (S ^ (j' + 1 - (i.castSucc : ℕ))) v by
        rw [Fin.val_succ, Fin.val_castSucc, ← mul_apply_eq_comp, ← pow_succ,
          show j' + 1 - (i + 1) + 1 = j' + 1 - i by omega],
        show S (b i.castSucc) = b i.succ by
          change S ((S ^ (i : ℕ)) x) = (S ^ ((i : ℕ) + 1)) x
          rw [← mul_apply_eq_comp, ← pow_succ']]
  have hP_pow_x : ∀ r : ℕ, P ((S ^ r) x) = (S ^ r) x := fun r ↦ by
    induction r with
    | zero => simpa using hP_x
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, hPS_comm, ih]
  have hP_range_le : LinearMap.range P ≤ cyclicSubmodule S x := by
    rintro _ ⟨v, rfl⟩; rw [hU_eq, hP_apply]
    exact Submodule.sum_mem U fun m _ ↦ Submodule.smul_mem U _ (Submodule.subset_span ⟨m, rfl⟩)
  have hP_id_on_cyc : ∀ u ∈ cyclicSubmodule S x, P u = u := fun u hu ↦ by
    rw [cyclicSubmodule_def] at hu
    induction hu using Submodule.span_induction with
    | mem z hz => obtain ⟨r, rfl⟩ := hz; exact hP_pow_x r
    | zero => exact map_zero P
    | add y z _ _ ihy ihz => rw [map_add, ihy, ihz]
    | smul c y _ ihy => rw [map_smul, ihy]
  refine ⟨LinearMap.ker P, fun w hw ↦ ?_, IsCompl.of_eq ?_ ?_⟩
  · rw [LinearMap.mem_ker] at hw ⊢; rw [hPS_comm, hw, map_zero]
  · rw [eq_bot_iff]; intro v ⟨hv_cyc, hv_ker⟩
    change P v = 0 at hv_ker; rw [← hP_id_on_cyc v hv_cyc, hv_ker]; exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]; intro v _; rw [(add_sub_cancel (P v) v).symm]
    exact Submodule.add_mem_sup (hP_range_le ⟨v, rfl⟩)
      (by rw [LinearMap.mem_ker, map_sub, hP_id_on_cyc (P v) (hP_range_le ⟨v, rfl⟩), sub_self])

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma restrict_pow_coe_local {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, A x ∈ M) (k : ℕ) (v : M) :
    (((A.toLinearMap.restrict hM) ^ k) v : H) = (A ^ k) (v : H) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

/-- Properties of the canonical span
`span ({e i | (i : ℤ) ≤ n - p - 2} ∪ {(((T†) ^ 2) ^ m) x | (m : ℤ) ≤ p})`
for any `2 ≤ n`, `-1 ≤ p ≤ n - 3`, and `x ∈ initialSubspace e (n + p).toNat` with
`⟪e (n + p).toNat, x⟫_ℂ ≠ 0`: it is `((T†) ^ 2)`-invariant, contained in
`initialSubspace e (n + p).toNat`, has `finrank = n`, and is non-cyclic under `((T†) ^ 2)`. -/
theorem nonCyclicAdjointSqSpan_properties (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {n : ℕ} (hn : 2 ≤ n) {p : ℤ}
    (hp_low : -1 ≤ p) (hp_high : p ≤ (n : ℤ) - 3) {x : H}
    (hx_mem : x ∈ initialSubspace e (n + p).toNat)
    (hx_ne : ⟪e (n + p).toNat, x⟫_ℂ ≠ 0) :
    let N := Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
      {((((forwardWeightedShift e w hw)†) ^ 2) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)})
    (∀ v ∈ N, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ N) ∧
      N ≤ initialSubspace e (n + p).toNat ∧
      Module.finrank ℂ N = n ∧
      ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) N := by
  let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
  let A : H →L[ℂ] H := B ^ 2
  let Se : Set H := {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)}
  let Sx : Set H := {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)}
  let N : Submodule ℂ H := Submodule.span ℂ (Se ∪ Sx)
  let d : ℕ := ((n : ℤ) - p - 2).toNat; let k : ℕ := ((n : ℤ) + p).toNat
  have hd_eq : (d : ℤ) = (n : ℤ) - p - 2 := Int.toNat_of_nonneg (by omega)
  have hk_eq : (k : ℤ) = (n : ℤ) + p := Int.toNat_of_nonneg (by omega)
  have hSe_eq : Se = {e i | (i : ℕ) (_ : i ≤ d)} := by
    ext v; simp only [Se, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, hiv⟩ ↦ ⟨i, by omega, hiv⟩, fun ⟨i, hi, hiv⟩ ↦ ⟨i, by omega, hiv⟩⟩
  have hSe_le_N : initialSubspace e d ≤ N := by
    rw [initialSubspace_def, ← hSe_eq]; exact Submodule.span_mono Set.subset_union_left
  have hN_inv : ∀ v ∈ N, A v ∈ N := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, hi, rfl⟩ | ⟨m, hm, rfl⟩
      · by_cases hi2 : 2 ≤ i
        · change (B ^ 2) (e i) ∈ N; rw [adjoint_forwardWeightedShift_pow_basis_of_le e hw hi2]
          exact Submodule.smul_mem N _ (Submodule.subset_span (Or.inl ⟨i - 2, by omega, rfl⟩))
        · change (B ^ 2) (e i) ∈ N
          rw [adjoint_forwardWeightedShift_pow_basis_of_lt e hw (by omega)]
          exact Submodule.zero_mem N
      · by_cases hmp : (m : ℤ) + 1 ≤ p
        · rw [← mul_apply_eq_comp, ← pow_succ']
          exact Submodule.subset_span (Or.inr ⟨m + 1, by omega, rfl⟩)
        · change (B ^ 2) (((B ^ 2) ^ m) x) ∈ N; rw [← pow_mul, ← mul_apply_eq_comp, ← pow_add]
          apply hSe_le_N; rw [← show k - (2 + 2 * m) = d by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw (by omega) hx_mem
    | zero => rw [map_zero]; exact Submodule.zero_mem N
    | add y z _ _ ihy ihz => rw [map_add]; exact add_mem ihy ihz
    | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem N c ihy
  have hN_le_Mk : N ≤ initialSubspace e k := by
    rw [Submodule.span_le]; rintro z (⟨i, hi, rfl⟩ | ⟨m, _, rfl⟩)
    · exact basis_mem_initialSubspace e (by omega)
    · change ((B ^ 2) ^ m) x ∈ initialSubspace e k; rw [← pow_mul]
      exact adjoint_forwardWeightedShift_pow_mem_initialSubspace e hw (2 * m) hx_mem
  have hN_fd : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hN_le_Mk
  have hN_dim_and_min : Module.finrank ℂ N = n ∧ (∃ z ∈ N, ⟪e k, z⟫_ℂ ≠ 0) := by
    by_cases hp0 : p = -1
    · have hSx_emp : Sx = ∅ := by
        ext z; simp only [Sx, hp0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm, _⟩; omega
      have hN_eq : N = initialSubspace e d := by
        change Submodule.span ℂ (Se ∪ Sx) = _
        rw [hSx_emp, Set.union_empty, hSe_eq, ← initialSubspace_def]
      refine ⟨by rw [hN_eq, finrank_initialSubspace, show d + 1 = n by omega], e k, ?_, ?_⟩
      · rw [hN_eq, show d = k by omega]; exact basis_mem_initialSubspace e le_rfl
      · rw [orthonormal_iff_ite.mp e.orthonormal k k]; simp
    · have hp_nonneg : 0 ≤ p := by omega
      let v : Fin n → H := fun r ↦ if (r : ℕ) ≤ d then e (r : ℕ) else (A ^ (n - 1 - (r : ℕ))) x
      let idx : Fin n → ℕ := fun r ↦
        if (r : ℕ) ≤ d then (r : ℕ) else k - 2 * (n - 1 - (r : ℕ))
      have hmono : StrictMono idx := fun r₁ r₂ hr ↦ by
        have hr' : (r₁ : ℕ) < (r₂ : ℕ) := hr; dsimp only [idx]; split_ifs <;> omega
      have hv_mem_idx : ∀ r, v r ∈ initialSubspace e (idx r) := fun r ↦ by
        dsimp only [v, idx]; split_ifs with hrd
        · exact basis_mem_initialSubspace e le_rfl
        · change ((B ^ 2) ^ (n - 1 - (r : ℕ))) x ∈ _; rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw (by omega) hx_mem
      have hv_ne_idx : ∀ r, ⟪e (idx r), v r⟫_ℂ ≠ 0 := fun r ↦ by
        dsimp only [v, idx]; split_ifs with hrd
        · rw [orthonormal_iff_ite.mp e.orthonormal (r : ℕ) (r : ℕ)]; simp
        · change ⟪e (k - 2 * (n - 1 - (r : ℕ))), ((B ^ 2) ^ (n - 1 - (r : ℕ))) x⟫_ℂ ≠ 0
          rw [← pow_mul, inner_basis_adjoint_forwardWeightedShift_pow,
            show k - 2 * (n - 1 - (r : ℕ)) + 2 * (n - 1 - (r : ℕ)) = k by omega]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos _ k)) hx_ne
      have hv_li := linearIndependent_of_strictMono_top_coord e hmono hv_mem_idx hv_ne_idx
      have hrange_eq : Set.range v = Se ∪ Sx := by
        ext z; simp only [Set.mem_range, Set.mem_union, Se, Sx, Set.mem_ofPred_eq]
        refine ⟨fun ⟨r, hrz⟩ ↦ ?_, ?_⟩
        · dsimp only [v] at hrz; split_ifs at hrz with hrd
          exacts [Or.inl ⟨r, by omega, hrz⟩, Or.inr ⟨n - 1 - (r : ℕ), by omega, hrz⟩]
        · rintro (⟨i, hi, rfl⟩ | ⟨m, hm, rfl⟩)
          · exact ⟨⟨i, by omega⟩, by
              dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h⟩
          · exact ⟨⟨n - 1 - m, by omega⟩, by
              dsimp only [v]
              rw [ite_eq_right_iff.mpr fun h ↦ by omega, show n - 1 - (n - 1 - m) = m by omega]⟩
      have hN_span : N = Submodule.span ℂ (Set.range v) := by
        change Submodule.span ℂ (Se ∪ Sx) = _; rw [hrange_eq]
      refine ⟨by rw [hN_span, finrank_span_eq_card hv_li, Fintype.card_fin],
        x, Submodule.subset_span (Or.inr ⟨0, hp_nonneg, by simp⟩), hx_ne⟩
  refine ⟨hN_inv, hN_le_Mk, hN_dim_and_min.1, ?_⟩
  rw [not_isCyclicSubspace_adjoint_sq_iff_min_index e hw (by omega) hN_dim_and_min.1
    hN_inv hN_le_Mk hN_dim_and_min.2]
  omega

/-- Transport identity under `(weightScalingCLE e w hw k₀).symm` for the canonical non-cyclic
`((T†) ^ 2)`-invariant span when `x ∈ initialSubspace e k₀`. -/
theorem map_nonCyclicAdjointSqSpan_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k₀ n : ℕ} {p : ℤ} {x : H} (hx : x ∈ initialSubspace e k₀) :
    (Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
      {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2) ^ m) x |
        (m : ℕ) (_ : (m : ℤ) ≤ p)})).map (weightScalingCLE e w hw k₀).symm.toLinearMap =
      Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 2) ^ m) ((weightScalingCLE e w hw k₀).symm x) |
          (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  let s : Set ℕ := {i : ℕ | (i : ℤ) ≤ (n : ℤ) - p - 2}
  have hSe : {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} = e '' s := by ext v; simp [s]
  have hpow : ∀ m : ℕ,
      ((((forwardWeightedShift e w hw)†) ^ 2) ^ m) ((weightScalingCLE e w hw k₀).symm x) =
        (weightScalingCLE e w hw k₀).symm
          (((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2) ^ m) x) :=
    fun m ↦ by rw [← pow_mul, ← pow_mul]; exact adjoint_pow_weightScalingCLE_symm e hw hx (2 * m)
  rw [hSe, Submodule.span_union, Submodule.span_union, Submodule.map_sup,
    map_span_basis_weightScalingCLE_symm e hw k₀ s, Submodule.map_span]
  congr 2; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, ⟨m, hm, hmu⟩, huv⟩ ↦ ⟨m, hm, huv ▸ hmu ▸ hpow m⟩,
    fun ⟨m, hm, hmv⟩ ↦ ⟨_, ⟨m, hm, rfl⟩, hmv ▸ (hpow m).symm⟩⟩

/-- Classification of `n`-dimensional non-cyclic `((T_1†) ^ 2)`-invariant subspaces contained in
some `initialSubspace e k₀` for the constant unit weight sequence `unitWeight`. -/
theorem eq_span_of_not_isCyclicSubspace_adjoint_sq_unitWeight (e : HilbertBasis ℕ ℂ H) {k₀ n : ℕ}
    {M : Submodule ℂ H} (hMk₀ : M ≤ initialSubspace e k₀) (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2) M)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2) v ∈ M) :
    ∃ (p : ℤ) (x : H), x ∈ M ∧ -1 ≤ p ∧ p ≤ (n : ℤ) - 3 ∧
      M ≤ initialSubspace e (n + p).toNat ∧ ⟪e (n + p).toNat, x⟫_ℂ ≠ 0 ∧
      M = Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2) ^ m) x |
          (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  let B : H →L[ℂ] H := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 2
  have hM_fd : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk₀
  have he01 := basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq_of_le e
    isPosBoundedWeight_unitWeight hMk₀ hnc hM
  have hM1_le : initialSubspace e 1 ≤ M := by
    rw [initialSubspace_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl; exacts [he01.1, he01.2]
  have hn2 : 2 ≤ n := by
    have hmono := Submodule.finrank_mono hM1_le; rwa [finrank_initialSubspace, hdim] at hmono
  obtain ⟨k, ⟨hMk, ⟨x, hxM, hx_ne⟩⟩, _⟩ :=
    existsUnique_min_initialSubspace_of_le e hMk₀ (ne_bot_of_not_isCyclicSubspace hnc)
  have hk_bounds := (not_isCyclicSubspace_adjoint_sq_iff_min_index e isPosBoundedWeight_unitWeight
    (by omega) hdim hM hMk ⟨x, hxM, hx_ne⟩).mp hnc
  let p : ℤ := (k : ℤ) - (n : ℤ)
  have hp_low : -1 ≤ p := by omega
  have hp_high : p ≤ (n : ℤ) - 3 := by omega
  have hnp_toNat : ((n : ℤ) + p).toNat = k := by
    rw [show (n : ℤ) + p = (k : ℤ) by omega, Int.toNat_natCast]
  let j : ℕ := k / 2; let t : ℕ := k % 2
  have hx_props := finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e
    isPosBoundedWeight_unitWeight (by decide : 1 ≤ 2) (hMk hxM) hx_ne
  have hAj_x_ne : (A ^ j) x ≠ 0 := hx_props.1
  let S : Module.End ℂ M := A.toLinearMap.restrict hM
  have hS_pow_zero : S ^ (j + 1) = 0 := by
    ext ⟨v, hvM⟩; change (((A.toLinearMap.restrict hM) ^ (j + 1)) ⟨v, hvM⟩ : H) = 0
    rw [restrict_pow_coe_local hM (j + 1) ⟨v, hvM⟩]; change ((B ^ 2) ^ (j + 1)) v = 0
    rw [← pow_mul]; exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
      isPosBoundedWeight_unitWeight (by omega) (hMk hvM)
  have hSj_x_ne : (S ^ j) ⟨x, hxM⟩ ≠ 0 := fun h0 ↦ hAj_x_ne <| by
    have hval := restrict_pow_coe_local hM j ⟨x, hxM⟩
    rw [h0, ZeroMemClass.coe_zero] at hval; exact hval.symm
  obtain ⟨W₀, hW₀_inv, hW₀_compl⟩ :=
    exists_invt_compl_cyclicSubmodule_of_pow_eq_zero hS_pow_zero hSj_x_ne
  let W : Submodule ℂ H := W₀.map M.subtype
  have hW_le_M : W ≤ M := Submodule.map_subtype_le M W₀
  have hcyc_map : (cyclicSubmodule S ⟨x, hxM⟩).map M.subtype = cyclicSpan A x := by
    rw [cyclicSubmodule_def, cyclicSpan_def, Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype]
    simp_rw [show ∀ a, ((S ^ a) ⟨x, hxM⟩ : H) = (A ^ a) x from
      fun a ↦ restrict_pow_coe_local hM a ⟨x, hxM⟩]
  have hdisj_xW : Disjoint (cyclicSpan A x) W := by
    rw [← hcyc_map, disjoint_iff, ← Submodule.map_inf M.subtype M.injective_subtype,
      hW₀_compl.inf_eq_bot, Submodule.map_bot]
  have hsup_xW : cyclicSpan A x ⊔ W = M := by
    rw [← hcyc_map, ← Submodule.map_sup, hW₀_compl.sup_eq_top, Submodule.map_subtype_top]
  have hW_inv : ∀ v ∈ W, A v ∈ W := by rintro _ ⟨w, hw, rfl⟩; exact ⟨S w, hW₀_inv w hw, rfl⟩
  have : FiniteDimensional ℂ (cyclicSpan A x) :=
    Submodule.finiteDimensional_of_le ((cyclicSpan_le_of_mem_of_invt hxM hM).trans hMk₀)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hW_le_M.trans hMk₀)
  have hW_dim : Module.finrank ℂ W = n - j - 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (cyclicSpan A x) W
    rw [hsup_xW, hdisj_xW.eq_bot, finrank_bot, add_zero, hdim, hx_props.2.2.2] at hadd; omega
  have hW_cyc : IsCyclicSubspace A W := by
    by_contra hW_nc
    have he01_W := basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq_of_le e
      isPosBoundedWeight_unitWeight (hW_le_M.trans hMk) hW_nc hW_inv
    have hM1_le_W : initialSubspace e 1 ≤ W := by
      rw [initialSubspace_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl; exacts [he01_W.1, he01_W.2]
    have hAj_mem_M1 : (A ^ j) x ∈ initialSubspace e 1 := by
      change ((B ^ 2) ^ j) x ∈ initialSubspace e 1; rw [← pow_mul]
      exact initialSubspace_mono e (by omega)
        (adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) (hMk hxM))
    exact hAj_x_ne <| (Submodule.mem_bot ℂ).mp <|
      hdisj_xW.eq_bot ▸ ⟨pow_apply_mem_cyclicSpan A x j, hM1_le_W hAj_mem_M1⟩
  obtain ⟨y, hyW, hy_span⟩ := (isCyclicSubspace_iff A W).mp hW_cyc
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    subst hy0; have hbot : cyclicSpan A 0 = ⊥ :=
      le_antisymm (by rw [cyclicSpan_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩; simp) bot_le
    rw [← hy_span, hbot, finrank_bot] at hW_dim; omega
  obtain ⟨my, _, hy_mem_my, hy_my_ne⟩ := exists_max_coord_of_ne_zero e (hMk (hW_le_M hyW)) hy_ne
  have hy_props := finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e
    isPosBoundedWeight_unitWeight (by decide : 1 ≤ 2) hy_mem_my hy_my_ne
  have hmy_div : my / 2 = n - j - 2 := by
    have h1 := hy_props.2.2.2; rw [hy_span, hW_dim] at h1; omega
  have hy_mem_bound : y ∈ initialSubspace e (2 * n - 2 * j - 3) :=
    initialSubspace_mono e (by omega) hy_mem_my
  have hAy_ne : (A ^ (n - j - 2)) y ≠ 0 := hmy_div ▸ hy_props.1
  have hli_end : LinearIndependent ℂ ![(A ^ j) x, (A ^ (n - j - 2)) y] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    have hmem_inf : c 0 • (A ^ j) x ∈ cyclicSpan A x ⊓ W :=
      ⟨Submodule.smul_mem _ _ (pow_apply_mem_cyclicSpan A x j), by
        rw [eq_neg_of_add_eq_zero_left hc, ← hy_span]
        exact neg_mem (Submodule.smul_mem _ _ (pow_apply_mem_cyclicSpan A y (n - j - 2)))⟩
    rw [hdisj_xW.eq_bot, Submodule.mem_bot] at hmem_inf
    have hc0 := (smul_eq_zero.mp hmem_inf).resolve_right hAj_x_ne
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc; exact hc.resolve_right hAy_ne
    intro i; fin_cases i <;> assumption
  have hind_basis : ∀ m ≤ n - j - 2, initialSubspace e (2 * m + 1) ≤ M := by
    intro m hm; induction m with
    | zero => exact hM1_le
    | succ l ih =>
      have ih_l : initialSubspace e (2 * l + 1) ≤ M := ih (by omega)
      let u : H := (A ^ (j - l - 1)) x; let v : H := (A ^ (n - j - l - 3)) y
      have hu_mem : u ∈ initialSubspace e ((2 * l + 2) + 1) := by
        change ((B ^ 2) ^ (j - l - 1)) x ∈ _; rw [← pow_mul]
        exact initialSubspace_mono e (by omega)
          (adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) (hMk hxM))
      have hv_mem : v ∈ initialSubspace e ((2 * l + 2) + 1) := by
        change ((B ^ 2) ^ (n - j - l - 3)) y ∈ _; rw [← pow_mul]
        exact initialSubspace_mono e (by omega)
          (adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hy_mem_bound)
      let E₂ : Submodule ℂ H := Submodule.span ℂ (Set.range ![e (2 * l + 2), e (2 * l + 3)])
      have : FiniteDimensional ℂ E₂ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      have hlow_mem : ∀ z : H, (∑ i ∈ Finset.range (2 * l + 2), ⟪e i, z⟫_ℂ • e i) ∈
          initialSubspace e (2 * l + 1) := fun z ↦ Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (basis_mem_initialSubspace e
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      have hE₂_mem : ∀ z ∈ initialSubspace e ((2 * l + 2) + 1),
          z - ∑ i ∈ Finset.range (2 * l + 2), ⟪e i, z⟫_ℂ • e i ∈ E₂ := fun z hz ↦ by
        rw [sub_sum_range_inner_eq_add_smul e hz]
        exact add_mem (Submodule.smul_mem E₂ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem E₂ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hkill : ∀ w ∈ initialSubspace e (2 * l + 1), (A ^ (l + 1)) w = 0 := fun w hw ↦ by
        change ((B ^ 2) ^ (l + 1)) w = 0; rw [← pow_mul]
        exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
          isPosBoundedWeight_unitWeight (by omega) hw
      let p₁ : H := u - ∑ i ∈ Finset.range (2 * l + 2), ⟪e i, u⟫_ℂ • e i
      let q₁ : H := v - ∑ i ∈ Finset.range (2 * l + 2), ⟪e i, v⟫_ℂ • e i
      have hp₁_M : p₁ ∈ M := sub_mem
        ((cyclicSpan_le_of_mem_of_invt hxM hM) (pow_apply_mem_cyclicSpan A x _))
        (ih_l (hlow_mem u))
      have hq₁_M : q₁ ∈ M := sub_mem
        (hW_le_M (hy_span ▸ pow_apply_mem_cyclicSpan A y _)) (ih_l (hlow_mem v))
      have hAp₁ : (A ^ (l + 1)) p₁ = (A ^ j) x := by
        dsimp only [p₁]
        rw [map_sub, hkill _ (hlow_mem u), sub_zero, ← mul_apply_eq_comp, ← pow_add,
          show l + 1 + (j - l - 1) = j by omega]
      have hAq₁ : (A ^ (l + 1)) q₁ = (A ^ (n - j - 2)) y := by
        dsimp only [q₁]
        rw [map_sub, hkill _ (hlow_mem v), sub_zero, ← mul_apply_eq_comp, ← pow_add,
          show l + 1 + (n - j - l - 3) = n - j - 2 by omega]
      have hpq_li : LinearIndependent ℂ ![p₁, q₁] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hc
        have happly := congrArg (A ^ (l + 1) : H →L[ℂ] H) hc
        rw [map_add, map_smul, map_smul, map_zero, hAp₁, hAq₁] at happly
        exact fun i ↦ Fintype.linearIndependent_iff.mp hli_end c
          (by simpa [Fin.sum_univ_two] using happly) i
      have hE₂_dim : Module.finrank ℂ E₂ = 2 := by
        have he_li : LinearIndependent ℂ ![e (2 * l + 2), e (2 * l + 3)] :=
          (by ext i; fin_cases i <;> rfl :
            e ∘ ![2 * l + 2, 2 * l + 3] = ![e (2 * l + 2), e (2 * l + 3)]) ▸
            e.orthonormal.linearIndependent.comp ![2 * l + 2, 2 * l + 3]
              fun i₁ i₂ heq ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp at heq ⊢
        rw [finrank_span_eq_card he_li, Fintype.card_fin]
      have hE₂_le_M : E₂ ≤ M := by
        have hpq_eq_E₂ : Submodule.span ℂ (Set.range ![p₁, q₁]) = E₂ := by
          refine Submodule.eq_of_le_of_finrank_eq (by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            fin_cases i <;> [exact hE₂_mem u hu_mem; exact hE₂_mem v hv_mem]) ?_
          rw [finrank_span_eq_card hpq_li, Fintype.card_fin, hE₂_dim]
        rw [← hpq_eq_E₂, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i <;> [exact hp₁_M; exact hq₁_M]
      rw [initialSubspace_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      by_cases hi_low : i ≤ 2 * l + 1
      · exact ih_l (basis_mem_initialSubspace e hi_low)
      · rcases show i = 2 * l + 2 ∨ i = 2 * l + 3 by omega with rfl | rfl
        exacts [hE₂_le_M (Submodule.subset_span ⟨0, rfl⟩),
          hE₂_le_M (Submodule.subset_span ⟨1, rfl⟩)]
  have hbase_all : initialSubspace e (2 * n - 2 * j - 3) ≤ M := by
    have h := hind_basis (n - j - 2) le_rfl
    rwa [show 2 * (n - j - 2) + 1 = 2 * n - 2 * j - 3 by omega] at h
  have hSe_sub_M : ∀ i : ℕ, (i : ℤ) ≤ (n : ℤ) - p - 2 → e i ∈ M := by
    intro i hi; rcases show t = 0 ∨ t = 1 by omega with ht0 | ht1
    · by_cases hi_lt : i ≤ 2 * n - 2 * j - 3
      · exact hbase_all (basis_mem_initialSubspace e hi_lt)
      · have hi_eq : i = 2 * n - 2 * j - 2 := by omega
        subst hi_eq; let m₀ : ℕ := 2 * j + 1 - n
        refine basis_mem_of_mem_of_lt_mem e
          ((cyclicSpan_le_of_mem_of_invt hxM hM) (pow_apply_mem_cyclicSpan A x m₀)) ?_ ?_
          (fun r hr ↦ hbase_all (basis_mem_initialSubspace e (by omega)))
        · change ((B ^ 2) ^ m₀) x ∈ _
          rw [← pow_mul, ← show k - 2 * m₀ = 2 * n - 2 * j - 2 by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) (hMk hxM)
        · change ⟪e (2 * n - 2 * j - 2), ((B ^ 2) ^ m₀) x⟫_ℂ ≠ 0
          rw [← pow_mul, inner_basis_adjoint_forwardWeightedShift_pow,
            show 2 * n - 2 * j - 2 + 2 * m₀ = k by omega]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
            (weightProd_ne_zero isPosBoundedWeight_unitWeight.pos _ k)) hx_ne
    · exact hbase_all (basis_mem_initialSubspace e (by omega))
  let N : Submodule ℂ H := Submodule.span ℂ
    ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪ {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)})
  have hN_le_M : N ≤ M := by
    rw [Submodule.span_le]; rintro _ (⟨i, hi, rfl⟩ | ⟨m, _, rfl⟩)
    · exact hSe_sub_M i hi
    · exact (cyclicSpan_le_of_mem_of_invt hxM hM) (pow_apply_mem_cyclicSpan A x m)
  have hN_dim := (nonCyclicAdjointSqSpan_properties e isPosBoundedWeight_unitWeight hn2
    hp_low hp_high (by simpa [hnp_toNat] using hMk hxM) (by simpa [hnp_toNat] using hx_ne)).2.2.1
  exact ⟨p, x, hxM, hp_low, hp_high, by simpa [hnp_toNat] using hMk,
    by simpa [hnp_toNat] using hx_ne,
    (Submodule.eq_of_le_of_finrank_eq hN_le_M (hN_dim.trans hdim.symm)).symm⟩

/-- Classification of `n`-dimensional non-cyclic `((T†) ^ 2)`-invariant subspaces contained in
some `initialSubspace e k₀` for arbitrary positive bounded weights `w`, deduced from the
`unitWeight` classification via `weightScalingCLE`. -/
theorem eq_span_of_not_isCyclicSubspace_adjoint_sq_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k₀ n : ℕ} {M : Submodule ℂ H}
    (hMk₀ : M ≤ initialSubspace e k₀) (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ M) :
    ∃ (p : ℤ) (x : H), x ∈ M ∧ -1 ≤ p ∧ p ≤ (n : ℤ) - 3 ∧
      M ≤ initialSubspace e (n + p).toNat ∧ ⟪e (n + p).toNat, x⟫_ℂ ≠ 0 ∧
      M = Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 2) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  let X := weightScalingCLE e w hw k₀
  let M' : Submodule ℂ H := M.map X.toLinearMap
  have hM'_le : M' ≤ initialSubspace e k₀ := by
    rw [← map_initialSubspace_weightScalingCLE e hw k₀ k₀]; exact Submodule.map_mono hMk₀
  obtain ⟨p, x', hx'M', hp_low, hp_high, hM'_np, hx'_ne, hM'_eq⟩ :=
    eq_span_of_not_isCyclicSubspace_adjoint_sq_unitWeight e hM'_le
      ((LinearEquiv.finrank_map_eq X.toLinearEquiv M).trans hdim)
      (mt (isCyclicSubspace_iff_map_weightScalingCLE e hw hMk₀ 2).mpr hnc)
      ((invt_adjoint_pow_iff_map_weightScalingCLE e hw hMk₀ 2).mp hM)
  rcases Submodule.mem_map.mp hx'M' with ⟨x, hxM, rfl⟩
  have hmap := congrArg (Submodule.map X.symm.toLinearMap) hM'_eq
  rw [map_nonCyclicAdjointSqSpan_weightScalingCLE_symm e hw (hM'_le hx'M'), ← Submodule.map_comp,
    show X.symm.toLinearMap.comp X.toLinearMap = LinearMap.id by ext z; simp, Submodule.map_id,
    show (weightScalingCLE e w hw k₀).symm (X.toLinearMap x) = x
      from X.symm_apply_apply x] at hmap
  exact ⟨p, x, hxM, hp_low, hp_high, fun v hv ↦
    (weightScalingCLE_mem_initialSubspace_iff e hw k₀ (n + p).toNat v).mp
      (hM'_np (Submodule.mem_map_of_mem hv)),
    (inner_basis_weightScalingCLE_ne_zero_iff e hw k₀ (n + p).toNat x).mp hx'_ne, hmap⟩

/-- Complete structure theorem for finite-dimensional non-cyclic `((T†) ^ 2)`-invariant subspaces
of a unicellular forward weighted shift `T`: every `n`-dimensional non-cyclic
`((T†) ^ 2)`-invariant subspace `M` has the form
`span ({e i | (i : ℤ) ≤ n - p - 2} ∪ {(((T†) ^ 2) ^ m) x | (m : ℤ) ≤ p})`
for some `p : ℤ` (`-1 ≤ p ≤ n - 3`) and `x ∈ M` with `⟪e (n + p).toNat, x⟫_ℂ ≠ 0`. -/
theorem eq_span_of_not_isCyclicSubspace_adjoint_sq {e : HilbertBasis ℕ ℂ H} {w : ℕ → ℝ}
    {hw : IsPosBoundedWeight w} (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ} (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ M) :
    ∃ (p : ℤ) (x : H), x ∈ M ∧ -1 ≤ p ∧ p ≤ (n : ℤ) - 3 ∧ ⟪e (n + p).toNat, x⟫_ℂ ≠ 0 ∧
      M = Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 2) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 2) hM
  obtain ⟨p, x, hxM, hp_low, hp_high, _, hx_ne, hM_eq⟩ :=
    eq_span_of_not_isCyclicSubspace_adjoint_sq_of_le e hw hk₀ hdim hnc hM
  exact ⟨p, x, hxM, hp_low, hp_high, hx_ne, hM_eq⟩

/-- Necessary and sufficient characterization of `n`-dimensional non-cyclic `((T†) ^ 2)`-invariant
subspaces for a unicellular forward weighted shift `T`. -/
theorem not_isCyclicSubspace_adjoint_sq_iff_eq_span {e : HilbertBasis ℕ ℂ H} {w : ℕ → ℝ}
    {hw : IsPosBoundedWeight w} (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} {n : ℕ} :
    (FiniteDimensional ℂ M ∧ Module.finrank ℂ M = n ∧
        ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 2) M ∧
        ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ M) ↔
      2 ≤ n ∧ ∃ (p : ℤ) (x : H), -1 ≤ p ∧ p ≤ (n : ℤ) - 3 ∧
        x ∈ initialSubspace e (n + p).toNat ∧ ⟪e (n + p).toNat, x⟫_ℂ ≠ 0 ∧
        M = Submodule.span ℂ ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - p - 2)} ∪
          {((((forwardWeightedShift e w hw)†) ^ 2) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  refine ⟨fun ⟨hfd, hdim, hnc, hM⟩ ↦ ?_, fun ⟨hn2, p, x, hp_low, hp_high, hx_mem, hx_ne, hM⟩ ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 2) hM
    obtain ⟨p, x, hxM, hp_low, hp_high, hM_np, hx_ne, hM_eq⟩ :=
      eq_span_of_not_isCyclicSubspace_adjoint_sq_of_le e hw hk₀ hdim hnc hM
    exact ⟨by omega, p, x, hp_low, hp_high, hM_np hxM, hx_ne, hM_eq⟩
  · have hprops := nonCyclicAdjointSqSpan_properties e hw hn2 hp_low hp_high hx_mem hx_ne
    rw [hM]
    exact ⟨Submodule.finiteDimensional_of_le hprops.2.1, hprops.2.2.1, hprops.2.2.2, hprops.1⟩

end Complete
end NonCyclicAdjointSq

/-! ### 3. Cyclic 3-Dimensional Invariant Subspaces Without Basis Vectors -/

section CyclicNoBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cyclic_three_dim_adjoint_pow_no_basis_aux (e : HilbertBasis ℕ ℂ H) {d : ℕ}
    (hd : 2 ≤ d) :
    let M : Submodule ℂ H :=
      Submodule.span ℂ {e 0 + e 1, e d + e (d + 1), e (2 * d) + e (2 * d + 1)}
    let A : H →L[ℂ] H :=
      ((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ d
    IsCyclicSubspace A M ∧ (∀ v ∈ M, A v ∈ M) ∧ Module.finrank ℂ M = 3 ∧ ∀ i : ℕ, e i ∉ M := by
  let B : H →L[ℂ] H := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ d
  let M : Submodule ℂ H :=
    Submodule.span ℂ {e 0 + e 1, e d + e (d + 1), e (2 * d) + e (2 * d + 1)}
  let x : H := e (2 * d) + e (2 * d + 1)
  have hA0 : A (e 0 + e 1) = 0 := by
    change (B ^ d) (e 0 + e 1) = 0
    rw [map_add, adjoint_forwardWeightedShift_pow_basis_of_lt e _ (by omega),
      adjoint_forwardWeightedShift_pow_basis_of_lt e _ (by omega), add_zero]
  have hA_step : ∀ q : ℕ, 1 ≤ q →
      A (e (q * d) + e (q * d + 1)) = e ((q - 1) * d) + e ((q - 1) * d + 1) := fun q hq ↦ by
    have hqd : d ≤ q * d := Nat.le_mul_of_pos_left d hq
    change (B ^ d) (e (q * d) + e (q * d + 1)) = _
    rw [map_add, adjoint_forwardWeightedShift_pow_basis_of_le e _ hqd,
      adjoint_forwardWeightedShift_pow_basis_of_le e _ (le_trans hqd (Nat.le_succ _)),
      weightProd_unitWeight, weightProd_unitWeight,
      show (q * d + 1) - d = (q - 1) * d + 1 by rw [Nat.sub_add_comm hqd, Nat.sub_mul, one_mul],
      show q * d - d = (q - 1) * d by rw [Nat.sub_mul, one_mul]]
    simp
  have hA1 : A (e d + e (d + 1)) = e 0 + e 1 := by simpa using hA_step 1 le_rfl
  have hA2 : A x = e d + e (d + 1) := by dsimp only [x]; simpa using hA_step 2 (by decide)
  have hM_inv : ∀ v ∈ M, A v ∈ M := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl
      · rw [hA0]; exact Submodule.zero_mem M
      · rw [hA1]; exact Submodule.subset_span (Or.inl rfl)
      · rw [hA2]; exact Submodule.subset_span (Or.inr (Or.inl rfl))
    | zero => rw [map_zero]; exact Submodule.zero_mem M
    | add y z _ _ ihy ihz => rw [map_add]; exact add_mem ihy ihz
    | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem M c ihy
  have hxM : x ∈ M := Submodule.subset_span (Or.inr (Or.inr rfl))
  have hM_eq_cyc : cyclicSpan A x = M := by
    refine le_antisymm (cyclicSpan_le_of_mem_of_invt hxM hM_inv) ?_
    rw [Submodule.span_le]; intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · rw [← hA1, ← hA2, ← mul_apply_eq_comp, ← pow_two]; exact pow_apply_mem_cyclicSpan A x 2
    · rw [← hA2, ← pow_one A]; exact pow_apply_mem_cyclicSpan A x 1
    · exact self_mem_cyclicSpan A x
  have hx_mem : x ∈ initialSubspace e (2 * d + 1) :=
    add_mem (basis_mem_initialSubspace e (by omega)) (basis_mem_initialSubspace e le_rfl)
  have horth := orthonormal_iff_ite.mp e.orthonormal
  have hx_ne : ⟪e (2 * d + 1), x⟫_ℂ ≠ 0 := by
    dsimp only [x]; rw [inner_add_right, horth (2 * d + 1) (2 * d), horth (2 * d + 1) (2 * d + 1)]
    simp
  have hdim : Module.finrank ℂ M = 3 := by
    have hfin := (finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e
      isPosBoundedWeight_unitWeight (by omega : 1 ≤ d) hx_mem hx_ne).2.2.2
    change Module.finrank ℂ (cyclicSpan A x) = (2 * d + 1) / d + 1 at hfin
    rw [hM_eq_cyc, show (2 * d + 1) / d = 2 by
      rw [Nat.mul_comm 2 d, Nat.mul_add_div (by omega : 0 < d),
        Nat.div_eq_of_lt (by omega : 1 < d), add_zero]] at hfin
    exact hfin
  have heq_gen : ∀ a b, (a = b ∨ a + 1 < b ∨ b + 1 < a) →
      ⟪e a, e b + e (b + 1)⟫_ℂ = ⟪e (a + 1), e b + e (b + 1)⟫_ℂ := fun a b hab ↦ by
    rw [inner_add_right, inner_add_right, horth, horth, horth, horth]
    rcases hab with rfl | h | h
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]
    · rw [ite_eq_right_iff.mpr fun h' ↦ by omega, ite_eq_right_iff.mpr fun h' ↦ by omega,
        ite_eq_right_iff.mpr fun h' ↦ by omega, ite_eq_right_iff.mpr fun h' ↦ by omega]
    · rw [ite_eq_right_iff.mpr fun h' ↦ by omega, ite_eq_right_iff.mpr fun h' ↦ by omega,
        ite_eq_right_iff.mpr fun h' ↦ by omega, ite_eq_right_iff.mpr fun h' ↦ by omega]
  have hpair : ∀ k, (k = 0 ∨ k = d ∨ k = 2 * d) → ∀ v ∈ M, ⟪e k, v⟫_ℂ = ⟪e (k + 1), v⟫_ℂ := by
    intro k hk v hv
    induction hv using Submodule.span_induction with
    | mem z hz => rcases hz with rfl | rfl | rfl <;> exact heq_gen _ _ (by omega)
    | zero => simp
    | add y z _ _ ihy ihz => rw [inner_add_right, inner_add_right, ihy, ihz]
    | smul c y _ ihy => rw [inner_smul_right, inner_smul_right, ihy]
  have hzero : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ d → j ≠ d + 1 → j ≠ 2 * d → j ≠ 2 * d + 1 →
      ∀ v ∈ M, ⟪e j, v⟫_ℂ = 0 := by
    intro j h0 h1 hd0 hd1 h20 h21 v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl <;>
        rw [inner_add_right, horth, horth, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
    | zero => simp
    | add y z _ _ ihy ihz => rw [inner_add_right, ihy, ihz, add_zero]
    | smul c y _ ihy => rw [inner_smul_right, ihy, mul_zero]
  refine ⟨(isCyclicSubspace_iff _ _).mpr ⟨x, hxM, hM_eq_cyc⟩, hM_inv, hdim, fun i hi ↦ ?_⟩
  have hnot : ∀ k, (k = 0 ∨ k = d ∨ k = 2 * d) → i ≠ k ∧ i ≠ k + 1 := fun k hk ↦ by
    have heq := hpair k hk (e i) hi; rw [horth, horth] at heq
    constructor <;> rintro rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ by omega] at heq
      exact one_ne_zero heq
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at heq
      exact zero_ne_one heq
  have ⟨h0, h1⟩ := hnot 0 (Or.inl rfl)
  have ⟨hd0, hd1⟩ := hnot d (Or.inr (Or.inl rfl))
  have ⟨h20, h21⟩ := hnot (2 * d) (Or.inr (Or.inr rfl))
  have hi0 := hzero i h0 h1 hd0 hd1 h20 h21 (e i) hi
  rw [horth, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hi0
  exact one_ne_zero hi0

/-- The 3-dimensional subspace `span {e 0 + e 1, e 2 + e 3, e 4 + e 5}` is cyclic and invariant
under `((T₁†) ^ 2)` for the unit-weight shift `T₁`, yet contains no orthonormal basis vector
`e i`. -/
theorem cyclic_three_dim_adjoint_sq_no_basis (e : HilbertBasis ℕ ℂ H) :
    let M : Submodule ℂ H := Submodule.span ℂ {e 0 + e 1, e 2 + e 3, e 4 + e 5}
    let A : H →L[ℂ] H :=
      ((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 2
    IsCyclicSubspace A M ∧ (∀ v ∈ M, A v ∈ M) ∧ Module.finrank ℂ M = 3 ∧ ∀ i : ℕ, e i ∉ M :=
  cyclic_three_dim_adjoint_pow_no_basis_aux e (by decide : 2 ≤ 2)

/-- The 3-dimensional subspace `span {e 0 + e 1, e 3 + e 4, e 6 + e 7}` is cyclic and invariant
under `((T₁†) ^ 3)` for the unit-weight shift `T₁`, yet contains no orthonormal basis vector
`e i`. -/
theorem cyclic_three_dim_adjoint_cube_no_basis (e : HilbertBasis ℕ ℂ H) :
    let M : Submodule ℂ H := Submodule.span ℂ {e 0 + e 1, e 3 + e 4, e 6 + e 7}
    let A : H →L[ℂ] H :=
      ((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3
    IsCyclicSubspace A M ∧ (∀ v ∈ M, A v ∈ M) ∧ Module.finrank ℂ M = 3 ∧ ∀ i : ℕ, e i ∉ M :=
  cyclic_three_dim_adjoint_pow_no_basis_aux e (by decide : 2 ≤ 3)

end CyclicNoBasis

/-! ### 4. Two-Orbit Linear Independence Criterion and Donoghue Counterexample -/

section Prop29

private lemma pow_apply_eq_zero_of_le_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {z : H} {m k : ℕ} (hmk : m ≤ k)
    (hz : (A ^ m) z = 0) : (A ^ k) z = 0 := by
  rw [show k = (k - m) + m by omega, pow_add, mul_apply_eq_comp, hz, map_zero]

private lemma linearIndependent_sumElim_pow_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {r s : ℕ} (hrs : r ≤ s) {x y : H}
    (hx_nil : (A ^ (r + 1)) x = 0) (hy_nil : (A ^ (s + 1)) y = 0)
    (hli : LinearIndependent ℂ ![(A ^ r) x, (A ^ s) y]) :
    LinearIndependent ℂ
      (Sum.elim (fun i : Fin (r + 1) ↦ (A ^ (i : ℕ)) x)
        (fun j : Fin (s + 1) ↦ (A ^ (j : ℕ)) y)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fintype.sum_sum_type] at hc; simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hδ_low : ∀ m : ℕ, m < s - r → ∀ j : Fin (s + 1), (j : ℕ) = m → c (Sum.inr j) = 0 :=
    fun m ↦ by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rintro hm_lt j rfl
        have happ := congrArg (A ^ (s - (j : ℕ))) hc
        rw [map_add, map_sum, map_sum, map_zero, Finset.sum_eq_zero (fun i _ ↦ by
          rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
            pow_apply_eq_zero_of_le_clm (by omega) hx_nil, smul_zero]), zero_add,
          Finset.sum_eq_single j (fun j' _ hne ↦ by
            rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
            · rw [ih j' hlt (by omega) j' rfl, zero_smul, map_zero]
            · rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
                pow_apply_eq_zero_of_le_clm (by omega) hy_nil, smul_zero])
            (fun hj ↦ absurd (Finset.mem_univ j) hj),
          map_smul, ← mul_apply_eq_comp, ← pow_add,
          show s - (j : ℕ) + (j : ℕ) = s by omega] at happ
        exact (smul_eq_zero.mp happ).resolve_right (by simpa using hli.ne_zero 1)
  have hγδ : ∀ m : ℕ, m ≤ r → ∀ i : Fin (r + 1), (i : ℕ) = m →
      c (Sum.inl i) = 0 ∧ c (Sum.inr ⟨(i : ℕ) + (s - r), by omega⟩) = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro hm_le i rfl
      let j₀ : Fin (s + 1) := ⟨(i : ℕ) + (s - r), by omega⟩
      have hj₀ : (j₀ : ℕ) = (i : ℕ) + (s - r) := rfl
      have happ := congrArg (A ^ (r - (i : ℕ))) hc
      rw [map_add, map_sum, map_sum, map_zero,
        Finset.sum_eq_single i (fun i' _ hne ↦ by
          rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
          · rw [(ih i' hlt (by omega) i' rfl).1, zero_smul, map_zero]
          · rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
              pow_apply_eq_zero_of_le_clm (by omega) hx_nil, smul_zero])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j₀ (fun j' _ hne ↦ by
          rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
          · rw [hj₀] at hlt
            by_cases hlow : (j' : ℕ) < s - r
            · rw [hδ_low j' hlow j' rfl, zero_smul, map_zero]
            · let i' : Fin (r + 1) := ⟨(j' : ℕ) - (s - r), by omega⟩
              have hi' : (i' : ℕ) = (j' : ℕ) - (s - r) := rfl
              have hδj' := (ih i' (by omega) (by omega) i' rfl).2
              have hj'_eq : (⟨(i' : ℕ) + (s - r), by omega⟩ : Fin (s + 1)) = j' := by
                ext; dsimp only; omega
              rw [hj'_eq] at hδj'; rw [hδj', zero_smul, map_zero]
          · rw [hj₀] at hgt; rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
              pow_apply_eq_zero_of_le_clm (by omega) hy_nil, smul_zero])
          (fun hj ↦ absurd (Finset.mem_univ j₀) hj),
        map_smul, ← mul_apply_eq_comp, ← pow_add, show r - (i : ℕ) + (i : ℕ) = r by omega,
        map_smul, ← mul_apply_eq_comp, ← pow_add,
        show r - (i : ℕ) + (j₀ : ℕ) = s by omega] at happ
      have h0 := Fintype.linearIndependent_iff.mp hli ![c (Sum.inl i), c (Sum.inr j₀)]
        (by simpa [Fin.sum_univ_two] using happ)
      exact ⟨by simpa using h0 0, by simpa using h0 1⟩
  rintro (i | j)
  · exact (hγδ i (Nat.le_of_lt_succ i.2) i rfl).1
  · have hj_le : (j : ℕ) ≤ s := Nat.le_of_lt_succ j.2
    by_cases hlow : (j : ℕ) < s - r
    · exact hδ_low j hlow j rfl
    · let i : Fin (r + 1) := ⟨(j : ℕ) - (s - r), by omega⟩
      have hi : (i : ℕ) = (j : ℕ) - (s - r) := rfl
      have hδj := (hγδ i (Nat.le_of_lt_succ i.2) i rfl).2
      have hj_eq : (⟨(i : ℕ) + (s - r), by omega⟩ : Fin (s + 1)) = j := by
        ext; dsimp only; omega
      rwa [hj_eq] at hδj

/-- General two-orbit linear independence criterion: assuming `(A ^ (r + 1)) x = 0` and
`(A ^ (s + 1)) y = 0`, the indexed truncated orbit family `Fin (r + 1) ⊕ Fin (s + 1) → H`
is linearly independent if and only if the endpoint pair `![(A ^ r) x, (A ^ s) y]` is linearly
independent. -/
theorem linearIndependent_sumElim_pow_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {r s : ℕ} {x y : H}
    (hx_nil : (A ^ (r + 1)) x = 0) (hy_nil : (A ^ (s + 1)) y = 0) :
    LinearIndependent ℂ
        (Sum.elim (fun i : Fin (r + 1) ↦ (A ^ (i : ℕ)) x)
          (fun j : Fin (s + 1) ↦ (A ^ (j : ℕ)) y)) ↔
      LinearIndependent ℂ ![(A ^ r) x, (A ^ s) y] := by
  refine ⟨fun hli ↦ ?_, fun hli ↦ ?_⟩
  · let ι : Fin 2 → Fin (r + 1) ⊕ Fin (s + 1) :=
      ![Sum.inl ⟨r, Nat.lt_succ_self r⟩, Sum.inr ⟨s, Nat.lt_succ_self s⟩]
    have hcomp : Sum.elim (fun i : Fin (r + 1) ↦ (A ^ (i : ℕ)) x)
        (fun j : Fin (s + 1) ↦ (A ^ (j : ℕ)) y) ∘ ι = ![(A ^ r) x, (A ^ s) y] := by
      ext a; fin_cases a <;> rfl
    exact hcomp ▸ hli.comp ι fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
  · by_cases hrs : r ≤ s
    · exact linearIndependent_sumElim_pow_of_le A hrs hx_nil hy_nil hli
    · have hswap : ![(A ^ r) x, (A ^ s) y] ∘ Equiv.swap (0 : Fin 2) 1 =
          ![(A ^ s) y, (A ^ r) x] := by ext a; fin_cases a <;> rfl
      have hli' := linearIndependent_sumElim_pow_of_le A (by omega : s ≤ r) hy_nil hx_nil
        (hswap ▸ hli.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _))
      have hcomm : Sum.elim (fun j : Fin (s + 1) ↦ (A ^ (j : ℕ)) y)
          (fun i : Fin (r + 1) ↦ (A ^ (i : ℕ)) x) ∘
          Equiv.sumComm (Fin (r + 1)) (Fin (s + 1)) =
        Sum.elim (fun i : Fin (r + 1) ↦ (A ^ (i : ℕ)) x)
          (fun j : Fin (s + 1) ↦ (A ^ (j : ℕ)) y) := by ext (i | j) <;> rfl
      exact hcomm ▸ hli'.comp (Equiv.sumComm (Fin (r + 1)) (Fin (s + 1))) (Equiv.injective _)

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Indexed two-orbit linear independence equivalence for `((T†) ^ l)` under nilpotency-order
annihilation bounds `(((T†) ^ l) ^ (r + 1)) x = 0` and `(((T†) ^ l) ^ (s + 1)) y = 0`. -/
theorem linearIndependent_sumElim_adjoint_pow_iff (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {l r s : ℕ} {x y : H}
    (hx_nil : ((((forwardWeightedShift e w hw)†) ^ l) ^ (r + 1)) x = 0)
    (hy_nil : ((((forwardWeightedShift e w hw)†) ^ l) ^ (s + 1)) y = 0) :
    let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
    LinearIndependent ℂ
        (Sum.elim (fun i : Fin (r + 1) ↦ ((B ^ l) ^ (i : ℕ)) x)
          (fun j : Fin (s + 1) ↦ ((B ^ l) ^ (j : ℕ)) y)) ↔
      LinearIndependent ℂ ![((B ^ l) ^ r) x, ((B ^ l) ^ s) y] :=
  linearIndependent_sumElim_pow_iff (((forwardWeightedShift e w hw)†) ^ l) hx_nil hy_nil

private lemma ncard_range_eq_card_iff_injective {α β : Type*} [Fintype α] (g : α → β) :
    (Set.range g).ncard = Fintype.card α ↔ Function.Injective g := by
  classical
  rw [show Set.range g = ↑(Finset.univ.image g) by simp, Set.ncard_coe_finset,
    ← Finset.card_univ (α := α), Finset.card_image_iff]
  simp [Set.injOn_univ]

private lemma linearIndependent_coe_congr {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {S T : Set V} (h : S = T) :
    LinearIndependent ℂ ((↑) : S → V) ↔ LinearIndependent ℂ ((↑) : T → V) := by
  subst h; rfl

/-- Set-union two-orbit linear independence equivalence for `((T†) ^ l)`, pairing linear
independence of the union with distinctness of the `(r + 1) + (s + 1)` orbit elements. -/
theorem linearIndependent_union_adjoint_pow_iff (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {l r s : ℕ} {x y : H}
    (hx_nil : ((((forwardWeightedShift e w hw)†) ^ l) ^ (r + 1)) x = 0)
    (hy_nil : ((((forwardWeightedShift e w hw)†) ^ l) ^ (s + 1)) y = 0) :
    let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
    let S : Set H :=
      {((B ^ l) ^ j) x | (j : ℕ) (_ : j ≤ r)} ∪ {((B ^ l) ^ j) y | (j : ℕ) (_ : j ≤ s)}
    (LinearIndependent ℂ ((↑) : S → H) ∧ S.ncard = (r + 1) + (s + 1)) ↔
      LinearIndependent ℂ ![((B ^ l) ^ r) x, ((B ^ l) ^ s) y] := by
  let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
  let S : Set H :=
    {((B ^ l) ^ j) x | (j : ℕ) (_ : j ≤ r)} ∪ {((B ^ l) ^ j) y | (j : ℕ) (_ : j ≤ s)}
  let f : Fin (r + 1) ⊕ Fin (s + 1) → H := Sum.elim
    (fun i : Fin (r + 1) ↦ ((B ^ l) ^ (i : ℕ)) x) (fun j : Fin (s + 1) ↦ ((B ^ l) ^ (j : ℕ)) y)
  have hS_eq : S = Set.range f := by
    ext v; simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Sum.exists]
    exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hjv⟩ ↦ Or.inl ⟨⟨j, Nat.lt_succ_of_le hj⟩, hjv⟩)
        (fun ⟨j, hj, hjv⟩ ↦ Or.inr ⟨⟨j, Nat.lt_succ_of_le hj⟩, hjv⟩),
      fun h ↦ h.elim (fun ⟨i, hiv⟩ ↦ Or.inl ⟨i, Nat.le_of_lt_succ i.2, hiv⟩)
        (fun ⟨j, hjv⟩ ↦ Or.inr ⟨j, Nat.le_of_lt_succ j.2, hjv⟩)⟩
  have hcard : Fintype.card (Fin (r + 1) ⊕ Fin (s + 1)) = (r + 1) + (s + 1) := by simp
  change (LinearIndependent ℂ ((↑) : S → H) ∧ S.ncard = (r + 1) + (s + 1)) ↔ _
  refine ⟨fun ⟨hli_S, hnc⟩ ↦ ?_, fun hli_end ↦ ?_⟩
  · have hinj := (ncard_range_eq_card_iff_injective f).mp (hS_eq ▸ hcard ▸ hnc)
    exact (linearIndependent_sumElim_adjoint_pow_iff e hw hx_nil hy_nil).mp
      ((linearIndependent_equiv (Equiv.ofInjective f hinj)).mpr
        ((linearIndependent_coe_congr hS_eq).mp hli_S))
  · have hli_f := (linearIndependent_sumElim_adjoint_pow_iff e hw hx_nil hy_nil).mpr hli_end
    exact ⟨(linearIndependent_coe_congr hS_eq).mpr
      ((linearIndependent_equiv (Equiv.ofInjective f hli_f.injective)).mp hli_f),
      hS_eq.symm ▸ hcard ▸ (ncard_range_eq_card_iff_injective f).mpr hli_f.injective⟩

/-- Counterexample on Donoghue's unicellular shift (`donoghueWeight`) showing that without the
nilpotency annihilation bounds, the endpoint pair `![x, ((B ^ 2) ^ 1) y]` can be linearly
independent and the truncated orbit sets disjoint while their union is linearly dependent. -/
theorem counterexample_unguarded_two_orbit_donoghue (e : HilbertBasis ℕ ℂ H) :
    let B : H →L[ℂ] H :=
      (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight)†
    let y : H := e 2 + e 1; let x : H := (2 : ℂ) • (e 2 + e 1)
    let Sx : Set H := {((B ^ 2) ^ j) x | (j : ℕ) (_ : j ≤ 0)}
    let Sy : Set H := {((B ^ 2) ^ j) y | (j : ℕ) (_ : j ≤ 1)}
    LinearIndependent ℂ ![x, ((B ^ 2) ^ 1) y] ∧ Disjoint Sx Sy ∧
      ¬ LinearIndependent ℂ ((↑) : (Sx ∪ Sy : Set H) → H) := by
  let B := (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight)†
  let y : H := e 2 + e 1; let x : H := (2 : ℂ) • (e 2 + e 1)
  let Sx : Set H := {((B ^ 2) ^ j) x | (j : ℕ) (_ : j ≤ 0)}
  let Sy : Set H := {((B ^ 2) ^ j) y | (j : ℕ) (_ : j ≤ 1)}
  have horth := orthonormal_iff_ite.mp e.orthonormal
  have hBy : (B ^ 2) y = ((1 / 2 : ℝ) : ℂ) • e 0 := by
    dsimp only [y]; rw [map_add, adjoint_forwardWeightedShift_pow_basis_of_le e _ (by decide),
      adjoint_forwardWeightedShift_pow_basis_of_lt e _ (by decide : 1 < 2), add_zero,
      weightProd_def, show Finset.Ico 0 2 = {0, 1} by decide,
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]; simp [donoghueWeight_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pow_one, hBy] at hc
    have h0 := congrArg (⟪e 0, ·⟫_ℂ) hc; have h1 := congrArg (⟪e 1, ·⟫_ℂ) hc
    simp only [inner_add_right, inner_smul_right, inner_zero_right, horth] at h0 h1
    norm_num at h0 h1; intro i; fin_cases i <;> assumption
  · rw [Set.disjoint_left]; rintro z ⟨j, hj0, rfl⟩ ⟨k, hk1, hkz⟩
    obtain rfl : j = 0 := by omega
    rw [pow_zero, one_apply_eq_self] at hkz
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · rw [pow_zero, one_apply_eq_self] at hkz
      have h := congrArg (⟪e 1, ·⟫_ℂ) hkz; simp only [inner_add_right, inner_smul_right, horth] at h
      norm_num at h
    · rw [pow_one] at hkz; change (B ^ 2) y = x at hkz; rw [hBy] at hkz
      have h := congrArg (⟪e 1, ·⟫_ℂ) hkz; dsimp only [x] at h
      simp only [inner_add_right, inner_smul_right, horth] at h; norm_num at h
  · intro hli
    let u₀ : (Sx ∪ Sy : Set H) := ⟨x, Or.inl ⟨0, le_rfl, by simp⟩⟩
    let v₀ : (Sx ∪ Sy : Set H) := ⟨y, Or.inr ⟨0, Nat.zero_le 1, by simp⟩⟩
    have huv : u₀ ≠ v₀ := fun h ↦ by
      have h1 : ⟪e 1, x⟫_ℂ = ⟪e 1, y⟫_ℂ :=
        congrArg (fun p : (Sx ∪ Sy : Set H) ↦ ⟪e 1, (p : H)⟫_ℂ) h
      dsimp only [x, y] at h1; simp only [inner_add_right, inner_smul_right, horth] at h1
      norm_num at h1
    let f : (Sx ∪ Sy : Set H) →₀ ℂ := Finsupp.single u₀ 1 + Finsupp.single v₀ (-2)
    have hlin : Finsupp.linearCombination ℂ ((↑) : (Sx ∪ Sy : Set H) → H) f = 0 := by
      simp only [f, map_add, Finsupp.linearCombination_single, one_smul]
      change x + (-2 : ℂ) • y = 0; dsimp only [x, y]; module
    have hf0 := congrArg (fun g : (Sx ∪ Sy : Set H) →₀ ℂ ↦ g u₀)
      ((linearIndependent_iff.mp hli) f hlin)
    simp [f, huv.symm] at hf0

end Complete
end Prop29

/-! ### 5. Finite-Dimensional Jointly $(T^\dagger)^2$/$(T^\dagger)^3$-Invariant Subspaces -/

section Theorem210

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma adjoint_pow_mem_of_sq_cube_invt {B : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM2 : ∀ v ∈ M, (B ^ 2) v ∈ M) (hM3 : ∀ v ∈ M, (B ^ 3) v ∈ M) :
    ∀ j : ℕ, 2 ≤ j → ∀ v ∈ M, (B ^ j) v ∈ M := fun j hj v hv ↦ by
  have hpow2 : ∀ k : ℕ, ∀ u ∈ M, ((B ^ 2) ^ k) u ∈ M := fun k ↦ by
    induction k with
    | zero => exact fun _ hu ↦ by simpa using hu
    | succ k ih => exact fun u hu ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hM2 _ (ih u hu)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pow_mul]; exact hpow2 k v hv
  · rw [show 2 * k + 1 = 2 * (k - 1) + 3 by omega, pow_add, mul_apply_eq_comp, pow_mul]
    exact hpow2 (k - 1) ((B ^ 3) v) (hM3 v hv)

private lemma adjoint_pow_mem_joint_span (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {n : ℕ} (hn : 1 ≤ n) {α β : ℂ} {m : ℕ} (hm : 2 ≤ m)
    {v : H} (hv : v ∈ Submodule.span ℂ
      ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n})) :
    (((forwardWeightedShift e w hw)†) ^ m) v ∈ Submodule.span ℂ
      ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n}) := by
  let N : Submodule ℂ H :=
    Submodule.span ℂ ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n})
  have hbasis : ∀ k ≤ n, (((forwardWeightedShift e w hw)†) ^ m) (e k) ∈ N := fun k hk ↦ by
    by_cases hmk : m ≤ k
    · rw [adjoint_forwardWeightedShift_pow_basis_of_le e hw hmk]
      exact Submodule.smul_mem N _ (Submodule.subset_span (Or.inl ⟨k - m, by omega, rfl⟩))
    · rw [adjoint_forwardWeightedShift_pow_basis_of_lt e hw (by omega)]
      exact Submodule.zero_mem N
  induction hv using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i, hi, rfl⟩ | hmem
    · exact hbasis i (by omega)
    · rw [Set.mem_singleton_iff.mp hmem, map_add, map_smul, map_smul]
      exact add_mem (Submodule.smul_mem N α (hbasis (n - 1) (by omega)))
        (Submodule.smul_mem N β (hbasis n le_rfl))
  | zero => rw [map_zero]; exact Submodule.zero_mem N
  | add y z _ _ ihy ihz => rw [map_add]; exact add_mem ihy ihz
  | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem N c ihy

/-- Properties of the canonical span `span ({e i | i + 1 < n} ∪ {α • e (n - 1) + β • e n})`
for `1 ≤ n` and `(α, β) ≠ (0, 0)`: for arbitrary positive bounded weights `w`, it is closed,
finite-dimensional of dimension `n`, contained in `initialSubspace e n`, and jointly invariant
under `((T†) ^ 2)` and `((T†) ^ 3)`. -/
theorem joint_invt_adjoint_sq_cube_span_properties (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {n : ℕ} (hn : 1 ≤ n) {α β : ℂ} (hαβ : (α, β) ≠ (0, 0)) :
    let N : Submodule ℂ H :=
      Submodule.span ℂ ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n})
    (∀ v ∈ N, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ N) ∧
      (∀ v ∈ N, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ N) ∧
      N ≤ initialSubspace e n ∧ IsClosed (N : Set H) ∧ FiniteDimensional ℂ N ∧
      Module.finrank ℂ N = n := by
  let N : Submodule ℂ H :=
    Submodule.span ℂ ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n})
  have hN_le : N ≤ initialSubspace e n := by
    rw [Submodule.span_le]; rintro z (⟨i, hi, rfl⟩ | hz)
    · exact basis_mem_initialSubspace e (by omega)
    · rw [Set.mem_singleton_iff.mp hz]
      exact add_mem (Submodule.smul_mem _ α (basis_mem_initialSubspace e (by omega)))
        (Submodule.smul_mem _ β (basis_mem_initialSubspace e le_rfl))
  have hN_fd : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hN_le
  let v : Fin n → H := fun i ↦
    if (i : ℕ) + 1 < n then e (i : ℕ) else α • e (n - 1) + β • e n
  let idx : Fin n → ℕ := fun i ↦
    if (i : ℕ) + 1 < n then (i : ℕ) else if β = 0 then n - 1 else n
  have hmono : StrictMono idx := fun r₁ r₂ hr ↦ by
    have : (r₁ : ℕ) < (r₂ : ℕ) := hr; have := r₂.2; dsimp only [idx]; split_ifs <;> omega
  have hv_mem : ∀ r, v r ∈ initialSubspace e (idx r) := fun r ↦ by
    dsimp only [v, idx]; split_ifs with hlt hβ
    · exact basis_mem_initialSubspace e le_rfl
    · rw [hβ, zero_smul, add_zero]
      exact Submodule.smul_mem _ α (basis_mem_initialSubspace e le_rfl)
    · exact add_mem (Submodule.smul_mem _ α (basis_mem_initialSubspace e (by omega)))
        (Submodule.smul_mem _ β (basis_mem_initialSubspace e le_rfl))
  have hv_ne : ∀ r, ⟪e (idx r), v r⟫_ℂ ≠ 0 := fun r ↦ by
    have horth := orthonormal_iff_ite.mp e.orthonormal
    dsimp only [v, idx]; split_ifs with hlt hβ
    · rw [horth]; simp
    · rw [hβ, zero_smul, add_zero, inner_smul_right, horth]
      simpa using fun h0 ↦ hαβ (Prod.ext h0 hβ)
    · rw [inner_add_right, inner_smul_right, inner_smul_right, horth n (n - 1), horth n n]
      simpa [show n ≠ n - 1 by omega] using hβ
  have hv_li := linearIndependent_of_strictMono_top_coord e hmono hv_mem hv_ne
  have hrange : Set.range v = {e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n} := by
    ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨r, hrz⟩ ↦ ?_, ?_⟩
    · dsimp only [v] at hrz; split_ifs at hrz with hr
      exacts [Or.inl ⟨r, hr, hrz⟩, Or.inr hrz.symm]
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨⟨i, by omega⟩, by dsimp only [v]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h⟩
      · exact ⟨⟨n - 1, by omega⟩, by dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ by omega⟩
  exact ⟨fun _ hv ↦ adjoint_pow_mem_joint_span e hw hn (by decide : 2 ≤ 2) hv,
    fun _ hv ↦ adjoint_pow_mem_joint_span e hw hn (by decide : 2 ≤ 3) hv,
    hN_le, N.isClosed_of_finiteDimensional, hN_fd, by
      rw [← hrange, finrank_span_eq_card hv_li, Fintype.card_fin]⟩

/-- Complete classification of `n`-dimensional (`1 ≤ n`) finite-dimensional subspaces jointly
invariant under `((T†) ^ 2)` and `((T†) ^ 3)` for a unicellular forward weighted shift `T`. -/
theorem eq_span_of_joint_invt_adjoint_sq_cube {e : HilbertBasis ℕ ℂ H} {w : ℕ → ℝ}
    {hw : IsPosBoundedWeight w} (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℂ M = n)
    (hM2 : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ M)
    (hM3 : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ∃ α β : ℂ, (α, β) ≠ (0, 0) ∧
      M = Submodule.span ℂ
        ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n}) := by
  let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
  have hMj := adjoint_pow_mem_of_sq_cube_invt hM2 hM3
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨k, ⟨hMk, ⟨x, hxM, hx_ne⟩⟩, _⟩ :=
    existsUnique_min_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 2) hM_ne hM2
  have hk_le_n : k ≤ n := by
    by_contra hgt
    let u : Fin k → H := fun r ↦ if (r : ℕ) + 1 < k then (B ^ (k - (r : ℕ))) x else x
    let idx : Fin k → ℕ := fun r ↦ if (r : ℕ) + 1 < k then (r : ℕ) else k
    have hmono : StrictMono idx := fun r₁ r₂ hr ↦ by
      have : (r₁ : ℕ) < (r₂ : ℕ) := hr; dsimp only [idx]; split_ifs <;> omega
    have hu_mem : ∀ r, u r ∈ initialSubspace e (idx r) := fun r ↦ by
      dsimp only [u, idx]; split_ifs with hr
      · simpa [show k - (k - (r : ℕ)) = (r : ℕ) by omega] using
          adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw
            (m := k - (r : ℕ)) (Nat.sub_le k (r : ℕ)) (hMk hxM)
      · exact hMk hxM
    have hu_ne : ∀ r, ⟪e (idx r), u r⟫_ℂ ≠ 0 := fun r ↦ by
      dsimp only [u, idx]; split_ifs with hr
      · rw [inner_basis_adjoint_forwardWeightedShift_pow,
          show (r : ℕ) + (k - (r : ℕ)) = k by omega]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos _ k)) hx_ne
      · exact hx_ne
    let u' : Fin k → M := fun r ↦ ⟨u r, by
      dsimp only [u]; split_ifs with hr
      · exact hMj (k - (r : ℕ)) (by omega) x hxM
      · exact hxM⟩
    have hu'_li : LinearIndependent ℂ u' := LinearIndependent.of_comp M.subtype
      (show LinearIndependent ℂ (M.subtype ∘ u') from
        linearIndependent_of_strictMono_top_coord e hmono hu_mem hu_ne)
    have hcard := hu'_li.fintype_card_le_finrank; rw [Fintype.card_fin, hdim] at hcard; omega
  have hMn : M ≤ initialSubspace e n := hMk.trans (initialSubspace_mono e hk_le_n)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨y, hyM, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
    let α : ℂ := ⟪e 0, y⟫_ℂ; let β : ℂ := ⟪e 1, y⟫_ℂ
    have hy_eq : α • e 0 + β • e 1 = y := by
      have hexp := sum_range_inner_eq_of_mem_initialSubspace e (hMn hyM)
      rwa [Finset.sum_range_succ, Finset.sum_range_one] at hexp
    have hαβ : (α, β) ≠ (0, 0) := fun h0 ↦ hy_ne <| by
      have ⟨hα, hβ⟩ := Prod.mk.inj h0
      rw [← hy_eq, hα, hβ, zero_smul, zero_smul, add_zero]
    have hNM : Submodule.span ℂ
        ({e i | (i : ℕ) (_ : i + 1 < 1)} ∪ {α • e (1 - 1) + β • e 1}) ≤ M := by
      rw [Submodule.span_le]; rintro z (⟨i, hi, _⟩ | hz)
      exacts [by omega, Set.mem_singleton_iff.mp hz ▸ Nat.sub_self 1 ▸ hy_eq.symm ▸ hyM]
    have hN_dim := (joint_invt_adjoint_sq_cube_span_properties e hw le_rfl hαβ).2.2.2.2.2
    exact ⟨α, β, hαβ, (Submodule.eq_of_le_of_finrank_eq hNM (hN_dim.trans hdim.symm)).symm⟩
  · by_cases hy_top : ∃ y ∈ M, ⟪e n, y⟫_ℂ ≠ 0
    · obtain ⟨y, hyM, hyn⟩ := hy_top
      have hbasis_M : ∀ r : ℕ, r ≤ n - 2 → e r ∈ M := fun r ↦ by
        induction r using Nat.strong_induction_on with
        | _ r ih =>
          intro hr
          have hpow_Mr : (B ^ (n - r)) y ∈ initialSubspace e r := by
            simpa [show n - (n - r) = r by omega] using
              adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw
                (m := n - r) (Nat.sub_le n r) (hMn hyM)
          have hpow_ne : ⟪e r, (B ^ (n - r)) y⟫_ℂ ≠ 0 := by
            rw [inner_basis_adjoint_forwardWeightedShift_pow, show r + (n - r) = n by omega]
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos r n)) hyn
          exact basis_mem_of_mem_of_lt_mem e (hMj (n - r) (by omega) y hyM) hpow_Mr hpow_ne
            (fun i hi ↦ ih i hi (by omega))
      let α : ℂ := ⟪e (n - 1), y⟫_ℂ; let β : ℂ := ⟪e n, y⟫_ℂ
      have hαβ : (α, β) ≠ (0, 0) := fun h0 ↦ hyn (congrArg Prod.snd h0)
      have hcomb_M : α • e (n - 1) + β • e n ∈ M := by
        have hdiff := sub_sum_range_inner_eq_add_smul e ((show n - 1 + 1 = n by omega) ▸ hMn hyM)
        rw [show n - 1 + 1 = n by omega] at hdiff; rw [← hdiff]
        exact sub_mem hyM (Submodule.sum_mem M fun i hi ↦ Submodule.smul_mem M _
          (hbasis_M i (by have := Finset.mem_range.mp hi; omega)))
      have hNM : Submodule.span ℂ
          ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n}) ≤ M := by
        rw [Submodule.span_le]; rintro z (⟨i, hi, rfl⟩ | hz)
        exacts [hbasis_M i (by omega), (Set.mem_singleton_iff.mp hz) ▸ hcomb_M]
      have hN_dim := (joint_invt_adjoint_sq_cube_span_properties e hw hn hαβ).2.2.2.2.2
      exact ⟨α, β, hαβ, (Submodule.eq_of_le_of_finrank_eq hNM (hN_dim.trans hdim.symm)).symm⟩
    · push Not at hy_top
      have hMeq : M = initialSubspace e (n - 1) := Submodule.eq_of_le_of_finrank_eq
        (fun y hyM ↦ (mem_initialSubspace_iff e (n - 1) y).mpr fun m hm ↦ by
          rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl | hlt
          exacts [hy_top y hyM, (mem_initialSubspace_iff e n y).mp (hMn hyM) m hlt])
        (by rw [hdim, finrank_initialSubspace, Nat.sub_add_cancel hn])
      have hspan_eq : Submodule.span ℂ
          ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {(1 : ℂ) • e (n - 1) + (0 : ℂ) • e n}) =
          initialSubspace e (n - 1) := by
        rw [initialSubspace_def]; congr 1; ext z
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, one_smul, zero_smul,
          add_zero]
        refine ⟨?_, fun ⟨i, hi, hiz⟩ ↦ ?_⟩
        · rintro (⟨i, hi, hiz⟩ | rfl); exacts [⟨i, by omega, hiz⟩, ⟨n - 1, le_rfl, rfl⟩]
        · rcases eq_or_lt_of_le hi with rfl | hlt
          exacts [Or.inr hiz.symm, Or.inl ⟨i, by omega, hiz⟩]
      exact ⟨1, 0, by simp, hMeq.trans hspan_eq.symm⟩

/-- Exact necessary and sufficient characterization of `n`-dimensional (`1 ≤ n`) closed subspaces
jointly invariant under `((T†) ^ 2)` and `((T†) ^ 3)` for a unicellular forward weighted shift
`T`. -/
theorem joint_invt_adjoint_sq_cube_iff_eq_span {e : HilbertBasis ℕ ℂ H} {w : ℕ → ℝ}
    {hw : IsPosBoundedWeight w} (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} {n : ℕ} (hn : 1 ≤ n) :
    (IsClosed (M : Set H) ∧ FiniteDimensional ℂ M ∧ Module.finrank ℂ M = n ∧
        (∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) v ∈ M) ∧
        (∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)) ↔
      ∃ α β : ℂ, (α, β) ≠ (0, 0) ∧
        M = Submodule.span ℂ ({e i | (i : ℕ) (_ : i + 1 < n)} ∪ {α • e (n - 1) + β • e n}) := by
  refine ⟨fun ⟨_, _, hdim, hM2, hM3⟩ ↦
      eq_span_of_joint_invt_adjoint_sq_cube huni hn hdim hM2 hM3, fun ⟨α, β, hαβ, hM⟩ ↦ ?_⟩
  have hprops := joint_invt_adjoint_sq_cube_span_properties e hw hn hαβ
  rw [hM]; exact ⟨hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2, hprops.1, hprops.2.1⟩

/-- Boundary `n = 0` counterexample on Donoghue's shift (`donoghueWeight`): the zero subspace
`⊥ : Submodule ℂ H` is closed, finite-dimensional of dimension `0`, and jointly invariant under
`((T†) ^ 2)` and `((T†) ^ 3)`, yet cannot equal `span {α • e a + β • e b}` for any distinct basis
indices `a ≠ b` and nonzero pair `(α, β) ≠ (0, 0)`. -/
theorem counterexample_joint_invt_adjoint_sq_cube_zero_dim (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    let M : Submodule ℂ H := ⊥
    IsClosed (M : Set H) ∧ FiniteDimensional ℂ M ∧ Module.finrank ℂ M = 0 ∧
      (∀ v ∈ M, ((T†) ^ 2) v ∈ M) ∧ (∀ v ∈ M, ((T†) ^ 3) v ∈ M) ∧
      (∀ (a b : ℕ), a ≠ b → ∀ α β : ℂ, (α, β) ≠ (0, 0) →
        M ≠ Submodule.span ℂ {α • e a + β • e b}) ∧
      (∀ β : ℂ, β ≠ 0 → M ≠ Submodule.span ℂ {β • e 0}) := by
  let M : Submodule ℂ H := ⊥; have horth := orthonormal_iff_ite.mp e.orthonormal
  refine ⟨M.isClosed_of_finiteDimensional, inferInstance, finrank_bot ℂ H,
    fun _ hv ↦ by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact M.zero_mem,
    fun _ hv ↦ by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact M.zero_mem, ?_, ?_⟩
  · intro a b hab α β hαβ hEq
    have h0 : α • e a + β • e b = 0 :=
      (Submodule.mem_bot ℂ).mp (hEq ▸ Submodule.subset_span (Set.mem_singleton _))
    have ha := congrArg (⟪e a, ·⟫_ℂ) h0; have hb := congrArg (⟪e b, ·⟫_ℂ) h0
    simp only [inner_add_right, inner_smul_right, horth, inner_zero_right, hab, hab.symm] at ha hb
    exact hαβ (Prod.ext (by simpa using ha) (by simpa using hb))
  · intro β hβ hEq
    have h := congrArg (⟪e 0, ·⟫_ℂ) (show β • e 0 = 0 from
      (Submodule.mem_bot ℂ).mp (hEq ▸ Submodule.subset_span (Set.mem_singleton _)))
    simp only [inner_smul_right, horth, inner_zero_right] at h; exact hβ (by simpa using h)

end Theorem210
end Papers.arxiv_2205_00252
