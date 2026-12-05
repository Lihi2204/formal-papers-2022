module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. Stover,
   "Bounds via spectral radius-preserving row sum expansions", arXiv:2202.13776,
   https://arxiv.org/abs/2202.13776. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2202_13776.Defs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Preservation Under Row and Column Sum Expansions

Formalization of Section 2 and the spectral-radius invariance claims of Section 1 of
Joseph P. Stover, *Bounds via spectral radius-preserving row sum expansions* (`arXiv:2202.13776`):

1. **Equitable partition spectral radius invariance**: any entrywise nonnegative matrix `Mtilde`
   admitting a surjective equitable partition `π : κ → ι` with quotient `M` satisfies
   `perronRoot Mtilde = perronRoot M`
   (`Papers.arxiv_2202_13776.perronRoot_eq_of_isEquitablePartition`).
2. **Block eigenpair equations and Theorem 2.1**: the left-eigenvector identities
   (`Papers.arxiv_2202_13776.rowSumExpansionBlocks_left_eig_eq`,
   `Papers.arxiv_2202_13776.rowSumExpansionBlocks_lift_eig`) and full spectral-radius equality for
   block row sum expansions (`perronRoot_fromBlocks_eq_of_isRowSumExpansionBlocks`),
   single-diagonal row sum expansions (`perronRoot_eq_of_isRowSumExpansionOn`,
   `Papers.arxiv_2202_13776.perronRoot_eq_of_isRowSumExpansion`), and column sum expansions
   (`Papers.arxiv_2202_13776.perronRoot_eq_of_isColSumExpansionOn`,
   `Papers.arxiv_2202_13776.perronRoot_eq_of_isColSumExpansion`).
3. **Simultaneous expansions and arbitrary sequences**: invariance under simultaneous row/column sum
   expansions (`Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousRowSumExpansion`,
   `Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousColSumExpansion`) and arbitrary finite
   chains of permutations, transposes, and row/column sum expansions
   (`Papers.arxiv_2202_13776.perronRoot_eq_of_isExpansionReachable`).
4. **Sharpness witness**: a concrete `3 × 3` block row expansion with non-square (`1 × 2` and
   `2 × 1`) diagonal blocks failing to preserve the spectral radius
   (`Papers.arxiv_2202_13776.exists_nonSquare_rowSum_expansion_ne_perronRoot`).

## Main declarations

* `Papers.arxiv_2202_13776.perronRoot_eq_of_isEquitablePartition`.
* `Papers.arxiv_2202_13776.rowSumExpansionBlocks_left_eig_eq`,
  `Papers.arxiv_2202_13776.rowSumExpansionBlocks_lift_eig`,
  `Papers.arxiv_2202_13776.perronRoot_fromBlocks_eq_of_isRowSumExpansionBlocks`.
* `Papers.arxiv_2202_13776.perronRoot_eq_of_isRowSumExpansionOn`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isRowSumExpansion`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isColSumExpansionOn`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isColSumExpansion`.
* `Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousRowSumExpansion`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousColSumExpansion`,
  `Papers.arxiv_2202_13776.IsEntrywiseNonneg.of_isExpansionReachable`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isExpansionReachable`.
* `Papers.arxiv_2202_13776.exists_nonSquare_rowSum_expansion_ne_perronRoot`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 135, 169–222) and Section 2 (line 317):
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousRowSumExpansion`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isSimultaneousColSumExpansion`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isColSumExpansion`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isExpansionReachable`.
- Section 2 (Theorem 2.1, equations (2.1)–(2.6), lines 225–315):
  `Papers.arxiv_2202_13776.rowSumExpansionBlocks_left_eig_eq`,
  `Papers.arxiv_2202_13776.rowSumExpansionBlocks_lift_eig`,
  `Papers.arxiv_2202_13776.perronRoot_fromBlocks_eq_of_isRowSumExpansionBlocks`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isRowSumExpansionOn`,
  `Papers.arxiv_2202_13776.perronRoot_eq_of_isRowSumExpansion`,
  `Papers.arxiv_2202_13776.exists_nonSquare_rowSum_expansion_ne_perronRoot`.
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2202_13776

/-! ### 1. Equitable Partition Spectral Radius Invariance -/

section EquitableInvariance

/-- If an entrywise nonnegative real matrix `Mtilde` admits a surjective equitable partition
`π : κ → ι` with quotient matrix `M`, then `perronRoot Mtilde = perronRoot M`. -/
theorem perronRoot_eq_of_isEquitablePartition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {π : κ → ι} (hπ : Function.Surjective π)
    {M : Matrix ι ι ℝ} {Mtilde : Matrix κ κ ℝ}
    (hMtilde : Mtilde.IsEntrywiseNonneg) (hEq : IsEquitablePartition π M Mtilde) :
    perronRoot Mtilde = perronRoot M := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty ι := ⟨fun a ↦ let ⟨k, _⟩ := hπ a; isEmptyElim k⟩
    rw [perronRoot_eq_zero_of_isEmpty, perronRoot_eq_zero_of_isEmpty]
  have : Nonempty ι := Nonempty.map π hκ
  have hM : M.IsEntrywiseNonneg := IsEquitablePartition.isEntrywiseNonneg_quotient hπ hEq hMtilde
  have hle_right : perronRoot M ≤ perronRoot Mtilde := by
    obtain ⟨r, hr0, hρM, v, hv0, hv_ne, hMv⟩ := exists_mulVec_eq_smul_of_nonneg hM
    have hr_eq : perronRoot M = r := by
      rw [perronRoot_def, hρM, ENNReal.toReal_ofReal hr0]
    have hMvtilde : Mtilde *ᵥ (v ∘ π) = r • (v ∘ π) := by
      rw [hEq.mulVec_comp v, hMv]
      rfl
    have hvtilde_ne : v ∘ π ≠ 0 := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
      obtain ⟨k, rfl⟩ := hπ a
      exact Function.ne_iff.mpr ⟨k, ha⟩
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hMtilde
      (fun k ↦ hv0 (π k)) hvtilde_ne hMvtilde.ge
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Mtilde,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg Mtilde)] at hle
    exact hr_eq.symm ▸ hle
  have hle_left : perronRoot Mtilde ≤ perronRoot M := by
    obtain ⟨rtilde, hrt0, hρMt, u, hu0, hu_ne, hMtu⟩ :=
      exists_mulVec_eq_smul_of_nonneg hMtilde.transpose
    have hrt_eq : perronRoot Mtilde = rtilde := by
      rw [← perronRoot_transpose, perronRoot_def, hρMt, ENNReal.toReal_ofReal hrt0]
    let w : ι → ℝ := fun a ↦ ∑ k ∈ Finset.univ.filter (fun k : κ ↦ π k = a), u k
    have hw0 : 0 ≤ w := fun a ↦ Finset.sum_nonneg fun k _ ↦ hu0 k
    have hw_ne : w ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu_ne
      have hpos : 0 < u k₀ := lt_of_le_of_ne (hu0 k₀) hk₀.symm
      have hmem : k₀ ∈ Finset.univ.filter (fun k : κ ↦ π k = π k₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩
      exact Function.ne_iff.mpr ⟨π k₀,
        (lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ ↦ hu0 k) hmem)).ne'⟩
    have hMTw : Mᵀ *ᵥ w = rtilde • w := by
      ext b
      simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, w]
      calc
        ∑ a : ι, M a b * ∑ k ∈ Finset.univ.filter (fun k : κ ↦ π k = a), u k
            = ∑ a : ι, ∑ k ∈ Finset.univ.filter (fun k : κ ↦ π k = a), M (π k) b * u k :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
        _ = ∑ k : κ, M (π k) b * u k :=
              Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset ι))
                (fun k _ ↦ Finset.mem_univ (π k)) _
        _ = ∑ k : κ, (∑ l ∈ Finset.univ.filter (fun l : κ ↦ π l = b), Mtilde k l) * u k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hEq k b]
        _ = ∑ l ∈ Finset.univ.filter (fun l : κ ↦ π l = b), ∑ k : κ, Mtildeᵀ l k * u k := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm (f := fun k l ↦ Mtilde k l * u k)]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ rfl
        _ = ∑ l ∈ Finset.univ.filter (fun l : κ ↦ π l = b), rtilde * u l :=
              Finset.sum_congr rfl fun l _ ↦ by
                simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hMtu l
        _ = rtilde * ∑ l ∈ Finset.univ.filter (fun l : κ ↦ π l = b), u l := by
              rw [Finset.mul_sum]
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hM.transpose hw0 hw_ne hMTw.ge
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Mᵀ, perronRoot_transpose,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg M)] at hle
    exact hrt_eq.symm ▸ hle
  exact le_antisymm hle_left hle_right

end EquitableInvariance

/-! ### 2. Block Eigenpair Identities and Theorem 2.1 -/

section Theorem21

/-- Algebraic left-eigenvector equations for a block matrix
`M = fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ ↦ d)`. -/
theorem rowSumExpansionBlocks_left_eig_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (b c : α → ℝ) (d ρ : ℝ) (x : α → ℝ) (y : ℝ)
    (heig : Sum.elim x (fun _ : Unit ↦ y) ᵥ*
      fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ : Unit ↦ d) =
      ρ • Sum.elim x (fun _ : Unit ↦ y)) :
    x ⬝ᵥ b = y * (ρ - d) ∧ x ᵥ* (ρ • 1 - A) = y • c := by
  have hL : ∀ i : α, (x ᵥ* A) i + y * c i = ρ * x i := fun i ↦ by
    have hi := congrFun heig (Sum.inl i)
    simpa [vecMul, dotProduct, fromBlocks, Fintype.sum_sum_type, add_comm] using hi
  have hR : x ⬝ᵥ b + y * d = ρ * y := by
    have hr := congrFun heig (Sum.inr ())
    simpa [vecMul, dotProduct, fromBlocks, Fintype.sum_sum_type] using hr
  refine ⟨by linarith, ?_⟩
  ext i
  simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hL i]

/-- Left-eigenvector lifting identities: if `(x, y)` is a left eigenvector of `M`
with eigenvalue `ρ` and `yvec : σ → ℝ` solves `yvec ᵥ* (ρ • 1 - D) = x ᵥ* B` with `∑ j, yvec j = y`,
then `(x, yvec)` is a left eigenvector of `fromBlocks A B C D` with eigenvalue `ρ`. -/
theorem rowSumExpansionBlocks_lift_eig {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq σ]
    {A : Matrix α α ℝ} {b c : α → ℝ} {d : ℝ}
    {B : Matrix α σ ℝ} {C : Matrix σ α ℝ} {D : Matrix σ σ ℝ}
    (h : IsRowSumExpansionBlocks A b c d B C D) {ρ : ℝ} {x : α → ℝ} {y : ℝ}
    (heig : Sum.elim x (fun _ : Unit ↦ y) ᵥ*
      fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ : Unit ↦ d) =
      ρ • Sum.elim x (fun _ : Unit ↦ y))
    {yvec : σ → ℝ} (hy_sum : ∑ j : σ, yvec j = y)
    (hy_eq : yvec ᵥ* (ρ • 1 - D) = x ᵥ* B) :
    Sum.elim x yvec ᵥ* fromBlocks A B C D = ρ • Sum.elim x yvec := by
  classical
  have hAB := (rowSumExpansionBlocks_left_eig_eq A b c d ρ x y heig).2
  rcases h with ⟨_, _, _, hC, _⟩
  ext (i | k)
  · have hyC : (yvec ᵥ* C) i = y * c i := by
      simp only [vecMul, dotProduct, hC _ i, ← Finset.sum_mul, hy_sum]
    have hxi := congrFun hAB i
    simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hxi
    simp only [vecMul, dotProduct, fromBlocks, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ a : α, x a * A a i) + ∑ j : σ, yvec j * C j i
          = (x ᵥ* A) i + (yvec ᵥ* C) i := rfl
      _ = (x ᵥ* A) i + y * c i := by rw [hyC]
      _ = ρ * x i := by linarith
  · have hyk := congrFun hy_eq k
    simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hyk
    simp only [vecMul, dotProduct, fromBlocks, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ a : α, x a * B a k) + ∑ j : σ, yvec j * D j k
          = (x ᵥ* B) k + (yvec ᵥ* D) k := rfl
      _ = ρ * yvec k := by linarith

/-- A block row sum expansion `fromBlocks A B C D` of
`fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ ↦ d)` preserves the
spectral radius. -/
theorem perronRoot_fromBlocks_eq_of_isRowSumExpansionBlocks {α σ : Type*}
    [Fintype α] [Fintype σ]
    {A : Matrix α α ℝ} {b c : α → ℝ} {d : ℝ}
    {B : Matrix α σ ℝ} {C : Matrix σ α ℝ} {D : Matrix σ σ ℝ}
    (h : IsRowSumExpansionBlocks A b c d B C D) :
    perronRoot (fromBlocks A B C D) =
      perronRoot
        (fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ : Unit ↦ d)) := by
  classical
  have hOn := h.isRowSumExpansionOn
  exact perronRoot_eq_of_isEquitablePartition hOn.2.1 hOn.1 hOn.isEquitablePartition

/-- If `Mtilde` is a row sum expansion of `M` on diagonal entry `i₀` along `π : κ → ι`, then
`perronRoot Mtilde = perronRoot M`. -/
theorem perronRoot_eq_of_isRowSumExpansionOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} {π : κ → ι}
    (h : IsRowSumExpansionOn M i₀ Mtilde π) :
    perronRoot Mtilde = perronRoot M :=
  perronRoot_eq_of_isEquitablePartition h.2.1 h.1 h.isEquitablePartition

/-- If `Mtilde` is a row sum expansion of `M` on any one of its diagonal elements `i₀`, then
`perronRoot Mtilde = perronRoot M`. -/
theorem perronRoot_eq_of_isRowSumExpansion {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} (h : IsRowSumExpansion M i₀ Mtilde) :
    perronRoot Mtilde = perronRoot M := by
  obtain ⟨π, hπ⟩ := h
  exact perronRoot_eq_of_isRowSumExpansionOn hπ

end Theorem21

/-! ### 3. Column Sum Expansions, Simultaneous Expansions, and Sequences -/

section ExtensionsAndSequences

/-- If `Mtilde` is a column sum expansion of `M` on `i₀` along `π`, then
`perronRoot Mtilde = perronRoot M`. -/
theorem perronRoot_eq_of_isColSumExpansionOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} {π : κ → ι}
    (h : IsColSumExpansionOn M i₀ Mtilde π) :
    perronRoot Mtilde = perronRoot M := by
  rw [← perronRoot_transpose Mtilde, ← perronRoot_transpose M]
  exact perronRoot_eq_of_isRowSumExpansionOn h

/-- Column sum expansions on any diagonal element preserve `perronRoot`. -/
theorem perronRoot_eq_of_isColSumExpansion {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i₀ : ι} {Mtilde : Matrix κ κ ℝ} (h : IsColSumExpansion M i₀ Mtilde) :
    perronRoot Mtilde = perronRoot M := by
  obtain ⟨π, hπ⟩ := h
  exact perronRoot_eq_of_isColSumExpansionOn hπ

/-- Simultaneous row sum expansions preserve `perronRoot`. -/
theorem perronRoot_eq_of_isSimultaneousRowSumExpansion {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {Mtilde : Matrix κ κ ℝ} (h : IsSimultaneousRowSumExpansion M Mtilde) :
    perronRoot Mtilde = perronRoot M := by
  rcases h with ⟨hnn, π, hπ, hEq⟩
  exact perronRoot_eq_of_isEquitablePartition hπ hnn hEq

/-- Simultaneous column sum expansions preserve `perronRoot`. -/
theorem perronRoot_eq_of_isSimultaneousColSumExpansion {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {Mtilde : Matrix κ κ ℝ} (h : IsSimultaneousColSumExpansion M Mtilde) :
    perronRoot Mtilde = perronRoot M := by
  rw [← perronRoot_transpose Mtilde, ← perronRoot_transpose M]
  exact perronRoot_eq_of_isSimultaneousRowSumExpansion h

/-- An expansion step preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isExpansionStep {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hp : p.2.IsEntrywiseNonneg) (h : IsExpansionStep p q) : q.2.IsEntrywiseNonneg := by
  cases h with
  | perm _ e => exact IsEntrywiseNonneg.reindex hp
  | transpose _ => exact hp.transpose
  | rowExp _ _ _ hexp =>
    obtain ⟨_, hπ⟩ := hexp
    exact hπ.1
  | colExp _ _ _ hexp =>
    obtain ⟨_, hπ⟩ := hexp
    exact hπ.1.transpose

/-- A finite sequence of permutations, transposes, and row/column sum expansions preserves
entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.of_isExpansionReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) (h : IsExpansionReachable M N) : N.IsEntrywiseNonneg := by
  rw [isExpansionReachable_def] at h
  suffices H : ∀ {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ},
      Relation.ReflTransGen IsExpansionStep p q → p.2.IsEntrywiseNonneg → q.2.IsEntrywiseNonneg from
    H h hM
  intro p q hgen hp
  induction hgen with
  | refl => exact hp
  | tail _ hstep ih => exact IsEntrywiseNonneg.of_isExpansionStep ih hstep

/-- Every elementary expansion step preserves `perronRoot`. -/
theorem perronRoot_eq_of_isExpansionStep {p q : Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (h : IsExpansionStep p q) : perronRoot q.2 = perronRoot p.2 := by
  cases h with
  | perm A e => exact perronRoot_reindex e A
  | transpose A => exact perronRoot_transpose A
  | rowExp _ _ _ hexp => exact perronRoot_eq_of_isRowSumExpansion hexp
  | colExp _ _ _ hexp => exact perronRoot_eq_of_isColSumExpansion hexp

private lemma perronRoot_eq_of_reflTransGen_isExpansionStep
    {p q : Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ}
    (h : Relation.ReflTransGen IsExpansionStep p q) :
    perronRoot q.2 = perronRoot p.2 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (perronRoot_eq_of_isExpansionStep hstep).trans ih

/-- Any finite sequence of permutations, transposes, and row or column sum expansions preserves
the spectral radius. -/
theorem perronRoot_eq_of_isExpansionReachable {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsExpansionReachable M N) : perronRoot N = perronRoot M :=
  @perronRoot_eq_of_reflTransGen_isExpansionStep ⟨m, M⟩ ⟨n, N⟩ h

end ExtensionsAndSequences

/-! ### 4. Sharpness Counterexample for Non-Square Diagonal Block Expansions -/

section Sharpness

/-- Sharpness witness for the requirement that diagonal entries expand into **square** blocks
(`main.tex`, lines 225 and 394): expanding `M = [[2, 4], [3, 1]]` (`perronRoot M = 5`) into a
`3 × 3` matrix `N = [[1, 1, 4], [1, 2, 1], [2, 1, 1]]` whose blocks along rows `(1 + 2)` and
columns `(2 + 1)` have row sums matching `M` (so the diagonal blocks are `1 × 2` and `2 × 1`)
fails to preserve the spectral radius: `perronRoot N < 4.8 < 5 = perronRoot M`. -/
theorem exists_nonSquare_rowSum_expansion_ne_perronRoot :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ),
      M.IsEntrywiseNonneg ∧ N.IsEntrywiseNonneg ∧
      (N 0 0 + N 0 1 = M 0 0) ∧ (N 0 2 = M 0 1) ∧
      (N 1 0 + N 1 1 = M 1 0) ∧ (N 2 0 + N 2 1 = M 1 0) ∧
      (N 1 2 = M 1 1) ∧ (N 2 2 = M 1 1) ∧
      perronRoot N ≠ perronRoot M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (![![2, 4], ![3, 1]] : Fin 2 → Fin 2 → ℝ)
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (![![1, 1, 4], ![1, 2, 1], ![2, 1, 1]] : Fin 3 → Fin 3 → ℝ)
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  have hN_nn : N.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [N]
  have hM_rho : perronRoot M = 5 := by
    rw [perronRoot_fin_two hM_nn]
    have htr : M.trace = 3 := by simp [M, trace_fin_two]; norm_num
    have hdt : M.det = -10 := by simp [M, det_fin_two]; norm_num
    rw [htr, hdt]
    have hsqrt : Real.sqrt ((3 / 2 : ℝ) ^ 2 - -10) = 7 / 2 := by
      rw [show (3 / 2 : ℝ) ^ 2 - -10 = (7 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  have hN_lt : perronRoot N < 5 := by
    let v : Fin 3 → ℝ := ![4, 3, 3]
    have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hNv : ∀ i : Fin 3, (N *ᵥ v) i < (24 / 5 : ℝ) * v i := fun i ↦ by
      fin_cases i <;> simp [N, v, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hlt := perronRoot_lt_of_exists_pos_mulVec_lt hN_nn (by norm_num : (0 : ℝ) < 24 / 5)
      hv_pos hNv
    linarith
  refine ⟨M, N, hM_nn, hN_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [N, M]; norm_num
  · simp [N, M]
  · simp [N, M]; norm_num
  · simp [N, M]; norm_num
  · simp [N, M]
  · simp [N, M]
  · linarith

end Sharpness

end Papers.arxiv_2202_13776
