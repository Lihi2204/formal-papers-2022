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

public import Papers.arxiv_2205_00252.FiniteDimCube

/-!
# Classification of Non-Cyclic Finite-Dimensional $(T^\dagger)^3$-Invariant Subspaces

This module formalizes under standard Lean axioms the sharp conditional structural theorems
for Clauses (2) and (3), the unconditional three-form classification of every non-cyclic
finite-dimensional $(T^\dagger)^3$-invariant subspace for arbitrary positive bounded weights and
unicellular forward weighted shifts, and the 5-dimensional Donoghue-shift counterexample showing
the necessity of the nilpotency guard in Clause (1).

## Main declarations

- `Papers.arxiv_2205_00252.unitWeight_clause_two`,
  `Papers.arxiv_2205_00252.nonCyclic_invt_adjoint_cube_clause_two`: sharp conditional second
  structural form when $(n + p) \equiv 0, 2 \pmod{3}$, proved for `unitWeight` and transported
  to arbitrary `IsPosBoundedWeight` via `weightScalingCLE`.
- `Papers.arxiv_2205_00252.nonCyclic_invt_adjoint_cube_clause_two_mod_one`: sharp conditional
  second structural form when $(n + p) \equiv 1 \pmod{3}$ ($r = 0$).
- `Papers.arxiv_2205_00252.nonCyclic_invt_adjoint_cube_clause_three`: sharp conditional third
  structural form when $(n + p) \equiv 1 \pmod{3}$.
- `Papers.arxiv_2205_00252.nonCyclic_invt_adjoint_cube_classification_of_isLeast`,
  `Papers.arxiv_2205_00252.exists_nonCyclic_invt_adjoint_cube_classification_of_le`,
  `Papers.arxiv_2205_00252.exists_nonCyclic_invt_adjoint_cube_classification`: unconditional
  three-form classification of non-cyclic finite-dimensional $(T^\dagger)^3$-invariant subspaces
  for arbitrary positive bounded weights on $M_{k_0}$ and for unicellular shifts.
- `Papers.arxiv_2205_00252.counterexample_unguarded_adjoint_cube_clause_one`: 5-dimensional
  counterexample on Donoghue's shift (`donoghueWeight`) showing that Clause (1) requires the
  nilpotency bound $((T^\dagger)^3)^{n - j - 1} y = 0$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 2,
lines 343–607):
- Theorem 2.8 (`\label{ thm 2.8}`, lines 343–603) and Remark 2.9 (`\label{rem 2.9}`,
  lines 605–607): `nonCyclic_invt_adjoint_cube_classification_of_isLeast`,
  `exists_nonCyclic_invt_adjoint_cube_classification_of_le`,
  `exists_nonCyclic_invt_adjoint_cube_classification`,
  `nonCyclic_invt_adjoint_cube_clause_two`, `nonCyclic_invt_adjoint_cube_clause_two_mod_one`,
  `nonCyclic_invt_adjoint_cube_clause_three`.

## Formalization Notes

In `arXiv:2205.00252v1`, the three-form classification of Theorem 2.8 and
Remark 2.9 holds unconditionally as an exhaustive disjunction over the three
listed subspace forms (`nonCyclic_invt_adjoint_cube_classification_of_isLeast`,
`exists_nonCyclic_invt_adjoint_cube_classification`). When read as standalone conditional
implications for an arbitrary $y \in M$, however, individual clauses (1), (2) (for
$t \in \{0, 2\}$), and (3) implicitly rely on the nilpotency-order bound satisfied by $y$ inside
the $(T^\dagger)^3$-invariant complement $\mathcal{W}$ constructed in the proof (specifically
$((T^\dagger)^3)^{n-j-1} y = 0$ in Clause (1), and maximal nilpotency order on an invariant
complement $\mathcal{W}$ in Clauses (2)–(3); note also the trailing `$+$` in $e_{n-2p-3+}$ on
line 357). Specifically, `counterexample_unguarded_adjoint_cube_clause_one` exhibits a
5-dimensional non-cyclic $(T^\dagger)^3$-invariant subspace for Donoghue's shift with $p = 1$,
$j = 2$, $t = 0$ where $x = e_6$ and $y = e_6 + e_1$ satisfy linear independence of
$\{(T^\dagger)^6 x, (T^\dagger)^3 y\}$ while $M$ is strictly larger than the 4-generator span in
Clause (1).
-/

public section

open scoped InnerProductSpace InnerProduct BigOperators ENNReal

namespace Papers.arxiv_2205_00252

section Classification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Weight-Scaling Conjugation Helpers -/

private lemma weightScalingCLE_adjoint_cube_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {v : H} (hv : v ∈ initialSubspace e k) (m : ℕ) :
    ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m)
        (weightScalingCLE e w hw k v) =
      weightScalingCLE e w hw k (((((forwardWeightedShift e w hw)†) ^ 3) ^ m) v) := by
  rw [← pow_mul, ← pow_mul]
  exact adjoint_unitWeight_pow_weightScalingCLE e hw hv (3 * m)

private lemma linearIndependent_pair_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k m₁ m₂ : ℕ} {u v : H}
    (hu : u ∈ initialSubspace e k) (hv : v ∈ initialSubspace e k)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e w hw)†) ^ 3) ^ m₁) u,
        ((((forwardWeightedShift e w hw)†) ^ 3) ^ m₂) v]) :
    LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m₁)
          (weightScalingCLE e w hw k u),
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m₂)
          (weightScalingCLE e w hw k v)] := by
  rw [weightScalingCLE_adjoint_cube_pow e hw hu m₁,
    weightScalingCLE_adjoint_cube_pow e hw hv m₂]
  have hcomp :
      (weightScalingCLE e w hw k).toLinearMap ∘
        ![((((forwardWeightedShift e w hw)†) ^ 3) ^ m₁) u,
          ((((forwardWeightedShift e w hw)†) ^ 3) ^ m₂) v] =
      ![weightScalingCLE e w hw k (((((forwardWeightedShift e w hw)†) ^ 3) ^ m₁) u),
        weightScalingCLE e w hw k (((((forwardWeightedShift e w hw)†) ^ 3) ^ m₂) v)] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hli.map' (weightScalingCLE e w hw k).toLinearMap
    (LinearEquiv.ker (weightScalingCLE e w hw k).toLinearEquiv)

private lemma three_part_span_eq_of_map_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {M : Submodule ℂ H} {x y : H}
    (hxk : x ∈ initialSubspace e k) (hyk : y ∈ initialSubspace e k) (B Px Py : ℤ)
    (hM' : M.map (weightScalingCLE e w hw k).toLinearMap =
      Submodule.span ℂ
        ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
          {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m)
              (weightScalingCLE e w hw k x) | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
          {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m)
              (weightScalingCLE e w hw k y) | (m : ℕ) (_ : (m : ℤ) ≤ Py)})) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ B)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ Px)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ Py)}) := by
  let X := weightScalingCLE e w hw k
  have hmap := congrArg (Submodule.map X.symm.toLinearMap) hM'
  rw [map_three_part_span_weightScalingCLE_symm e hw hxk hyk B Px Py, ← Submodule.map_comp,
    show X.symm.toLinearMap.comp X.toLinearMap = LinearMap.id by ext z; simp,
    Submodule.map_id] at hmap
  exact hmap

omit [CompleteSpace H] in
private lemma isLeast_map_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ} {x : H}
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0) :
    let k := ((n : ℤ) + p).toNat
    let X := weightScalingCLE e w hw k
    IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M.map X.toLinearMap ≤ initialSubspace e ((n : ℤ) + q).toNat}
      p ∧ ⟪e k, X x⟫_ℂ ≠ 0 := by
  let k := ((n : ℤ) + p).toNat
  let X := weightScalingCLE e w hw k
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hM'_le : M.map X.toLinearMap ≤ initialSubspace e k := by
    rw [← map_initialSubspace_weightScalingCLE e hw k k]; exact Submodule.map_mono hMk
  have hx'_ne : ⟪e k, X x⟫_ℂ ≠ 0 := (inner_basis_weightScalingCLE_ne_zero_iff e hw k k x).mpr hx_ne
  have hx'M' : X x ∈ M.map X.toLinearMap := Submodule.mem_map_of_mem hx
  have hM'_ne : M.map X.toLinearMap ≠ ⊥ := fun hbot ↦
    hx'_ne (by rw [show X x = 0 from (Submodule.mem_bot ℂ).mp (hbot ▸ hx'M'), inner_zero_right])
  exact ⟨(isLeast_offset_iff_exists_inner_ne_zero e hM'_ne).mpr
    ⟨hp.1.1, hM'_le, X x, hx'M', hx'_ne⟩, hx'_ne⟩

/-! ### 2. Sharp Conditional Clauses (2), (2) mod 1, and (3) -/

private lemma unitWeight_cyclicSpan_le_initialSubspace_three_mul_add_two
    {e : HilbertBasis ℕ ℂ H} {Z : Submodule ℂ H} {z : H} {mz : ℕ}
    (hZ_eq : Z = cyclicSpan
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) z)
    (hz_init : z ∈ initialSubspace e (3 * mz + 2)) :
    Z ≤ initialSubspace e (3 * mz + 2) := by
  rw [hZ_eq, cyclicSpan_def, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [← pow_mul]
  exact adjoint_forwardWeightedShift_pow_mem_initialSubspace e
    isPosBoundedWeight_unitWeight (3 * m) hz_init

/-- Sharp conditional theorem for the second structural form in the `unitWeight` case when
`(n + p) % 3 = 0 ∨ (n + p) % 3 = 2`: given an invariant complement `W` to `cyclicSpan A x` in `M`
with nilpotency index `my + 1` (`my = j - 1 - r` for `t = 0`, `my = j - r` for `t = 2`),
`2 * r ≤ p + 1`, and linear independence of `![(A ^ j) x, (A ^ my) y]`, `M` assumes the second
three-part spanning form. -/
theorem unitWeight_clause_two {e : HilbertBasis ℕ ℂ H} {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) M)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 0 ∨ ((n : ℤ) + p).toNat % 3 = 2)
    {x : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0)
    {W : Submodule ℂ H}
    (hW_inv : ∀ v ∈ W,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ W)
    (hW_sup : cyclicSpan
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) x ⊔ W = M)
    (hW_disj : Disjoint
      (cyclicSpan (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) x) W)
    {r : ℕ} (hr : 2 * (r : ℤ) ≤ p + 1) {y : H} (hyW : y ∈ W)
    (hW_nil : ∀ v ∈ W,
      ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
        ((if ((n : ℤ) + p).toNat % 3 = 0 then ((n : ℤ) + p).toNat / 3 - 1 - r
          else ((n : ℤ) + p).toNat / 3 - r) + 1)) v = 0)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (if ((n : ℤ) + p).toNat % 3 = 0 then ((n : ℤ) + p).toNat / 3 - 1 - r
            else ((n : ℤ) + p).toNat / 3 - r)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) x |
          (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ))}) := by
  let B := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 3
  let k : ℕ := ((n : ℤ) + p).toNat
  let j : ℕ := k / 3
  let my : ℕ := if k % 3 = 0 then j - 1 - r else j - r
  have hp0 : 0 ≤ (n : ℤ) + p := hp.1.1
  have hk_eq : (k : ℤ) = (n : ℤ) + p := Int.toNat_of_nonneg hp0
  have hmod_div : k = 3 * j + k % 3 := (Nat.div_add_mod k 3).symm
  have ht' : k % 3 = 0 ∨ k % 3 = 2 := ht
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hWM : W ≤ M := le_sup_right.trans_eq hW_sup
  have hcx_le : cyclicSpan A x ≤ M := cyclicSpan_le_of_mem_of_invt hx hM
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWM.trans hMk)
  have _ : FiniteDimensional ℂ (cyclicSpan A x) :=
    Submodule.finiteDimensional_of_le (hcx_le.trans hMk)
  obtain ⟨hk_lo, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal
    isPosBoundedWeight_unitWeight hdim hMk ⟨x, hx, hx_ne⟩ hM).mp hnc
  obtain ⟨hx_top_ne, hx_nil, _, hcyc_x_dim⟩ :=
    finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e isPosBoundedWeight_unitWeight
      (by decide : 1 ≤ 3) (hMk hx) hx_ne
  have hW_dim : Module.finrank ℂ W = n - j - 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (cyclicSpan A x) W
    rw [hW_sup, hW_disj.eq_bot, finrank_bot, add_zero, hcyc_x_dim, hdim] at hadd
    omega
  have hW_nil' : ∀ v ∈ W, (A ^ (my + 1)) v = 0 := hW_nil
  have hli' : LinearIndependent ℂ ![(A ^ j) x, (A ^ my) y] := hli
  have hy_ne : (A ^ my) y ≠ 0 := fun h0 ↦ by
    obtain ⟨_, h1⟩ := (linearIndependent_pair_iff ((A ^ j) x) ((A ^ my) y)).mp hli' 0 1
      (by simp [h0])
    exact one_ne_zero h1
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hy_ne (by
    rw [show y = 0 from (Submodule.mem_bot ℂ).mp (hbot ▸ hyW), map_zero])
  have _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  have hj2 : j + 2 ≤ n := by
    have := Module.finrank_pos (R := ℂ) (M := W)
    omega
  obtain ⟨Z, hZW, hZ_inv, hZ_sup, hZ_disj, hZ_dim⟩ :=
    exists_invt_compl_of_pow_succ_eq_zero hW_inv hW_nil' hyW hy_ne
  have _ : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (hZW.trans (hWM.trans hMk))
  have hZ_dim' : Module.finrank ℂ Z = n - j - my - 2 := by
    rw [hZ_dim, hW_dim]; omega
  have hmy_le_dim : my ≤ n - j - 2 := by
    have hcyc_y_le : cyclicSpan A y ≤ W := cyclicSpan_le_of_mem_of_invt hyW hW_inv
    have hy_li := linearIndependent_clm_pow_of_pow_pred_ne_zero A (Nat.le_add_left 1 my)
      (by simpa using hy_ne) (hW_nil' y hyW)
    have hcyc_y_eq : cyclicSpan A y =
        Submodule.span ℂ (Set.range fun m : Fin (my + 1) ↦ (A ^ (m : ℕ)) y) := by
      rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A (hW_nil' y hyW)]; congr 1; ext v
      exact ⟨fun ⟨m, hm, hmv⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, hmv⟩,
        fun ⟨m, hmv⟩ ↦ ⟨m, Nat.le_of_lt_succ m.2, hmv⟩⟩
    have hle := Submodule.finrank_mono hcyc_y_le
    rw [hcyc_y_eq, finrank_span_eq_card hy_li, Fintype.card_fin, hW_dim] at hle
    omega
  have hM_sup : cyclicSpan A x ⊔ (cyclicSpan A y ⊔ Z) = M := by rwa [hZ_sup]
  rcases eq_or_lt_of_le hmy_le_dim with hmy_eq | hmy_lt
  · have hZ_bot : Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rcases ht' with ht0 | ht2
    · have hj1 : 1 ≤ j := by omega
      have hmy_val : my = j - 1 - r := by
        dsimp only [my]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      have hrj : r ≤ j - 1 := by omega
      have hB0 : (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ) = 0 := by omega
      have hx0_init : (A ^ j) x ∈ initialSubspace e 0 := by
        change ((B ^ 3) ^ j) x ∈ initialSubspace e 0
        rw [← pow_mul, show (0 : ℕ) = k - 3 * j by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) (hMk hx)
      have he0M : initialSubspace e 0 ≤ M := by
        refine initialSubspace_le_of_li e (d := 0) (u := ![(A ^ j) x])
          (fun l ↦ by fin_cases l; exact pow_mem_of_invt hM hx j)
          (fun l ↦ by fin_cases l; exact hx0_init) ?_
        rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_one] at hc
        intro l; fin_cases l; exact (smul_eq_zero.mp hc).resolve_right hx_top_ne
      refine three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
        (fun i hi ↦ he0M (basis_mem_initialSubspace e (by omega)))
        (by rw [hZ_bot]; exact bot_le) ?_ ?_
      · intro m hm hmP
        have hmj : m = j := by omega
        subst hmj
        rw [← initialSubspace_eq_span_int_le e (by omega : (0 : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * r),
          show ((n : ℤ) - 2 * p - 3 + 3 * (r : ℤ)).toNat = 0 by omega]
        exact hx0_init
      · intro m hm hmP; omega
    · have hmy_val : my = j - r := by
        dsimp only [my]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hrj : r ≤ j := by omega
      exact three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
        (fun i hi ↦ by omega) (by rw [hZ_bot]; exact bot_le)
        (fun m hm hmP ↦ by omega) (fun m hm hmP ↦ by omega)
  · have hZ_ne : Z ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hZ_dim'; omega
    obtain ⟨z, hzZ, hZ_eq, _, hz_nil, hmz_le, htri⟩ :=
      exists_cyclic_third_summand isPosBoundedWeight_unitWeight hMk hWM hZW hZ_ne hW_inv hZ_inv
        hx_top_ne hx_nil hW_disj hyW hy_ne hW_nil' hZ_disj
    let mz : ℕ := Module.finrank ℂ Z - 1
    have hmz_val : mz = n - j - my - 3 := by omega
    have hz_nil' : (A ^ (mz + 1)) z = 0 := by
      rwa [show mz + 1 = Module.finrank ℂ Z by omega]
    have hz_init : z ∈ initialSubspace e (3 * mz + 2) :=
      mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hz_nil'
    have hy_init : y ∈ initialSubspace e (3 * my + 2) :=
      mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight
        (hW_nil' y hyW)
    have hZ_init : Z ≤ initialSubspace e (3 * mz + 2) :=
      unitWeight_cyclicSpan_le_initialSubspace_three_mul_add_two hZ_eq hz_init
    rcases ht' with ht0 | ht2
    · have hj1 : 1 ≤ j := by omega
      have hmy_val : my = j - 1 - r := by
        dsimp only [my]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      have hrj : r ≤ j - 1 := by omega
      have hx_init : x ∈ initialSubspace e (3 * j) := by
        simpa [show k = 3 * j by omega] using hMk hx
      have hinit_le : initialSubspace e (3 * mz + 3) ≤ M :=
        unitWeight_initialSubspace_three_mod_three_le e hmz_le (by omega) hM hx hx_init
          (hWM hyW) (hW_nil' y hyW) (hZW.trans hWM hzZ) hz_nil' htri
      have hspanB : Submodule.span ℂ
          {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} =
          initialSubspace e (3 * mz + 3) := by
        rw [← initialSubspace_eq_span_int_le e (by omega)]
        congr 1; omega
      refine three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
        (fun i hi ↦ hinit_le (basis_mem_initialSubspace e (by omega))) ?_ ?_ ?_
      · rw [hspanB]
        exact hZ_init.trans (initialSubspace_mono e (by omega))
      · intro m hm _
        rw [hspanB]
        have hm_sub : ((B ^ 3) ^ m) x ∈ initialSubspace e (3 * j - 3 * m) := by
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hx_init
        exact initialSubspace_mono e (by omega) hm_sub
      · intro m hm _
        rw [hspanB]
        have hm_sub : ((B ^ 3) ^ m) y ∈ initialSubspace e (3 * my + 2 - 3 * m) := by
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hy_init
        exact initialSubspace_mono e (by omega) hm_sub
    · have hmy_val : my = j - r := by
        dsimp only [my]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hrj : r ≤ j := by omega
      have hx_init : x ∈ initialSubspace e (3 * j + 2) := by
        simpa [show k = 3 * j + 2 by omega] using hMk hx
      have hinit_le : initialSubspace e (3 * mz + 2) ≤ M :=
        unitWeight_initialSubspace_two_mod_three_le e hmz_le (by omega) hM hx hx_init
          (hWM hyW) (hW_nil' y hyW) (hZW.trans hWM hzZ) hz_nil' htri
      have hspanB : Submodule.span ℂ
          {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} =
          initialSubspace e (3 * mz + 2) := by
        rw [← initialSubspace_eq_span_int_le e (by omega)]
        congr 1; omega
      refine three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
        (fun i hi ↦ hinit_le (basis_mem_initialSubspace e (by omega))) ?_ ?_ ?_
      · rw [hspanB]; exact hZ_init
      · intro m hm _
        rw [hspanB]
        have hm_sub : ((B ^ 3) ^ m) x ∈ initialSubspace e (3 * j + 2 - 3 * m) := by
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hx_init
        exact initialSubspace_mono e (by omega) hm_sub
      · intro m hm _
        rw [hspanB]
        have hm_sub : ((B ^ 3) ^ m) y ∈ initialSubspace e (3 * my + 2 - 3 * m) := by
          rw [← pow_mul]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
            isPosBoundedWeight_unitWeight (by omega) hy_init
        exact initialSubspace_mono e (by omega) hm_sub

/-- Sharp conditional theorem for the second structural form for arbitrary positive bounded
weights `w` when `(n + p) % 3 = 0 ∨ (n + p) % 3 = 2`. -/
theorem nonCyclic_invt_adjoint_cube_clause_two {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 0 ∨ ((n : ℤ) + p).toNat % 3 = 2)
    {x : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0)
    {W : Submodule ℂ H} (hW_inv : ∀ v ∈ W, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ W)
    (hW_sup : cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x ⊔ W = M)
    (hW_disj : Disjoint (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x) W)
    {r : ℕ} (hr : 2 * (r : ℤ) ≤ p + 1) {y : H} (hyW : y ∈ W)
    (hW_nil : ∀ v ∈ W,
      ((((forwardWeightedShift e w hw)†) ^ 3) ^
        ((if ((n : ℤ) + p).toNat % 3 = 0 then ((n : ℤ) + p).toNat / 3 - 1 - r
          else ((n : ℤ) + p).toNat / 3 - r) + 1)) v = 0)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e w hw)†) ^ 3) ^
          (if ((n : ℤ) + p).toNat % 3 = 0 then ((n : ℤ) + p).toNat / 3 - 1 - r
            else ((n : ℤ) + p).toNat / 3 - r)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ))}) := by
  let k : ℕ := ((n : ℤ) + p).toNat
  let X := weightScalingCLE e w hw k
  let M' : Submodule ℂ H := M.map X.toLinearMap
  let W' : Submodule ℂ H := W.map X.toLinearMap
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hWM : W ≤ M := le_sup_right.trans_eq hW_sup
  have hx'M' : X x ∈ M' := Submodule.mem_map_of_mem hx
  obtain ⟨hp', hx'_ne⟩ := isLeast_map_weightScalingCLE e hw hp hx hx_ne
  have hW'_sup : cyclicSpan
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) (X x) ⊔ W' =
      M' := by
    rw [← map_cyclicSpan_weightScalingCLE e hw (hMk hx) 3, ← Submodule.map_sup, hW_sup]
  have hW'_disj : Disjoint
      (cyclicSpan
        (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) (X x)) W' := by
    rw [← map_cyclicSpan_weightScalingCLE e hw (hMk hx) 3, disjoint_iff,
      ← Submodule.map_inf _ X.injective, hW_disj.eq_bot, Submodule.map_bot]
  have hW'_nil : ∀ v ∈ W',
      ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
        ((if k % 3 = 0 then k / 3 - 1 - r else k / 3 - r) + 1)) v = 0 := by
    rintro _ ⟨u, huW, rfl⟩
    change ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ _)
      (weightScalingCLE e w hw k u) = 0
    rw [weightScalingCLE_adjoint_cube_pow e hw (hMk (hWM huW)), hW_nil u huW, map_zero]
  refine three_part_span_eq_of_map_weightScalingCLE e hw (hMk hx) (hMk (hWM hyW)) _ _ _ ?_
  exact unitWeight_clause_two
    ((LinearEquiv.finrank_map_eq X.toLinearEquiv M).trans hdim)
    (mt (isCyclicSubspace_iff_map_weightScalingCLE e hw hMk 3).mpr hnc)
    ((invt_adjoint_pow_iff_map_weightScalingCLE e hw hMk 3).mp hM)
    hp' ht hx'M' hx'_ne
    ((invt_adjoint_pow_iff_map_weightScalingCLE e hw (hWM.trans hMk) 3).mp hW_inv)
    hW'_sup hW'_disj hr (Submodule.mem_map_of_mem hyW) hW'_nil
    (linearIndependent_pair_weightScalingCLE e hw (hMk hx) (hMk (hWM hyW)) hli)

omit [CompleteSpace H] in
private lemma exists_coeff_pow_of_mem_cyclicSpan {A : H →L[ℂ] H} {x u : H} {j : ℕ}
    (hx_nil : (A ^ (j + 1)) x = 0) (hu : u ∈ cyclicSpan A x) :
    ∃ α : ℂ, (A ^ j) u = α • (A ^ j) x := by
  rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A hx_nil] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨m, _, rfl⟩
    rcases m with _ | m'
    · exact ⟨1, by simp⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, ← mul_apply_eq_comp, ← pow_add]
      exact pow_apply_eq_zero_of_le_clm A (n := j + 1) (by omega) hx_nil
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨α, hα⟩ := iha; obtain ⟨β, hβ⟩ := ihb
    exact ⟨α + β, by rw [map_add, hα, hβ, add_smul]⟩
  | smul c a _ iha =>
    obtain ⟨α, hα⟩ := iha
    exact ⟨c * α, by rw [map_smul, hα, smul_smul]⟩

private lemma unitWeight_clause_two_mod_one {e : HilbertBasis ℕ ℂ H} {M : Submodule ℂ H}
    {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) M)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 1)
    {x y : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0) (hy : y ∈ M)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (((n : ℤ) + p).toNat / 3)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3)} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) x |
          (m : ℕ) (_ : (m : ℤ) ≤ p)} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  let B := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 3
  let k : ℕ := ((n : ℤ) + p).toNat
  let j : ℕ := k / 3
  have hp0 : 0 ≤ (n : ℤ) + p := hp.1.1
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  obtain ⟨hk_lo, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal
    isPosBoundedWeight_unitWeight hdim hMk ⟨x, hx, hx_ne⟩ hM).mp hnc
  obtain ⟨hx_top_ne, hx_nil, _, hcyc_x_dim⟩ :=
    finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e isPosBoundedWeight_unitWeight
      (by decide : 1 ≤ 3) (hMk hx) hx_ne
  have hy_init_k : y ∈ initialSubspace e (3 * j + 1) := by
    simpa [show k = 3 * j + 1 by omega] using hMk hy
  have hx_init_k : x ∈ initialSubspace e (3 * j + 1) := by
    simpa [show k = 3 * j + 1 by omega] using hMk hx
  have hy_nil : (A ^ (j + 1)) y = 0 := by
    change ((B ^ 3) ^ (j + 1)) y = 0
    rw [← pow_mul]
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
      isPosBoundedWeight_unitWeight (by omega) hy_init_k
  have hM_nil : ∀ v ∈ M, (A ^ (j + 1)) v = 0 := fun v hv ↦ by
    change ((B ^ 3) ^ (j + 1)) v = 0
    rw [← pow_mul]
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
      isPosBoundedWeight_unitWeight (by omega) (hMk hv)
  obtain ⟨W, hWM, hW_inv, hW_sup, hW_disj, hW_dim⟩ :=
    exists_invt_compl_of_pow_succ_eq_zero hM hM_nil hx hx_top_ne
  have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWM.trans hMk)
  have hW_dim' : Module.finrank ℂ W = n - j - 1 := by rw [hW_dim, hdim]; omega
  obtain ⟨u₁, hu₁, y₁, hy₁W, huy⟩ := Submodule.mem_sup.mp (hW_sup ▸ hy : y ∈ cyclicSpan A x ⊔ W)
  obtain ⟨α, hα⟩ := exists_coeff_pow_of_mem_cyclicSpan hx_nil hu₁
  have hy₁_top : (A ^ j) y₁ = (-α) • (A ^ j) x + (A ^ j) y := by
    have hsum := congrArg (A ^ j) huy
    rw [map_add, hα] at hsum
    rw [← hsum, neg_smul]; abel
  have hy₁_ne : (A ^ j) y₁ ≠ 0 := fun h0 ↦ by
    rw [hy₁_top, ← one_smul ℂ ((A ^ j) y)] at h0
    have hc := (linearIndependent_pair_iff ((A ^ j) x) ((A ^ j) y)).mp hli (-α) 1 h0
    exact one_ne_zero hc.2
  have hW_nil : ∀ v ∈ W, (A ^ (j + 1)) v = 0 := fun v hv ↦ hM_nil v (hWM hv)
  obtain ⟨Z, hZW, hZ_inv, hZ_sup, hZ_disj, hZ_dim⟩ :=
    exists_invt_compl_of_pow_succ_eq_zero hW_inv hW_nil hy₁W hy₁_ne
  have _ : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (hZW.trans (hWM.trans hMk))
  have hZ_dim' : Module.finrank ℂ Z = n - 2 * j - 2 := by rw [hZ_dim, hW_dim']; omega
  have hM_sup : cyclicSpan A x ⊔ (cyclicSpan A y ⊔ Z) = M := by
    have hxy_eq : cyclicSpan A x ⊔ cyclicSpan A y = cyclicSpan A x ⊔ cyclicSpan A y₁ := by
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · refine cyclicSpan_le_of_mem_of_invt ?_ fun v hv ↦ ?_
        · rw [← huy]
          exact Submodule.add_mem_sup hu₁ (self_mem_cyclicSpan A y₁)
        · rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (apply_mem_cyclicSpan A ha) (apply_mem_cyclicSpan A hb)
      · refine cyclicSpan_le_of_mem_of_invt ?_ fun v hv ↦ ?_
        · rw [show y₁ = y - u₁ by rw [← huy]; abel]
          exact sub_mem (Submodule.mem_sup_right (self_mem_cyclicSpan A y))
            (Submodule.mem_sup_left hu₁)
        · rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (apply_mem_cyclicSpan A ha) (apply_mem_cyclicSpan A hb)
    rw [← sup_assoc, hxy_eq, sup_assoc, hZ_sup, hW_sup]
  have hM1_le : initialSubspace e 1 ≤ M := by
    refine initialSubspace_le_of_li e (d := 1) (u := ![(A ^ j) x, (A ^ j) y]) ?_ ?_ hli
    · intro l; fin_cases l
      · exact pow_mem_of_invt hM hx j
      · exact pow_mem_of_invt hM hy j
    · intro l; fin_cases l
      · dsimp only; change ((B ^ 3) ^ j) x ∈ initialSubspace e 1
        rw [← pow_mul, show (1 : ℕ) = (3 * j + 1) - 3 * j by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hx_init_k
      · dsimp only; change ((B ^ 3) ^ j) y ∈ initialSubspace e 1
        rw [← pow_mul, show (1 : ℕ) = (3 * j + 1) - 3 * j by omega]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hy_init_k
  have hj_dim : 2 * j + 2 ≤ n := by
    have hli_sum := linearIndependent_sum_pow_of_pow_succ_eq_zero A hx_nil hy_nil hli
    let f : Fin (j + 1) ⊕ Fin (j + 1) → M := Sum.elim
      (fun m ↦ ⟨(A ^ (m : ℕ)) x, pow_mem_of_invt hM hx _⟩)
      (fun m ↦ ⟨(A ^ (m : ℕ)) y, pow_mem_of_invt hM hy _⟩)
    have hf_li : LinearIndependent ℂ f := by
      apply LinearIndependent.of_comp M.subtype
      convert hli_sum using 1; ext (m | m) <;> rfl
    have hcard := hf_li.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin, hdim] at hcard; omega
  rcases eq_or_lt_of_le hj_dim with h2j | h2j_lt
  · have hZ_bot : Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hp_val : p = (j : ℤ) - 1 := by omega
    have hspanB : Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3)} =
        initialSubspace e 1 := by
      rw [← initialSubspace_eq_span_int_le e (by omega)]; congr 1; omega
    refine three_part_span_eq_of_bounds e hM hx hy hx_nil hy_nil hM_sup
      (fun i hi ↦ hM1_le (basis_mem_initialSubspace e (by omega)))
      (by rw [hZ_bot]; exact bot_le) ?_ ?_
    · intro m hm hmP
      have hmj : m = j := by omega
      subst hmj; rw [hspanB]
      change ((B ^ 3) ^ j) x ∈ initialSubspace e 1
      rw [← pow_mul, show (1 : ℕ) = (3 * j + 1) - 3 * j by omega]
      exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
        isPosBoundedWeight_unitWeight (by omega) hx_init_k
    · intro m hm hmP
      have hmj : m = j := by omega
      subst hmj; rw [hspanB]
      change ((B ^ 3) ^ j) y ∈ initialSubspace e 1
      rw [← pow_mul, show (1 : ℕ) = (3 * j + 1) - 3 * j by omega]
      exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
        isPosBoundedWeight_unitWeight (by omega) hy_init_k
  · have hZ_ne : Z ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hZ_dim'; omega
    obtain ⟨z, hzZ, hZ_eq, _, hz_nil, hmz_le, htri₁⟩ :=
      exists_cyclic_third_summand isPosBoundedWeight_unitWeight hMk hWM hZW hZ_ne hW_inv hZ_inv
        hx_top_ne hx_nil hW_disj hy₁W hy₁_ne hW_nil hZ_disj
    let mz : ℕ := Module.finrank ℂ Z - 1
    have hmz_val : mz = n - 2 * j - 3 := by omega
    have htri : LinearIndependent ℂ ![(A ^ j) x, (A ^ j) y, (A ^ mz) z] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      have hc' : (c 0 + c 1 * α) • (A ^ j) x + c 1 • (A ^ j) y₁ + c 2 • (A ^ mz) z = 0 := by
        have hhy : (A ^ j) y = α • (A ^ j) x + (A ^ j) y₁ := by
          rw [hy₁_top, neg_smul]; abel
        rw [hhy, smul_add, smul_smul] at hc
        calc (c 0 + c 1 * α) • (A ^ j) x + c 1 • (A ^ j) y₁ + c 2 • (A ^ mz) z
            = c 0 • (A ^ j) x + ((c 1 * α) • (A ^ j) x + c 1 • (A ^ j) y₁) +
                c 2 • (A ^ mz) z := by rw [add_smul]; abel
          _ = 0 := hc
      have htri_c := Fintype.linearIndependent_iff.mp htri₁ ![c 0 + c 1 * α, c 1, c 2]
        (by simpa [Fin.sum_univ_three, add_assoc] using hc')
      have hc1 : c 1 = 0 := htri_c 1
      have hc2 : c 2 = 0 := htri_c 2
      have hc0 : c 0 = 0 := by simpa [hc1] using htri_c 0
      intro l; fin_cases l <;> assumption
    have hz_nil' : (A ^ (mz + 1)) z = 0 := by
      rwa [show mz + 1 = Module.finrank ℂ Z by omega]
    have hz_init : z ∈ initialSubspace e (3 * mz + 2) :=
      mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hz_nil'
    have hZ_init : Z ≤ initialSubspace e (3 * mz + 2) := by
      rw [hZ_eq, cyclicSpan_def, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      change ((B ^ 3) ^ m) z ∈ initialSubspace e (3 * mz + 2)
      rw [← pow_mul]
      exact adjoint_forwardWeightedShift_pow_mem_initialSubspace e
        isPosBoundedWeight_unitWeight (3 * m) hz_init
    have hinit_le_2 : initialSubspace e (3 * mz + 2) ≤ M :=
      unitWeight_initialSubspace_two_mod_three_le e hmz_le le_rfl hM hx
        (initialSubspace_mono e (by omega) hx_init_k) hy hy_nil (hZW.trans hWM hzZ)
        hz_nil' htri
    have hmz_lt_j : mz + 1 ≤ j := by omega
    let u : Fin 2 → H := ![(A ^ (j - (mz + 1))) x, (A ^ (j - (mz + 1))) y]
    have hinit_le_4 : initialSubspace e (3 * mz + 4) ≤ M := by
      simpa [show (3 * mz + 2) + 2 = 3 * mz + 4 by omega] using
        initialSubspace_add_le_of_li_mod e (a := 3 * mz + 2) (d := 2) hinit_le_2 (u := u)
          (fun l ↦ by fin_cases l <;> exact pow_mem_of_invt hM (by assumption) _)
          (fun l ↦ by
            fin_cases l
            · dsimp only
              change ((B ^ 3) ^ (j - (mz + 1))) x ∈ initialSubspace e ((3 * mz + 2) + 2)
              rw [← pow_mul, show (3 * mz + 2) + 2 = (3 * j + 1) - 3 * (j - (mz + 1)) by omega]
              exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
                isPosBoundedWeight_unitWeight (by omega) hx_init_k
            · dsimp only
              change ((B ^ 3) ^ (j - (mz + 1))) y ∈ initialSubspace e ((3 * mz + 2) + 2)
              rw [← pow_mul, show (3 * mz + 2) + 2 = (3 * j + 1) - 3 * (j - (mz + 1)) by omega]
              exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
                isPosBoundedWeight_unitWeight (by omega) hy_init_k)
          (fun c hc ↦ by
            have hkill : (A ^ (mz + 1)) (∑ l : Fin 2, c l • u l) = 0 := by
              change ((B ^ 3) ^ (mz + 1)) (∑ l : Fin 2, c l • u l) = 0
              rw [← pow_mul]
              exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e
                isPosBoundedWeight_unitWeight (by omega) hc
            rw [map_sum, Fin.sum_univ_two] at hkill
            simp only [map_smul, u, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, ← mul_apply_eq_comp, ← pow_add,
              show (mz + 1) + (j - (mz + 1)) = j by omega] at hkill
            exact Fintype.linearIndependent_iff.mp hli c
              (by simpa [Fin.sum_univ_two] using hkill))
    have hspanB : Submodule.span ℂ {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3)} =
        initialSubspace e (3 * mz + 4) := by
      rw [← initialSubspace_eq_span_int_le e (by omega)]; congr 1; omega
    refine three_part_span_eq_of_bounds e hM hx hy hx_nil hy_nil hM_sup
      (fun i hi ↦ hinit_le_4 (basis_mem_initialSubspace e (by omega))) ?_ ?_ ?_
    · rw [hspanB]; exact hZ_init.trans (initialSubspace_mono e (by omega))
    · intro m hm hmP
      rw [hspanB]
      have hm_sub : ((B ^ 3) ^ m) x ∈ initialSubspace e (3 * j + 1 - 3 * m) := by
        rw [← pow_mul]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hx_init_k
      exact initialSubspace_mono e (by omega) hm_sub
    · intro m hm hmP
      rw [hspanB]
      have hm_sub : ((B ^ 3) ^ m) y ∈ initialSubspace e (3 * j + 1 - 3 * m) := by
        rw [← pow_mul]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hy_init_k
      exact initialSubspace_mono e (by omega) hm_sub

/-- Sharp conditional theorem for the second structural form when `(n + p) % 3 = 1` (`r = 0`). -/
theorem nonCyclic_invt_adjoint_cube_clause_two_mod_one {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 1)
    {x y : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0) (hy : y ∈ M)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p)} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p)}) := by
  let k : ℕ := ((n : ℤ) + p).toNat
  let X := weightScalingCLE e w hw k
  let M' : Submodule ℂ H := M.map X.toLinearMap
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hM'_le : M' ≤ initialSubspace e k := by
    rw [← map_initialSubspace_weightScalingCLE e hw k k]; exact Submodule.map_mono hMk
  have hx'_ne : ⟪e k, X x⟫_ℂ ≠ 0 := (inner_basis_weightScalingCLE_ne_zero_iff e hw k k x).mpr hx_ne
  have hx'M' : X x ∈ M' := Submodule.mem_map_of_mem hx
  have hM'_ne : M' ≠ ⊥ := fun hbot ↦
    hx'_ne (by rw [show X x = 0 from (Submodule.mem_bot ℂ).mp (hbot ▸ hx'M'), inner_zero_right])
  have hp' : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M' ≤ initialSubspace e ((n : ℤ) + q).toNat} p :=
    (isLeast_offset_iff_exists_inner_ne_zero e hM'_ne).mpr
      ⟨hp.1.1, hM'_le, X x, hx'M', hx'_ne⟩
  refine three_part_span_eq_of_map_weightScalingCLE e hw (hMk hx) (hMk hy) _ _ _ ?_
  exact unitWeight_clause_two_mod_one
    ((LinearEquiv.finrank_map_eq X.toLinearEquiv M).trans hdim)
    (mt (isCyclicSubspace_iff_map_weightScalingCLE e hw hMk 3).mpr hnc)
    ((invt_adjoint_pow_iff_map_weightScalingCLE e hw hMk 3).mp hM)
    hp' ht hx'M' hx'_ne (Submodule.mem_map_of_mem hy)
    (linearIndependent_pair_weightScalingCLE e hw (hMk hx) (hMk hy) hli)

private lemma unitWeight_clause_three {e : HilbertBasis ℕ ℂ H} {M : Submodule ℂ H}
    {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) M)
    (hM : ∀ v ∈ M,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 1)
    {x : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0)
    {W : Submodule ℂ H}
    (hW_inv : ∀ v ∈ W,
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) v ∈ W)
    (hW_sup : cyclicSpan
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) x ⊔ W = M)
    (hW_disj : Disjoint
      (cyclicSpan (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) x) W)
    {r : ℕ} (hr : 2 * (r : ℤ) ≤ p) {y : H} (hyW : y ∈ W)
    (hW_nil : ∀ v ∈ W,
      ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
        (((n : ℤ) + p).toNat / 3 - 1 - r + 1)) v = 0)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
          (((n : ℤ) + p).toNat / 3 - 1 - r)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) x |
          (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ) - 1)}) := by
  let B := (forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†
  let A : H →L[ℂ] H := B ^ 3
  let k : ℕ := ((n : ℤ) + p).toNat
  let j : ℕ := k / 3
  let my : ℕ := j - 1 - r
  have hp0 : 0 ≤ (n : ℤ) + p := hp.1.1
  have hk_eq : (k : ℤ) = (n : ℤ) + p := Int.toNat_of_nonneg hp0
  have hmod_div : k = 3 * j + k % 3 := (Nat.div_add_mod k 3).symm
  have ht' : k % 3 = 1 := ht
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hWM : W ≤ M := le_sup_right.trans_eq hW_sup
  have hcx_le : cyclicSpan A x ≤ M := cyclicSpan_le_of_mem_of_invt hx hM
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWM.trans hMk)
  have _ : FiniteDimensional ℂ (cyclicSpan A x) :=
    Submodule.finiteDimensional_of_le (hcx_le.trans hMk)
  obtain ⟨hk_lo, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal
    isPosBoundedWeight_unitWeight hdim hMk ⟨x, hx, hx_ne⟩ hM).mp hnc
  have hj1 : 1 ≤ j := by omega
  have hrj : r ≤ j - 1 := by omega
  obtain ⟨hx_top_ne, hx_nil, _, hcyc_x_dim⟩ :=
    finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e isPosBoundedWeight_unitWeight
      (by decide : 1 ≤ 3) (hMk hx) hx_ne
  have hW_dim : Module.finrank ℂ W = n - j - 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (cyclicSpan A x) W
    rw [hW_sup, hW_disj.eq_bot, finrank_bot, add_zero, hcyc_x_dim, hdim] at hadd
    omega
  have hW_nil' : ∀ v ∈ W, (A ^ (my + 1)) v = 0 := hW_nil
  have hli' : LinearIndependent ℂ ![(A ^ j) x, (A ^ my) y] := hli
  have hy_ne : (A ^ my) y ≠ 0 := fun h0 ↦ by
    obtain ⟨_, h1⟩ := (linearIndependent_pair_iff ((A ^ j) x) ((A ^ my) y)).mp hli' 0 1
      (by simp [h0])
    exact one_ne_zero h1
  obtain ⟨Z, hZW, hZ_inv, hZ_sup, hZ_disj, hZ_dim⟩ :=
    exists_invt_compl_of_pow_succ_eq_zero hW_inv hW_nil' hyW hy_ne
  have _ : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (hZW.trans (hWM.trans hMk))
  have hZ_dim' : Module.finrank ℂ Z = n - j - my - 2 := by
    rw [hZ_dim, hW_dim]; omega
  have hmy_le_dim : my ≤ n - j - 2 := by
    have hcyc_y_le : cyclicSpan A y ≤ W := cyclicSpan_le_of_mem_of_invt hyW hW_inv
    have hy_li := linearIndependent_clm_pow_of_pow_pred_ne_zero A (Nat.le_add_left 1 my)
      (by simpa using hy_ne) (hW_nil' y hyW)
    have hcyc_y_eq : cyclicSpan A y =
        Submodule.span ℂ (Set.range fun m : Fin (my + 1) ↦ (A ^ (m : ℕ)) y) := by
      rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero A (hW_nil' y hyW)]; congr 1; ext v
      exact ⟨fun ⟨m, hm, hmv⟩ ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, hmv⟩,
        fun ⟨m, hmv⟩ ↦ ⟨m, Nat.le_of_lt_succ m.2, hmv⟩⟩
    have hle := Submodule.finrank_mono hcyc_y_le
    rw [hcyc_y_eq, finrank_span_eq_card hy_li, Fintype.card_fin, hW_dim] at hle
    omega
  have hM_sup : cyclicSpan A x ⊔ (cyclicSpan A y ⊔ Z) = M := by rwa [hZ_sup]
  rcases eq_or_lt_of_le hmy_le_dim with hmy_eq | hmy_lt
  · have hZ_bot : Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
      (fun i hi ↦ by omega) (by rw [hZ_bot]; exact bot_le)
      (fun m hm hmP ↦ by omega) (fun m hm hmP ↦ by omega)
  · have hZ_ne : Z ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hZ_dim'; omega
    obtain ⟨z, hzZ, hZ_eq, _, hz_nil, hmz_le, htri⟩ :=
      exists_cyclic_third_summand isPosBoundedWeight_unitWeight hMk hWM hZW hZ_ne hW_inv hZ_inv
        hx_top_ne hx_nil hW_disj hyW hy_ne hW_nil' hZ_disj
    let mz : ℕ := Module.finrank ℂ Z - 1
    have hmz_val : mz = n - j - my - 3 := by omega
    have hz_nil' : (A ^ (mz + 1)) z = 0 := by
      rwa [show mz + 1 = Module.finrank ℂ Z by omega]
    have hz_init : z ∈ initialSubspace e (3 * mz + 2) :=
      mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight hz_nil'
    have hy_init : y ∈ initialSubspace e (3 * my + 2) :=
      mem_initialSubspace_three_mul_add_two_of_cube_nil isPosBoundedWeight_unitWeight
        (hW_nil' y hyW)
    have hZ_init : Z ≤ initialSubspace e (3 * mz + 2) :=
      unitWeight_cyclicSpan_le_initialSubspace_three_mul_add_two hZ_eq hz_init
    have hx_init_k : x ∈ initialSubspace e (3 * j + 1) := by
      simpa [show k = 3 * j + 1 by omega] using hMk hx
    have hinit_le : initialSubspace e (3 * mz + 2) ≤ M :=
      unitWeight_initialSubspace_two_mod_three_le e hmz_le (by omega) hM hx
        (initialSubspace_mono e (by omega) hx_init_k) (hWM hyW) (hW_nil' y hyW)
        (hZW.trans hWM hzZ) hz_nil' htri
    have hspanB : Submodule.span ℂ
        {e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} =
        initialSubspace e (3 * mz + 2) := by
      rw [← initialSubspace_eq_span_int_le e (by omega)]; congr 1; omega
    refine three_part_span_eq_of_bounds e hM hx (hWM hyW) hx_nil (hW_nil' y hyW) hM_sup
      (fun i hi ↦ hinit_le (basis_mem_initialSubspace e (by omega))) ?_ ?_ ?_
    · rw [hspanB]; exact hZ_init
    · intro m hm _
      rw [hspanB]
      have hm_sub : ((B ^ 3) ^ m) x ∈ initialSubspace e (3 * j + 1 - 3 * m) := by
        rw [← pow_mul]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hx_init_k
      exact initialSubspace_mono e (by omega) hm_sub
    · intro m hm _
      rw [hspanB]
      have hm_sub : ((B ^ 3) ^ m) y ∈ initialSubspace e (3 * my + 2 - 3 * m) := by
        rw [← pow_mul]
        exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e
          isPosBoundedWeight_unitWeight (by omega) hy_init
      exact initialSubspace_mono e (by omega) hm_sub

/-- Sharp conditional theorem for the third structural form (when `(n + p) % 3 = 1` and
`2 * r ≤ p`) for arbitrary positive bounded weights `w`. -/
theorem nonCyclic_invt_adjoint_cube_clause_three {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    (ht : ((n : ℤ) + p).toNat % 3 = 1)
    {x : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0)
    {W : Submodule ℂ H} (hW_inv : ∀ v ∈ W, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ W)
    (hW_sup : cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x ⊔ W = M)
    (hW_disj : Disjoint (cyclicSpan (((forwardWeightedShift e w hw)†) ^ 3) x) W)
    {r : ℕ} (hr : 2 * (r : ℤ) ≤ p) {y : H} (hyW : y ∈ W)
    (hW_nil : ∀ v ∈ W,
      ((((forwardWeightedShift e w hw)†) ^ 3) ^
        (((n : ℤ) + p).toNat / 3 - 1 - r + 1)) v = 0)
    (hli : LinearIndependent ℂ
      ![((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3)) x,
        ((((forwardWeightedShift e w hw)†) ^ 3) ^ (((n : ℤ) + p).toNat / 3 - 1 - r)) y]) :
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {((((forwardWeightedShift e w hw)†) ^ 3) ^ m) y |
          (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ) - 1)}) := by
  let k : ℕ := ((n : ℤ) + p).toNat
  let X := weightScalingCLE e w hw k
  let M' : Submodule ℂ H := M.map X.toLinearMap
  let W' : Submodule ℂ H := W.map X.toLinearMap
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have hWM : W ≤ M := le_sup_right.trans_eq hW_sup
  have hx'M' : X x ∈ M' := Submodule.mem_map_of_mem hx
  obtain ⟨hp', hx'_ne⟩ := isLeast_map_weightScalingCLE e hw hp hx hx_ne
  have hW'_sup : cyclicSpan
      (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) (X x) ⊔ W' =
      M' := by
    rw [← map_cyclicSpan_weightScalingCLE e hw (hMk hx) 3, ← Submodule.map_sup, hW_sup]
  have hW'_disj : Disjoint
      (cyclicSpan
        (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) (X x)) W' := by
    rw [← map_cyclicSpan_weightScalingCLE e hw (hMk hx) 3, disjoint_iff,
      ← Submodule.map_inf _ X.injective, hW_disj.eq_bot, Submodule.map_bot]
  have hW'_nil : ∀ v ∈ W',
      ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^
        (k / 3 - 1 - r + 1)) v = 0 := by
    rintro _ ⟨u, huW, rfl⟩
    change ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ 3) ^ _)
      (weightScalingCLE e w hw k u) = 0
    rw [weightScalingCLE_adjoint_cube_pow e hw (hMk (hWM huW)), hW_nil u huW, map_zero]
  refine three_part_span_eq_of_map_weightScalingCLE e hw (hMk hx) (hMk (hWM hyW)) _ _ _ ?_
  exact unitWeight_clause_three
    ((LinearEquiv.finrank_map_eq X.toLinearEquiv M).trans hdim)
    (mt (isCyclicSubspace_iff_map_weightScalingCLE e hw hMk 3).mpr hnc)
    ((invt_adjoint_pow_iff_map_weightScalingCLE e hw hMk 3).mp hM)
    hp' ht hx'M' hx'_ne
    ((invt_adjoint_pow_iff_map_weightScalingCLE e hw (hWM.trans hMk) 3).mp hW_inv)
    hW'_sup hW'_disj hr (Submodule.mem_map_of_mem hyW) hW'_nil
    (linearIndependent_pair_weightScalingCLE e hw (hMk hx) (hMk (hWM hyW)) hli)

/-! ### 3. Unconditional Three-Form Classification (Theorem 2.8 & Remark 2.9) -/

omit [CompleteSpace H] in
/-- The three structural spanning forms for a non-cyclic `n`-dimensional
`((T†) ^ 3)`-invariant subspace `M` with least offset `p : ℤ` and witness `x ∈ M`. -/
def AdjointCubeThreeFormClassification (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H)
    (M : Submodule ℂ H) (n : ℕ) (p : ℤ) (x : H) : Prop :=
  (∃ y ∈ M,
    M = Submodule.span ℂ
      ({(A ^ m) x | (m : ℕ) (_ : m ≤ ((n : ℤ) + p).toNat / 3)} ∪
        {(A ^ m) y | (m : ℕ) (_ : m ≤ n - ((n : ℤ) + p).toNat / 3 - 2)})) ∨
  (∃ (r : ℕ) (y : H), 2 * (r : ℤ) ≤ p + 1 ∧
    (((n : ℤ) + p).toNat % 3 = 1 → r = 0) ∧ y ∈ M ∧
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} ∪
        {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ))})) ∨
  (∃ (r : ℕ) (y : H), ((n : ℤ) + p).toNat % 3 = 1 ∧ 2 * (r : ℤ) ≤ p ∧ y ∈ M ∧
    M = Submodule.span ℂ
      ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} ∪
        {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
        {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ) - 1)}))

omit [CompleteSpace H] in
lemma adjointCubeThreeFormClassification_def (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H)
    (M : Submodule ℂ H) (n : ℕ) (p : ℤ) (x : H) :
    AdjointCubeThreeFormClassification e A M n p x =
      ((∃ y ∈ M,
        M = Submodule.span ℂ
          ({(A ^ m) x | (m : ℕ) (_ : m ≤ ((n : ℤ) + p).toNat / 3)} ∪
            {(A ^ m) y | (m : ℕ) (_ : m ≤ n - ((n : ℤ) + p).toNat / 3 - 2)})) ∨
      (∃ (r : ℕ) (y : H), 2 * (r : ℤ) ≤ p + 1 ∧
        (((n : ℤ) + p).toNat % 3 = 1 → r = 0) ∧ y ∈ M ∧
        M = Submodule.span ℂ
          ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} ∪
            {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
            {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ))})) ∨
      (∃ (r : ℕ) (y : H), ((n : ℤ) + p).toNat % 3 = 1 ∧ 2 * (r : ℤ) ≤ p ∧ y ∈ M ∧
        M = Submodule.span ℂ
          ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} ∪
            {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
            {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ) - 1)}))) := by rfl

omit [CompleteSpace H] in
@[simp, grind =] theorem adjointCubeThreeFormClassification_iff (e : HilbertBasis ℕ ℂ H)
    (A : H →L[ℂ] H) (M : Submodule ℂ H) (n : ℕ) (p : ℤ) (x : H) :
    AdjointCubeThreeFormClassification e A M n p x ↔
      ((∃ y ∈ M,
        M = Submodule.span ℂ
          ({(A ^ m) x | (m : ℕ) (_ : m ≤ ((n : ℤ) + p).toNat / 3)} ∪
            {(A ^ m) y | (m : ℕ) (_ : m ≤ n - ((n : ℤ) + p).toNat / 3 - 2)})) ∨
      (∃ (r : ℕ) (y : H), 2 * (r : ℤ) ≤ p + 1 ∧
        (((n : ℤ) + p).toNat % 3 = 1 → r = 0) ∧ y ∈ M ∧
        M = Submodule.span ℂ
          ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 3 + 3 * (r : ℤ))} ∪
            {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
            {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ))})) ∨
      (∃ (r : ℕ) (y : H), ((n : ℤ) + p).toNat % 3 = 1 ∧ 2 * (r : ℤ) ≤ p ∧ y ∈ M ∧
        M = Submodule.span ℂ
          ({e i | (i : ℕ) (_ : (i : ℤ) ≤ (n : ℤ) - 2 * p - 2 + 3 * (r : ℤ))} ∪
            {(A ^ m) x | (m : ℕ) (_ : (m : ℤ) ≤ p - (r : ℤ))} ∪
            {(A ^ m) y | (m : ℕ) (_ : (m : ℤ) ≤ p - 2 * (r : ℤ) - 1)}))) := by rfl

/-- Unconditional three-form classification for any positive bounded weight `w` and any
`n`-dimensional non-cyclic `((T†) ^ 3)`-invariant subspace `M` with given least offset `p : ℤ`
(`M ≤ initialSubspace e (n + p).toNat`) and witness `x ∈ M` with
`⟪e (n + p).toNat, x⟫_ℂ ≠ 0`. -/
theorem nonCyclic_invt_adjoint_cube_classification_of_isLeast {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {M : Submodule ℂ H} {n : ℕ} {p : ℤ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M)
    (hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p)
    {x : H} (hx : x ∈ M) (hx_ne : ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0) :
    AdjointCubeThreeFormClassification e (((forwardWeightedShift e w hw)†) ^ 3) M n p x := by
  classical
  let B := (forwardWeightedShift e w hw)†
  let A : H →L[ℂ] H := B ^ 3
  let k : ℕ := ((n : ℤ) + p).toNat
  let j : ℕ := k / 3
  have hp0 : 0 ≤ (n : ℤ) + p := hp.1.1
  have hMk : M ≤ initialSubspace e k := hp.1.2
  have _ : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk
  obtain ⟨hk_lo, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hMk
    ⟨x, hx, hx_ne⟩ hM).mp hnc
  have hj2 : j + 2 ≤ n := by omega
  obtain ⟨hx_top_ne, hx_nil, _, hcyc_x_dim⟩ :=
    finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace e hw (by decide : 1 ≤ 3) (hMk hx) hx_ne
  have hM_nil : ∀ v ∈ M, (A ^ (j + 1)) v = 0 := fun v hv ↦ by
    change ((B ^ 3) ^ (j + 1)) v = 0
    rw [← pow_mul]
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw
      (by omega) (hMk hv)
  obtain ⟨W, hWM, hW_inv, hW_sup, hW_disj, hW_dim⟩ :=
    exists_invt_compl_of_pow_succ_eq_zero hM hM_nil hx hx_top_ne
  have _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (hWM.trans hMk)
  have hW_dim' : Module.finrank ℂ W = n - j - 1 := by rw [hW_dim, hdim]; omega
  have hW_ne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW_dim'; omega
  by_cases h1 : ∃ y ∈ W, (A ^ (n - j - 2)) y ≠ 0
  · obtain ⟨y, hyW, hy_ne⟩ := h1
    have hy_nil : (A ^ (n - j - 1)) y = 0 := by
      by_contra hne
      have hex : ∃ m : ℕ, (A ^ (m + 1)) y = 0 := ⟨j, hM_nil y (hWM hyW)⟩
      let m := Nat.find hex
      have hm_nil : (A ^ (m + 1)) y = 0 := Nat.find_spec hex
      have hm_ne : (A ^ m) y ≠ 0 := by
        rcases hm_eq : m with _ | m'
        · intro h0
          exact hne (pow_apply_eq_zero_of_le_clm A (n := 0) (by omega) h0)
        · exact Nat.find_min hex
            (show m' < Nat.find hex by rw [show Nat.find hex = m' + 1 from hm_eq]; omega)
      have hm_ge : n - j - 1 ≤ m := by
        by_contra hlt
        exact hne (pow_apply_eq_zero_of_le_clm A (n := m + 1) (by omega) hm_nil)
      have hli_y := linearIndependent_clm_pow_of_pow_pred_ne_zero A (Nat.le_add_left 1 m)
        (by simpa using hm_ne) hm_nil
      let f : Fin (m + 1) → W := fun i ↦ ⟨(A ^ (i : ℕ)) y, pow_mem_of_invt hW_inv hyW i⟩
      have hf_li : LinearIndependent ℂ f := LinearIndependent.of_comp W.subtype hli_y
      have hcard := hf_li.fintype_card_le_finrank
      rw [Fintype.card_fin, hW_dim'] at hcard; omega
    have hli : LinearIndependent ℂ ![(A ^ j) x, (A ^ (n - j - 2)) y] :=
      linearIndependent_pair_of_disjoint hW_disj (pow_apply_mem_cyclicSpan A x j) hx_top_ne
        (pow_mem_of_invt hW_inv hyW _) hy_ne
    exact Or.inl ⟨y, hWM hyW,
      nonCyclic_invt_adjoint_cube_clause_one hw hdim hnc hM hp hx hx_ne (hWM hyW) hy_nil hli⟩
  · push Not at h1
    let F : Finset ℕ := (Finset.range (j + 1)).filter fun m ↦ ∃ v ∈ W, (A ^ m) v ≠ 0
    have hFne : F.Nonempty := by
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ j), v, hvW, by simpa⟩⟩
    let my : ℕ := F.max' hFne
    obtain ⟨hmy_range, y, hyW, hy_ne⟩ := Finset.mem_filter.mp (F.max'_mem hFne)
    have hmy_le_j : my ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hmy_range)
    have hW_nil : ∀ v ∈ W, (A ^ (my + 1)) v = 0 := fun v hvW ↦ by
      by_cases hmj : my + 1 ≤ j
      · by_contra hne
        have hmem : my + 1 ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmj), v, hvW, hne⟩
        have hle := F.le_max' (my + 1) hmem
        omega
      · rw [show my = j by omega]
        exact hM_nil v (hWM hvW)
    have hmy_lt : my < n - j - 2 := by
      by_contra hge
      exact hy_ne (pow_apply_eq_zero_of_le_clm A (n := n - j - 2) (by omega) (h1 y hyW))
    have hli : LinearIndependent ℂ ![(A ^ j) x, (A ^ my) y] :=
      linearIndependent_pair_of_disjoint hW_disj (pow_apply_mem_cyclicSpan A x j) hx_top_ne
        (pow_mem_of_invt hW_inv hyW my) hy_ne
    obtain ⟨Z, hZW, hZ_inv, hZ_sup, hZ_disj, hZ_dim⟩ :=
      exists_invt_compl_of_pow_succ_eq_zero hW_inv hW_nil hyW hy_ne
    have _ : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (hZW.trans (hWM.trans hMk))
    have hZ_dim' : Module.finrank ℂ Z = n - j - my - 2 := by rw [hZ_dim, hW_dim']; omega
    have hZ_ne : Z ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hZ_dim'; omega
    obtain ⟨_, _, _, _, _, hmz_le, _⟩ :=
      exists_cyclic_third_summand hw hMk hWM hZW hZ_ne hW_inv hZ_inv
        hx_top_ne hx_nil hW_disj hyW hy_ne hW_nil hZ_disj
    have h2my : n - j - my - 3 ≤ my := by omega
    rcases Nat.mod_lt k (by decide : 0 < 3) with hmod
    have hmod_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod_cases with ht0 | ht1 | ht2
    · have hmy_lt_j : my < j := by
        by_contra hge
        have hmy_eq : my = j := by omega
        have hx_init : (A ^ j) x ∈ initialSubspace e 0 := by
          change ((B ^ 3) ^ j) x ∈ initialSubspace e 0
          rw [← pow_mul, show (0 : ℕ) = k - 3 * j by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw (by omega) (hMk hx)
        have hy_init : (A ^ j) y ∈ initialSubspace e 0 := by
          change ((B ^ 3) ^ j) y ∈ initialSubspace e 0
          rw [← pow_mul, show (0 : ℕ) = k - 3 * j by omega]
          exact adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub e hw (by omega)
            (hMk (hWM hyW))
        let q : Fin 2 → initialSubspace e 0 := fun l ↦
          if l = 0 then ⟨(A ^ j) x, hx_init⟩ else ⟨(A ^ j) y, hy_init⟩
        have hq_li : LinearIndependent ℂ q := by
          apply LinearIndependent.of_comp (initialSubspace e 0).subtype
          have hli_j : LinearIndependent ℂ ![(A ^ j) x, (A ^ j) y] := by
            have h := hli
            rw [hmy_eq] at h
            exact h
          convert hli_j using 1
          ext l; fin_cases l <;> rfl
        have hcard := hq_li.fintype_card_le_finrank
        rw [Fintype.card_fin, finrank_initialSubspace] at hcard
        omega
      let r : ℕ := j - 1 - my
      have hmy_eq : my = (if k % 3 = 0 then j - 1 - r else j - r) := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]; omega
      have hr : 2 * (r : ℤ) ≤ p + 1 := by omega
      exact Or.inr (Or.inl ⟨r, y, hr, fun h1' ↦ by omega, hWM hyW,
        nonCyclic_invt_adjoint_cube_clause_two hw hdim hnc hM hp (Or.inl ht0) hx hx_ne
          hW_inv hW_sup hW_disj hr hyW (hmy_eq ▸ hW_nil) (hmy_eq ▸ hli)⟩)
    · by_cases hmy_eq : my = j
      · have hr0 : 2 * ((0 : ℕ) : ℤ) ≤ p + 1 := by omega
        refine Or.inr (Or.inl ⟨0, y, hr0, fun _ ↦ rfl, hWM hyW, ?_⟩)
        have hli_j : LinearIndependent ℂ ![(A ^ j) x, (A ^ j) y] := by
          have h := hli
          rw [hmy_eq] at h
          exact h
        simpa using nonCyclic_invt_adjoint_cube_clause_two_mod_one hw hdim hnc hM hp ht1
          hx hx_ne (hWM hyW) hli_j
      · have hmy_lt_j : my < j := by omega
        let r : ℕ := j - 1 - my
        have hmy_eq' : my = j - 1 - r := by omega
        have hr : 2 * (r : ℤ) ≤ p := by omega
        exact Or.inr (Or.inr ⟨r, y, ht1, hr, hWM hyW,
          nonCyclic_invt_adjoint_cube_clause_three hw hdim hnc hM hp ht1 hx hx_ne
            hW_inv hW_sup hW_disj hr hyW (hmy_eq' ▸ hW_nil) (hmy_eq' ▸ hli)⟩)
    · let r : ℕ := j - my
      have hmy_eq : my = (if k % 3 = 0 then j - 1 - r else j - r) := by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; omega
      have hr : 2 * (r : ℤ) ≤ p + 1 := by omega
      exact Or.inr (Or.inl ⟨r, y, hr, fun h1' ↦ by omega, hWM hyW,
        nonCyclic_invt_adjoint_cube_clause_two hw hdim hnc hM hp (Or.inr ht2) hx hx_ne
          hW_inv hW_sup hW_disj hr hyW (hmy_eq ▸ hW_nil) (hmy_eq ▸ hli)⟩)

/-- Unconditional three-form classification for any positive bounded weight `w` and any
`n`-dimensional non-cyclic `((T†) ^ 3)`-invariant subspace `M` contained in some
`initialSubspace e k₀`. -/
theorem exists_nonCyclic_invt_adjoint_cube_classification_of_le {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {k₀ n : ℕ} {M : Submodule ℂ H}
    (hMk₀ : M ≤ initialSubspace e k₀) (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ∃ (p : ℤ) (x : H), -1 ≤ p ∧ p ≤ 2 * (n : ℤ) - 4 ∧
      IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p ∧
      x ∈ M ∧ ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0 ∧
      AdjointCubeThreeFormClassification e (((forwardWeightedShift e w hw)†) ^ 3) M n p x := by
  classical
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    apply hnc; rw [hbot, isCyclicSubspace_iff]
    refine ⟨0, Submodule.zero_mem ⊥, le_antisymm ?_ bot_le⟩
    rw [cyclicSpan_def, Submodule.span_le]; rintro _ ⟨m, rfl⟩; simp
  have hex : ∃ k : ℕ, M ≤ initialSubspace e k := ⟨k₀, hMk₀⟩
  let k := Nat.find hex
  have hk_le : M ≤ initialSubspace e k := Nat.find_spec hex
  have hk_min : ∀ k' < k, ¬ M ≤ initialSubspace e k' := fun k' hk' ↦ Nat.find_min hex hk'
  obtain ⟨x, hxM, hx_ne⟩ :=
    (minimal_initialSubspace_iff_exists_inner_ne_zero e hM_ne hk_le).mp hk_min
  obtain ⟨hk_lo, hk_hi⟩ := (not_isCyclicSubspace_adjoint_cube_iff_of_minimal hw hdim hk_le
    ⟨x, hxM, hx_ne⟩ hM).mp hnc
  let p : ℤ := (k : ℤ) - (n : ℤ)
  have hnp : ((n : ℤ) + p).toNat = k := by rw [show (n : ℤ) + p = k by omega, Int.toNat_natCast]
  have hp : IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p :=
    (isLeast_offset_iff_exists_inner_ne_zero e hM_ne).mpr
      ⟨by omega, by rwa [hnp], x, hxM, by rwa [hnp]⟩
  exact ⟨p, x, by omega, by omega, hp, hxM, by rwa [hnp],
    nonCyclic_invt_adjoint_cube_classification_of_isLeast hw hdim hnc hM hp hxM (by rwa [hnp])⟩

/-- Complete unconditional three-form classification for any unicellular forward weighted shift
`T = forwardWeightedShift e w hw` and any `n`-dimensional non-cyclic `((T†) ^ 3)`-invariant
subspace `M`. -/
theorem exists_nonCyclic_invt_adjoint_cube_classification {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw))
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] {n : ℕ}
    (hdim : Module.finrank ℂ M = n)
    (hnc : ¬ IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ 3) M)
    (hM : ∀ v ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) v ∈ M) :
    ∃ (p : ℤ) (x : H), -1 ≤ p ∧ p ≤ 2 * (n : ℤ) - 4 ∧
      IsLeast {q : ℤ | 0 ≤ (n : ℤ) + q ∧ M ≤ initialSubspace e ((n : ℤ) + q).toNat} p ∧
      x ∈ M ∧ ⟪e ((n : ℤ) + p).toNat, x⟫_ℂ ≠ 0 ∧
      AdjointCubeThreeFormClassification e (((forwardWeightedShift e w hw)†) ^ 3) M n p x := by
  obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni (by decide : 1 ≤ 3) hM
  exact exists_nonCyclic_invt_adjoint_cube_classification_of_le hw hk₀ hdim hnc hM

/-! ### 4. Counterexample to Unguarded Clause (1) on Donoghue's Shift -/

/-- Explicit 5-dimensional counterexample on Donoghue's shift (`donoghueWeight`) showing that
Clause (1) fails without the nilpotency guard `(((T†) ^ 3) ^ (n - j - 1)) y = 0`:
`M = span {e 0, e 3, e 6, e 1, e 2}` is 5-dimensional, non-cyclic, and `((T†) ^ 3)`-invariant
with least offset `p = 1` (`n + p = 6`, `j = 2`, `t = 0`); `x = e 6` and `y = e 6 + e 1` lie in `M`
with `⟪e 6, x⟫_ℂ ≠ 0` and `![(((T†) ^ 3) ^ 2) x, (((T†) ^ 3) ^ 1) y]` linearly independent, yet
the 4-generator span of Clause (1) has dimension `≤ 4` and omits `e 2 ∈ M`. -/
theorem counterexample_unguarded_adjoint_cube_clause_one (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    let A : H →L[ℂ] H := (T†) ^ 3
    let M : Submodule ℂ H := Submodule.span ℂ {e 0, e 3, e 6, e 1, e 2}
    let x : H := e 6
    let y : H := e 6 + e 1
    let S : Submodule ℂ H := Submodule.span ℂ
      ({(A ^ m) x | (m : ℕ) (_ : m ≤ 2)} ∪ {(A ^ m) y | (m : ℕ) (_ : m ≤ 1)})
    Module.finrank ℂ M = 5 ∧
      ¬ IsCyclicSubspace A M ∧
      (∀ v ∈ M, A v ∈ M) ∧
      IsLeast {q : ℤ | 0 ≤ (5 : ℤ) + q ∧ M ≤ initialSubspace e ((5 : ℤ) + q).toNat} 1 ∧
      x ∈ M ∧
      ⟪e ((5 : ℤ) + 1).toNat, x⟫_ℂ ≠ 0 ∧
      y ∈ M ∧
      LinearIndependent ℂ ![(A ^ 2) x, (A ^ 1) y] ∧
      Module.finrank ℂ S ≤ 4 ∧
      e 2 ∈ M ∧
      e 2 ∉ S ∧
      M ≠ S := by
  let B := (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight)†
  let A : H →L[ℂ] H := B ^ 3
  let M : Submodule ℂ H := Submodule.span ℂ {e 0, e 3, e 6, e 1, e 2}
  let x : H := e 6
  let y : H := e 6 + e 1
  let S : Submodule ℂ H := Submodule.span ℂ
    ({(A ^ m) x | (m : ℕ) (_ : m ≤ 2)} ∪ {(A ^ m) y | (m : ℕ) (_ : m ≤ 1)})
  have he0M : e 0 ∈ M := Submodule.subset_span (by simp)
  have he3M : e 3 ∈ M := Submodule.subset_span (by simp)
  have he6M : e 6 ∈ M := Submodule.subset_span (by simp)
  have he1M : e 1 ∈ M := Submodule.subset_span (by simp)
  have he2M : e 2 ∈ M := Submodule.subset_span (by simp)
  have hM_le : M ≤ initialSubspace e 6 := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> exact basis_mem_initialSubspace e (by decide)
  have hM_dim : Module.finrank ℂ M = 5 := by
    let idx : Fin 5 → ℕ := ![0, 3, 6, 1, 2]
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp [idx] at heq ⊢
    have hv_li : LinearIndependent ℂ (fun i : Fin 5 ↦ e (idx i)) :=
      e.orthonormal.linearIndependent.comp idx hidx_inj
    have hM_eq : M = Submodule.span ℂ (Set.range fun i : Fin 5 ↦ e (idx i)) := by
      dsimp only [M]; congr 1; ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [idx]
    rw [hM_eq, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hM_inv : ∀ v ∈ M, A v ∈ M := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · change (B ^ 3) (e 0) ∈ M
        rw [adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
          (by decide)]
        exact Submodule.zero_mem M
      · change (B ^ 3) (e 3) ∈ M
        rw [adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
          (by decide)]
        exact Submodule.smul_mem M _ he0M
      · change (B ^ 3) (e 6) ∈ M
        rw [adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
          (by decide)]
        exact Submodule.smul_mem M _ he3M
      · change (B ^ 3) (e 1) ∈ M
        rw [adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
          (by decide)]
        exact Submodule.zero_mem M
      · change (B ^ 3) (e 2) ∈ M
        rw [adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
          (by decide)]
        exact Submodule.zero_mem M
    | zero => rw [map_zero]; exact Submodule.zero_mem M
    | add u w _ _ ihu ihw => rw [map_add]; exact add_mem ihu ihw
    | smul c u _ ihu => rw [map_smul]; exact Submodule.smul_mem M c ihu
  have hxM : x ∈ M := he6M
  have hyM : y ∈ M := add_mem he6M he1M
  have hx_ne : ⟪e ((5 : ℤ) + 1).toNat, x⟫_ℂ ≠ 0 := by
    change ⟪e 6, e 6⟫_ℂ ≠ 0
    rw [orthonormal_iff_ite.mp e.orthonormal 6 6]; simp
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    have h0 := e.orthonormal.ne_zero 0
    exact h0 ((Submodule.mem_bot ℂ).mp (hbot ▸ he0M))
  have hp : IsLeast {q : ℤ | 0 ≤ (5 : ℤ) + q ∧ M ≤ initialSubspace e ((5 : ℤ) + q).toNat} 1 :=
    (isLeast_offset_iff_exists_inner_ne_zero e hM_ne).mpr
      ⟨by decide, by simpa using hM_le, x, hxM, hx_ne⟩
  have hnc : ¬ IsCyclicSubspace A M := by
    rw [not_isCyclicSubspace_adjoint_cube_iff_of_minimal isPosBoundedWeight_donoghueWeight
      hM_dim hM_le ⟨x, hxM, by simpa using hx_ne⟩ hM_inv]
    omega
  have hA0x : (A ^ 0) x = e 6 := by simp [x]
  have hA1x : (A ^ 1) x = (weightProd donoghueWeight 3 6 : ℂ) • e 3 := by
    change (B ^ 3) (e 6) = _
    rw [adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
      (by decide)]
  have hA2x : (A ^ 2) x = (weightProd donoghueWeight 0 6 : ℂ) • e 0 := by
    change ((B ^ 3) ^ 2) (e 6) = _
    rw [← pow_mul, adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
      (by decide)]
  have hA0y : (A ^ 0) y = e 6 + e 1 := by simp [y]
  have hA1y : (A ^ 1) y = (weightProd donoghueWeight 3 6 : ℂ) • e 3 := by
    change (B ^ 3) (e 6 + e 1) = _
    rw [map_add, adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
      (by decide), adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
      (by decide), add_zero]
  have hc06_ne : (weightProd donoghueWeight 0 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weightProd_ne_zero isPosBoundedWeight_donoghueWeight.pos 0 6)
  have hc36_ne : (weightProd donoghueWeight 3 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weightProd_ne_zero isPosBoundedWeight_donoghueWeight.pos 3 6)
  have hli : LinearIndependent ℂ ![(A ^ 2) x, (A ^ 1) y] := by
    rw [linearIndependent_pair_iff, hA2x, hA1y]
    intro a b hab
    have horth := orthonormal_iff_ite.mp e.orthonormal
    have h0 := congrArg (fun v ↦ ⟪e 0, v⟫_ℂ) hab
    have h3 := congrArg (fun v ↦ ⟪e 3, v⟫_ℂ) hab
    have horth00 : ⟪e 0, e 0⟫_ℂ = 1 := by rw [horth]; simp
    have horth03 : ⟪e 0, e 3⟫_ℂ = 0 := by rw [horth]; simp
    have horth30 : ⟪e 3, e 0⟫_ℂ = 0 := by rw [horth]; simp
    have horth33 : ⟪e 3, e 3⟫_ℂ = 1 := by rw [horth]; simp
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      horth00, horth03, horth30, horth33, mul_one, mul_zero, add_zero, zero_add] at h0 h3
    exact ⟨(mul_eq_zero.mp h0).resolve_right hc06_ne,
      (mul_eq_zero.mp h3).resolve_right hc36_ne⟩
  let S₄ : Submodule ℂ H := Submodule.span ℂ {e 0, e 3, e 6, e 1}
  have hS_le : S ≤ S₄ := by
    rw [Submodule.span_le]
    rintro z (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · interval_cases m
      · rw [hA0x]; exact Submodule.subset_span (by simp)
      · rw [hA1x]; exact Submodule.smul_mem S₄ _ (Submodule.subset_span (by simp))
      · rw [hA2x]; exact Submodule.smul_mem S₄ _ (Submodule.subset_span (by simp))
    · interval_cases m
      · rw [hA0y]; exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      · rw [hA1y]; exact Submodule.smul_mem S₄ _ (Submodule.subset_span (by simp))
  have _ : FiniteDimensional ℂ S₄ := by
    rw [show S₄ = Submodule.span ℂ (Set.range ![e 0, e 3, e 6, e 1]) by
      dsimp only [S₄]; congr 1; ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
        exact ⟨2, rfl⟩; exact ⟨3, rfl⟩], fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hS_dim : Module.finrank ℂ S ≤ 4 := by
    have hS₄_dim : Module.finrank ℂ S₄ ≤ 4 := by
      let Φ : (Fin 4 → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ ![e 0, e 3, e 6, e 1]
      have hle := Φ.finrank_range_le
      rw [Fintype.range_linearCombination ℂ ![e 0, e 3, e 6, e 1], Module.finrank_fin_fun] at hle
      have hS₄_eq : S₄ = Submodule.span ℂ (Set.range ![e 0, e 3, e 6, e 1]) := by
        dsimp only [S₄]; congr 1; ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
          exact ⟨2, rfl⟩; exact ⟨3, rfl⟩], fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
      rwa [← hS₄_eq] at hle
    exact (Submodule.finrank_mono hS_le).trans hS₄_dim
  have he2_notMem : e 2 ∉ S := fun he2S ↦ by
    have horth := orthonormal_iff_ite.mp e.orthonormal
    have hinner : ∀ v ∈ S₄, ⟪e 2, v⟫_ℂ = 0 := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl | rfl | rfl <;> simp [horth]
      | zero => exact inner_zero_right _
      | add u w _ _ ihu ihw => rw [inner_add_right, ihu, ihw, add_zero]
      | smul c u _ ihu => rw [inner_smul_right, ihu, mul_zero]
    have h0 := hinner (e 2) (hS_le he2S)
    rw [horth 2 2] at h0; simp at h0
  have hM_ne_S : M ≠ S := fun heq ↦ he2_notMem (heq ▸ he2M)
  exact ⟨hM_dim, hnc, hM_inv, hp, hxM, hx_ne, hyM, hli, hS_dim, he2M, he2_notMem, hM_ne_S⟩

end Classification

end Papers.arxiv_2205_00252
