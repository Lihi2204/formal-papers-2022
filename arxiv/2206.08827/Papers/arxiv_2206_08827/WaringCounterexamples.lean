module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad, "The
   image of polynomials and Waring type problems on upper triangular matrix algebras",
   arXiv:2206.08827, https://arxiv.org/abs/2206.08827, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08827.WaringDefs

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Counterexamples to Intermediate Proof Steps in Waring-Type Problems

Counterexamples witnessing two intermediate proof-step discrepancies in `sec_waring.tex` of
`Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on upper triangular
matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), proved under
standard Lean axioms and scoped strictly inside `namespace Papers.arxiv_2206_08827`:

- `waring_proof_step_spillover_counterexample`: refutes the intermediate claim $p(u^{(1)}) = X_1$
  for $m = 7, t = 3$ using $p = [x_0, x_1][x_1, x_2][x_2, x_0]$, showing that whenever
  $(p(u))_{0, 3} \neq 0$, the spillover entry $(p(u))_{1, 4}$ is also nonzero.
- `waring_order_two_case3_counterexample`: refutes the unswapped order-$2$ Case 3 matrix ansatz on
  $T_3(K)$ using $p = [x_0, x_2][x_1, x_3]$, showing that $(p(u))_{0, 2}$ is independent of
  $(u_0)_{1, 2}$ and $(u_0)_{0, 2}$.

## Main declarations

- `Papers.arxiv_2206_08827.waring_proof_step_spillover_counterexample`
- `Papers.arxiv_2206_08827.waring_order_two_case3_counterexample`

## Source correspondence

- `sec_waring.tex` (lines 496–537 and 639–680): `waring_proof_step_spillover_counterexample`.
- `sec_waring.tex` (lines 698–709): `waring_order_two_case3_counterexample`.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

section Counterexamples

variable {K : Type*} [Field K]

private lemma comm_mul_three_entry {m : ℕ} {A B C : UpperTriangularAlg K m}
    (hA : A ∈ Matrix.upperTriangularFilter K m 0)
    (hB : B ∈ Matrix.upperTriangularFilter K m 0)
    (hC : C ∈ Matrix.upperTriangularFilter K m 0)
    {a : Fin m} (ha : a.val + 3 < m) :
    ((A * B * C : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)
        a ⟨a.val + 3, ha⟩ =
      (A : Matrix (Fin m) (Fin m) K) a ⟨a.val + 1, by omega⟩ *
      (B : Matrix (Fin m) (Fin m) K) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ *
      (C : Matrix (Fin m) (Fin m) K) ⟨a.val + 2, by omega⟩ ⟨a.val + 3, ha⟩ := by
  have hA0 := Matrix.mem_upperTriangularFilter_iff.mp hA
  have hB0 := Matrix.mem_upperTriangularFilter_iff.mp hB
  have hC0 := Matrix.mem_upperTriangularFilter_iff.mp hC
  simp only [MulMemClass.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨a.val + 2, by omega⟩ : Fin m)]
  · congr 1
    rw [Finset.sum_eq_single (⟨a.val + 1, by omega⟩ : Fin m)]
    · intro k _ hk
      by_cases h1 : k.val ≤ a.val
      · rw [hA0 a k (by omega), zero_mul]
      · have h2 : a.val + 2 ≤ k.val := by
          have hne : k.val ≠ a.val + 1 := fun h ↦ hk (Fin.ext h)
          omega
        rw [hB0 k ⟨a.val + 2, by omega⟩ (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    by_cases h1 : c.val ≤ a.val + 1
    · have hzero : ∑ k : Fin m, (A : Matrix (Fin m) (Fin m) K) a k *
          (B : Matrix (Fin m) (Fin m) K) k c = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k.val ≤ a.val
          · rw [hA0 a k (by omega), zero_mul]
          · rw [hB0 k c (by omega), mul_zero]
      rw [hzero, zero_mul]
    · have h2 : a.val + 3 ≤ c.val := by
        have hne : c.val ≠ a.val + 2 := fun h ↦ hc (Fin.ext h)
        omega
      rw [hC0 c ⟨a.val + 3, ha⟩ (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma comm_entry_succ {m : ℕ} (U V : UpperTriangularAlg K m) {a : Fin m}
    (ha : a.val + 1 < m) :
    ((U * V - V * U : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)
        a ⟨a.val + 1, ha⟩ =
      ((U : Matrix (Fin m) (Fin m) K) a a -
        (U : Matrix (Fin m) (Fin m) K) ⟨a.val + 1, ha⟩ ⟨a.val + 1, ha⟩) *
        (V : Matrix (Fin m) (Fin m) K) a ⟨a.val + 1, ha⟩ +
      ((V : Matrix (Fin m) (Fin m) K) ⟨a.val + 1, ha⟩ ⟨a.val + 1, ha⟩ -
        (V : Matrix (Fin m) (Fin m) K) a a) *
        (U : Matrix (Fin m) (Fin m) K) a ⟨a.val + 1, ha⟩ := by
  let b : Fin m := ⟨a.val + 1, ha⟩
  have hprod : ∀ X Y : UpperTriangularAlg K m,
      ((X * Y : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K) a b =
        (X : Matrix (Fin m) (Fin m) K) a a * (Y : Matrix (Fin m) (Fin m) K) a b +
        (X : Matrix (Fin m) (Fin m) K) a b * (Y : Matrix (Fin m) (Fin m) K) b b := by
    intro X Y
    rw [MulMemClass.coe_mul, Matrix.mul_apply]
    have hsub : ∑ k ∈ ({a, b} : Finset (Fin m)),
        (X : Matrix (Fin m) (Fin m) K) a k * (Y : Matrix (Fin m) (Fin m) K) k b =
        ∑ k : Fin m,
          (X : Matrix (Fin m) (Fin m) K) a k * (Y : Matrix (Fin m) (Fin m) K) k b := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases lt_or_gt_of_ne hk.1 with hka | hak
      · rw [Matrix.mem_blockTriangularSubalgebra.mp X.2 hka, zero_mul]
      · have hbk : b < k := Fin.mk_lt_mk.mpr (by
          have : a.val < k.val := hak
          have hne : k.val ≠ a.val + 1 := fun h ↦ hk.2 (Fin.ext h)
          omega)
        rw [Matrix.mem_blockTriangularSubalgebra.mp Y.2 hbk, mul_zero]
    rw [← hsub, Finset.sum_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))]
  change ((U * V : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K) a b -
      ((V * U : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K) a b = _
  rw [hprod U V, hprod V U]
  ring

private lemma comm_mul_two_entry {m : ℕ} {A B : UpperTriangularAlg K m}
    (hA : A ∈ Matrix.upperTriangularFilter K m 0)
    (hB : B ∈ Matrix.upperTriangularFilter K m 0)
    {a : Fin m} (ha : a.val + 2 < m) :
    ((A * B : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)
        a ⟨a.val + 2, ha⟩ =
      (A : Matrix (Fin m) (Fin m) K) a ⟨a.val + 1, by omega⟩ *
      (B : Matrix (Fin m) (Fin m) K) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, ha⟩ := by
  have hA0 := Matrix.mem_upperTriangularFilter_iff.mp hA
  have hB0 := Matrix.mem_upperTriangularFilter_iff.mp hB
  simp only [MulMemClass.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨a.val + 1, by omega⟩ : Fin m)]
  · intro k _ hk
    by_cases h1 : k.val ≤ a.val
    · rw [hA0 a k (by omega), zero_mul]
    · have h2 : a.val + 2 ≤ k.val := by
        have hne : k.val ≠ a.val + 1 := fun h ↦ hk (Fin.ext h)
        omega
      rw [hB0 k ⟨a.val + 2, ha⟩ (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Counterexample refuting the intermediate claim `p(u^{(1)}) = X_1` for `m = 7, t = 3`:
for `p = [x_0, x_1][x_1, x_2][x_2, x_0]`, we have `HasZeroConstTerm p`, `HasPolyOrder K p 3`,
`minDistinctIndexCount K p 3 = 2`, and `mipPoly p ![0, 1, 2] ≠ 0`, yet for every diagonal array
`v : Fin 7 → Fin 3 → K` along which `mipPoly p ![0, 1, 2]` is nonzero on all injective `4`-tuples
and every choice of row-`2` / row-`5` entries of `u_2`, if `(p(u))_{0, 3} ≠ 0` then the spillover
entry `(p(u))_{1, 4}` is also nonzero. -/
theorem waring_proof_step_spillover_counterexample [Infinite K] :
    let p : FreeAlgebra K (Fin 3) :=
      (ι K 0 * ι K 1 - ι K 1 * ι K 0) *
      (ι K 1 * ι K 2 - ι K 2 * ι K 1) *
      (ι K 2 * ι K 0 - ι K 0 * ι K 2)
    HasZeroConstTerm p ∧ HasPolyOrder K p 3 ∧ minDistinctIndexCount K p 3 = 2 ∧
      mipPoly p ![0, 1, 2] ≠ 0 ∧
      ∀ (v : Fin 7 → Fin 3 → K),
        (∀ σ : Fin 4 ↪ Fin 7,
          MvPolynomial.eval (Function.uncurry (v ∘ σ)) (mipPoly p ![0, 1, 2]) ≠ 0) →
        ∀ (y₀₃ y₀₄ y₀₅ y₀₆ y₃₆ : K),
          let u : Fin 3 → UpperTriangularAlg K 7 :=
            ![⟨Matrix.of fun α β ↦
                if α = β then v α 0
                else if (α = 0 ∧ β = 1) ∨ (α = 3 ∧ β = 4) then 1 else 0,
              by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩,
              ⟨Matrix.of fun α β ↦
                if α = β then v α 1
                else if (α = 1 ∧ β = 2) ∨ (α = 4 ∧ β = 5) then 1 else 0,
              by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩,
              ⟨Matrix.of fun α β ↦
                if α = β then v α 2
                else if α = 2 ∧ β = 3 then y₀₃
                else if α = 2 ∧ β = 4 then y₀₄
                else if α = 2 ∧ β = 5 then y₀₅
                else if α = 2 ∧ β = 6 then y₀₆
                else if α = 5 ∧ β = 6 then y₃₆ else 0,
              by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩]
          (FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 0 3 =
            (v 1 1 - v 0 1) * (v 2 2 - v 1 2) * (v 3 0 - v 2 0) * y₀₃ ∧
          (FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 1 4 =
            (v 1 0 - v 2 0) * (v 2 1 - v 3 1) * (v 3 2 - v 4 2) * y₀₃ ∧
          ((FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 0 3 ≠ 0 →
            (FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 1 4 ≠ 0) := by
  intro p
  have hlift : ∀ {m : ℕ} (u : Fin 3 → UpperTriangularAlg K m),
      FreeAlgebra.lift K u p =
        (u 0 * u 1 - u 1 * u 0) * (u 1 * u 2 - u 2 * u 1) * (u 2 * u 0 - u 0 * u 2) :=
    fun u ↦ by simp [p]
  have hp : HasZeroConstTerm p := by
    have h01 : HasZeroConstTerm (ι K (0 : Fin 3) * ι K 1 - ι K 1 * ι K 0) :=
      ((hasZeroConstTerm_ι 1).mul_left _).sub ((hasZeroConstTerm_ι 0).mul_left _)
    exact (h01.mul_right _).mul_right _
  have hsat3 : Algebra.SatisfiesPoly K (UpperTriangularAlg K 3) p := by
    have hmem : p ∈ FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 3) 3 := by
      have h1 : ι K (0 : Fin 3) * ι K 1 - ι K 1 * ι K 0 ∈
          FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 3) 1 := by
        rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
        exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _
      have h2 : ι K (1 : Fin 3) * ι K 2 - ι K 2 * ι K 1 ∈
          FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 3) 1 := by
        rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
        exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _
      have h3 : ι K (2 : Fin 3) * ι K 0 - ι K 0 * ι K 2 ∈
          FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 3) 1 := by
        rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
        exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _
      exact FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow
        (FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow h1 h2) h3
    exact Algebra.mem_tIdeal_iff.mp
      (FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal (R := K) (X := Fin 3) (m := 3) hmem)
  have heval012 : ∀ w : Fin 4 → Fin 3 → K,
      MvPolynomial.eval (Function.uncurry w) (mipPoly p ![0, 1, 2]) =
        (w 1 1 - w 0 1) * (w 2 2 - w 1 2) * (w 3 0 - w 2 0) := by
    intro w
    have hcor := lift_superdiagTuple_corner w ![0, 1, 2] (fun _ ↦ (1 : K)) p
    simp only [Finset.prod_const_one, mul_one] at hcor
    rw [← hcor, hlift]
    let S := superdiagTuple w ![0, 1, 2] (fun _ ↦ (1 : K))
    have h3 := comm_mul_three_entry
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 0) (S 1))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 1) (S 2))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 2) (S 0))
      (a := (0 : Fin 4)) (by decide)
    change ((_ : UpperTriangularAlg K 4) : Matrix (Fin 4) (Fin 4) K) 0 ⟨(0 : Fin 4).val + 3, _⟩ = _
    rw [h3]
    have h1 : (⟨(0 : Fin 4).val + 1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨(0 : Fin 4).val + 2, by decide⟩ : Fin 4) = 2 := rfl
    have h3' : (⟨(0 : Fin 4).val + 3, by decide⟩ : Fin 4) = 3 := rfl
    have h12 : (⟨(1 : Fin 4).val + 1, by decide⟩ : Fin 4) = 2 := rfl
    have h23 : (⟨(2 : Fin 4).val + 1, by decide⟩ : Fin 4) = 3 := rfl
    rw [h1, h2, h3', ← h1, comm_entry_succ _ _ (a := (0 : Fin 4)) (by decide), h1,
      ← h12, comm_entry_succ _ _ (a := (1 : Fin 4)) (by decide), h12,
      ← h23, comm_entry_succ _ _ (a := (2 : Fin 4)) (by decide), h23]
    have hs : ∀ (i : Fin 3) (s : Fin 3),
        (superdiagTuple w ![0, 1, 2] (fun _ ↦ (1 : K)) i : Matrix (Fin 4) (Fin 4) K)
          s.castSucc s.succ = if i = (![0, 1, 2] : Fin 3 → Fin 3) s then 1 else 0 :=
      fun i s ↦ superdiagTuple_apply_succ w ![0, 1, 2] (fun _ ↦ 1) i s
    simp only [S, superdiagTuple_apply_diag]
    have h01_0 := hs 0 0; have h01_1 := hs 1 0
    have h12_1 := hs 1 1; have h12_2 := hs 2 1
    have h23_2 := hs 2 2; have h23_0 := hs 0 2
    have hcs2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hsu2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hcs2, hsu2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h01_0 h01_1 h12_1 h12_2 h23_2 h23_0
    change ((w 0 0 - w 1 0) * (S 1 : Matrix (Fin 4) (Fin 4) K) 0 1 +
        (w 1 1 - w 0 1) * (S 0 : Matrix (Fin 4) (Fin 4) K) 0 1) *
      ((w 1 1 - w 2 1) * (S 2 : Matrix (Fin 4) (Fin 4) K) 1 2 +
        (w 2 2 - w 1 2) * (S 1 : Matrix (Fin 4) (Fin 4) K) 1 2) *
      ((w 2 2 - w 3 2) * (S 0 : Matrix (Fin 4) (Fin 4) K) 2 3 +
        (w 3 0 - w 2 0) * (S 2 : Matrix (Fin 4) (Fin 4) K) 2 3) = _
    dsimp only [S]
    rw [h01_0, h01_1, h12_1, h12_2, h23_2, h23_0]
    simp
  have hmip012 : mipPoly p ![0, 1, 2] ≠ 0 := by
    intro h0
    let w : Fin 4 → Fin 3 → K := ![ ![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0] ]
    have h := heval012 w
    rw [h0, map_zero] at h
    norm_num [w] at h
  have hnot4 : ¬ Algebra.SatisfiesPoly K (UpperTriangularAlg K 4) p := by
    intro hsat4
    have h0 := eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat4 (by decide : 3 < 4) ![0, 1, 2]
      ![ ![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0] ]
    rw [heval012] at h0
    norm_num at h0
  have hord : HasPolyOrder K p 3 := (hasPolyOrder_succ_iff (t := 2)).mpr ⟨hsat3, hnot4⟩
  have hmip010 : mipPoly p ![0, 1, 0] ≠ 0 := by
    intro h0
    let w : Fin 4 → Fin 3 → K := ![ ![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0] ]
    have hcor := lift_superdiagTuple_corner w ![0, 1, 0] (fun _ ↦ (1 : K)) p
    rw [h0, map_zero, zero_mul, hlift] at hcor
    let S := superdiagTuple w ![0, 1, 0] (fun _ ↦ (1 : K))
    have h3 := comm_mul_three_entry
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 0) (S 1))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 1) (S 2))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 2) (S 0))
      (a := (0 : Fin 4)) (by decide)
    change ((_ : UpperTriangularAlg K 4) : Matrix (Fin 4) (Fin 4) K) 0
      ⟨(0 : Fin 4).val + 3, _⟩ = 0 at hcor
    rw [h3] at hcor
    have h1 : (⟨(0 : Fin 4).val + 1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨(0 : Fin 4).val + 2, by decide⟩ : Fin 4) = 2 := rfl
    have h3' : (⟨(0 : Fin 4).val + 3, by decide⟩ : Fin 4) = 3 := rfl
    have h12 : (⟨(1 : Fin 4).val + 1, by decide⟩ : Fin 4) = 2 := rfl
    have h23 : (⟨(2 : Fin 4).val + 1, by decide⟩ : Fin 4) = 3 := rfl
    rw [h1, h2, h3', ← h1, comm_entry_succ _ _ (a := (0 : Fin 4)) (by decide), h1,
      ← h12, comm_entry_succ _ _ (a := (1 : Fin 4)) (by decide), h12,
      ← h23, comm_entry_succ _ _ (a := (2 : Fin 4)) (by decide), h23] at hcor
    have hs : ∀ (i : Fin 3) (s : Fin 3),
        (superdiagTuple w ![0, 1, 0] (fun _ ↦ (1 : K)) i : Matrix (Fin 4) (Fin 4) K)
          s.castSucc s.succ = if i = (![0, 1, 0] : Fin 3 → Fin 3) s then 1 else 0 :=
      fun i s ↦ superdiagTuple_apply_succ w ![0, 1, 0] (fun _ ↦ 1) i s
    have h01_0 := hs 0 0; have h01_1 := hs 1 0
    have h12_1 := hs 1 1; have h12_2 := hs 2 1
    have h23_2 := hs 2 2; have h23_0 := hs 0 2
    have hcs2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hsu2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hcs2, hsu2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h01_0 h01_1 h12_1 h12_2 h23_2 h23_0
    simp only [S, superdiagTuple_apply_diag] at hcor
    change ((w 0 0 - w 1 0) * (S 1 : Matrix (Fin 4) (Fin 4) K) 0 1 +
        (w 1 1 - w 0 1) * (S 0 : Matrix (Fin 4) (Fin 4) K) 0 1) *
      ((w 1 1 - w 2 1) * (S 2 : Matrix (Fin 4) (Fin 4) K) 1 2 +
        (w 2 2 - w 1 2) * (S 1 : Matrix (Fin 4) (Fin 4) K) 1 2) *
      ((w 2 2 - w 3 2) * (S 0 : Matrix (Fin 4) (Fin 4) K) 2 3 +
        (w 3 0 - w 2 0) * (S 2 : Matrix (Fin 4) (Fin 4) K) 2 3) = 0 at hcor
    dsimp only [S] at hcor
    rw [h01_0, h01_1, h12_1, h12_2, h23_2, h23_0] at hcor
    norm_num [w] at hcor
  have hI : minDistinctIndexCount K p 3 = 2 := by
    have hle : minDistinctIndexCount K p 3 ≤ 2 := by
      have hcard : (Finset.univ.image (![0, 1, 0] : Fin 3 → Fin 3)).card = 2 := by decide
      exact hcard ▸ minDistinctIndexCount_le hmip010
    have hge1 : 1 ≤ minDistinctIndexCount K p 3 := by
      obtain ⟨idx, _, hcard⟩ :=
        exists_mipPoly_ne_zero_card_eq_minDistinctIndexCount ⟨![0, 1, 2], hmip012⟩
      rw [← hcard]
      exact Finset.card_pos.mpr ((Finset.univ_nonempty (α := Fin 3)).image idx)
    have hne1 : minDistinctIndexCount K p 3 ≠ 1 := by
      intro h1
      obtain ⟨i₀, hi₀⟩ := (minDistinctIndexCount_eq_one_iff (t := 3) (by decide)).mp h1
      apply hi₀
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      let w : Fin 4 → Fin 3 → K := fun a i ↦ x (a, i)
      have hcor := lift_superdiagTuple_corner w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) p
      simp only [Finset.prod_const_one, mul_one] at hcor
      have hxfun : Function.uncurry w = x := funext fun ⟨_, _⟩ ↦ rfl
      rw [hxfun] at hcor
      rw [← hcor, hlift]
      have hdiag_comm : ∀ j₁ j₂ : Fin 3, j₁ ≠ i₀ → j₂ ≠ i₀ →
          superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₁ *
            superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₂ -
          superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₂ *
            superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₁ = 0 := by
        intro j₁ j₂ hj₁ hj₂
        have hdiag_j : ∀ j : Fin 3, j ≠ i₀ →
            (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j :
              Matrix (Fin 4) (Fin 4) K) = Matrix.diagonal (fun a ↦ w a j) := by
          intro j hj
          ext a b
          by_cases hab : a = b
          · subst hab; simp [superdiagTuple_apply_diag]
          · simp only [Matrix.diagonal_apply_ne _ hab]
            by_cases hlt : b < a
            · exact (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j).2 hlt
            · by_cases hstep : b.val = a.val + 1
              · have ha3 : a.val < 3 := by have := b.isLt; omega
                let s : Fin 3 := ⟨a.val, ha3⟩
                have ha_eq : a = s.castSucc := Fin.ext rfl
                have hb_eq : b = s.succ := Fin.ext hstep
                rw [ha_eq, hb_eq, superdiagTuple_apply_succ]
                simp [hj]
              · have hge : a.val + 2 ≤ b.val := by
                  have hle : a.val ≤ b.val := Nat.le_of_not_lt hlt
                  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
                  omega
                exact superdiagTuple_apply_of_add_two_le w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ 1) j hge
        apply Subtype.ext
        change (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₁ :
              Matrix (Fin 4) (Fin 4) K) *
            (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₂ :
              Matrix (Fin 4) (Fin 4) K) -
          (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₂ :
              Matrix (Fin 4) (Fin 4) K) *
            (superdiagTuple w (fun _ : Fin 3 ↦ i₀) (fun _ ↦ (1 : K)) j₁ :
              Matrix (Fin 4) (Fin 4) K) = 0
        rw [hdiag_j j₁ hj₁, hdiag_j j₂ hj₂, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        have hcomm : (fun a ↦ w a j₁ * w a j₂) = (fun a ↦ w a j₂ * w a j₁) :=
          funext fun a ↦ mul_comm _ _
        rw [hcomm, sub_self]
      fin_cases i₀
      · rw [hdiag_comm 1 2 (by decide) (by decide), mul_zero, zero_mul]; rfl
      · rw [hdiag_comm 2 0 (by decide) (by decide), mul_zero]; rfl
      · rw [hdiag_comm 0 1 (by decide) (by decide), zero_mul, zero_mul]; rfl
    omega
  refine ⟨hp, hord, hI, hmip012, fun v hv y₀₃ y₀₄ y₀₅ y₀₆ y₃₆ ↦ ?_⟩
  intro u
  have h03 : (FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 0 3 =
      (v 1 1 - v 0 1) * (v 2 2 - v 1 2) * (v 3 0 - v 2 0) * y₀₃ := by
    rw [hlift]
    have h3 := comm_mul_three_entry
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 0) (u 1))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 1) (u 2))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 2) (u 0))
      (a := (0 : Fin 7)) (by decide)
    change ((_ : UpperTriangularAlg K 7) : Matrix (Fin 7) (Fin 7) K) 0 ⟨(0 : Fin 7).val + 3, _⟩ = _
    rw [h3]
    have h1 : (⟨(0 : Fin 7).val + 1, by decide⟩ : Fin 7) = 1 := rfl
    have h2 : (⟨(0 : Fin 7).val + 2, by decide⟩ : Fin 7) = 2 := rfl
    have h3' : (⟨(0 : Fin 7).val + 3, by decide⟩ : Fin 7) = 3 := rfl
    have h12 : (⟨(1 : Fin 7).val + 1, by decide⟩ : Fin 7) = 2 := rfl
    have h23 : (⟨(2 : Fin 7).val + 1, by decide⟩ : Fin 7) = 3 := rfl
    rw [h1, h2, h3', ← h1, comm_entry_succ _ _ (a := (0 : Fin 7)) (by decide), h1,
      ← h12, comm_entry_succ _ _ (a := (1 : Fin 7)) (by decide), h12,
      ← h23, comm_entry_succ _ _ (a := (2 : Fin 7)) (by decide), h23]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.of_apply]
    simp
    ring
  have h14 : (FreeAlgebra.lift K u p : Matrix (Fin 7) (Fin 7) K) 1 4 =
      (v 1 0 - v 2 0) * (v 2 1 - v 3 1) * (v 3 2 - v 4 2) * y₀₃ := by
    rw [hlift]
    have h3 := comm_mul_three_entry
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 0) (u 1))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 1) (u 2))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 2) (u 0))
      (a := (1 : Fin 7)) (by decide)
    change ((_ : UpperTriangularAlg K 7) : Matrix (Fin 7) (Fin 7) K) 1 ⟨(1 : Fin 7).val + 3, _⟩ = _
    rw [h3]
    have h2 : (⟨(1 : Fin 7).val + 1, by decide⟩ : Fin 7) = 2 := rfl
    have h3' : (⟨(1 : Fin 7).val + 2, by decide⟩ : Fin 7) = 3 := rfl
    have h4 : (⟨(1 : Fin 7).val + 3, by decide⟩ : Fin 7) = 4 := rfl
    have h23 : (⟨(2 : Fin 7).val + 1, by decide⟩ : Fin 7) = 3 := rfl
    have h34 : (⟨(3 : Fin 7).val + 1, by decide⟩ : Fin 7) = 4 := rfl
    rw [h2, h3', h4, ← h2, comm_entry_succ _ _ (a := (1 : Fin 7)) (by decide), h2,
      ← h23, comm_entry_succ _ _ (a := (2 : Fin 7)) (by decide), h23,
      ← h34, comm_entry_succ _ _ (a := (3 : Fin 7)) (by decide), h34]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.of_apply]
    simp
    ring
  refine ⟨h03, h14, fun h03_ne ↦ ?_⟩
  rw [h03] at h03_ne
  have hy_ne : y₀₃ ≠ 0 := right_ne_zero_of_mul h03_ne
  have h10_ne : v 1 0 - v 2 0 ≠ 0 := by
    have h := hv ⟨![0, 3, 1, 2], by decide⟩
    rw [heval012] at h
    have h3 : (![0, 3, 1, 2] : Fin 4 → Fin 7) 3 = 2 := by decide
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h3] at h
    intro heq
    apply h
    have : v 2 0 - v 1 0 = 0 := by linear_combination -heq
    rw [this, mul_zero]
  have h21_ne : v 2 1 - v 3 1 ≠ 0 := by
    have h := hv ⟨![2, 3, 0, 1], by decide⟩
    rw [heval012] at h
    have h3 : (![2, 3, 0, 1] : Fin 4 → Fin 7) 3 = 1 := by decide
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h3] at h
    intro heq
    apply h
    have : v 3 1 - v 2 1 = 0 := by linear_combination -heq
    rw [this, zero_mul, zero_mul]
  have h32_ne : v 3 2 - v 4 2 ≠ 0 := by
    have h := hv ⟨![0, 3, 4, 1], by decide⟩
    rw [heval012] at h
    have h3 : (![0, 3, 4, 1] : Fin 4 → Fin 7) 3 = 1 := by decide
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h3] at h
    intro heq
    apply h
    have : v 4 2 - v 3 2 = 0 := by linear_combination -heq
    rw [this, mul_zero, zero_mul]
  rw [h14]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h10_ne h21_ne) h32_ne) hy_ne

/-- Counterexample refuting the unswapped order-`2` Case 3 matrix ansatz on `T_3(K)`:
for `p = [x_0, x_2][x_1, x_3]`, we have `HasZeroConstTerm p`, `HasPolyOrder K p 2`,
`minDistinctIndexCount K p 2 = 2`, `mipPoly p ![0, 1] ≠ 0`, and
`mipPoly p ![1, 0] = mipPoly p ![0, 0] = mipPoly p ![1, 1] = 0`, yet setting all strictly
upper-triangular entries of `u_1` to `1` and `(u_0)_{0, 1} = 1` forces `(p(u))_{0, 2}` to equal
`MvPolynomial.eval (Function.uncurry v) (mipPoly p ![0, 1])` independently of `(u_0)_{1, 2}` and
`(u_0)_{0, 2}`. -/
theorem waring_order_two_case3_counterexample [Infinite K] :
    let p : FreeAlgebra K (Fin 4) :=
      (ι K 0 * ι K 2 - ι K 2 * ι K 0) * (ι K 1 * ι K 3 - ι K 3 * ι K 1)
    HasZeroConstTerm p ∧ HasPolyOrder K p 2 ∧ minDistinctIndexCount K p 2 = 2 ∧
      mipPoly p ![0, 1] ≠ 0 ∧ mipPoly p ![1, 0] = 0 ∧
      mipPoly p ![0, 0] = 0 ∧ mipPoly p ![1, 1] = 0 ∧
      ∀ (v : Fin 3 → Fin 4 → K) (y z : K),
        let u : Fin 4 → UpperTriangularAlg K 3 :=
          ![⟨Matrix.of fun α β ↦
              if α = β then v α 0
              else if α = 0 ∧ β = 1 then 1
              else if α = 1 ∧ β = 2 then y
              else if α = 0 ∧ β = 2 then z else 0,
            by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩,
            ⟨Matrix.of fun α β ↦
              if α = β then v α 1
              else if α < β then 1 else 0,
            by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩,
            ⟨Matrix.of fun α β ↦ if α = β then v α 2 else 0,
            by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩,
            ⟨Matrix.of fun α β ↦ if α = β then v α 3 else 0,
            by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩]
        (FreeAlgebra.lift K u p : Matrix (Fin 3) (Fin 3) K) 0 2 =
          MvPolynomial.eval (Function.uncurry v) (mipPoly p ![0, 1]) := by
  intro p
  have hlift : ∀ {m : ℕ} (u : Fin 4 → UpperTriangularAlg K m),
      FreeAlgebra.lift K u p = (u 0 * u 2 - u 2 * u 0) * (u 1 * u 3 - u 3 * u 1) :=
    fun u ↦ by simp [p]
  have hp : HasZeroConstTerm p := by
    have h02 : HasZeroConstTerm (ι K (0 : Fin 4) * ι K 2 - ι K 2 * ι K 0) :=
      ((hasZeroConstTerm_ι 2).mul_left _).sub ((hasZeroConstTerm_ι 0).mul_left _)
    exact h02.mul_right _
  have hsat2 : Algebra.SatisfiesPoly K (UpperTriangularAlg K 2) p := by
    have hmem : p ∈ FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 4) 2 := by
      have h1 : ι K (0 : Fin 4) * ι K 2 - ι K 2 * ι K 0 ∈
          FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 4) 1 := by
        rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
        exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _
      have h2 : ι K (1 : Fin 4) * ι K 3 - ι K 3 * ι K 1 ∈
          FreeAlgebra.commutatorTwoSidedIdealPow K (Fin 4) 1 := by
        rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
        exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _
      exact FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow h1 h2
    exact Algebra.mem_tIdeal_iff.mp
      (FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal (R := K) (X := Fin 4) (m := 2) hmem)
  have heval_any : ∀ (idx : Fin 2 → Fin 4) (w : Fin 3 → Fin 4 → K),
      MvPolynomial.eval (Function.uncurry w) (mipPoly p idx) =
        ((w 0 0 - w 1 0) * (if (2 : Fin 4) = idx 0 then 1 else 0) +
          (w 1 2 - w 0 2) * (if (0 : Fin 4) = idx 0 then 1 else 0)) *
        ((w 1 1 - w 2 1) * (if (3 : Fin 4) = idx 1 then 1 else 0) +
          (w 2 3 - w 1 3) * (if (1 : Fin 4) = idx 1 then 1 else 0)) := by
    intro idx w
    have hcor := lift_superdiagTuple_corner w idx (fun _ ↦ (1 : K)) p
    simp only [Finset.prod_const_one, mul_one] at hcor
    rw [← hcor, hlift]
    let S := superdiagTuple w idx (fun _ ↦ (1 : K))
    have h2 := comm_mul_two_entry
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 0) (S 2))
      (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (S 1) (S 3))
      (a := (0 : Fin 3)) (by decide)
    change ((_ : UpperTriangularAlg K 3) : Matrix (Fin 3) (Fin 3) K) 0 ⟨(0 : Fin 3).val + 2, _⟩ = _
    rw [h2]
    have h1 : (⟨(0 : Fin 3).val + 1, by decide⟩ : Fin 3) = 1 := rfl
    have h2' : (⟨(0 : Fin 3).val + 2, by decide⟩ : Fin 3) = 2 := rfl
    have h12 : (⟨(1 : Fin 3).val + 1, by decide⟩ : Fin 3) = 2 := rfl
    rw [h1, h2', ← h1, comm_entry_succ _ _ (a := (0 : Fin 3)) (by decide), h1,
      ← h12, comm_entry_succ _ _ (a := (1 : Fin 3)) (by decide), h12]
    have hs : ∀ (i : Fin 4) (s : Fin 2),
        (superdiagTuple w idx (fun _ ↦ (1 : K)) i : Matrix (Fin 3) (Fin 3) K)
          s.castSucc s.succ = if i = idx s then 1 else 0 :=
      fun i s ↦ superdiagTuple_apply_succ w idx (fun _ ↦ 1) i s
    have h01_0 := hs 0 0; have h01_2 := hs 2 0
    have h12_1 := hs 1 1; have h12_3 := hs 3 1
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two] at h01_0 h01_2 h12_1 h12_3
    simp only [S, superdiagTuple_apply_diag]
    change ((w 0 0 - w 1 0) * (S 2 : Matrix (Fin 3) (Fin 3) K) 0 1 +
        (w 1 2 - w 0 2) * (S 0 : Matrix (Fin 3) (Fin 3) K) 0 1) *
      ((w 1 1 - w 2 1) * (S 3 : Matrix (Fin 3) (Fin 3) K) 1 2 +
        (w 2 3 - w 1 3) * (S 1 : Matrix (Fin 3) (Fin 3) K) 1 2) = _
    dsimp only [S]
    rw [h01_0, h01_2, h12_1, h12_3]
  have hmip01 : mipPoly p ![0, 1] ≠ 0 := by
    intro h0
    let w : Fin 3 → Fin 4 → K := ![ ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1] ]
    have h := heval_any ![0, 1] w
    rw [h0, map_zero] at h
    norm_num [w] at h
  have hnot3 : ¬ Algebra.SatisfiesPoly K (UpperTriangularAlg K 3) p := by
    intro hsat3
    have h0 := eval_mipPoly_eq_zero_of_satisfiesPoly hp hsat3 (by decide : 2 < 3) ![0, 1]
      ![ ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1] ]
    rw [heval_any] at h0
    norm_num at h0
  have hord : HasPolyOrder K p 2 := (hasPolyOrder_succ_iff (t := 1)).mpr ⟨hsat2, hnot3⟩
  have hzero_of : ∀ idx : Fin 2 → Fin 4,
      (idx 0 ≠ 0 ∧ idx 0 ≠ 2) ∨ (idx 1 ≠ 1 ∧ idx 1 ≠ 3) → mipPoly p idx = 0 := by
    intro idx hcond
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let w : Fin 3 → Fin 4 → K := fun a i ↦ x (a, i)
    have hxfun : Function.uncurry w = x := funext fun ⟨_, _⟩ ↦ rfl
    rw [← hxfun, heval_any]
    rcases hcond with ⟨h0, h2⟩ | ⟨h1, h3⟩
    · simp [Ne.symm h0, Ne.symm h2]
    · simp [Ne.symm h1, Ne.symm h3]
  have h10 : mipPoly p ![1, 0] = 0 := hzero_of ![1, 0] (Or.inl ⟨by decide, by decide⟩)
  have h00 : mipPoly p ![0, 0] = 0 := hzero_of ![0, 0] (Or.inr ⟨by decide, by decide⟩)
  have h11 : mipPoly p ![1, 1] = 0 := hzero_of ![1, 1] (Or.inl ⟨by decide, by decide⟩)
  have hI : minDistinctIndexCount K p 2 = 2 := by
    have hle : minDistinctIndexCount K p 2 ≤ 2 := minDistinctIndexCount_le_self p 2
    have hge1 : 1 ≤ minDistinctIndexCount K p 2 := by
      obtain ⟨idx, _, hcard⟩ :=
        exists_mipPoly_ne_zero_card_eq_minDistinctIndexCount ⟨![0, 1], hmip01⟩
      rw [← hcard]
      exact Finset.card_pos.mpr ((Finset.univ_nonempty (α := Fin 2)).image idx)
    have hne1 : minDistinctIndexCount K p 2 ≠ 1 := by
      intro h1
      obtain ⟨i₀, hi₀⟩ := (minDistinctIndexCount_eq_one_iff (t := 2) (by decide)).mp h1
      fin_cases i₀
      · exact hi₀ (hzero_of _ (Or.inr ⟨by decide, by decide⟩))
      · exact hi₀ (hzero_of _ (Or.inl ⟨by decide, by decide⟩))
      · exact hi₀ (hzero_of _ (Or.inr ⟨by decide, by decide⟩))
      · exact hi₀ (hzero_of _ (Or.inl ⟨by decide, by decide⟩))
    omega
  refine ⟨hp, hord, hI, hmip01, h10, h00, h11, fun v y z ↦ ?_⟩
  intro u
  rw [hlift, heval_any]
  have h2 := comm_mul_two_entry
    (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 0) (u 2))
    (Matrix.sub_mul_mem_upperTriangularFilter_zero (R := K) (u 1) (u 3))
    (a := (0 : Fin 3)) (by decide)
  change ((_ : UpperTriangularAlg K 3) : Matrix (Fin 3) (Fin 3) K) 0 ⟨(0 : Fin 3).val + 2, _⟩ = _
  rw [h2]
  have h1 : (⟨(0 : Fin 3).val + 1, by decide⟩ : Fin 3) = 1 := rfl
  have h2' : (⟨(0 : Fin 3).val + 2, by decide⟩ : Fin 3) = 2 := rfl
  have h12 : (⟨(1 : Fin 3).val + 1, by decide⟩ : Fin 3) = 2 := rfl
  rw [h1, h2', ← h1, comm_entry_succ _ _ (a := (0 : Fin 3)) (by decide), h1,
    ← h12, comm_entry_succ _ _ (a := (1 : Fin 3)) (by decide), h12]
  have hu3 : u 3 = ⟨Matrix.of fun α β ↦ if α = β then v α 3 else 0,
      by intro α β h; fin_cases α <;> fin_cases β <;> simp_all⟩ := rfl
  simp only [u, hu3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.of_apply]
  have hlt12 : (1 : Fin 3) < 2 := by decide
  simp [hlt12]

end Counterexamples

end Papers.arxiv_2206_08827
