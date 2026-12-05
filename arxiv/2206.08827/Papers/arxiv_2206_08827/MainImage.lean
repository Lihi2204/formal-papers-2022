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

public import Papers.arxiv_2206_08827.MultiIndex

/-!
# Images of Noncommutative Polynomials on General Upper Triangular Matrix Algebras

Formalization of the general-$m$ image characterizations and strictness example in
`sec_mainthm.tex` (lines 88–266) and part 5 of Theorem 5.18 in `sec_waring.tex` for
*The image of polynomials and Waring type problems on upper triangular matrix algebras*
(Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), strictly inside
`namespace Papers.arxiv_2206_08827` under standard Lean axioms:

1. **Order `t ≥ m` vanishing**: `polyImage_eq_singleton_zero_of_le_order` shows that every
   zero-constant-term polynomial of order `t ≥ m` maps `T_m(K)` to `{0}`.
2. **Order `m - 1` image characterization**:
   `polyImage_succ_eq_upperTriangularFilter_of_hasPolyOrder` and
   `polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one` prove
   `p(T_m(K)) = T_m(K)^{(m - 2)}` for `m ≥ 2` over any field `K` using `superdiagTuple` and
   `lift_superdiagTuple_corner`.
3. **Order `1` image characterization**: `polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one`
   proves `p(T_m(K)) = T_m(K)^{(0)}` over every infinite field `K` by solving for the strictly
   upper-triangular entries of a single active variable `u_{i₀}` recursively along increasing
   superdiagonal distance `d = β - α`.
4. **General order `t` filtration inclusion**:
   `polyImage_subset_upperTriangularFilter_of_hasPolyOrder` proves
   `p(T_m(K)) ⊆ T_m(K)^{(t - 1)}` for every positive order `t ≥ 1`.
5. **Strict containment example**: `counterExampleMatrix` (`E_{0, 2} + E_{2, 4} ∈ T_5(K)^{(1)}`),
   `counterExampleMatrix_notMem_polyImage_commutatorSqPoly`, and
   `polyImage_commutatorSqPoly_five_ssubset` prove that the image of `(X_0 X_1 - X_1 X_0)^2` on
   `T_5(K)` is a strict subset of `T_5(K)^{(1)}` over every nontrivial commutative ring `K`.

## Main declarations

- `Papers.arxiv_2206_08827.polyImage_eq_singleton_zero_of_le_order`
- `Papers.arxiv_2206_08827.polyImage_succ_eq_upperTriangularFilter_of_hasPolyOrder`
- `Papers.arxiv_2206_08827.polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one`
- `Papers.arxiv_2206_08827.polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one`
- `Papers.arxiv_2206_08827.polyImage_subset_upperTriangularFilter_of_hasPolyOrder`
- `Papers.arxiv_2206_08827.counterExampleMatrix`,
  `Papers.arxiv_2206_08827.counterExampleMatrix_mem_upperTriangularFilter`,
  `Papers.arxiv_2206_08827.counterExampleMatrix_notMem_polyImage_commutatorSqPoly`,
  `Papers.arxiv_2206_08827.polyImage_commutatorSqPoly_five_ssubset`,
  `Papers.arxiv_2206_08827.polyImage_commutatorSqPoly_five_ne`

## Source correspondence

- `sec_waring.tex` (Theorem 5.18, item 5, line 721):
  `polyImage_eq_singleton_zero_of_le_order`.
- `sec_mainthm.tex` (Proposition 5.4, lines 88–152):
  `polyImage_succ_eq_upperTriangularFilter_of_hasPolyOrder`,
  `polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one`.
- `sec_mainthm.tex` (Proposition 5.5, lines 154–194):
  `polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one`.
- `sec_mainthm.tex` (Proposition 5.6, lines 196–202):
  `polyImage_subset_upperTriangularFilter_of_hasPolyOrder`.
- `sec_mainthm.tex` (Example 5.7, lines 206–266):
  `counterExampleMatrix`, `counterExampleMatrix_mem_upperTriangularFilter`,
  `counterExampleMatrix_notMem_polyImage_commutatorSqPoly`,
  `polyImage_commutatorSqPoly_five_ssubset`, `polyImage_commutatorSqPoly_five_ne`.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. Vanishing when order is at least the matrix size -/

/-- If a zero-constant-term polynomial `p` over a field `K` has order `t ≥ m`, then its image on
`T_m(K)` is `{0}`. -/
theorem polyImage_eq_singleton_zero_of_le_order {K : Type*} [Field K] {n m t : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (hord : HasPolyOrder K p t)
    (hmt : m ≤ t) :
    polyImage m p = {0} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext X
    simp only [mem_polyImage_iff, Set.mem_singleton_iff]
    constructor
    · intro _
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    · rintro rfl
      refine ⟨0, ?_⟩
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
  · exact polyImage_eq_singleton_zero_iff.mpr (hord.satisfiesPoly_of_le hp (by omega) hmt)

/-! ### 2. Image of a polynomial of order `m - 1` -/

/-- For `r ≥ 1`, if a zero-constant-term polynomial `p` over a field `K` has order `r`, then
`p(T_{r + 1}(K)) = T_{r + 1}(K)^{(r - 1)}`. -/
theorem polyImage_succ_eq_upperTriangularFilter_of_hasPolyOrder {K : Type*} [Field K] {n r : ℕ}
    (hr : 1 ≤ r) {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p r) :
    polyImage (r + 1) p =
      (Matrix.upperTriangularFilter K (r + 1) (r - 1) : Set (UpperTriangularAlg K (r + 1))) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K r) p :=
    hord.satisfiesPoly_of_le hp hr le_rfl
  apply Set.Subset.antisymm
  · exact polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp hr hsat
  · intro X hX
    obtain ⟨idx, v, hlam⟩ := exists_eval_mipPoly_ne_zero_of_hasPolyOrder hp hr hord
    let lam₀ : K := MvPolynomial.eval (Function.uncurry v) (mipPoly p idx)
    let c : Fin r → K := fun s ↦
      if s.val = 0 then
        lam₀⁻¹ * (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 (Fin.last r)
      else 1
    refine ⟨superdiagTuple v idx c, ?_⟩
    have hL := Matrix.mem_upperTriangularFilter_iff.mp
      (lift_mem_upperTriangularFilter_of_satisfiesPoly hp hr hsat (superdiagTuple v idx c))
    have hR := Matrix.mem_upperTriangularFilter_iff.mp hX
    apply Subtype.ext
    ext α β
    by_cases hcorner : α = 0 ∧ β = Fin.last r
    · rcases hcorner with ⟨rfl, rfl⟩
      rw [lift_superdiagTuple_corner]
      let s0 : Fin r := ⟨0, by omega⟩
      have hprod : ∏ s : Fin r, c s =
          lam₀⁻¹ * (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 (Fin.last r) := by
        rw [Finset.prod_eq_single s0]
        · simp [c, s0]
        · intro s _ hne
          have hs : s.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [c, hs]
        · intro hmem
          exact absurd (Finset.mem_univ s0) hmem
      rw [hprod]
      change lam₀ * (lam₀⁻¹ * (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) 0 (Fin.last r)) = _
      rw [mul_inv_cancel_left₀ hlam]
    · have hle : (β : ℕ) ≤ (α : ℕ) + (r - 1) := by
        have hα := α.isLt
        have hβ := β.isLt
        have hne : ¬ ((α : ℕ) = 0 ∧ (β : ℕ) = r) := fun h ↦
          hcorner ⟨Fin.ext h.1, Fin.ext (by simpa using h.2)⟩
        omega
      rw [hL α β hle, hR α β hle]

/-- For `m ≥ 2`, if a zero-constant-term polynomial `p` over a field `K` has order `m - 1`, then
`p(T_m(K)) = T_m(K)^{(m - 2)}`. -/
theorem polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one {K : Type*} [Field K]
    {n m : ℕ} (hm : 2 ≤ m) {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p (m - 1)) :
    polyImage m p =
      (Matrix.upperTriangularFilter K m (m - 2) : Set (UpperTriangularAlg K m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  have hr : 1 ≤ r := by omega
  have h1 : r + 1 - 1 = r := by omega
  have h2 : r + 1 - 2 = r - 1 := by omega
  rw [h1] at hord
  rw [h2]
  exact polyImage_succ_eq_upperTriangularFilter_of_hasPolyOrder hr hp hord

/-! ### 3. Image of a polynomial of order `1` -/

section OrderOne

/-- Upper-triangular tuple whose `i`-th matrix has diagonal `v · i`, strictly upper-triangular
entries `Y a b` when `i = i₀`, and `0` strictly above the diagonal for `i ≠ i₀`. -/
private def singleActiveTuple {R : Type*} [CommSemiring R] {n m : ℕ}
    (v : Fin m → Fin n → R) (i₀ : Fin n) (Y : Fin m → Fin m → R) :
    Fin n → UpperTriangularAlg R m :=
  fun i ↦
    ⟨Matrix.of fun a b ↦
      if a = b then v a i
      else if a < b then if i = i₀ then Y a b else 0
      else 0,
    by
      intro a b hab
      change b < a at hab
      have hne : a ≠ b := ne_of_gt hab
      have hnotlt : ¬ a < b := not_lt_of_gt hab
      simp [hne, hnotlt]⟩

private lemma singleActiveTuple_apply_diag {R : Type*} [CommSemiring R] {n m : ℕ}
    (v : Fin m → Fin n → R) (i₀ : Fin n) (Y : Fin m → Fin m → R) (i : Fin n) (a : Fin m) :
    (singleActiveTuple v i₀ Y i : Matrix (Fin m) (Fin m) R) a a = v a i := by
  simp [singleActiveTuple]

private lemma singleActiveTuple_apply_of_lt {R : Type*} [CommSemiring R] {n m : ℕ}
    (v : Fin m → Fin n → R) (i₀ : Fin n) (Y : Fin m → Fin m → R) (i : Fin n) {a b : Fin m}
    (hab : a < b) :
    (singleActiveTuple v i₀ Y i : Matrix (Fin m) (Fin m) R) a b =
      if i = i₀ then Y a b else 0 := by
  simp [singleActiveTuple, ne_of_lt hab, hab]

private lemma polyWeightEntry_singleActiveTuple_one {R : Type*} [CommSemiring R] {n m : ℕ}
    (v : Fin m → Fin n → R) (i₀ : Fin n) (Y : Fin m → Fin m → R) (p : FreeAlgebra R (Fin n))
    {α β : Fin m} (hαβ : α < β) :
    polyWeightEntry (singleActiveTuple v i₀ Y) p α β 1 =
      MvPolynomial.eval (Function.uncurry ![v α, v β]) (mipPoly p ![i₀]) * Y α β := by
  rw [polyWeightEntry_def, strictChains_one_of_lt hαβ, Finset.sum_singleton,
    Finset.sum_eq_single ![i₀]]
  · have hv : (fun q : Fin 2 × Fin n ↦
        (singleActiveTuple v i₀ Y q.2 : Matrix (Fin m) (Fin m) R)
          (![α, β] q.1) (![α, β] q.1)) =
        Function.uncurry ![v α, v β] := by
      funext ⟨a, i⟩
      fin_cases a <;> simp [singleActiveTuple_apply_diag]
    rw [hv, Fin.prod_univ_one]
    simp [singleActiveTuple_apply_of_lt v i₀ Y i₀ hαβ]
  · intro idx _ hne
    have hne0 : idx 0 ≠ i₀ := fun h ↦
      hne (funext fun t ↦ by rw [Fin.eq_zero t]; exact h)
    rw [Fin.prod_univ_one]
    simp [singleActiveTuple_apply_of_lt v i₀ Y (idx 0) hαβ, hne0]
  · intro hmem
    exact absurd (Finset.mem_univ ![i₀]) hmem

private lemma lift_singleActiveTuple_apply_of_lt {R : Type*} [CommSemiring R] {n m : ℕ}
    (v : Fin m → Fin n → R) (i₀ : Fin n) (Y Y_prev : Fin m → Fin m → R)
    (p : FreeAlgebra R (Fin n)) {α β : Fin m} (hαβ : α < β)
    (hagree : ∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < (β : ℕ) - (α : ℕ) →
      Y a b = Y_prev a b)
    (hzero : Y_prev α β = 0) :
    (FreeAlgebra.lift R (singleActiveTuple v i₀ Y) p : Matrix (Fin m) (Fin m) R) α β =
      MvPolynomial.eval (Function.uncurry ![v α, v β]) (mipPoly p ![i₀]) * Y α β +
        (FreeAlgebra.lift R (singleActiveTuple v i₀ Y_prev) p :
          Matrix (Fin m) (Fin m) R) α β := by
  have h1 : 1 ∈ Finset.Icc 1 ((β : ℕ) - (α : ℕ)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [lift_apply_eq_sum_polyWeightEntry _ p hαβ, lift_apply_eq_sum_polyWeightEntry _ p hαβ,
    ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1,
    polyWeightEntry_singleActiveTuple_one v i₀ Y p hαβ,
    polyWeightEntry_singleActiveTuple_one v i₀ Y_prev p hαβ,
    hzero, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_ne : r ≠ 1 := (Finset.mem_erase.mp hr).1
  have hr_ge : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
  refine polyWeightEntry_congr_of_lt_gap p (by omega) ?_ ?_
  · intro i a
    simp [singleActiveTuple_apply_diag]
  · intro i a b hab hgap
    simp [singleActiveTuple_apply_of_lt _ _ _ _ hab, hagree a b hab hgap]

/-- Recursive approximation constructing the strictly upper-triangular entries of `u_{i₀}` up to
superdiagonal distance `d`. -/
private noncomputable def orderOneApprox {K : Type*} [Field K] {n m : ℕ}
    (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K) (i₀ : Fin n)
    (X : UpperTriangularAlg K m) : ℕ → Fin m → Fin m → K
  | 0, _, _ => 0
  | d + 1, α, β =>
      if (α : ℕ) + (d + 1) = (β : ℕ) then
        (MvPolynomial.eval (Function.uncurry ![v α, v β]) (mipPoly p ![i₀]))⁻¹ *
          ((X : Matrix (Fin m) (Fin m) K) α β -
            (FreeAlgebra.lift K (singleActiveTuple v i₀ (orderOneApprox p v i₀ X d)) p :
              Matrix (Fin m) (Fin m) K) α β)
      else
        orderOneApprox p v i₀ X d α β

private lemma orderOneApprox_eq_zero_of_lt {K : Type*} [Field K] {n m : ℕ}
    (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K) (i₀ : Fin n)
    (X : UpperTriangularAlg K m) :
    ∀ d : ℕ, ∀ α β : Fin m, (α : ℕ) + d < (β : ℕ) → orderOneApprox p v i₀ X d α β = 0
  | 0, _, _, _ => rfl
  | d + 1, α, β, h => by
      have hne : (α : ℕ) + (d + 1) ≠ (β : ℕ) := by omega
      simp only [orderOneApprox, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne]
      exact orderOneApprox_eq_zero_of_lt p v i₀ X d α β (by omega)

private lemma orderOneApprox_eq_of_le {K : Type*} [Field K] {n m : ℕ}
    (p : FreeAlgebra K (Fin n)) (v : Fin m → Fin n → K) (i₀ : Fin n)
    (X : UpperTriangularAlg K m) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {α β : Fin m}
    (hgap : (β : ℕ) ≤ (α : ℕ) + d₁) :
    orderOneApprox p v i₀ X d₂ α β = orderOneApprox p v i₀ X d₁ α β := by
  induction d₂ with
  | zero =>
      have : d₁ = 0 := by omega
      subst this
      rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · rfl
      · have hne : (α : ℕ) + (k + 1) ≠ (β : ℕ) := by omega
        simp only [orderOneApprox, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne]
        exact ih (by omega)

end OrderOne

/-- Over an infinite field `K`, if a zero-constant-term polynomial `p` has order `1`, then
`p(T_m(K)) = T_m(K)^{(0)}`. -/
theorem polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one {K : Type*} [Field K] [Infinite K]
    {n m : ℕ} {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p 1) :
    polyImage m p = (Matrix.upperTriangularFilter K m 0 : Set (UpperTriangularAlg K m)) := by
  have hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K 1) p :=
    hord.satisfiesPoly_of_le hp le_rfl le_rfl
  apply Set.Subset.antisymm
  · exact polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp le_rfl hsat
  · intro X hX
    obtain ⟨idx, hidx⟩ := exists_mipPoly_ne_zero_of_hasPolyOrder hp le_rfl hord
    let i₀ : Fin n := idx 0
    have hidx_eq : idx = ![i₀] := funext fun t ↦ by rw [Fin.eq_zero t]; rfl
    rw [hidx_eq] at hidx
    obtain ⟨v, hv⟩ := exists_forall_inj_eval_ne_zero_finset
      ({mipPoly p ![i₀]} : Finset (MvPolynomial (Fin 2 × Fin n) K))
      (by simpa using hidx) m
    have hlam : ∀ α β : Fin m, α < β →
        MvPolynomial.eval (Function.uncurry ![v α, v β]) (mipPoly p ![i₀]) ≠ 0 := by
      intro α β hαβ
      let σ : Fin 2 ↪ Fin m :=
        ⟨![α, β], fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab (ne_of_lt hαβ)
          · exact absurd hab.symm (ne_of_lt hαβ)
          · rfl⟩
      have hcomp : v ∘ σ = ![v α, v β] := by
        funext t
        fin_cases t <;> rfl
      simpa [hcomp] using hv (mipPoly p ![i₀]) (Finset.mem_singleton_self _) σ
    let Y : Fin m → Fin m → K := orderOneApprox p v i₀ X m
    refine ⟨singleActiveTuple v i₀ Y, ?_⟩
    have hL := Matrix.mem_upperTriangularFilter_iff.mp
      (lift_mem_upperTriangularFilter_of_satisfiesPoly hp le_rfl hsat (singleActiveTuple v i₀ Y))
    have hR := Matrix.mem_upperTriangularFilter_iff.mp hX
    apply Subtype.ext
    ext α β
    by_cases hαβ : α < β
    · let d : ℕ := (β : ℕ) - (α : ℕ) - 1
      have hβ_eq : (α : ℕ) + (d + 1) = (β : ℕ) := by omega
      have hd_le : d + 1 ≤ m := by have := β.isLt; omega
      have hagree : ∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < (β : ℕ) - (α : ℕ) →
          Y a b = orderOneApprox p v i₀ X d a b := by
        intro a b hab hgap
        exact orderOneApprox_eq_of_le p v i₀ X (by omega) (by omega)
      have hzero : orderOneApprox p v i₀ X d α β = 0 :=
        orderOneApprox_eq_zero_of_lt p v i₀ X d α β (by omega)
      have hstep := lift_singleActiveTuple_apply_of_lt v i₀ Y (orderOneApprox p v i₀ X d) p hαβ
        hagree hzero
      have hY_val : Y α β =
          (MvPolynomial.eval (Function.uncurry ![v α, v β]) (mipPoly p ![i₀]))⁻¹ *
            ((X : Matrix (Fin m) (Fin m) K) α β -
              (FreeAlgebra.lift K (singleActiveTuple v i₀ (orderOneApprox p v i₀ X d)) p :
                Matrix (Fin m) (Fin m) K) α β) := by
        have hstep_eq : Y α β = orderOneApprox p v i₀ X (d + 1) α β :=
          orderOneApprox_eq_of_le p v i₀ X hd_le (by omega)
        rw [hstep_eq]
        simp only [orderOneApprox, ite_eq_left_iff.mpr fun hne ↦ absurd hβ_eq hne]
      rw [hstep, hY_val, mul_inv_cancel_left₀ (hlam α β hαβ), sub_add_cancel]
    · have hle : (β : ℕ) ≤ (α : ℕ) + 0 := by
        have : β ≤ α := le_of_not_gt hαβ
        omega
      rw [hL α β hle, hR α β hle]

/-! ### 4. General filtration containment for positive order `t` -/

/-- If a zero-constant-term polynomial `p` over a field `K` has positive order `t ≥ 1`, then
`p(T_m(K)) ⊆ T_m(K)^{(t - 1)}`. -/
theorem polyImage_subset_upperTriangularFilter_of_hasPolyOrder {K : Type*} [Field K]
    {n m t : ℕ} {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hord : HasPolyOrder K p t) :
    polyImage m p ⊆ (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) :=
  polyImage_subset_upperTriangularFilter_of_satisfiesPoly hp ht
    (hord.satisfiesPoly_of_le hp ht le_rfl)

/-! ### 5. Strictness example for order `2` in `T_5(K)` -/

/-- The `5 × 5` upper-triangular matrix `E_{0, 2} + E_{2, 4}` witnessing strict containment of
`p(T_5(K))` inside `T_5(K)^{(1)}` for `p = (X_0 X_1 - X_1 X_0)^2`. -/
def counterExampleMatrix (K : Type*) [CommRing K] : UpperTriangularAlg K 5 :=
  ⟨Matrix.single (0 : Fin 5) 2 1 + Matrix.single (2 : Fin 5) 4 1,
    Matrix.BlockTriangular.add
      (Matrix.blockTriangular_single (m := Fin 5) (b := _root_.id)
        (by decide : (0 : Fin 5) ≤ 2) 1)
      (Matrix.blockTriangular_single (m := Fin 5) (b := _root_.id)
        (by decide : (2 : Fin 5) ≤ 4) 1)⟩

/-- Definitional unfolding of `counterExampleMatrix`. -/
theorem counterExampleMatrix_def (K : Type*) [CommRing K] :
    counterExampleMatrix K =
      ⟨Matrix.single (0 : Fin 5) 2 1 + Matrix.single (2 : Fin 5) 4 1,
        Matrix.BlockTriangular.add
          (Matrix.blockTriangular_single (m := Fin 5) (b := _root_.id)
            (by decide : (0 : Fin 5) ≤ 2) 1)
          (Matrix.blockTriangular_single (m := Fin 5) (b := _root_.id)
            (by decide : (2 : Fin 5) ≤ 4) 1)⟩ := by
  rfl

/-- Underlying matrix of `counterExampleMatrix K`. -/
@[simp, grind =]
theorem coe_counterExampleMatrix (K : Type*) [CommRing K] :
    (counterExampleMatrix K : Matrix (Fin 5) (Fin 5) K) =
      Matrix.single (0 : Fin 5) 2 1 + Matrix.single (2 : Fin 5) 4 1 := by
  rfl

/-- `counterExampleMatrix K` lies in the filtration ideal `T_5(K)^{(1)}`. -/
theorem counterExampleMatrix_mem_upperTriangularFilter (K : Type*) [CommRing K] :
    counterExampleMatrix K ∈ Matrix.upperTriangularFilter K 5 1 := by
  rw [Matrix.mem_upperTriangularFilter_iff]
  intro i j hij
  rw [coe_counterExampleMatrix, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h1 h2 h3
  · exfalso; rcases h1 with ⟨rfl, rfl⟩; omega
  · exfalso; rcases h1 with ⟨rfl, rfl⟩; omega
  · exfalso; rcases h3 with ⟨rfl, rfl⟩; omega
  · simp

private lemma strictlyUpper_sq_apply_02 {K : Type*} [CommRing K] {C : UpperTriangularAlg K 5}
    (hC : C ∈ Matrix.upperTriangularFilter K 5 0) :
    ((C ^ 2 : UpperTriangularAlg K 5) : Matrix (Fin 5) (Fin 5) K) 0 2 =
      (C : Matrix (Fin 5) (Fin 5) K) 0 1 * (C : Matrix (Fin 5) (Fin 5) K) 1 2 := by
  have hzero := Matrix.mem_upperTriangularFilter_iff.mp hC
  have h00 : (C : Matrix (Fin 5) (Fin 5) K) 0 0 = 0 := hzero 0 0 (by decide)
  have h22 : (C : Matrix (Fin 5) (Fin 5) K) 2 2 = 0 := hzero 2 2 (by decide)
  have h32 : (C : Matrix (Fin 5) (Fin 5) K) 3 2 = 0 := hzero 3 2 (by decide)
  have h42 : (C : Matrix (Fin 5) (Fin 5) K) 4 2 = 0 := hzero 4 2 (by decide)
  simp [sq, Matrix.mul_apply, Fin.sum_univ_five, h00, h22, h32, h42]

private lemma strictlyUpper_sq_apply_13 {K : Type*} [CommRing K] {C : UpperTriangularAlg K 5}
    (hC : C ∈ Matrix.upperTriangularFilter K 5 0) :
    ((C ^ 2 : UpperTriangularAlg K 5) : Matrix (Fin 5) (Fin 5) K) 1 3 =
      (C : Matrix (Fin 5) (Fin 5) K) 1 2 * (C : Matrix (Fin 5) (Fin 5) K) 2 3 := by
  have hzero := Matrix.mem_upperTriangularFilter_iff.mp hC
  have h10 : (C : Matrix (Fin 5) (Fin 5) K) 1 0 = 0 := hzero 1 0 (by decide)
  have h11 : (C : Matrix (Fin 5) (Fin 5) K) 1 1 = 0 := hzero 1 1 (by decide)
  have h33 : (C : Matrix (Fin 5) (Fin 5) K) 3 3 = 0 := hzero 3 3 (by decide)
  have h43 : (C : Matrix (Fin 5) (Fin 5) K) 4 3 = 0 := hzero 4 3 (by decide)
  simp [sq, Matrix.mul_apply, Fin.sum_univ_five, h10, h11, h33, h43]

private lemma strictlyUpper_sq_apply_24 {K : Type*} [CommRing K] {C : UpperTriangularAlg K 5}
    (hC : C ∈ Matrix.upperTriangularFilter K 5 0) :
    ((C ^ 2 : UpperTriangularAlg K 5) : Matrix (Fin 5) (Fin 5) K) 2 4 =
      (C : Matrix (Fin 5) (Fin 5) K) 2 3 * (C : Matrix (Fin 5) (Fin 5) K) 3 4 := by
  have hzero := Matrix.mem_upperTriangularFilter_iff.mp hC
  have h20 : (C : Matrix (Fin 5) (Fin 5) K) 2 0 = 0 := hzero 2 0 (by decide)
  have h21 : (C : Matrix (Fin 5) (Fin 5) K) 2 1 = 0 := hzero 2 1 (by decide)
  have h22 : (C : Matrix (Fin 5) (Fin 5) K) 2 2 = 0 := hzero 2 2 (by decide)
  have h44 : (C : Matrix (Fin 5) (Fin 5) K) 4 4 = 0 := hzero 4 4 (by decide)
  simp [sq, Matrix.mul_apply, Fin.sum_univ_five, h20, h21, h22, h44]

/-- Over every nontrivial commutative ring `K` (in particular every field), `E_{0, 2} + E_{2, 4}`
does not lie in the image of `(X_0 X_1 - X_1 X_0)^2` on `T_5(K)`. -/
theorem counterExampleMatrix_notMem_polyImage_commutatorSqPoly (K : Type*) [CommRing K]
    [Nontrivial K] :
    counterExampleMatrix K ∉ polyImage 5 (commutatorSqPoly K) := by
  rw [mem_polyImage_iff]
  rintro ⟨u, hu⟩
  rw [lift_commutatorSqPoly] at hu
  let C : UpperTriangularAlg K 5 := u 0 * u 1 - u 1 * u 0
  have hC : C ∈ Matrix.upperTriangularFilter K 5 0 :=
    Matrix.sub_mul_mem_upperTriangularFilter_zero (u 0) (u 1)
  have h02 : (C : Matrix (Fin 5) (Fin 5) K) 0 1 * (C : Matrix (Fin 5) (Fin 5) K) 1 2 = 1 := by
    have h := congrArg (fun M : UpperTriangularAlg K 5 ↦ (M : Matrix (Fin 5) (Fin 5) K) 0 2) hu
    rw [strictlyUpper_sq_apply_02 hC] at h
    simpa [C] using h
  have h13 : (C : Matrix (Fin 5) (Fin 5) K) 1 2 * (C : Matrix (Fin 5) (Fin 5) K) 2 3 = 0 := by
    have h := congrArg (fun M : UpperTriangularAlg K 5 ↦ (M : Matrix (Fin 5) (Fin 5) K) 1 3) hu
    rw [strictlyUpper_sq_apply_13 hC] at h
    simpa [C] using h
  have h24 : (C : Matrix (Fin 5) (Fin 5) K) 2 3 * (C : Matrix (Fin 5) (Fin 5) K) 3 4 = 1 := by
    have h := congrArg (fun M : UpperTriangularAlg K 5 ↦ (M : Matrix (Fin 5) (Fin 5) K) 2 4) hu
    rw [strictlyUpper_sq_apply_24 hC] at h
    simpa [C] using h
  have h10 : (1 : K) = 0 := by
    calc
      (1 : K) = 1 * 1 := (one_mul 1).symm
      _ = ((C : Matrix (Fin 5) (Fin 5) K) 0 1 * (C : Matrix (Fin 5) (Fin 5) K) 1 2) *
          ((C : Matrix (Fin 5) (Fin 5) K) 2 3 * (C : Matrix (Fin 5) (Fin 5) K) 3 4) := by
        rw [h02, h24]
      _ = (C : Matrix (Fin 5) (Fin 5) K) 0 1 *
          ((C : Matrix (Fin 5) (Fin 5) K) 1 2 * (C : Matrix (Fin 5) (Fin 5) K) 2 3) *
          (C : Matrix (Fin 5) (Fin 5) K) 3 4 := by
        ring
      _ = 0 := by
        rw [h13]
        ring
  exact one_ne_zero h10

/-- Over every nontrivial commutative ring `K` (in particular every field), the image of
`(X_0 X_1 - X_1 X_0)^2` on `T_5(K)` is a strict subset of `T_5(K)^{(1)}`. -/
theorem polyImage_commutatorSqPoly_five_ssubset (K : Type*) [CommRing K] [Nontrivial K] :
    polyImage 5 (commutatorSqPoly K) ⊂
      (Matrix.upperTriangularFilter K 5 1 : Set (UpperTriangularAlg K 5)) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · exact polyImage_subset_upperTriangularFilter_of_satisfiesPoly
      (hasZeroConstTerm_commutatorSqPoly K) (by decide)
      (satisfiesPoly_commutatorSqPoly_upperTriangular_two K)
  · intro heq
    exact counterExampleMatrix_notMem_polyImage_commutatorSqPoly K
      (heq.symm ▸ counterExampleMatrix_mem_upperTriangularFilter K)

/-- Over every nontrivial commutative ring `K` (in particular every field), the image of
`(X_0 X_1 - X_1 X_0)^2` on `T_5(K)` is not equal to `T_5(K)^{(1)}`. -/
theorem polyImage_commutatorSqPoly_five_ne (K : Type*) [CommRing K] [Nontrivial K] :
    polyImage 5 (commutatorSqPoly K) ≠
      (Matrix.upperTriangularFilter K 5 1 : Set (UpperTriangularAlg K 5)) :=
  (polyImage_commutatorSqPoly_five_ssubset K).ne

end Papers.arxiv_2206_08827
