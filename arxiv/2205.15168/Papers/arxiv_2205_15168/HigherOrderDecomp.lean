module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.SpaceDecomp

/-!
# Higher-Order Tensor Space Decomposition and Blow-Up

Recursive construction of optimal tensor-space decompositions for every order `n ≥ 3`, the
higher-order blow-up parameter family, and concrete rational-field witnesses from Harm Derksen,
Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic
tensors* (`main-arxiv.tex`, `arXiv:2205.15168`), formalized under
standard Lean axioms.

## Main declarations

- `mem_decompSet_nn1_k0`, `mem_decompSet_nn1_0k`: direct `[n, n, 1; k, 0, n^2 - k * n]`
  decompositions over any field `K` for `0 < n` and `k ≤ n`.
- `mem_decompSet_higher_order_step`: induction invariant
  `decompConcat (decompRepeat d (decompMat ![n] ![n^(d-2)]))
    (decompRepeat (n - d) (decompMat ![1] ![n^(d-1)])) ∈ decompSet K (d * 1 + (n - d) * 1)`
  for `4 ≤ n` and `3 ≤ d ≤ n`.
- `mem_decompSet_higher_order_repeat`, `mem_decompSet_higher_order_const`: Lemma 4.3
  (`lem:higher-order-construction`) for all `3 ≤ n`.
- `exists_isOpen_nonempty_coord_spaceDecomp_n`, `exists_coord_spaceDecomp_n`,
  `exists_isOpen_nonempty_piTensorProduct_spaceDecomp_n`,
  `exists_piTensorProduct_spaceDecomp_n`: Theorem 1.8 (`thm:space-decomp-n`) in Zariski-open,
  coordinate, `PiTensorProduct`, and direct-sum optimal (`iSupIndep`) forms.
- `mem_decompSet_higher_order_blowup`, `exists_isOpen_nonempty_higher_order_blowup`: higher-order
  blow-up `[k*d; k^(k-2)*d^(k-1)]^{⊙ k}` for `3 ≤ k`, `1 ≤ d` (Section 3.3).
- `witness_decompSet_333_rat`, `witness_decompSet_4444_rat`, `witness_decompSet_333_blowup_rat`,
  `witness_decompSet_4444_blowup_rat`: concrete witnesses over `ℚ`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.2, lines 350–357 (Theorem 1.8, `thm:space-decomp-n`).
- Section 3.3, lines 880–881 (higher-order blow-up).
- Section 4.2, lines 1071–1125 (Lemma 4.3, `lem:higher-order-construction`, equations
  `eq:elts-in-S` and `eq:ind-claim`).

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct

universe u

/-! ### Direct `[n, n, 1; k, 0, n^2 - k * n]` construction over any field -/

/-- Direct slice construction over any field `K`: for `0 < n` and `k ≤ n`,
`decompMat ![n, n, 1] ![k, 0, n ^ 2 - k * n] ∈ decompSet K 3`. -/
theorem mem_decompSet_nn1_k0 {K : Type u} [Field K] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    decompMat ![n, n, 1] ![k, 0, n ^ 2 - k * n] ∈ decompSet K 3 := by
  let W₀ : Submodule K (Matrix (Fin n) (Fin 1) K) :=
    { carrier := {M | ∀ j : Fin n, k ≤ j.1 → M j 0 = 0}
      add_mem' := fun {A B} hA hB j hj ↦ by
        change A j 0 + B j 0 = 0
        rw [hA j hj, hB j hj, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {A} hA j hj ↦ by
        change c * A j 0 = 0; rw [hA j hj, mul_zero] }
  let W₂ : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {M | ∀ i j : Fin n, j.1 < k → M i j = 0}
      add_mem' := fun {A B} hA hB i j hj ↦ by
        change A i j + B i j = 0
        rw [hA i j hj, hB i j hj, add_zero]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c {A} hA i j hj ↦ by
        change c * A i j = 0; rw [hA i j hj, mul_zero] }
  have hW₀ : Module.finrank K W₀ = k := by
    let e₀ : W₀ ≃ₗ[K] (Fin k → K) :=
      { toFun := fun M r ↦ M.1 (Fin.castLE hk r) 0
        invFun := fun v ↦ ⟨Matrix.of fun j _ ↦ if h : j.1 < k then v ⟨j.1, h⟩ else 0,
          fun j hj ↦ by simp [show ¬ j.1 < k by omega]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| Matrix.ext fun j z ↦ by
          rw [Subsingleton.elim z 0]; simp only [Matrix.of_apply]
          split_ifs with hj
          · rfl
          · exact (hM j (by omega)).symm
        right_inv := fun v ↦ funext fun r ↦ by simp [r.2] }
    rw [e₀.finrank_eq, Module.finrank_fin_fun]
  have hW₂ : Module.finrank K W₂ = n ^ 2 - k * n := by
    let e₂ : W₂ ≃ₗ[K] (Fin n × Fin (n - k) → K) :=
      { toFun := fun M p ↦ M.1 p.1 ⟨k + p.2.1, by have := p.2.2; omega⟩
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦
          if h : j.1 < k then 0 else f (i, ⟨j.1 - k, by have := j.2; omega⟩),
          fun i j hj ↦ by simp [hj]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
          simp only [Matrix.of_apply]
          split_ifs with hj
          · exact (hM i j hj).symm
          · congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun f ↦ funext fun ⟨i, r⟩ ↦ by
          simp only [Matrix.of_apply, show ¬ k + r.1 < k by omega, ↓reduceDIte]
          congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega)) }
    rw [e₂.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_sub_left_distrib, sq, mul_comm n k]
  let W₀' : Submodule K (Matrix (Fin (![n, n, 1] 1)) (Fin (![n, n, 1] 2)) K) := W₀
  let W₂' : Submodule K (Matrix (Fin (![n, n, 1] 0)) (Fin (![n, n, 1] 1)) K) := W₂
  have hsup_top : matSlotSubmodule1 ![n, n, 1] W₀' ⊔ matSlotSubmodule3 ![n, n, 1] W₂' = ⊤ := by
    rw [eq_top_iff]; rintro T -
    let T₁ : (∀ s : Fin 3, Fin (![n, n, 1] s)) → K :=
      fun x ↦ if (x 1).1 < k then T x else 0
    let T₂ : (∀ s : Fin 3, Fin (![n, n, 1] s)) → K :=
      fun x ↦ if (x 1).1 < k then 0 else T x
    have hT₁ : T₁ ∈ matSlotSubmodule1 ![n, n, 1] W₀' := by
      rw [mem_matSlotSubmodule1_iff]; intro i j hj
      have h1 : (vec3Dep (n := ![n, n, 1]) i j (0 : Fin 1) 1).1 = j.1 :=
        congrArg Fin.val (vec3Dep_one (n := ![n, n, 1]) i j (0 : Fin 1))
      change (if (vec3Dep (n := ![n, n, 1]) i j (0 : Fin 1) 1).1 < k then
        T (vec3Dep (n := ![n, n, 1]) i j (0 : Fin 1)) else 0) = 0
      rw [h1]; simp [show ¬ j.1 < k by omega]
    have hT₂ : T₂ ∈ matSlotSubmodule3 ![n, n, 1] W₂' := by
      rw [mem_matSlotSubmodule3_iff]; intro z i j hj
      have h1 : (vec3Dep (n := ![n, n, 1]) i j z 1).1 = j.1 :=
        congrArg Fin.val (vec3Dep_one (n := ![n, n, 1]) i j z)
      change (if (vec3Dep (n := ![n, n, 1]) i j z 1).1 < k then
        0 else T (vec3Dep (n := ![n, n, 1]) i j z)) = 0
      rw [h1]; simp [hj]
    have hsum : T = T₁ + T₂ := funext fun x ↦ by
      change T x = (if (x 1).1 < k then T x else 0) + (if (x 1).1 < k then 0 else T x)
      split_ifs <;> simp
    exact hsum ▸ Submodule.add_mem_sup hT₁ hT₂
  have hkn : k * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hk
  rw [mem_decompSet_iff_exists_coord, mem_decompDimSet_iff, decompMat_zero, decompMat_one]
  refine ⟨⟨fun i ↦ by fin_cases i <;> [exact hn; exact hn; exact Nat.zero_lt_one], ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, zero_mul, add_zero]
    change k * n + (n ^ 2 - k * n) * 1 = n * n * 1
    rw [mul_one, mul_one, Nat.add_sub_of_le hkn, sq]
  · let W : ∀ i : Fin 3, Submodule K (coordHatSpace K ![n, n, 1] i) :=
      Fin.cases (W₀'.map (matEquivCoordHat1 K ![n, n, 1]).toLinearMap)
        (Fin.cases ⊥ (Fin.cases (W₂'.map (matEquivCoordHat3 K ![n, n, 1]).toLinearMap) finZeroElim))
    refine ⟨W, fun i ↦ by
      fin_cases i
      · exact (LinearEquiv.finrank_map_eq (matEquivCoordHat1 K ![n, n, 1]) W₀').trans hW₀
      · exact finrank_bot K _
      · exact (LinearEquiv.finrank_map_eq (matEquivCoordHat3 K ![n, n, 1]) W₂').trans hW₂, ?_⟩
    refine top_unique ?_
    have h0 : matSlotSubmodule1 ![n, n, 1] W₀' = coordSlotSubmodule ![n, n, 1] 0 (W 0) :=
      matSlotSubmodule1_eq_coordSlotSubmodule ![n, n, 1] W₀'
    have h2 : matSlotSubmodule3 ![n, n, 1] W₂' = coordSlotSubmodule ![n, n, 1] 2 (W 2) :=
      matSlotSubmodule3_eq_coordSlotSubmodule ![n, n, 1] W₂'
    rw [← hsup_top, h0, h2]
    exact sup_le (le_iSup (fun i : Fin 3 ↦ coordSlotSubmodule ![n, n, 1] i (W i)) 0)
      (le_iSup (fun i : Fin 3 ↦ coordSlotSubmodule ![n, n, 1] i (W i)) 2)

/-- Column-permuted direct slice construction: for `0 < n` and `k ≤ n`,
`decompMat ![n, n, 1] ![0, k, n ^ 2 - k * n] ∈ decompSet K 3`. -/
theorem mem_decompSet_nn1_0k {K : Type u} [Field K] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    decompMat ![n, n, 1] ![0, k, n ^ 2 - k * n] ∈ decompSet K 3 := by
  have hsub : (decompMat ![n, n, 1] ![k, 0, n ^ 2 - k * n]).submatrix id
      (Equiv.swap (0 : Fin 3) 1) = decompMat ![n, n, 1] ![0, k, n ^ 2 - k * n] := by
    rw [decompMat_def, decompMat_def]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Equiv.swap_apply_def]
  rw [← hsub, mem_decompSet_submatrix_perm]
  exact mem_decompSet_nn1_k0 hn hk

/-! ### Even/odd construction and recursive induction (Lemma 4.3) -/

private lemma exists_ab_balance {n : ℕ} (hn : 4 ≤ n) :
    ∃ a b : Fin n → ℕ, (∀ i, a i ≤ 3) ∧ (∀ i, b i ≤ 3) ∧
      (∀ i, a i * b i = 0) ∧ (∑ i : Fin n, a i = n) ∧ (∑ i : Fin n, b i = n) := by
  let m := n / 2
  have hm : 2 ≤ m := by omega
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
    have hbi : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) =
        Finset.univ.map ⟨Fin.castLE (by omega : m ≤ n), Fin.castLE_injective _⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.2⟩
    rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m).card = n - m := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.1 < m)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hcomp; omega
  by_cases hpar : n % 2 = 0
  · let a : Fin n → ℕ := fun i ↦ if i.1 < m then 2 else 0
    let b : Fin n → ℕ := fun i ↦ if i.1 < m then 0 else 2
    refine ⟨a, b, fun i ↦ by dsimp [a]; split_ifs <;> omega,
      fun i ↦ by dsimp [b]; split_ifs <;> omega,
      fun i ↦ by dsimp [a, b]; split_ifs <;> simp, ?_, ?_⟩
    · simp only [a, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, hcard_lt]; omega
    · simp only [b, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        smul_eq_mul, hcard_ge]; omega
  · let a : Fin n → ℕ := fun i ↦ if i.1 = 0 then 3 else if i.1 < m then 2 else 0
    let b : Fin n → ℕ := fun i ↦ if i.1 < m then 0 else if i.1 = m then 1 else 2
    refine ⟨a, b, fun i ↦ by dsimp [a]; split_ifs <;> omega,
      fun i ↦ by dsimp [b]; split_ifs <;> omega,
      fun i ↦ by dsimp [a, b]; split_ifs <;> first | simp | omega, ?_, ?_⟩
    · have ha_eq : ∀ i : Fin n, a i = (if i.1 < m then 2 else 0) + (if i.1 = 0 then 1 else 0) :=
        fun i ↦ by dsimp [a]; split_ifs <;> omega
      simp_rw [ha_eq]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, if i.1 < m then (2 : ℕ) else 0) = m * 2 := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, hcard_lt]
      have h2 : (∑ i : Fin n, if i.1 = 0 then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]; omega
    · have hb_eq : ∀ i : Fin n,
          b i + (if i.1 = m then 1 else 0) = if ¬ i.1 < m then 2 else 0 := fun i ↦ by
        dsimp [b]; split_ifs <;> omega
      have hsum_add := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hb_eq i
      rw [Finset.sum_add_distrib] at hsum_add
      have h1 : (∑ i : Fin n, if ¬ i.1 < m then (2 : ℕ) else 0) = (n - m) * 2 := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, hcard_ge]
      have h2 : (∑ i : Fin n, if i.1 = m then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; have : i.1 ≠ m := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2] at hsum_add; omega

private def indN (n d : ℕ) : Fin n → ℕ := fun i ↦ if i.1 < d then n else 1

private def indA (n d : ℕ) : Fin n → ℕ := fun i ↦ if i.1 < d then n ^ (d - 2) else n ^ (d - 1)

private lemma mem_decompSet_ind_base {K : Type u} [Field K] [Infinite K] {n : ℕ} (hn : 4 ≤ n) :
    decompMat (indN n 3) (indA n 3) ∈ decompSet K n := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, b, ha3, hb3, hab0, hsum_a, hsum_b⟩ := exists_ab_balance hn
  have h4 (i : Fin n) :
      decompMat ![n, n, 1, 1] ![a i, b i, n, n ^ 2 - (a i + b i + 1) * n] ∈ decompSet K 4 := by
    have h3 : decompMat ![n, n, 1] ![a i, b i, n ^ 2 - (a i + b i) * n] ∈ decompSet K 3 := by
      rcases Nat.mul_eq_zero.1 (hab0 i) with hai | hbi
      · rw [hai, zero_add]; exact mem_decompSet_nn1_0k hn0 (by have := hb3 i; omega)
      · rw [hbi, add_zero]; exact mem_decompSet_nn1_k0 hn0 (by have := ha3 i; omega)
    have hle : (a i + b i + 1) * n ≤ n ^ 2 := by
      have hab_le : a i + b i + 1 ≤ n := by
        rcases Nat.mul_eq_zero.1 (hab0 i) with h | h <;> have := ha3 i <;> have := hb3 i <;> omega
      rw [sq]; exact Nat.mul_le_mul_right n hab_le
    have hsplit : n + (n ^ 2 - (a i + b i + 1) * n) = n ^ 2 - (a i + b i) * n := by
      have hmul : (a i + b i + 1) * n = (a i + b i) * n + n := by ring
      omega
    have hc4 : decompMat ![n, n, 1, 1] ![a i, b i, n, n ^ 2 - (a i + b i + 1) * n] =
        decompConcat (decompMat ![n, n] ![a i, b i])
          (decompMat ![1, 1] ![n, n ^ 2 - (a i + b i + 1) * n]) := by
      rw [decompMat_def, decompConcat_def, decompMat_def, decompMat_def]
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    have hc3 : decompMat ![n, n, 1] ![a i, b i, n ^ 2 - (a i + b i) * n] =
        decompConcat (decompMat ![n, n] ![a i, b i])
          (decompMat ![1] ![n + (n ^ 2 - (a i + b i + 1) * n)]) := by
      rw [hsplit, decompMat_def, decompConcat_def, decompMat_def, decompMat_def]
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [hc4, mem_decompSet_concat_one_one_iff, ← hc3]
    exact h3
  have hnnn1 : decompMat ![n, n, n, 1] ![n, n, n, n ^ 3 - 3 * n ^ 2] ∈ decompSet K 4 := by
    refine mem_decompSet_directSum_fin (2 : Fin 4) hn0
      (nF := fun _ ↦ ![n, n, 1, 1])
      (aF := fun i ↦ ![a i, b i, n, n ^ 2 - (a i + b i + 1) * n])
      (fun _ c hc ↦ by fin_cases c <;> first | exact (hc rfl).elim | rfl)
      (by simp)
      (fun c hc ↦ ?_)
      (fun _ ↦ rfl) h4
    fin_cases c
    · exact hsum_a
    · exact hsum_b
    · exact (hc rfl).elim
    · change (∑ i : Fin n, (n ^ 2 - (a i + b i + 1) * n)) = n ^ 3 - 3 * n ^ 2
      have hterm (i : Fin n) :
          (n ^ 2 - (a i + b i + 1) * n) + (a i + b i + 1) * n = n ^ 2 := by
        have hab_le : a i + b i + 1 ≤ n := by
          rcases Nat.mul_eq_zero.1 (hab0 i) with h | h <;>
            have := ha3 i <;> have := hb3 i <;> omega
        exact Nat.sub_add_cancel (by rw [sq]; exact Nat.mul_le_mul_right n hab_le)
      have hsum_all := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_add_distrib] at hsum_all
      have hsum_sub : (∑ i : Fin n, (a i + b i + 1) * n) = 3 * n ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_a, hsum_b]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        ring
      have hsum_rhs : (∑ _ : Fin n, n ^ 2) = n ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      rw [hsum_sub, hsum_rhs] at hsum_all
      omega
  have hconcat :
      decompConcat (decompMat ![n, n, n] ![n, n, n])
        (decompMat (fun _ : Fin (n - 3) ↦ 1) (fun _ : Fin (n - 3) ↦ n ^ 2)) ∈
      decompSet K (3 + (n - 3)) := by
    rw [mem_decompSet_concat_ones_iff]
    have hsum_ones : (∑ _ : Fin (n - 3), n ^ 2) = n ^ 3 - 3 * n ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Nat.sub_mul, ← pow_succ']
    have heq4 : decompConcat (decompMat ![n, n, n] ![n, n, n])
        (decompMat ![1] ![∑ _ : Fin (n - 3), n ^ 2]) =
        decompMat ![n, n, n, 1] ![n, n, n, n ^ 3 - 3 * n ^ 2] := by
      rw [hsum_ones, decompConcat_def, decompMat_def, decompMat_def, decompMat_def]
      ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [heq4]; exact hnnn1
  have hreidx :
      (decompConcat (decompMat ![n, n, n] ![n, n, n])
        (decompMat (fun _ : Fin (n - 3) ↦ 1) (fun _ : Fin (n - 3) ↦ n ^ 2))).submatrix id
        (finCongr (show n = 3 + (n - 3) by omega)) =
      decompMat (indN n 3) (indA n 3) := by
    ext r c
    rw [Matrix.submatrix_apply, id_eq, finCongr_apply]
    by_cases hc : c.1 < 3
    · have hcast : Fin.cast (show n = 3 + (n - 3) by omega) c = Fin.castAdd (n - 3) ⟨c.1, hc⟩ :=
        Fin.ext rfl
      rw [hcast, decompConcat_castAdd]
      fin_cases r
      · change decompMat ![n, n, n] ![n, n, n] 0 ⟨c.1, hc⟩ = decompMat (indN n 3) (indA n 3) 0 c
        rw [decompMat_zero, decompMat_zero]; simp only [indN, hc, ↓reduceIte]
        have : (⟨c.1, hc⟩ : Fin 3) = 0 ∨ (⟨c.1, hc⟩ : Fin 3) = 1 ∨ (⟨c.1, hc⟩ : Fin 3) = 2 := by
          omega
        rcases this with h | h | h <;> simp [h]
      · change decompMat ![n, n, n] ![n, n, n] 1 ⟨c.1, hc⟩ = decompMat (indN n 3) (indA n 3) 1 c
        rw [decompMat_one, decompMat_one]; simp only [indA, hc, ↓reduceIte]
        have : (⟨c.1, hc⟩ : Fin 3) = 0 ∨ (⟨c.1, hc⟩ : Fin 3) = 1 ∨ (⟨c.1, hc⟩ : Fin 3) = 2 := by
          omega
        rcases this with h | h | h <;> simp [h]
    · have hcast : Fin.cast (show n = 3 + (n - 3) by omega) c =
          Fin.natAdd 3 ⟨c.1 - 3, by have := c.2; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcast, decompConcat_natAdd]
      fin_cases r
      · change decompMat (fun _ ↦ 1) (fun _ ↦ n ^ 2) 0 _ = decompMat (indN n 3) (indA n 3) 0 c
        rw [decompMat_zero, decompMat_zero]; simp [indN, hc]
      · change decompMat (fun _ ↦ 1) (fun _ ↦ n ^ 2) 1 _ = decompMat (indN n 3) (indA n 3) 1 c
        rw [decompMat_one, decompMat_one]; simp [indA, hc]
  rw [← hreidx, mem_decompSet_submatrix_equiv]
  exact hconcat

private lemma mem_decompSet_ind_step {K : Type u} [Field K] [Infinite K] {n : ℕ} (hn : 4 ≤ n) :
    ∀ {d : ℕ}, 3 ≤ d → d ≤ n → decompMat (indN n d) (indA n d) ∈ decompSet K n
  | 0, hd, _ => (by omega : False).elim
  | 1, hd, _ => (by omega : False).elim
  | 2, hd, _ => (by omega : False).elim
  | 3, _, _ => mem_decompSet_ind_base hn
  | d + 1, hd, hdn => by
    by_cases hd3 : d < 3
    · have : d = 2 := by omega
      subst this; exact mem_decompSet_ind_base hn
    · have ih := mem_decompSet_ind_step (K := K) hn (by omega : 3 ≤ d) (by omega : d ≤ n)
      let j : Fin n := ⟨d, by omega⟩
      refine mem_decompSet_directSum_fin j (by omega : 0 < n)
        (nF := fun _ ↦ indN n d) (aF := fun _ ↦ indA n d) ?_ ?_ ?_ ?_ (fun _ ↦ ih)
      · intro _ i hi
        have hne : i.1 ≠ d := fun h ↦ hi (Fin.ext h)
        dsimp [indN]; split_ifs <;> first | rfl | omega
      · simp [indN, j]
      · intro i hi
        have hne : i.1 ≠ d := fun h ↦ hi (Fin.ext h)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, indA]
        by_cases hlt : i.1 < d
        · have hlt' : i.1 < d + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
          rw [← pow_succ', show d - 2 + 1 = d + 1 - 2 by omega]
        · have hge' : ¬ i.1 < d + 1 := by omega
          simp only [hlt, hge', ↓reduceIte]
          rw [← pow_succ', show d - 1 + 1 = d + 1 - 1 by omega]
      · intro _
        simp only [indA, j, lt_self_iff_false, ↓reduceIte, Nat.lt_add_one]
        congr 1

/-- Induction invariant (`eq:ind-claim`, lines 1109–1111) in `decompConcat`/`decompRepeat` form:
for `4 ≤ n` and `3 ≤ d ≤ n`,
`[n; n^(d-2)]^{⊙ d} ⊙ [1; n^(d-1)]^{⊙ (n - d)} ∈ decompSet K (d * 1 + (n - d) * 1)`. -/
theorem mem_decompSet_higher_order_step {K : Type u} [Field K] [Infinite K] {n d : ℕ}
    (hn : 4 ≤ n) (hd3 : 3 ≤ d) (hdn : d ≤ n) :
    decompConcat (decompRepeat d (decompMat ![n] ![n ^ (d - 2)]))
      (decompRepeat (n - d) (decompMat ![1] ![n ^ (d - 1)])) ∈
      decompSet K (d * 1 + (n - d) * 1) := by
  have heq :
      (decompMat (indN n d) (indA n d)).submatrix id
        (finCongr (show d * 1 + (n - d) * 1 = n by omega)) =
      decompConcat (decompRepeat d (decompMat ![n] ![n ^ (d - 2)]))
        (decompRepeat (n - d) (decompMat ![1] ![n ^ (d - 1)])) := by
    ext r c
    rw [Matrix.submatrix_apply, id_eq, finCongr_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) c
    · rw [decompConcat_castAdd, decompRepeat_one_col_apply]
      have hi : i.1 < d := by have := i.2; omega
      fin_cases r <;> simp [decompMat_zero, decompMat_one, indN, indA, hi]
    · rw [decompConcat_natAdd, decompRepeat_one_col_apply]
      have hj : ¬ d + j.1 < d := by omega
      fin_cases r <;> simp [decompMat_zero, decompMat_one, indN, indA, hj]
  rw [← heq, mem_decompSet_submatrix_equiv]
  exact mem_decompSet_ind_step hn hd3 hdn

/-- Lemma 4.3 (`lem:higher-order-construction`, constant-vector form): for every infinite field
`K` and `n ≥ 3`, `decompMat (fun _ : Fin n ↦ n) (fun _ : Fin n ↦ n ^ (n - 2)) ∈ decompSet K n`. -/
theorem mem_decompSet_higher_order_const {K : Type u} [Field K] [Infinite K] {n : ℕ} (hn : 3 ≤ n) :
    decompMat (fun _ : Fin n ↦ n) (fun _ : Fin n ↦ n ^ (n - 2)) ∈ decompSet K n := by
  by_cases hn3 : n = 3
  · subst hn3
    have heq : decompMat (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3 ^ (3 - 2)) =
        decompMat ![3, 3, 3] ![3, 3, 3] := by
      rw [decompMat_def, decompMat_def]; ext r c; fin_cases r <;> fin_cases c <;> rfl
    rw [heq]; exact mem_decompSet_333_333
  · have hn4 : 4 ≤ n := by omega
    have h := mem_decompSet_ind_step (K := K) hn4 (by omega : 3 ≤ n) le_rfl
    have heqN : indN n n = fun _ : Fin n ↦ n := funext fun i ↦ by simp [indN, i.2]
    have heqA : indA n n = fun _ : Fin n ↦ n ^ (n - 2) := funext fun i ↦ by simp [indA, i.2]
    rwa [heqN, heqA] at h

/-- Lemma 4.3 (`lem:higher-order-construction`, `decompRepeat` form): for every infinite field `K`
and every `n ≥ 3`, `[n; n^(n-2)]^{⊙ n} ∈ decompSet K (n * 1)`. -/
theorem mem_decompSet_higher_order_repeat {K : Type u} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) :
    decompRepeat n (decompMat ![n] ![n ^ (n - 2)]) ∈ decompSet K (n * 1) := by
  have heq : (decompMat (fun _ : Fin n ↦ n) (fun _ : Fin n ↦ n ^ (n - 2))).submatrix id
      (finCongr (Nat.mul_one n)) = decompRepeat n (decompMat ![n] ![n ^ (n - 2)]) := by
    ext r c
    rw [Matrix.submatrix_apply, id_eq, decompRepeat_one_col_apply]
    fin_cases r <;> simp [decompMat_zero, decompMat_one]
  rw [← heq, mem_decompSet_submatrix_equiv]
  exact mem_decompSet_higher_order_const hn

/-! ### Theorem 1.8 (`thm:space-decomp-n`) and higher-order blow-up -/

/-- Theorem 1.8 (`thm:space-decomp-n`, Zariski-open coordinate form): for every infinite field `K`
and `n ≥ 3`, there is a nonempty Zariski-open locus of `n`-tuples of `n^(n-2)`-dimensional
subspaces of `coordHatSpace K (fun _ ↦ n) i` yielding a direct-sum decomposition of
`(Fin n → Fin n) → K`. -/
theorem exists_isOpen_nonempty_coord_spaceDecomp_n {K : Type u} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ 𝒢 : Set (∀ i : Fin n, Grassmannian K (n ^ (n - 2)) (coordHatSpace K (fun _ : Fin n ↦ n) i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (fun _ : Fin n ↦ n ^ (n - 2))
        (fun i ↦ coordHatSpace K (fun _ : Fin n ↦ n) i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        (⨆ i : Fin n, coordSlotSubmodule (fun _ : Fin n ↦ n) i (W i).submodule) = ⊤ ∧
        iSupIndep (fun i : Fin n ↦ coordSlotSubmodule (fun _ : Fin n ↦ n) i (W i).submodule) := by
  have hM := mem_decompSet_higher_order_const (K := K) hn
  rw [mem_decompSet_iff_open_coordGrassmannian, decompMat_zero, decompMat_one] at hM
  rcases hM with ⟨hdim, 𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩
  refine ⟨𝒢, h𝒢_open, h𝒢_ne, fun W hW ↦ ⟨h𝒢_top W hW, ?_⟩⟩
  exact iSupIndep_coordSlotSubmodule_of_mem_decompDimSet hdim
    (fun i ↦ (W i).finrank_submodule) (h𝒢_top W hW)

/-- Theorem 1.8 (`thm:space-decomp-n`, existential coordinate form): for every infinite field `K`
and `n ≥ 3`, there exist `n^(n-2)`-dimensional subspaces `X i ⊆ coordHatSpace K (fun _ ↦ n) i`
forming an optimal direct-sum decomposition of `(Fin n → Fin n) → K`. -/
theorem exists_coord_spaceDecomp_n {K : Type u} [Field K] [Infinite K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ X : ∀ i : Fin n, Submodule K (coordHatSpace K (fun _ : Fin n ↦ n) i),
      (∀ i, Module.finrank K (X i) = n ^ (n - 2)) ∧
      (⨆ i : Fin n, coordSlotSubmodule (fun _ : Fin n ↦ n) i (X i)) = ⊤ ∧
      iSupIndep (fun i : Fin n ↦ coordSlotSubmodule (fun _ : Fin n ↦ n) i (X i)) := by
  obtain ⟨_, _, ⟨W, hW⟩, h𝒢⟩ := exists_isOpen_nonempty_coord_spaceDecomp_n (K := K) hn
  rcases h𝒢 W hW with ⟨htop, hindep⟩
  exact ⟨fun i ↦ (W i).submodule, fun i ↦ (W i).finrank_submodule, htop, hindep⟩

/-- Theorem 1.8 (`thm:space-decomp-n`, Zariski-open `PiTensorProduct` form): for any `n ≥ 3` and
any `n` vector spaces `V j` of dimension `n` over an infinite field `K` (in particular
`V _ = (Fin n → K)`), there is a nonempty Zariski-open locus of `n^(n-2)`-dimensional subspaces
`X i ⊆ hatTensorSpace K V i` yielding a direct-sum decomposition of `⨂[K] j : Fin n, V j`. -/
theorem exists_isOpen_nonempty_piTensorProduct_spaceDecomp_n {K : Type u} [Field K] [Infinite K]
    {n : ℕ} (hn : 3 ≤ n) (V : Fin n → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (hV : ∀ j, Module.finrank K (V j) = n) :
    ∃ 𝒢 : Set (∀ i : Fin n, Grassmannian K (n ^ (n - 2)) (hatTensorSpace K V i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K (fun _ : Fin n ↦ n ^ (n - 2))
        (fun i ↦ hatTensorSpace K V i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        (⨆ i : Fin n, slotSubmodule i (W i).submodule) = ⊤ ∧
        iSupIndep (fun i : Fin n ↦ slotSubmodule i (W i).submodule) := by
  have hM := mem_decompSet_higher_order_const (K := K) hn
  rw [mem_decompSet_iff, decompMat_zero, decompMat_one] at hM
  rcases hM with ⟨hdim, hV_all⟩
  obtain ⟨𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩ := hV_all V hV
  refine ⟨𝒢, h𝒢_open, h𝒢_ne, fun W hW ↦ ⟨h𝒢_top W hW, ?_⟩⟩
  exact iSupIndep_slotSubmodule_of_mem_decompDimSet hdim hV
    (fun i ↦ (W i).finrank_submodule) (h𝒢_top W hW)

/-- Theorem 1.8 (`thm:space-decomp-n`, existential `PiTensorProduct` form): for any `n ≥ 3` and
any `n` vector spaces `V j` of dimension `n` over an infinite field `K`, there exist
`n^(n-2)`-dimensional subspaces `X i ⊆ hatTensorSpace K V i` forming an optimal direct-sum
decomposition of `⨂[K] j : Fin n, V j`. -/
theorem exists_piTensorProduct_spaceDecomp_n {K : Type u} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) (V : Fin n → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (hV : ∀ j, Module.finrank K (V j) = n) :
    ∃ X : ∀ i : Fin n, Submodule K (hatTensorSpace K V i),
      (∀ i, Module.finrank K (X i) = n ^ (n - 2)) ∧
      (⨆ i : Fin n, slotSubmodule i (X i)) = ⊤ ∧
      iSupIndep (fun i : Fin n ↦ slotSubmodule i (X i)) := by
  obtain ⟨_, _, ⟨W, hW⟩, h𝒢⟩ := exists_isOpen_nonempty_piTensorProduct_spaceDecomp_n hn V hV
  rcases h𝒢 W hW with ⟨htop, hindep⟩
  exact ⟨fun i ↦ (W i).submodule, fun i ↦ (W i).finrank_submodule, htop, hindep⟩

/-- Higher-order blow-up parameter matrix (Section 3.3, lines 880–881): for any infinite field `K`,
order `k ≥ 3`, and scale `d ≥ 1`,
`decompMat (fun _ : Fin k ↦ k * d) (fun _ : Fin k ↦ k ^ (k - 2) * d ^ (k - 1)) ∈ decompSet K k`. -/
theorem mem_decompSet_higher_order_blowup {K : Type u} [Field K] [Infinite K] {k d : ℕ}
    (hk : 3 ≤ k) (hd : 1 ≤ d) :
    decompMat (fun _ : Fin k ↦ k * d) (fun _ : Fin k ↦ k ^ (k - 2) * d ^ (k - 1)) ∈
      decompSet K k := by
  have hblow := mem_decompSet_blowup (m := fun _ : Fin k ↦ d)
    (mem_decompSet_higher_order_const (K := K) hk) (fun _ ↦ by omega)
  have heq : (fun i : Fin k ↦ k ^ (k - 2) * ∏ j ∈ ({i}ᶜ : Finset (Fin k)), d) =
      (fun _ : Fin k ↦ k ^ (k - 2) * d ^ (k - 1)) := funext fun i ↦ by
    have hcard : ({i}ᶜ : Finset (Fin k)).card = k - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    simp [Finset.prod_const, hcard]
  simpa only [heq] using hblow

/-- Zariski-open coordinate form of the higher-order blow-up (Section 3.3): for `k ≥ 3` and
`d ≥ 1` over an infinite field `K`, there is a nonempty Zariski-open locus of `k`-tuples of
`k^(k-2) * d^(k-1)`-dimensional subspaces yielding a direct-sum decomposition of
`(Fin k → Fin (k * d)) → K`. -/
theorem exists_isOpen_nonempty_higher_order_blowup {K : Type u} [Field K] [Infinite K] {k d : ℕ}
    (hk : 3 ≤ k) (hd : 1 ≤ d) :
    ∃ 𝒢 : Set (∀ i : Fin k, Grassmannian K (k ^ (k - 2) * d ^ (k - 1))
        (coordHatSpace K (fun _ : Fin k ↦ k * d) i)),
      @IsOpen _ (grassmannianTupleZariskiTopology K
        (fun _ : Fin k ↦ k ^ (k - 2) * d ^ (k - 1))
        (fun i ↦ coordHatSpace K (fun _ : Fin k ↦ k * d) i)) 𝒢 ∧
      𝒢.Nonempty ∧ ∀ W ∈ 𝒢,
        (⨆ i : Fin k, coordSlotSubmodule (fun _ : Fin k ↦ k * d) i (W i).submodule) = ⊤ ∧
        iSupIndep (fun i : Fin k ↦
          coordSlotSubmodule (fun _ : Fin k ↦ k * d) i (W i).submodule) := by
  have hM := mem_decompSet_higher_order_blowup (K := K) hk hd
  rw [mem_decompSet_iff_open_coordGrassmannian, decompMat_zero, decompMat_one] at hM
  rcases hM with ⟨hdim, 𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩
  refine ⟨𝒢, h𝒢_open, h𝒢_ne, fun W hW ↦ ⟨h𝒢_top W hW, ?_⟩⟩
  exact iSupIndep_coordSlotSubmodule_of_mem_decompDimSet hdim
    (fun i ↦ (W i).finrank_submodule) (h𝒢_top W hW)

/-! ### Concrete intended-domain witnesses over `ℚ` -/

/-- Concrete intended-domain witness over `ℚ`: `[3, 3, 3; 3, 3, 3] ∈ decompSet ℚ 3`. -/
theorem witness_decompSet_333_rat : decompMat ![3, 3, 3] ![3, 3, 3] ∈ decompSet ℚ 3 :=
  mem_decompSet_333_333

/-- Concrete intended-domain witness over `ℚ`: `[4, 4, 4, 4; 16, 16, 16, 16] ∈ decompSet ℚ 4`. -/
theorem witness_decompSet_4444_rat :
    decompMat (fun _ : Fin 4 ↦ 4) (fun _ : Fin 4 ↦ 16) ∈ decompSet ℚ 4 :=
  mem_decompSet_higher_order_const (n := 4) (by decide)

/-- Concrete intended-domain witness over `ℚ`: order-3 blow-up `[6, 6, 6; 12, 12, 12]`. -/
theorem witness_decompSet_333_blowup_rat :
    decompMat (fun _ : Fin 3 ↦ 6) (fun _ : Fin 3 ↦ 12) ∈ decompSet ℚ 3 :=
  mem_decompSet_333_blowup (d₀ := 2) (by decide)

/-- Concrete intended-domain witness over `ℚ`: order-4 blow-up
`[8, 8, 8, 8; 128, 128, 128, 128]`. -/
theorem witness_decompSet_4444_blowup_rat :
    decompMat (fun _ : Fin 4 ↦ 8) (fun _ : Fin 4 ↦ 128) ∈ decompSet ℚ 4 :=
  mem_decompSet_higher_order_blowup (k := 4) (d := 2) (by decide) (by decide)

end Papers.arxiv_2205_15168
