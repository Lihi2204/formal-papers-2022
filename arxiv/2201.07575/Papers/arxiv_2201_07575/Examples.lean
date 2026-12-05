module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2201_07575.Defs
public import Papers.arxiv_2201_07575.WongSequence
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Darouach Counterexample and Illustrative Examples

This module formalizes Darouach's algebraic rank condition, the Section 3 counterexample
disproving Darouach's theorem, and all three illustrative examples from Section 5 of
Jaiswal, Berger, and Tomar (`arXiv:2201.07575v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_07575.DarouachCondition`: Darouach's block-matrix rank condition
   (Equation 2).
- `Papers.arxiv_2201_07575.darouachCondition_iff_rank_blockMatF_two`: Equivalence between
  `DarouachCondition` and $\mathrm{rank}\,\mathcal{F}_2 = \mathrm{rank}\,\mathcal{F}_{2,L}$.
- `Papers.arxiv_2201_07575.counterexE`, `counterexA`, `counterexC`, `counterexL`: The Section 3
  counterexample matrices.
- `Papers.arxiv_2201_07575.counterex_soln`: Distributional solution formula  on
  $[0, \infty)$ for the Section 3 counterexample.
- `Papers.arxiv_2201_07575.counterex_darouachCondition`,
  `Papers.arxiv_2201_07575.counterex_not_isPartiallyImpulseObservable`, and
  `Papers.arxiv_2201_07575.not_darouach_theorem`: Refutation of Theorem 1.
- `Papers.arxiv_2201_07575.exp1E`, `exp1A`, `exp1C`, `exp1L`,
  `Papers.arxiv_2201_07575.exp1_not_isPartiallyImpulseObservable`,
  `Papers.arxiv_2201_07575.exp1_rank_F3`, `Papers.arxiv_2201_07575.exp1_rank_FL3`:
  Example 1.
- `Papers.arxiv_2201_07575.exp2_rank_F4`, `Papers.arxiv_2201_07575.exp2_rank_FL4`:
  Example 2.
- `Papers.arxiv_2201_07575.exp3C`, `Papers.arxiv_2201_07575.exp3_impulse_formula`,
  `Papers.arxiv_2201_07575.exp3_isPartiallyImpulseObservable`,
  `Papers.arxiv_2201_07575.exp3_rank_F4`, `Papers.arxiv_2201_07575.exp3_rank_FL4`:
  Example 3.

## Source correspondence

- `main.tex:95-101`: Darouach's theorem and
  block-matrix rank criterion.
- `main.tex:238-251`: Section 3 counterexample and explicit
  distributional solution formula.
- `main.tex:593-603`: Example 1.
- `main.tex:605-610`: Example 2.
- `main.tex:614-635`: Example 3.

See `Papers/arxiv_2201_07575/README.md` for paper-wide formalization notes.
-/

public section

namespace Papers.arxiv_2201_07575

open Matrix Set
open scoped BigOperators

/-! ### Private rank-nullity and block-kernel helpers -/

private theorem rank_eq_of_ker_equiv {α β : Type*} [Fintype β] {d : ℕ}
    (M : Matrix α β ℝ) (e : LinearMap.ker M.mulVecLin ≃ₗ[ℝ] (Fin d → ℝ)) :
    M.rank = Fintype.card β - d := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = d := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hdom : Module.finrank ℝ (β → ℝ) = Fintype.card β :=
    Module.finrank_fintype_fun_eq_card ℝ
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℝ (β → ℝ) at hrn
  omega

private theorem rank_eq_of_sum_prod_ker_iff {K : Type*} [Field K] {α₁ α₂ : Type*} {n : ℕ}
    (M₁ : Matrix α₁ (Fin n ⊕ Fin n) K) (M₂ : Matrix α₂ (Fin 2 × Fin n) K)
    (hker : ∀ (u v : Fin n → K),
      Sum.elim u v ∈ LinearMap.ker M₁.mulVecLin ↔
        (fun q : Fin 2 × Fin n ↦ if q.1 = 0 then u q.2 else v q.2) ∈
          LinearMap.ker M₂.mulVecLin) :
    M₁.rank = M₂.rank := by
  let e : LinearMap.ker M₁.mulVecLin ≃ₗ[K] LinearMap.ker M₂.mulVecLin :=
    { toFun := fun w ↦
        ⟨fun q ↦ if q.1 = 0 then w.1 (Sum.inl q.2) else w.1 (Sum.inr q.2), by
          have hw : Sum.elim (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr) = w.1 := by ext k; cases k <;> rfl
          exact (hker (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr)).mp (hw.symm ▸ w.2)⟩
      invFun := fun v ↦
        ⟨Sum.elim (fun b ↦ v.1 (0, b)) (fun b ↦ v.1 (1, b)), by
          have hv : (fun q : Fin 2 × Fin n ↦ if q.1 = 0 then v.1 (0, q.2) else v.1 (1, q.2)) =
              v.1 := by ext ⟨i, b⟩; fin_cases i <;> rfl
          exact (hker (fun b ↦ v.1 (0, b)) (fun b ↦ v.1 (1, b))).mpr (hv.symm ▸ v.2)⟩
      map_add' := fun _ _ ↦ by ext ⟨i, b⟩; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext ⟨i, b⟩; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext k; cases k <;> simp
      right_inv := fun _ ↦ by ext ⟨i, b⟩; fin_cases i <;> simp }
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
  have hfe := LinearEquiv.finrank_eq e
  have hd₁ : Module.finrank K (Fin n ⊕ Fin n → K) = n + n := by simp [Fintype.card_sum]
  have hd₂ : Module.finrank K (Fin 2 × Fin n → K) = 2 * n := by simp [Fintype.card_prod]
  change M₁.rank + Module.finrank K (LinearMap.ker M₁.mulVecLin) =
    Module.finrank K (Fin n ⊕ Fin n → K) at hrn₁
  change M₂.rank + Module.finrank K (LinearMap.ker M₂.mulVecLin) =
    Module.finrank K (Fin 2 × Fin n → K) at hrn₂
  omega

private theorem mem_ker_blockMatF_iff {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (l : ℕ) (v : Fin l × Fin n → K) :
    v ∈ LinearMap.ker (blockMatF E A C l).mulVecLin ↔
      ∀ i : Fin l,
        if h : i.1 + 1 < l then
          E *ᵥ (fun b ↦ v (i, b)) + A *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0 ∧
          C *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0
        else
          E *ᵥ (fun b ↦ v (i, b)) = 0 := by
  rw [blockMatF_def, mem_ker_blockBidiag]
  constructor
  · intro hv i
    have hi := hv i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi
      exact ⟨by ext a; simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using
          congr_fun hi (Sum.inl a),
        by ext a; simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using
          congr_fun hi (Sum.inr a)⟩
    · simp only [h, ↓reduceDIte] at hi
      ext a; simpa [barE_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inl a)
  · intro hv i
    have hi := hv i
    split_ifs with h <;> simp only [h, ↓reduceDIte] at hi
    · ext a; rcases a with a | a
      · simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congr_fun hi.1 a
      · simpa [barE_def, barA_def, Matrix.fromRows_mulVec] using congr_fun hi.2 a
    · ext a; rcases a with a | a
      · simpa [barE_def, Matrix.fromRows_mulVec] using congr_fun hi a
      · simp [barE_def, Matrix.fromRows_mulVec]

private theorem mem_ker_blockMatFL_iff_local {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ) (v : Fin l × Fin n → K) :
    v ∈ LinearMap.ker (blockMatFL E A C L l).mulVecLin ↔
      v ∈ LinearMap.ker (blockMatF E A C l).mulVecLin ∧
      ∀ j : Fin l, 0 < j.1 → L *ᵥ (fun b ↦ v (j, b)) = 0 := by
  rw [blockMatFL_def, blockMatF_def, mem_ker_blockBidiag, mem_ker_blockBidiag]
  constructor
  · intro hv
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · have hi := hv i
      split_ifs with h <;> simp only [h, ↓reduceDIte] at hi
      · ext a; simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inl a)
      · ext a; simpa [barE₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inl a)
    · let i : Fin l := ⟨j.1 - 1, by omega⟩
      have h : i.1 + 1 < l := by dsimp [i]; omega
      have hij : (⟨i.1 + 1, h⟩ : Fin l) = j := Fin.ext (by dsimp [i]; omega)
      have hi := hv i; simp only [h, ↓reduceDIte, hij] at hi
      ext a; simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inr a)
  · rintro ⟨hvF, hvL⟩ i
    have hi := hvF i
    split_ifs with h <;> simp only [h, ↓reduceDIte] at hi
    · have hL := hvL ⟨i.1 + 1, h⟩ (Nat.succ_pos i.1)
      ext a; rcases a with a | a
      · simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi a
      · simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hL a
    · ext a; rcases a with a | a
      · simpa [barE₁_def, Matrix.fromRows_mulVec] using congr_fun hi a
      · simp [barE₁_def, Matrix.fromRows_mulVec]

/-! ### Darouach's algebraic rank condition -/

/-- Darouach's algebraic rank condition for partial impulse observability of `(E, A, C)` with
respect to `L`: the block matrix `[E, A; 0, E; 0, C; 0, L]` has the same rank as
`[E, A; 0, E; 0, C]`. -/
def DarouachCondition {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) : Prop :=
  (Matrix.fromBlocks E A (0 : Matrix ((Fin m ⊕ Fin p) ⊕ Fin r) (Fin n) K)
      (Matrix.fromRows (Matrix.fromRows E C) L)).rank =
    (Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) K)
      (Matrix.fromRows E C)).rank

theorem darouachCondition_def {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    DarouachCondition E A C L =
      ((Matrix.fromBlocks E A (0 : Matrix ((Fin m ⊕ Fin p) ⊕ Fin r) (Fin n) K)
          (Matrix.fromRows (Matrix.fromRows E C) L)).rank =
        (Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) K)
          (Matrix.fromRows E C)).rank) := by rfl

private theorem mem_ker_blockMatF_two {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (v : Fin 2 × Fin n → K) :
    v ∈ LinearMap.ker (blockMatF E A C 2).mulVecLin ↔
      E *ᵥ (fun b ↦ v (0, b)) + A *ᵥ (fun b ↦ v (1, b)) = 0 ∧
      E *ᵥ (fun b ↦ v (1, b)) = 0 ∧ C *ᵥ (fun b ↦ v (1, b)) = 0 := by
  rw [mem_ker_blockMatF_iff]
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hv 1
    simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte] at h0
    simp only [Fin.val_one, Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte] at h1
    exact ⟨h0.1, h1, h0.2⟩
  · rintro ⟨hEA, hE, hC⟩ i
    fin_cases i
    · simpa using And.intro hEA hC
    · simpa using hE

/-- Darouach's rank condition is equivalent to the two-block rank equality
`rank (blockMatF E A C 2) = rank (blockMatFL E A C L 2)`. -/
theorem darouachCondition_iff_rank_blockMatF_two {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    DarouachCondition E A C L ↔
      (blockMatF E A C 2).rank = (blockMatFL E A C L 2).rank := by
  have hRhs :
      (Matrix.fromBlocks E A (0 : Matrix (Fin m ⊕ Fin p) (Fin n) K)
        (Matrix.fromRows E C)).rank = (blockMatF E A C 2).rank := by
    refine rank_eq_of_sum_prod_ker_iff _ _ fun u v ↦ ?_
    rw [mem_ker_blockMatF_two]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, ↓reduceIte,
      one_ne_zero]
    constructor
    · intro hw
      refine ⟨by ext i; simpa using congr_fun hw (Sum.inl i),
        by ext i; simpa [Matrix.fromRows_mulVec] using congr_fun hw (Sum.inr (Sum.inl i)),
        by ext i; simpa [Matrix.fromRows_mulVec] using congr_fun hw (Sum.inr (Sum.inr i))⟩
    · rintro ⟨hEA, hE, hC⟩
      ext k; rcases k with i | (i | i)
      · simpa using congr_fun hEA i
      · simpa [Matrix.fromRows_mulVec] using congr_fun hE i
      · simpa [Matrix.fromRows_mulVec] using congr_fun hC i
  have hLhs :
      (Matrix.fromBlocks E A (0 : Matrix ((Fin m ⊕ Fin p) ⊕ Fin r) (Fin n) K)
        (Matrix.fromRows (Matrix.fromRows E C) L)).rank = (blockMatFL E A C L 2).rank := by
    refine rank_eq_of_sum_prod_ker_iff _ _ fun u v ↦ ?_
    rw [mem_ker_blockMatFL_iff_local, mem_ker_blockMatF_two]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, ↓reduceIte,
      one_ne_zero]
    constructor
    · intro hw
      refine ⟨⟨by ext i; simpa using congr_fun hw (Sum.inl i),
          by ext i; simpa [Matrix.fromRows_mulVec] using
            congr_fun hw (Sum.inr (Sum.inl (Sum.inl i))),
          by ext i; simpa [Matrix.fromRows_mulVec] using
            congr_fun hw (Sum.inr (Sum.inl (Sum.inr i)))⟩,
        fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd hj (by decide)
      · ext i; simpa [Matrix.fromRows_mulVec] using congr_fun hw (Sum.inr (Sum.inr i))
    · rintro ⟨⟨hEA, hE, hC⟩, hL⟩
      have hL1 : L *ᵥ v = 0 := by simpa using hL 1 (by decide)
      ext k; rcases k with i | ((i | i) | i)
      · simpa using congr_fun hEA i
      · simpa [Matrix.fromRows_mulVec] using congr_fun hE i
      · simpa [Matrix.fromRows_mulVec] using congr_fun hC i
      · simpa [Matrix.fromRows_mulVec] using congr_fun hL1 i
  rw [darouachCondition_def, hLhs, hRhs, eq_comm]

/-! ### Section 3 counterexample and disproof of Darouach's theorem -/

/-- The nilpotent Jordan-block matrix `E` of the counterexample system. -/
def counterexE : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

theorem counterexE_def : counterexE = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by rfl

/-- The identity matrix `A = I` of the counterexample system. -/
def counterexA : Matrix (Fin 3) (Fin 3) ℝ := 1

theorem counterexA_def : counterexA = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- The measured output matrix `C = [0, 0, 1]` of the counterexample system. -/
def counterexC : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]

theorem counterexC_def : counterexC = !![0, 0, 1] := by rfl

/-- The unknown output matrix `L = [0, 1, 0]` of the counterexample system. -/
def counterexL : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 0]

theorem counterexL_def : counterexL = !![0, 1, 0] := by rfl

private theorem counterexE_mulVec (v : Fin 3 → ℝ) : counterexE *ᵥ v = ![v 1, v 2, 0] := by
  ext j; fin_cases j <;> simp [counterexE_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem counterexE_sq_mulVec (v : Fin 3 → ℝ) : counterexE ^ 2 *ᵥ v = ![v 2, 0, 0] := by
  rw [sq, ← Matrix.mulVec_mulVec, counterexE_mulVec, counterexE_mulVec]
  ext j; fin_cases j <;> simp

private theorem counterexA_mulVec (v : Fin 3 → ℝ) : counterexA *ᵥ v = v := by
  simp [counterexA_def]

private theorem counterexC_mulVec (v : Fin 3 → ℝ) : counterexC *ᵥ v = ![v 2] := by
  ext j; fin_cases j; simp [counterexC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem counterexL_mulVec (v : Fin 3 → ℝ) : counterexL *ᵥ v = ![v 1] := by
  ext j; fin_cases j; simp [counterexL_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem pwDeriv_zero_of_eq_zero_Ici {f : ℝ → ℝ} (hf : ∀ s ≥ 0, f s = 0)
    {t : ℝ} (ht : 0 ≤ t) : pwDeriv f t = 0 := by
  rw [pwDeriv_eq_of_eqOn_Ico (lt_add_one t) (differentiableAt_const (0 : ℝ))]
  · exact deriv_const t (0 : ℝ)
  · intro s hs; exact hf s (ht.trans hs.1)

private theorem leftLim_zero_of_eq_zero_Ici {f : ℝ → ℝ} (hf : ∀ s ≥ 0, f s = 0)
    {t : ℝ} (ht : 0 < t) : leftLim f t = 0 := by
  refine leftLim_eq_of_eqOn_Ioo ht continuousAt_const ?_
  intro s hs; exact hf s (by linarith [hs.1])

private theorem counterex_soln_of_satisfies {x : Fin 3 → PwSmoothDist}
    (hx : SatisfiesDescriptorSysOnIciZero counterexE counterexA x) (i : Fin 3) :
    PwSmoothDist.EqOnIciZero (x i)
      (-((counterexE *ᵥ fun j ↦ leftLim (x j).reg 0) i • diracImpulse 0 0) -
       ((counterexE ^ 2 *ᵥ fun j ↦ leftLim (x j).reg 0) i • diracImpulse 0 1)) := by
  rw [satisfiesDescriptorSysOnIciZero_iff] at hx
  have hx2 := (PwSmoothDist.eqOnIciZero_iff _ _).mp (hx 2)
  have hx1 := (PwSmoothDist.eqOnIciZero_iff _ _).mp (hx 1)
  have hx0 := (PwSmoothDist.eqOnIciZero_iff _ _).mp (hx 0)
  have hx2_reg : ∀ t ≥ 0, (x 2).reg t = 0 := fun t ht ↦ by
    simpa [counterexE_mulVec, counterexA_mulVec] using (hx2.1 t ht).symm
  have hx2_imp : ∀ t ≥ 0, (x 2).impulse t = 0 := fun t ht ↦ by
    ext k; simpa [counterexE_mulVec, counterexA_mulVec] using
      (congr_arg (fun p : ℕ →₀ ℝ ↦ p k) (hx2.2 t ht)).symm
  have hx1_reg : ∀ t ≥ 0, (x 1).reg t = 0 := fun t ht ↦ by
    have h : (x 1).reg t = (x 2).deriv.reg t := by
      simpa [counterexE_mulVec, counterexA_mulVec] using (hx1.1 t ht).symm
    rw [h, PwSmoothDist.deriv_reg]
    exact pwDeriv_zero_of_eq_zero_Ici hx2_reg ht
  have hx0_reg : ∀ t ≥ 0, (x 0).reg t = 0 := fun t ht ↦ by
    have h : (x 0).reg t = (x 1).deriv.reg t := by
      simpa [counterexE_mulVec, counterexA_mulVec] using (hx0.1 t ht).symm
    rw [h, PwSmoothDist.deriv_reg]
    exact pwDeriv_zero_of_eq_zero_Ici hx1_reg ht
  have hx1_imp_k : ∀ t ≥ 0, ∀ k : ℕ,
      (x 1).impulse t k = if t = 0 ∧ k = 0 then -leftLim (x 2).reg 0 else 0 := fun t ht k ↦ by
    have h : (x 1).impulse t k = (x 2).deriv.impulse t k := by
      simpa [counterexE_mulVec, counterexA_mulVec] using
        (congr_arg (fun p : ℕ →₀ ℝ ↦ p k) (hx1.2 t ht)).symm
    rw [h]
    cases k with
    | zero =>
      rw [PwSmoothDist.deriv_impulse_zero, hx2_reg t ht]
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · rw [leftLim_zero_of_eq_zero_Ici hx2_reg hpos]; simp [ne_of_gt hpos]
    | succ k => rw [PwSmoothDist.deriv_impulse_succ, hx2_imp t ht]; simp
  have hx0_imp_k : ∀ t ≥ 0, ∀ k : ℕ,
      (x 0).impulse t k =
        (if t = 0 ∧ k = 0 then -leftLim (x 1).reg 0 else 0) +
        (if t = 0 ∧ k = 1 then -leftLim (x 2).reg 0 else 0) := fun t ht k ↦ by
    have h : (x 0).impulse t k = (x 1).deriv.impulse t k := by
      simpa [counterexE_mulVec, counterexA_mulVec] using
        (congr_arg (fun p : ℕ →₀ ℝ ↦ p k) (hx0.2 t ht)).symm
    rw [h]
    cases k with
    | zero =>
      rw [PwSmoothDist.deriv_impulse_zero, hx1_reg t ht]
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · rw [leftLim_zero_of_eq_zero_Ici hx1_reg hpos]; simp [ne_of_gt hpos]
    | succ k => rw [PwSmoothDist.deriv_impulse_succ, hx1_imp_k t ht k]; cases k <;> simp
  rw [counterexE_mulVec, counterexE_sq_mulVec, PwSmoothDist.eqOnIciZero_iff]
  fin_cases i
  · refine ⟨fun t ht ↦ by simpa using hx0_reg t ht, fun t ht ↦ ?_⟩
    ext k; change (x 0).impulse t k = _; rw [hx0_imp_k t ht k]
    simp [diracImpulse_impulse_apply, eq_comm]; split_ifs <;> ring
  · refine ⟨fun t ht ↦ by simpa using hx1_reg t ht, fun t ht ↦ ?_⟩
    ext k; change (x 1).impulse t k = _; rw [hx1_imp_k t ht k]
    simp [diracImpulse_impulse_apply, eq_comm]; split_ifs <;> ring
  · refine ⟨fun t ht ↦ by simpa using hx2_reg t ht, fun t ht ↦ ?_⟩
    ext k; change (x 2).impulse t k = _; rw [hx2_imp t ht]; simp

/-- Every distributional solution `(x, y, z)` in the ITP-behavior of the counterexample system
satisfies `x|_{[0, ∞)} = -δ • (E *ᵥ x(0-)) - δ' • (E^2 *ᵥ x(0-))` componentwise on `[0, ∞)`. -/
theorem counterex_soln {x : Fin 3 → PwSmoothDist} {y z : Fin 1 → PwSmoothDist}
    (h : (x, y, z) ∈ itpBehavior counterexE counterexA counterexC counterexL) (i : Fin 3) :
    PwSmoothDist.EqOnIciZero (x i)
      (-((counterexE *ᵥ fun j ↦ leftLim (x j).reg 0) i • diracImpulse 0 0) -
       ((counterexE ^ 2 *ᵥ fun j ↦ leftLim (x j).reg 0) i • diracImpulse 0 1)) :=
  counterex_soln_of_satisfies ((mem_itpBehavior_iff _ _ _ _ _ _ _).mp h).1 i

/-- The counterexample system satisfies Darouach's algebraic rank condition. -/
theorem counterex_darouachCondition :
    DarouachCondition counterexE counterexA counterexC counterexL := by
  rw [darouachCondition_iff_rank_blockMatF_two, rank_blockMatF_eq_rank_blockMatFL_iff_ker]
  intro v hv i hi
  fin_cases i
  · exact absurd hi (by decide)
  · have hE := ((mem_ker_blockMatF_two counterexE counterexA counterexC v).mp hv).2.1
    have hv11 : v (1, 1) = 0 := by simpa [counterexE_mulVec] using congr_fun hE 0
    rw [counterexL_mulVec]
    ext a; fin_cases a; simpa using hv11

/-- The counterexample system is not partially impulse observable with respect to `counterexL`. -/
theorem counterex_not_isPartiallyImpulseObservable :
    ¬ IsPartiallyImpulseObservable counterexE counterexA counterexC counterexL := by
  intro hobs
  rw [isPartiallyImpulseObservable_iff_forall_sol] at hobs
  let c1 : PwSmoothDist := PwSmoothDist.ofPwSmooth (fun _ ↦ 1) (isPwSmooth_const 1)
  have hc1_deriv : c1.deriv = 0 := by
    ext t k
    · simp only [c1, PwSmoothDist.deriv_reg, PwSmoothDist.ofPwSmooth_reg, PwSmoothDist.zero_reg,
        Pi.zero_apply]
      rw [pwDeriv_eq_of_eqOn_Ico (lt_add_one t) (differentiableAt_const (1 : ℝ)) (fun _ _ ↦ rfl)]
      exact deriv_const t (1 : ℝ)
    · cases k with
      | zero =>
        simp only [c1, PwSmoothDist.deriv_impulse_zero, PwSmoothDist.ofPwSmooth_reg,
          PwSmoothDist.zero_impulse, Pi.zero_apply, Finsupp.zero_apply]
        rw [leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const (fun _ _ ↦ rfl)]; ring
      | succ k => simp [c1]
  let x : Fin 3 → PwSmoothDist := ![-diracImpulse 0 1, -diracImpulse 0 0, c1 - heavisideDist 0]
  have hx : SatisfiesDescriptorSysOnIciZero counterexE counterexA x := by
    rw [satisfiesDescriptorSysOnIciZero_iff]
    intro i; rw [PwSmoothDist.eqOnIciZero_iff]
    fin_cases i
    · exact ⟨fun t _ ↦ by
          simp [distVec_def, counterexE_def, counterexA_def, x, Fin.sum_univ_three],
        fun t _ ↦ by
          ext k; simp [distVec_def, counterexE_def, counterexA_def, x, Fin.sum_univ_three]⟩
    · exact ⟨fun t _ ↦ by
          simp [distVec_def, counterexE_def, counterexA_def, x, hc1_deriv, Fin.sum_univ_three],
        fun t _ ↦ by
          ext k; simp [distVec_def, counterexE_def, counterexA_def, x, hc1_deriv,
            Fin.sum_univ_three]⟩
    · exact ⟨fun t ht ↦ by
          have hnot : ¬ t < 0 := not_lt.mpr ht
          simp [distVec_def, counterexE_def, counterexA_def, x, c1, hnot, Fin.sum_univ_three],
        fun t _ ↦ by
          ext k; simp [distVec_def, counterexE_def, counterexA_def, x, c1, Fin.sum_univ_three]⟩
  have hy : ∀ t ≥ 0, ∀ i : Fin 1, (distVec counterexC x i).impulse t = 0 := by
    intro t _ i; fin_cases i; ext k; simp [distVec_def, counterexC_def, x, c1, Fin.sum_univ_three]
  have hz0 := congr_fun (congr_arg DFunLike.coe (hobs x hx hy 0 (le_refl 0) 0)) 0
  simp [distVec_def, counterexL_def, x, Fin.sum_univ_three] at hz0

/-- Refutation of Darouach's theorem: partial impulse observability is not in general equivalent
to `DarouachCondition`. -/
theorem not_darouach_theorem :
    ¬ ∀ {m n p r : ℕ} (E A : Matrix (Fin m) (Fin n) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin r) (Fin n) ℝ),
      IsPartiallyImpulseObservable E A C L ↔ DarouachCondition E A C L := by
  intro h
  exact counterex_not_isPartiallyImpulseObservable
    ((h counterexE counterexA counterexC counterexL).mpr counterex_darouachCondition)

/-! ### Illustrative Example 1 -/

/-- The matrix `E = [1, 0]` of the first illustrative example. -/
def exp1E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

theorem exp1E_def : exp1E = !![1, 0] := by rfl

/-- The matrix `A = [0, 1]` of the first illustrative example. -/
def exp1A : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

theorem exp1A_def : exp1A = !![0, 1] := by rfl

/-- The measured output matrix `C = [1, 0]` of the first illustrative example. -/
def exp1C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

theorem exp1C_def : exp1C = !![1, 0] := by rfl

/-- The unknown output matrix `L = [0, 1]` of the first illustrative example. -/
def exp1L : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

theorem exp1L_def : exp1L = !![0, 1] := by rfl

private theorem exp1E_mulVec (v : Fin 2 → ℝ) : exp1E *ᵥ v = ![v 0] := by
  ext j; fin_cases j; simp [exp1E_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exp1A_mulVec (v : Fin 2 → ℝ) : exp1A *ᵥ v = ![v 1] := by
  ext j; fin_cases j; simp [exp1A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exp1C_mulVec (v : Fin 2 → ℝ) : exp1C *ᵥ v = ![v 0] := exp1E_mulVec v

private theorem exp1L_mulVec (v : Fin 2 → ℝ) : exp1L *ᵥ v = ![v 1] := exp1A_mulVec v

/-- The first illustrative example is not partially impulse observable with respect to `exp1L`,
witnessed by `x₁ = heavisideDist 0` and `x₂ = diracImpulse 0 0`. -/
theorem exp1_not_isPartiallyImpulseObservable :
    ¬ IsPartiallyImpulseObservable exp1E exp1A exp1C exp1L := by
  intro hobs
  rw [isPartiallyImpulseObservable_iff_forall_sol] at hobs
  let x : Fin 2 → PwSmoothDist := ![heavisideDist 0, diracImpulse 0 0]
  have hx : SatisfiesDescriptorSysOnIciZero exp1E exp1A x := by
    rw [satisfiesDescriptorSysOnIciZero_iff]
    intro i; fin_cases i; rw [PwSmoothDist.eqOnIciZero_iff]
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [distVec_def, exp1E_def, exp1A_def, x, Fin.sum_univ_two]
    · ext k; simp [distVec_def, exp1E_def, exp1A_def, x, Fin.sum_univ_two]
  have hy : ∀ t ≥ 0, ∀ i : Fin 1, (distVec exp1C x i).impulse t = 0 := by
    intro t _ i; fin_cases i; ext k
    simp [distVec_def, exp1C_def, x, Fin.sum_univ_two]
  have hz := hobs x hx hy 0 (le_refl 0) 0
  have hz0 := congr_fun (congr_arg DFunLike.coe hz) 0
  simp [distVec_def, exp1L_def, x, Fin.sum_univ_two] at hz0

private theorem mem_ker_exp1_F3 (v : Fin 3 × Fin 2 → ℝ) :
    v ∈ LinearMap.ker (blockMatF exp1E exp1A exp1C 3).mulVecLin ↔
      v (0, 0) = -v (1, 1) ∧ v (1, 0) = 0 ∧ v (2, 0) = 0 ∧ v (2, 1) = 0 := by
  rw [mem_ker_blockMatF_iff]
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hv 1
    simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
      exp1E_mulVec, exp1A_mulVec, exp1C_mulVec] at h0
    simp only [Fin.val_one, Nat.reduceAdd, Nat.lt_add_one, ↓reduceDIte,
      exp1E_mulVec, exp1A_mulVec, exp1C_mulVec] at h1
    have h0E : v (0, 0) + v (1, 1) = 0 := by simpa using congr_fun h0.1 0
    have h0C : v (1, 0) = 0 := by simpa using congr_fun h0.2 0
    have h1E : v (1, 0) + v (2, 1) = 0 := by simpa using congr_fun h1.1 0
    have h1C : v (2, 0) = 0 := by simpa using congr_fun h1.2 0
    exact ⟨by linarith, h0C, h1C, by linarith⟩
  · rintro ⟨h00, h10, h20, h21⟩ i
    fin_cases i <;> simp [exp1E_mulVec, exp1A_mulVec, exp1C_mulVec, h00, h10, h20, h21]

/-- In the first illustrative example, the three-block matrix `blockMatF` has rank `4`. -/
theorem exp1_rank_F3 : (blockMatF exp1E exp1A exp1C 3).rank = 4 := by
  let e : LinearMap.ker (blockMatF exp1E exp1A exp1C 3).mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v.1 (0, 1), v.1 (1, 1)]
      invFun := fun c ↦
        ⟨fun q ↦ if q = (0, 0) then -c 1 else if q = (0, 1) then c 0
          else if q = (1, 1) then c 1 else 0, by rw [mem_ker_exp1_F3]; simp⟩
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      left_inv := fun v ↦ by
        rcases (mem_ker_exp1_F3 v.1).mp v.2 with ⟨h00, h10, h20, h21⟩
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h00, h10, h20, h21]
      right_inv := fun _ ↦ by ext j; fin_cases j <;> simp }
  simpa [Fintype.card_prod] using rank_eq_of_ker_equiv (blockMatF exp1E exp1A exp1C 3) e

/-- In the first illustrative example, the extended three-block matrix `blockMatFL` has rank `5`. -/
theorem exp1_rank_FL3 : (blockMatFL exp1E exp1A exp1C exp1L 3).rank = 5 := by
  have hker : ∀ v : Fin 3 × Fin 2 → ℝ,
      v ∈ LinearMap.ker (blockMatFL exp1E exp1A exp1C exp1L 3).mulVecLin ↔
        v (0, 0) = 0 ∧ v (1, 0) = 0 ∧ v (1, 1) = 0 ∧ v (2, 0) = 0 ∧ v (2, 1) = 0 := by
    intro v
    rw [mem_ker_blockMatFL_iff_local, mem_ker_exp1_F3]
    constructor
    · rintro ⟨⟨h00, h10, h20, h21⟩, hL⟩
      have h11 : v (1, 1) = 0 := by simpa [exp1L_mulVec] using congr_fun (hL 1 (by decide)) 0
      exact ⟨by linarith, h10, h11, h20, h21⟩
    · rintro ⟨h00, h10, h11, h20, h21⟩
      refine ⟨⟨by linarith, h10, h20, h21⟩, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd hj (by decide)
      · simp [exp1L_mulVec, h11]
      · simp [exp1L_mulVec, h21]
  let e : LinearMap.ker (blockMatFL exp1E exp1A exp1C exp1L 3).mulVecLin ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun v ↦ ![v.1 (0, 1)]
      invFun := fun c ↦ ⟨fun q ↦ if q = (0, 1) then c 0 else 0, by rw [hker]; simp⟩
      map_add' := fun _ _ ↦ by ext j; fin_cases j; simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j; simp
      left_inv := fun v ↦ by
        rcases (hker v.1).mp v.2 with ⟨h00, h10, h11, h20, h21⟩
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, h20, h21]
      right_inv := fun _ ↦ by ext j; fin_cases j; simp }
  simpa [Fintype.card_prod] using rank_eq_of_ker_equiv (blockMatFL exp1E exp1A exp1C exp1L 3) e

/-! ### Illustrative Example 2 -/

private theorem mem_ker_counterex_F4_iff {p : ℕ} (C : Matrix (Fin p) (Fin 3) ℝ)
    (v : Fin 4 × Fin 3 → ℝ) :
    v ∈ LinearMap.ker (blockMatF counterexE counterexA C 4).mulVecLin ↔
      v (1, 0) = -v (0, 1) ∧ v (1, 1) = -v (0, 2) ∧ v (1, 2) = 0 ∧
      v (2, 0) = v (0, 2) ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 ∧
      v (3, 0) = 0 ∧ v (3, 1) = 0 ∧ v (3, 2) = 0 ∧
      C *ᵥ (fun b ↦ v (1, b)) = 0 ∧ C *ᵥ (fun b ↦ v (2, b)) = 0 ∧
      C *ᵥ (fun b ↦ v (3, b)) = 0 := by
  rw [mem_ker_blockMatF_iff]
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 : ![v (3, 1), v (3, 2), 0] = (0 : Fin 3 → ℝ) := by
      simpa [counterexE_mulVec] using hv 3
    simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
      counterexE_mulVec, counterexA_mulVec] at h0
    simp only [Fin.val_one, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      counterexE_mulVec, counterexA_mulVec] at h1
    simp only [Fin.val_two, Nat.reduceAdd, Nat.lt_add_one, ↓reduceDIte,
      counterexE_mulVec, counterexA_mulVec] at h2
    have e31 : v (3, 1) = 0 := by simpa using congr_fun h3 0
    have e32 : v (3, 2) = 0 := by simpa using congr_fun h3 1
    have e20 : v (2, 1) + v (3, 0) = 0 := by simpa using congr_fun h2.1 0
    have e21 : v (2, 2) + v (3, 1) = 0 := by simpa using congr_fun h2.1 1
    have e10 : v (1, 1) + v (2, 0) = 0 := by simpa using congr_fun h1.1 0
    have e11 : v (1, 2) + v (2, 1) = 0 := by simpa using congr_fun h1.1 1
    have e00 : v (0, 1) + v (1, 0) = 0 := by simpa using congr_fun h0.1 0
    have e01 : v (0, 2) + v (1, 1) = 0 := by simpa using congr_fun h0.1 1
    have e02 : v (1, 2) = 0 := by simpa using congr_fun h0.1 2
    exact ⟨by linarith, by linarith, e02, by linarith, by linarith, by linarith,
      by linarith, e31, e32, h0.2, h1.2, h2.2⟩
  · rintro ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32, hc1, hc2, hc3⟩ i
    fin_cases i
    · exact ⟨by ext a; fin_cases a <;>
        simp [counterexE_mulVec, counterexA_mulVec, h10, h11, h12], hc1⟩
    · exact ⟨by ext a; fin_cases a <;>
        simp [counterexE_mulVec, counterexA_mulVec, h11, h12, h20, h21, h22], hc2⟩
    · exact ⟨by ext a; fin_cases a <;>
        simp [counterexE_mulVec, counterexA_mulVec, h21, h22, h30, h31, h32], hc3⟩
    · ext a; fin_cases a <;> simp [counterexE_mulVec, h31, h32]

private theorem mem_ker_exp2_F4 (v : Fin 4 × Fin 3 → ℝ) :
    v ∈ LinearMap.ker (blockMatF counterexE counterexA counterexC 4).mulVecLin ↔
      v (1, 0) = -v (0, 1) ∧ v (1, 1) = -v (0, 2) ∧ v (1, 2) = 0 ∧
      v (2, 0) = v (0, 2) ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 ∧
      v (3, 0) = 0 ∧ v (3, 1) = 0 ∧ v (3, 2) = 0 := by
  rw [mem_ker_counterex_F4_iff]
  constructor
  · rintro ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32, -, -, -⟩
    exact ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
  · rintro ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
    exact ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32,
      by simp [counterexC_mulVec, h12], by simp [counterexC_mulVec, h22],
      by simp [counterexC_mulVec, h32]⟩

/-- In the second illustrative example, the four-block matrix `blockMatF` has rank `9`. -/
theorem exp2_rank_F4 : (blockMatF counterexE counterexA counterexC 4).rank = 9 := by
  let e : LinearMap.ker (blockMatF counterexE counterexA counterexC 4).mulVecLin ≃ₗ[ℝ]
      (Fin 3 → ℝ) :=
    { toFun := fun v ↦ ![v.1 (0, 0), v.1 (0, 1), v.1 (0, 2)]
      invFun := fun c ↦
        ⟨fun q ↦ if q = (0, 0) then c 0 else if q = (0, 1) then c 1 else if q = (0, 2) then c 2
          else if q = (1, 0) then -c 1 else if q = (1, 1) then -c 2
          else if q = (2, 0) then c 2 else 0, by rw [mem_ker_exp2_F4]; simp⟩
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      left_inv := fun v ↦ by
        rcases (mem_ker_exp2_F4 v.1).mp v.2 with
          ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h10, h11, h12, h20, h21, h22, h30, h31, h32]
      right_inv := fun _ ↦ by ext j; fin_cases j <;> simp }
  simpa [Fintype.card_prod] using
    rank_eq_of_ker_equiv (blockMatF counterexE counterexA counterexC 4) e

/-- In the second illustrative example, the extended four-block matrix `blockMatFL` has rank
`10`. -/
theorem exp2_rank_FL4 : (blockMatFL counterexE counterexA counterexC counterexL 4).rank = 10 := by
  have hker : ∀ v : Fin 4 × Fin 3 → ℝ,
      v ∈ LinearMap.ker (blockMatFL counterexE counterexA counterexC counterexL 4).mulVecLin ↔
        v (0, 2) = 0 ∧ v (1, 0) = -v (0, 1) ∧ v (1, 1) = 0 ∧ v (1, 2) = 0 ∧
        v (2, 0) = 0 ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 ∧
        v (3, 0) = 0 ∧ v (3, 1) = 0 ∧ v (3, 2) = 0 := by
    intro v
    rw [mem_ker_blockMatFL_iff_local, mem_ker_exp2_F4]
    constructor
    · rintro ⟨⟨h10, h11, h12, h20, h21, h22, h30, h31, h32⟩, hL⟩
      have hv11 : v (1, 1) = 0 := by simpa [counterexL_mulVec] using congr_fun (hL 1 (by decide)) 0
      refine ⟨by linarith, h10, hv11, h12, by linarith, h21, h22, h30, h31, h32⟩
    · rintro ⟨h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
      refine ⟨⟨h10, by linarith, h12, by linarith, h21, h22, h30, h31, h32⟩, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd hj (by decide)
      · simp [counterexL_mulVec, h11]
      · simp [counterexL_mulVec, h21]
      · simp [counterexL_mulVec, h31]
  let e : LinearMap.ker
      (blockMatFL counterexE counterexA counterexC counterexL 4).mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v.1 (0, 0), v.1 (0, 1)]
      invFun := fun c ↦
        ⟨fun q ↦ if q = (0, 0) then c 0 else if q = (0, 1) then c 1
          else if q = (1, 0) then -c 1 else 0, by rw [hker]; simp⟩
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      left_inv := fun v ↦ by
        rcases (hker v.1).mp v.2 with
          ⟨h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
      right_inv := fun _ ↦ by ext j; fin_cases j <;> simp }
  simpa [Fintype.card_prod] using
    rank_eq_of_ker_equiv (blockMatFL counterexE counterexA counterexC counterexL 4) e

/-! ### Illustrative Example 3 -/

/-- The measured output matrix `C = [1, 0, 0]` of the third illustrative example. -/
def exp3C : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

theorem exp3C_def : exp3C = !![1, 0, 0] := by rfl

private theorem exp3C_mulVec (v : Fin 3 → ℝ) : exp3C *ᵥ v = ![v 0] := by
  ext j; fin_cases j; simp [exp3C_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit impulsive parts of `y` and `z` on `[0, ∞)` for every solution `(x, y, z)` in the
ITP-behavior of the third illustrative example. -/
theorem exp3_impulse_formula {x : Fin 3 → PwSmoothDist} {y z : Fin 1 → PwSmoothDist}
    (h : (x, y, z) ∈ itpBehavior counterexE counterexA exp3C counterexL) :
    (y 0).impulse 0 =
      (-(leftLim (x 1).reg 0 • diracImpulse 0 0) -
        leftLim (x 2).reg 0 • diracImpulse 0 1).impulse 0 ∧
    (z 0).impulse 0 = (-(leftLim (x 2).reg 0 • diracImpulse 0 0)).impulse 0 ∧
    (∀ t > 0, (y 0).impulse t = 0 ∧ (z 0).impulse t = 0) := by
  rcases (mem_itpBehavior_iff _ _ _ _ _ _ _).mp h with ⟨hsys, hy_mem, hz_mem⟩
  have hsol := fun i ↦ (PwSmoothDist.eqOnIciZero_iff _ _).mp (counterex_soln_of_satisfies hsys i)
  have hy_eq : ∀ t ≥ 0, (y 0).impulse t = (x 0).impulse t := fun t ht ↦ by
    rw [((PwSmoothDist.eqOnIciZero_iff _ _).mp (hy_mem 0)).2 t ht]
    ext k; simp [distVec_def, exp3C_def, Fin.sum_univ_three]
  have hz_eq : ∀ t ≥ 0, (z 0).impulse t = (x 1).impulse t := fun t ht ↦ by
    rw [((PwSmoothDist.eqOnIciZero_iff _ _).mp (hz_mem 0)).2 t ht]
    ext k; simp [distVec_def, counterexL_def, Fin.sum_univ_three]
  refine ⟨?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [hy_eq 0 (le_refl 0), (hsol 0).2 0 (le_refl 0), counterexE_mulVec, counterexE_sq_mulVec]
    rfl
  · rw [hz_eq 0 (le_refl 0), (hsol 1).2 0 (le_refl 0), counterexE_mulVec, counterexE_sq_mulVec]
    ext k; simp
  · have hne : t ≠ 0 := ne_of_gt ht
    rw [hy_eq t (le_of_lt ht), (hsol 0).2 t (le_of_lt ht)]
    ext k; simp [hne]
  · have hne : t ≠ 0 := ne_of_gt ht
    rw [hz_eq t (le_of_lt ht), (hsol 1).2 t (le_of_lt ht)]
    ext k; simp [hne]

/-- The third illustrative example is partially impulse observable with respect to
`counterexL`. -/
theorem exp3_isPartiallyImpulseObservable :
    IsPartiallyImpulseObservable counterexE counterexA exp3C counterexL := by
  rw [isPartiallyImpulseObservable_def]
  intro x y z h hy t ht i
  fin_cases i
  rcases exp3_impulse_formula h with ⟨hy0, hz0, hpos⟩
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hy_zero : (y 0).impulse 0 = 0 := hy 0 (le_refl 0) 0
    have hx2 : leftLim (x 2).reg 0 = 0 := by
      simpa using congr_arg (fun p : ℕ →₀ ℝ ↦ p 1) (hy_zero.symm.trans hy0)
    change (z 0).impulse 0 = 0
    rw [hz0, hx2]
    simp
  · exact (hpos t hgt).2

private theorem mem_ker_exp3_F4 (v : Fin 4 × Fin 3 → ℝ) :
    v ∈ LinearMap.ker (blockMatF counterexE counterexA exp3C 4).mulVecLin ↔
      v (0, 1) = 0 ∧ v (0, 2) = 0 ∧
      v (1, 0) = 0 ∧ v (1, 1) = 0 ∧ v (1, 2) = 0 ∧
      v (2, 0) = 0 ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 ∧
      v (3, 0) = 0 ∧ v (3, 1) = 0 ∧ v (3, 2) = 0 := by
  rw [mem_ker_counterex_F4_iff]
  constructor
  · rintro ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32, hc1, hc2, -⟩
    have e10 : v (1, 0) = 0 := by simpa [exp3C_mulVec] using congr_fun hc1 0
    have e20 : v (2, 0) = 0 := by simpa [exp3C_mulVec] using congr_fun hc2 0
    exact ⟨by linarith, by linarith, e10, by linarith, h12, e20, h21, h22, h30, h31, h32⟩
  · rintro ⟨h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
    exact ⟨by linarith, by linarith, h12, by linarith, h21, h22, h30, h31, h32,
      by simp [exp3C_mulVec, h10], by simp [exp3C_mulVec, h20], by simp [exp3C_mulVec, h30]⟩

/-- In the third illustrative example, the four-block matrix `blockMatF` has rank `11`. -/
theorem exp3_rank_F4 : (blockMatF counterexE counterexA exp3C 4).rank = 11 := by
  let e : LinearMap.ker (blockMatF counterexE counterexA exp3C 4).mulVecLin ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun v ↦ ![v.1 (0, 0)]
      invFun := fun c ↦ ⟨fun q ↦ if q = (0, 0) then c 0 else 0, by rw [mem_ker_exp3_F4]; simp⟩
      map_add' := fun _ _ ↦ by ext j; fin_cases j; simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j; simp
      left_inv := fun v ↦ by
        rcases (mem_ker_exp3_F4 v.1).mp v.2 with
          ⟨h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp [h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
      right_inv := fun _ ↦ by ext j; fin_cases j; simp }
  simpa [Fintype.card_prod] using
    rank_eq_of_ker_equiv (blockMatF counterexE counterexA exp3C 4) e

/-- In the third illustrative example, the extended four-block matrix `blockMatFL` has rank
`11`. -/
theorem exp3_rank_FL4 : (blockMatFL counterexE counterexA exp3C counterexL 4).rank = 11 := by
  have heq : (blockMatF counterexE counterexA exp3C 4).rank =
      (blockMatFL counterexE counterexA exp3C counterexL 4).rank := by
    rw [rank_blockMatF_eq_rank_blockMatFL_iff_ker]
    intro v hv j hj
    rcases (mem_ker_exp3_F4 v).mp hv with ⟨_, _, _, h11, _, _, h21, _, _, h31, _⟩
    fin_cases j
    · exact absurd hj (by decide)
    · simp [counterexL_mulVec, h11]
    · simp [counterexL_mulVec, h21]
    · simp [counterexL_mulVec, h31]
  rw [← heq]
  exact exp3_rank_F4

end Papers.arxiv_2201_07575
