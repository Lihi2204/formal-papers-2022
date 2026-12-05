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

public import Papers.arxiv_2205_15168.Defs

/-!
# Tensor and Bilinear Direct Sums

Direct sum constructions on abstract `PiTensorProduct` tensors, coordinate tensors, and bilinear
maps from Section 5 of Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal
reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms, together with the restriction and subrank inequalities `T + S ≤ T ⊕ S`.

## Main declarations

- `Papers.«arxiv-2205.15168».tensorDirectSum`,
  `Papers.«arxiv-2205.15168».restrictsTo_add_tensorDirectSum`,
  `Papers.«arxiv-2205.15168».subrank_add_le_subrank_tensorDirectSum`: direct sums on
  `PiTensorProduct` and `T + S ≤ T ⊕ S`.
- `Papers.«arxiv-2205.15168».coordDirectSum`,
  `Papers.«arxiv-2205.15168».restrictsTo_add_coordDirectSum`,
  `Papers.«arxiv-2205.15168».coordSubrank_add_le_coordDirectSum`: coordinate tensor direct sums
  and `T + S ≤ T ⊕ S`.
- `Papers.«arxiv-2205.15168».bilinDirectSum`,
  `Papers.«arxiv-2205.15168».bilinSubrank_bilinDirectSum_coordTensorToBilin`,
  `Papers.«arxiv-2205.15168».bilinSubrank_add_le_bilinDirectSum`: direct sums of bilinear maps
  and `B₁ + B₂ ≤ B₁ ⊕ B₂`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.2, lines 238–239 and Section 5 (`\label{sec:not-additive}`, `\label{thm:non-add}`,
  line 1137): `tensorDirectSum`, `restrictsTo_add_tensorDirectSum`,
  `subrank_add_le_subrank_tensorDirectSum`, `coordDirectSum`, `restrictsTo_add_coordDirectSum`,
  `coordSubrank_add_le_coordDirectSum`, `bilinDirectSum`,
  `bilinSubrank_bilinDirectSum_coordTensorToBilin`, `bilinSubrank_add_le_bilinDirectSum`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct

section DirectSum

/-- Direct sum `T ⊕ S` in `⨂[R] i, (M i × N i)` for `T : ⨂[R] i, M i` and `S : ⨂[R] i, N i`. -/
noncomputable def tensorDirectSum {R ι : Type*} [CommSemiring R] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (T : ⨂[R] i, M i) (S : ⨂[R] i, N i) : ⨂[R] i, (M i × N i) :=
  PiTensorProduct.map (fun i ↦ LinearMap.inl R (M i) (N i)) T +
    PiTensorProduct.map (fun i ↦ LinearMap.inr R (M i) (N i)) S

/-- Unfolding identity for `tensorDirectSum`. -/
theorem tensorDirectSum_def {R ι : Type*} [CommSemiring R] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (T : ⨂[R] i, M i) (S : ⨂[R] i, N i) :
    tensorDirectSum T S =
      PiTensorProduct.map (fun i ↦ LinearMap.inl R (M i) (N i)) T +
        PiTensorProduct.map (fun i ↦ LinearMap.inr R (M i) (N i)) S := by
  rfl

/-- The sum `T + S` restricts from the direct sum `tensorDirectSum T S`. -/
theorem restrictsTo_add_tensorDirectSum {R ι : Type*} [CommSemiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (T S : ⨂[R] i, M i) :
    RestrictsTo R (T + S) (tensorDirectSum T S) := by
  let φ : ∀ i, (M i × M i) →ₗ[R] M i :=
    fun i ↦ LinearMap.fst R (M i) (M i) + LinearMap.snd R (M i) (M i)
  refine ⟨φ, ?_⟩
  rw [tensorDirectSum_def, map_add, ← LinearMap.comp_apply, ← map_comp,
    ← LinearMap.comp_apply, ← map_comp]
  have hl : (fun i ↦ (φ i).comp (LinearMap.inl R (M i) (M i))) = fun _ ↦ LinearMap.id :=
    funext fun i ↦ LinearMap.ext fun x ↦ by simp [φ]
  have hr : (fun i ↦ (φ i).comp (LinearMap.inr R (M i) (M i))) = fun _ ↦ LinearMap.id :=
    funext fun i ↦ LinearMap.ext fun x ↦ by simp [φ]
  simp [hl, hr]

/-- `subrank K (T + S) ≤ subrank K (tensorDirectSum T S)` when `2 ≤ Fintype.card ι`. -/
theorem subrank_add_le_subrank_tensorDirectSum {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (T S : ⨂[K] i, M i) : subrank K (T + S) ≤ subrank K (tensorDirectSum T S) :=
  subrank_mono_of_restrictsTo hι (restrictsTo_add_tensorDirectSum T S)

/-- Coordinate tensor direct sum `T ⊕ S : (∀ i, Fin (m i + n i)) → K`, placing `T` in the
top-left block `∀ i, (x i : ℕ) < m i` and `S` in the bottom-right block `∀ i, m i ≤ (x i : ℕ)`. -/
noncomputable def coordDirectSum {K ι : Type*} [CommSemiring K] {m n : ι → ℕ}
    (T : (∀ i, Fin (m i)) → K) (S : (∀ i, Fin (n i)) → K) :
    (∀ i, Fin (m i + n i)) → K :=
  let _ := Classical.propDecidable
  fun x ↦
    if h₁ : ∀ i, (x i : ℕ) < m i then T (fun i ↦ ⟨(x i).1, h₁ i⟩)
    else if h₂ : ∀ i, m i ≤ (x i : ℕ) then
      S (fun i ↦ ⟨(x i).1 - m i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩)
    else 0

/-- Unfolding identity for `coordDirectSum`. -/
theorem coordDirectSum_def {K ι : Type*} [CommSemiring K] [Fintype ι] {m n : ι → ℕ}
    (T : (∀ i, Fin (m i)) → K) (S : (∀ i, Fin (n i)) → K) :
    coordDirectSum T S = fun x ↦
      if h₁ : ∀ i, (x i : ℕ) < m i then T (fun i ↦ ⟨(x i).1, h₁ i⟩)
      else if h₂ : ∀ i, m i ≤ (x i : ℕ) then
        S (fun i ↦ ⟨(x i).1 - m i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩)
      else 0 := by
  ext x
  dsimp [coordDirectSum]
  convert rfl

@[simp, grind =] theorem coordDirectSum_apply {K ι : Type*} [CommSemiring K] [Fintype ι]
    {m n : ι → ℕ} (T : (∀ i, Fin (m i)) → K) (S : (∀ i, Fin (n i)) → K)
    (x : ∀ i, Fin (m i + n i)) :
    coordDirectSum T S x =
      if h₁ : ∀ i, (x i : ℕ) < m i then T (fun i ↦ ⟨(x i).1, h₁ i⟩)
      else if h₂ : ∀ i, m i ≤ (x i : ℕ) then
        S (fun i ↦ ⟨(x i).1 - m i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩)
      else 0 := by
  dsimp [coordDirectSum]
  convert rfl

@[simp] theorem coordDirectSum_castAdd {K ι : Type*} [CommSemiring K] {m n : ι → ℕ}
    (T : (∀ i, Fin (m i)) → K) (S : (∀ i, Fin (n i)) → K) (y : ∀ i, Fin (m i)) :
    coordDirectSum T S (fun i ↦ Fin.castAdd (n i) (y i)) = T y := by
  classical
  have h₁ : ∀ i, (y i).1 < m i := fun i ↦ (y i).isLt
  dsimp [coordDirectSum]
  split_ifs
  rfl

@[simp] theorem coordDirectSum_natAdd {K ι : Type*} [CommSemiring K] [Nonempty ι]
    {m n : ι → ℕ} (T : (∀ i, Fin (m i)) → K) (S : (∀ i, Fin (n i)) → K)
    (z : ∀ i, Fin (n i)) :
    coordDirectSum T S (fun i ↦ Fin.natAdd (m i) (z i)) = S z := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h₁ : ¬ ∀ i, ((Fin.natAdd (m i) (z i) : Fin (m i + n i)) : ℕ) < m i :=
    fun h ↦ by have := h i₀; simp at this
  have h₂ : ∀ i, m i ≤ ((Fin.natAdd (m i) (z i) : Fin (m i + n i)) : ℕ) :=
    fun i ↦ by simp
  dsimp [coordDirectSum]
  split_ifs with h1 h2
  · exact (h₁ h1).elim
  · congr 1; ext i; simp
  · exact (h2 h₂).elim

/-- Over `[Nonempty ι] [Finite ι]`, the coordinate sum `T + S` restricts from the coordinate
direct sum `coordDirectSum T S`. -/
theorem restrictsTo_add_coordDirectSum {K ι : Type*} [CommSemiring K] [Nonempty ι] [Finite ι]
    {n : ι → ℕ} (T S : (∀ i, Fin (n i)) → K) :
    RestrictsTo K ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm (T + S))
      ((piFunEquiv (R := K) (fun i ↦ Fin (n i + n i))).symm (coordDirectSum T S)) := by
  cases nonempty_fintype ι
  classical
  rw [coordRestrictsTo_iff_exists_matAction]
  let A : ∀ i, Matrix (Fin (n i)) (Fin (n i + n i)) K := fun i ↦
    Matrix.of fun a b ↦ (if a.1 = b.1 then 1 else 0) + (if a.1 + n i = b.1 then 1 else 0)
  refine ⟨A, funext fun x ↦ ?_⟩
  rw [coordMatAction_apply, Pi.add_apply]
  let y₁ : ∀ i, Fin (n i + n i) := fun i ↦ Fin.castAdd (n i) (x i)
  let y₂ : ∀ i, Fin (n i + n i) := fun i ↦ Fin.natAdd (n i) (x i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ by
    have hv := congrArg Fin.val (congrFun h i₀)
    have hlt := (x i₀).isLt
    dsimp [y₁, y₂] at hv
    omega
  have hterm₁ : (∏ i, A i (x i) (y₁ i)) * coordDirectSum T S y₁ = T x := by
    have hprod : (∏ i, A i (x i) (y₁ i)) = 1 := Finset.prod_eq_one fun i _ ↦ by
      have hxi := (x i).isLt
      have hn0 : n i ≠ 0 := by omega
      dsimp [A, y₁]; simp [hn0]
    rw [hprod, one_mul, coordDirectSum_castAdd]
  have hterm₂ : (∏ i, A i (x i) (y₂ i)) * coordDirectSum T S y₂ = S x := by
    have hprod : (∏ i, A i (x i) (y₂ i)) = 1 := Finset.prod_eq_one fun i _ ↦ by
      have hxi := (x i).isLt
      have hn0 : n i ≠ 0 := by omega
      dsimp [A, y₂]; simp [hn0, Nat.add_comm]
    rw [hprod, one_mul, coordDirectSum_natAdd]
  have hzero : ∀ y : ∀ i, Fin (n i + n i), y ≠ y₁ → y ≠ y₂ →
      (∏ i, A i (x i) (y i)) * coordDirectSum T S y = 0 := by
    intro y hne₁ hne₂
    by_cases h₁ : ∀ i, (y i).1 < n i
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne₁
      have hne_a : (x i).1 ≠ (y i).1 := fun h ↦ hi (Fin.ext (by dsimp [y₁]; simp [h]))
      have hne_b : (x i).1 + n i ≠ (y i).1 := by have := h₁ i; omega
      have hAi : A i (x i) (y i) = 0 := by dsimp [A]; simp [hne_a, hne_b]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hAi, zero_mul]
    · by_cases h₂ : ∀ i, n i ≤ (y i).1
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne₂
        have hxi := (x i).isLt
        have hne_a : (x i).1 ≠ (y i).1 := by have := h₂ i; omega
        have hne_b : (x i).1 + n i ≠ (y i).1 := fun h ↦ hi (Fin.ext (by
          dsimp [y₂]; omega))
        have hAi : A i (x i) (y i) = 0 := by dsimp [A]; simp [hne_a, hne_b]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hAi, zero_mul]
      · rw [coordDirectSum_apply]
        split_ifs
        exact mul_zero _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁), hterm₁,
    Finset.sum_eq_single y₂ _
      (fun h ↦ (h (Finset.mem_erase.mpr ⟨hy₁₂.symm, Finset.mem_univ _⟩)).elim),
    hterm₂]
  intro y hy hy₂
  exact hzero y (Finset.mem_erase.mp hy).1 hy₂

/-- `coordSubrank K (T + S) ≤ coordSubrank K (coordDirectSum T S)` when `2 ≤ Fintype.card ι`. -/
theorem coordSubrank_add_le_coordDirectSum {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (T S : (∀ i, Fin (n i)) → K) :
    coordSubrank K (T + S) ≤ coordSubrank K (coordDirectSum T S) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [coordSubrank_def, coordSubrank_def]
  exact subrank_mono_of_restrictsTo hι (restrictsTo_add_coordDirectSum T S)

/-- Direct sum `(T ⊕ S) (u₁, v₁) (u₂, v₂) = (T u₁ u₂, S v₁ v₂)` of two bilinear maps. -/
def bilinDirectSum {K V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [CommSemiring K]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid V₂] [Module K V₂]
    [AddCommMonoid V₃] [Module K V₃] [AddCommMonoid W₁] [Module K W₁]
    [AddCommMonoid W₂] [Module K W₂] [AddCommMonoid W₃] [Module K W₃]
    (T : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (S : W₁ →ₗ[K] W₂ →ₗ[K] W₃) :
    (V₁ × W₁) →ₗ[K] (V₂ × W₂) →ₗ[K] (V₃ × W₃) where
  toFun x :=
    { toFun := fun y ↦ (T x.1 y.1, S x.2 y.2)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem bilinDirectSum_apply {K V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [CommSemiring K]
    [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid V₂] [Module K V₂]
    [AddCommMonoid V₃] [Module K V₃] [AddCommMonoid W₁] [Module K W₁]
    [AddCommMonoid W₂] [Module K W₂] [AddCommMonoid W₃] [Module K W₃]
    (T : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (S : W₁ →ₗ[K] W₂ →ₗ[K] W₃) (x : V₁ × W₁) (y : V₂ × W₂) :
    bilinDirectSum T S x y = (T x.1 y.1, S x.2 y.2) := by
  rfl

/-- Under `BilinReducesTo`, `bilinDirectSum` of coordinate bilinear maps has the same bilinear
subrank as `coordDirectSum T S`. -/
theorem bilinSubrank_bilinDirectSum_coordTensorToBilin {K : Type*} [Field K] {m n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (m i)) → K) (S : (∀ i : Fin 3, Fin (n i)) → K) :
    bilinSubrank K (bilinDirectSum (coordTensorToBilin T) (coordTensorToBilin S)) =
      coordSubrank K (coordDirectSum T S) := by
  rw [← bilinSubrank_coordTensorToBilin, bilinSubrank_def, bilinSubrank_def]
  let mn : Fin 3 → ℕ := fun i ↦ m i + n i
  let e : ∀ i : Fin 3, ((Fin (m i) → K) × (Fin (n i) → K)) ≃ₗ[K] (Fin (mn i) → K) :=
    fun i ↦
      { toFun := fun p c ↦ if hc : c.1 < m i then p.1 ⟨c.1, hc⟩
          else p.2 ⟨c.1 - m i, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) c.isLt⟩
        invFun := fun f ↦ (fun a ↦ f (Fin.castAdd (n i) a), fun b ↦ f (Fin.natAdd (m i) b))
        map_add' := fun p q ↦ by ext c; dsimp; split_ifs <;> rfl
        map_smul' := fun r p ↦ by ext c; dsimp; split_ifs <;> rfl
        left_inv := fun p ↦ by
          ext a
          · dsimp; simp [a.isLt]
          · dsimp; simp
        right_inv := fun f ↦ by
          ext c; dsimp
          split_ifs with hc
          · congr 1
          · congr 1; exact Fin.ext (by dsimp; omega) }
  have hL : ∀ v₁ v₂,
      coordTensorToBilin (n := mn) (coordDirectSum T S) v₁ v₂ =
        e 2 (bilinDirectSum (coordTensorToBilin T) (coordTensorToBilin S)
          ((e 0).symm v₁) ((e 1).symm v₂)) := by
    intro v₁ v₂
    ext k
    simp only [coordTensorToBilin_apply, bilinDirectSum_apply]
    dsimp [e]
    split_ifs with hk
    · rw [coordTensorToBilin_apply]
      have hsum := Fintype.sum_equiv finSumFinEquiv _
        (fun a : Fin (mn 0) ↦ ∑ b : Fin (mn 1),
          v₁ a * v₂ b * coordDirectSum T S (vec3Dep (n := mn) a b k)) (fun _ ↦ rfl)
      rw [← hsum, Fintype.sum_sum_type]
      have hright : (∑ a : Fin (n 0), ∑ b : Fin (mn 1), v₁ (finSumFinEquiv (Sum.inr a)) *
          v₂ b * coordDirectSum T S (vec3Dep (n := mn) (finSumFinEquiv (Sum.inr a)) b k)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coordDirectSum_apply]
        split_ifs with h₁ h₂
        · exfalso; have := h₁ 0; simp at this
        · exfalso; have := h₂ 2; simp only [vec3Dep_two] at this; omega
        · exact mul_zero _
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hright2 : (∑ b : Fin (n 1), v₁ (finSumFinEquiv (Sum.inl a)) *
          v₂ (finSumFinEquiv (Sum.inr b)) * coordDirectSum T S
            (vec3Dep (n := mn) (finSumFinEquiv (Sum.inl a))
              (finSumFinEquiv (Sum.inr b)) k)) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coordDirectSum_apply]
        split_ifs with h₁ h₂
        · exfalso; have := h₁ 1; simp at this
        · exfalso; have := h₂ 2; simp only [vec3Dep_two] at this; omega
        · exact mul_zero _
      rw [hright2, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : vec3Dep (n := mn) (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) k =
          fun i ↦ Fin.castAdd (n i) (vec3Dep a b ⟨k.1, hk⟩ i) := by
        ext i; fin_cases i <;> simp
      rw [heq, coordDirectSum_castAdd]
      rfl
    · rw [coordTensorToBilin_apply]
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hleft : (∑ a : Fin (m 0), ∑ b : Fin (mn 1), v₁ (finSumFinEquiv (Sum.inl a)) *
          v₂ b * coordDirectSum T S (vec3Dep (n := mn) (finSumFinEquiv (Sum.inl a)) b k)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coordDirectSum_apply]
        split_ifs with h₁ h₂
        · exact (hk (by simpa using h₁ 2)).elim
        · exfalso; have := h₂ 0; simp only [finSumFinEquiv_apply_left, vec3Dep_zero,
            Fin.val_castAdd] at this; have := a.isLt; omega
        · exact mul_zero _
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hleft2 : (∑ b : Fin (m 1), v₁ (finSumFinEquiv (Sum.inr a)) *
          v₂ (finSumFinEquiv (Sum.inl b)) * coordDirectSum T S
            (vec3Dep (n := mn) (finSumFinEquiv (Sum.inr a))
              (finSumFinEquiv (Sum.inl b)) k)) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coordDirectSum_apply]
        split_ifs with h₁ h₂
        · exact (hk (by simpa using h₁ 2)).elim
        · exfalso; have := h₂ 1; simp only [finSumFinEquiv_apply_left, vec3Dep_one,
            Fin.val_castAdd] at this; have := b.isLt; omega
        · exact mul_zero _
      rw [hleft2, zero_add]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      let k' : Fin (n 2) := ⟨k.1 - m 2, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩
      have heq : vec3Dep (n := mn) (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) k =
          fun i ↦ Fin.natAdd (m i) (vec3Dep a b k' i) := by
        ext i; fin_cases i <;> simp [k']
        omega
      rw [heq, coordDirectSum_natAdd]
      rfl
  have hred₁ : BilinReducesTo (coordTensorToBilin (coordDirectSum T S))
      (bilinDirectSum (coordTensorToBilin T) (coordTensorToBilin S)) :=
    bilinReducesTo_iff.mpr ⟨(e 0).symm.toLinearMap, (e 1).symm.toLinearMap, (e 2).toLinearMap, hL⟩
  have hred₂ : BilinReducesTo (bilinDirectSum (coordTensorToBilin T) (coordTensorToBilin S))
      (coordTensorToBilin (coordDirectSum T S)) := by
    refine bilinReducesTo_iff.mpr
      ⟨(e 0).toLinearMap, (e 1).toLinearMap, (e 2).symm.toLinearMap, fun x y ↦ ?_⟩
    have hx := hL (e 0 x) (e 1 y)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hx
    exact ((e 2).symm_apply_eq.mpr hx).symm
  congr 1
  ext r
  exact ⟨fun hr ↦ hr.trans hred₂, fun hr ↦ hr.trans hred₁⟩

/-- For coordinate bilinear maps `B₁, B₂`, `bilinSubrank K (B₁ + B₂) ≤
bilinSubrank K (bilinDirectSum B₁ B₂)`. -/
theorem bilinSubrank_add_le_bilinDirectSum {K : Type*} [Field K] {n : Fin 3 → ℕ}
    (B₁ B₂ : (Fin (n 0) → K) →ₗ[K] (Fin (n 1) → K) →ₗ[K] (Fin (n 2) → K)) :
    bilinSubrank K (B₁ + B₂) ≤ bilinSubrank K (bilinDirectSum B₁ B₂) := by
  let T := (coordTensorToBilin (K := K) (n := n)).symm B₁
  let S := (coordTensorToBilin (K := K) (n := n)).symm B₂
  have hB₁ : B₁ = coordTensorToBilin T := (coordTensorToBilin.apply_symm_apply B₁).symm
  have hB₂ : B₂ = coordTensorToBilin S := (coordTensorToBilin.apply_symm_apply B₂).symm
  rw [hB₁, hB₂, ← map_add, bilinSubrank_coordTensorToBilin,
    bilinSubrank_bilinDirectSum_coordTensorToBilin]
  exact coordSubrank_add_le_coordDirectSum (by decide : 2 ≤ Fintype.card (Fin 3)) T S

end DirectSum

end Papers.arxiv_2205_15168
