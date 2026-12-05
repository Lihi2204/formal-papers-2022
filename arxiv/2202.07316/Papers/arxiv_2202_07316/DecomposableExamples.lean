module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2202_07316.BasicProperties
public import Papers.arxiv_2202_07316.Defs
public import Papers.arxiv_2202_07316.OptimalityConditions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Worked Decomposable Examples for Convertible Nonconvex Optimization

Formalization of the Section 4 worked examples from
*Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization*
(`arXiv:2202.07316`):
- **Example 4.1**: sparse least-squares objective `‖A x - b‖² + λ ‖x‖₀` (`λ > 0`), its weak
  uniform CN form with `2n` auxiliary variables and `3n` equality constraints, and its `n`-block
  decomposition into `3`-variable blocks `w_i = (x_i, y_i, y_{i+n})`;
- **Example 4.2**: nonsmooth problem `(x₁ + x₂ - 1)² + λ (|x₁|^{1/2} + |x₂|^{1/2})`, unique
  global optimality of `(0, 0)` with value `1` for `λ > 2`, and its 2-block decomposable weak
  uniform exact CN form `(Ex4.2)₁`, `(Ex4.2)₂`;
- **Example 4.3**: weighted sparse optimization `(∑_{i=1}^n i x_i - 2 n)² + λ ∑_{i=1}^n |x_i|₀`,
  its weak uniform CN form, its `p`-block decomposition for `n = e p`, and unique global
  optimality of `x = 0` with value `4 n²` for `λ > 4 n²`;
- **Example 4.4**: Bagirov nonsmooth max-abs problem `n max_i |x_i| - ∑_{i=1}^n |x_i|`,
  nonnegativity, characterization of global minimizers `(±α, ..., ±α)` with value `0`, and its
  weak uniform CN form on `ℝⁿ × S₂`;
- **Example 4.5**: chained nonsmooth problem
  `∑_{i=1}^{n-1} (-x_i + 2(x_i² + x_{i+1}² - 1) + 1.75 |x_i² + x_{i+1}² - 1|)`, its weak uniform
  exact CN form on `ℝⁿ × S₂`, and verification of the single overlapping variable `{x_{ej+1}}`
  between adjacent subproblems `(Ex4.5)_{j-1}` and `(Ex4.5)_j`.

## Main declarations

* Example 4.1: `ex4_1_f`, `ex4_1_P`, `ex4_1_isWeakUniformCNFormOn`, `ex4_1_block_decomposable`.
* Example 4.2: `ex4_2_f`, `ex4_2_P`, `ex4_2_unique_globalOpt`,
  `ex4_2_isWeakUniformExactCNFormOn`, `ex4_2_two_block_decomposable`.
* Example 4.3: `ex4_3_f`, `ex4_3_P`, `ex4_3_unique_globalOpt`,
  `ex4_3_isWeakUniformCNFormOn`, `ex4_3_block_decomposable`.
* Example 4.4: `ex4_4_f`, `ex4_4_S₂`, `ex4_4_P`, `ex4_4_nonneg`, `ex4_4_eq_zero_iff`,
  `ex4_4_sign_pattern_globalOpt`, `ex4_4_isWeakUniformCNFormOn`.
* Example 4.5: `ex4_5_f`, `ex4_5_S₂`, `ex4_5_P`, `ex4_5_isWeakUniformExactCNFormOn`,
  `ex4_5_adjacent_block_overlap`.

## Source correspondence

- `main.tex`, Section 4 (lines 822–840 and 1044–1327):
  Examples 4.1–4.5.
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Shared Convexity, Smoothness, and Algebraic Helpers -/

section Helpers

private noncomputable def coordLinMap {γ : Type*} (k : γ) : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ where
  toFun z := z k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma coordLinMap_apply {γ : Type*} (k : γ) (z : EuclideanSpace ℝ γ) :
    coordLinMap k z = z k := rfl

private lemma differentiable_coordFn {γ : Type*} (k : γ) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ γ ↦ z k) :=
  fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt

private lemma convexOn_finset_sum {γ ι : Type*} {s : Finset ι}
    {f : ι → EuclideanSpace ℝ γ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_coord_mul {γ : Type*} (c : ℝ) (k : γ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ c * z k) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩

private lemma isWeakUniformConvexOn_of_convex_diff {γ : Type*} [Fintype γ]
    {S : Set (EuclideanSpace ℝ γ)} {g : EuclideanSpace ℝ γ → ℝ}
    (hc : ConvexOn ℝ S g) (hd : Differentiable ℝ g) :
    IsWeakUniformConvexOn S g := by
  rw [isWeakUniformConvexOn_def]; refine ⟨fun _ ↦ 0, ?_⟩
  rw [isWeakUniformConvexWithOn_def]
  refine ⟨hc.1, fun z _ ↦ hd z, fun _ _ ↦ Matrix.PosSemidef.zero, fun z hz d hzd ↦ ?_⟩
  have h := (strongConvexOn_zero.mpr hc).add_add_le_of_hasFDerivWithinAt
    hz hzd (hd z).hasFDerivAt.hasFDerivWithinAt
  rw [add_sub_cancel_left, ← inner_gradient_left] at h
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]; linarith

private lemma convexOn_affine_sq_univ {γ : Type*} (L : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ (L z - c) ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • z₁ + b • z₂) - c = a * (L z₁ - c) + b * (L z₂ - c) := by
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    simp only [map_add, map_smul, smul_eq_mul]; linarith
  dsimp only; rw [hlin]
  exact (Even.convexOn_pow (by decide : Even 2)).2 (mem_univ _) (mem_univ _) ha hb hab

private lemma convexOn_coord_even_pow_sub {γ : Type*} (k₁ k₂ : γ) {p : ℕ} (hp : Even p) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ p - z k₂) := by
  rw [show (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ p - z k₂) =
    (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ p) + ⇑(-coordLinMap k₂) from
    funext fun z ↦ by simp [sub_eq_add_neg]]
  exact (hp.convexOn_pow.comp_linearMap (coordLinMap k₁)).add
    ((-coordLinMap k₂).convexOn convex_univ)

private lemma convexOn_sum_coords_sq_sub {γ : Type*} (k₁ k₂ k₃ : γ) (c : ℝ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ (z k₁ + z k₂ - c) ^ 2 - z k₃) := by
  rw [show (fun z : EuclideanSpace ℝ γ ↦ (z k₁ + z k₂ - c) ^ 2 - z k₃) =
    (fun z : EuclideanSpace ℝ γ ↦ ((coordLinMap k₁ + coordLinMap k₂) z - c) ^ 2) +
      ⇑(-coordLinMap k₃) from funext fun z ↦ by simp [sub_eq_add_neg]]
  exact (convexOn_affine_sq_univ (coordLinMap k₁ + coordLinMap k₂) c).add
    ((-coordLinMap k₃).convexOn convex_univ)

private lemma convexOn_sq_add_shifted_sq_sub {γ : Type*} (k₁ k₂ k₃ : γ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ 2 + (z k₂ - 1) ^ 2 - z k₃) := by
  rw [show (fun z : EuclideanSpace ℝ γ ↦ z k₁ ^ 2 + (z k₂ - 1) ^ 2 - z k₃) =
    ((fun z : EuclideanSpace ℝ γ ↦ (coordLinMap k₁ z - 0) ^ 2) +
      (fun z : EuclideanSpace ℝ γ ↦ (coordLinMap k₂ z - 1) ^ 2)) +
      ⇑(-coordLinMap k₃) from funext fun z ↦ by simp [sub_eq_add_neg]]
  exact ((convexOn_affine_sq_univ (coordLinMap k₁) 0).add
    (convexOn_affine_sq_univ (coordLinMap k₂) 1)).add ((-coordLinMap k₃).convexOn convex_univ)

private lemma fourth_root_rpow_half {t a b c : ℝ}
    (h1 : a ^ 4 - c = 0) (h2 : t ^ 2 - c = 0) (h3 : b ^ 2 - a = 0) :
    a = |t| ^ ((1 : ℝ) / 2) := by
  have ha : a = b ^ 2 := (sub_eq_zero.mp h3).symm
  have ha_nn : 0 ≤ a := ha ▸ sq_nonneg b
  have hr_nn : 0 ≤ |t| ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg t) _
  have hpow : a ^ 4 = (|t| ^ ((1 : ℝ) / 2)) ^ 4 := by
    rw [sub_eq_zero.mp h1, ← sub_eq_zero.mp h2, ← sq_abs,
      ← Real.rpow_natCast (|t| ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_natCast |t| 2]; norm_num
  have h1' : (a ^ 2 - (|t| ^ ((1 : ℝ) / 2)) ^ 2) * (a ^ 2 + (|t| ^ ((1 : ℝ) / 2)) ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp h1' with h2' | h2'
  · have h3' : (a - |t| ^ ((1 : ℝ) / 2)) * (a + |t| ^ ((1 : ℝ) / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp h3' with h4 | h4 <;> nlinarith
  · nlinarith [sq_nonneg a, sq_nonneg (|t| ^ ((1 : ℝ) / 2))]

private lemma binary_indicator_le_sq {a b c : ℝ}
    (h1 : (a + b - 1) ^ 2 - c = 0) (h2 : a ^ 2 + (b - 1) ^ 2 - c = 0) (h3 : b ^ 2 - b = 0) :
    (if a ≠ 0 then (1 : ℝ) else 0) ≤ b ^ 2 := by
  have hbin : b = 0 ∨ b = 1 :=
    (mul_eq_zero.mp (show b * (b - 1) = 0 by linarith)).imp_right sub_eq_zero.mp
  split_ifs with ha
  · rcases hbin with rfl | hb1
    · exfalso; apply ha; linarith
    · simp [hb1]
  · exact sq_nonneg b

private lemma unique_zero_globalOpt_of_strict {ι : Type*} {f : EuclideanSpace ℝ ι → ℝ}
    (hstrict : ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → f 0 < f x) :
    IsGlobalOptCNO f 0 ∧ ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → f 0 < f x := by
  refine ⟨?_, hstrict⟩; rw [isGlobalOptCNO_iff]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (hstrict x hx).le

/-- Shared CN program `[φ(x) + λ ∑ y_i² : ((x_i+y_i-1)²-y_{i+n}, x_i²+(y_i-1)²-y_{i+n}, y_i²-y_i)]`
used in Examples 4.1 and 4.3. -/
def sparseBinaryProg {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n × Fin 3) Empty where
  obj z := φ (fstProj z) + lam * ∑ i : Fin n, z (Sum.inr (Sum.inl i)) ^ 2
  eqCon ic z :=
    match ic.2 with
    | 0 => (z (Sum.inl ic.1) + z (Sum.inr (Sum.inl ic.1)) - 1) ^ 2 - z (Sum.inr (Sum.inr ic.1))
    | 1 => z (Sum.inl ic.1) ^ 2 + (z (Sum.inr (Sum.inl ic.1)) - 1) ^ 2 - z (Sum.inr (Sum.inr ic.1))
    | 2 => z (Sum.inr (Sum.inl ic.1)) ^ 2 - z (Sum.inr (Sum.inl ic.1))
  ineqCon j := j.elim

private lemma sparseBinaryProg_isWeakUniformCNFormOn {n : ℕ} (hn : 0 < n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_conv : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      φ (fstProj z)))
    (hφ_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      φ (fstProj z)))
    {lam : ℝ} (hlam : 0 < lam) :
    IsWeakUniformCNFormOn (sparseBinaryProg φ lam) univ univ
      (fun x ↦ φ x + lam * (l0Norm x : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hobj_conv : ConvexOn ℝ univ (sparseBinaryProg φ lam).obj :=
    hφ_conv.add ((convexOn_finset_sum fun i _ ↦
      (Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (coordLinMap (Sum.inr (Sum.inl i)))).smul hlam.le)
  have hobj_diff : Differentiable ℝ (sparseBinaryProg φ lam).obj :=
    hφ_diff.add ((Differentiable.fun_sum fun i _ ↦
      (differentiable_coordFn (Sum.inr (Sum.inl i))).pow 2).const_mul lam)
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) (sparseBinaryProg φ lam).obj := by
    rw [jointSet_univ_univ]; exact isWeakUniformConvexOn_of_convex_diff hobj_conv hobj_diff
  rw [isWeakUniformCNFormOn_def]; refine ⟨?_, hw_obj⟩; rw [isCNFormOn_def]
  refine ⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn, fun ic ↦ ?_, fun x _ ↦ ?_⟩
  · rw [jointSet_univ_univ]; rcases ic with ⟨i, c⟩; fin_cases c
    · exact convexOn_sum_coords_sq_sub (Sum.inl i) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i)) 1
    · exact convexOn_sq_add_shifted_sq_sub (Sum.inl i) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i))
    · exact convexOn_coord_even_pow_sub (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) (by decide)
  · let y : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ if x i ≠ 0 then (1 : ℝ) else 0)
        (fun i ↦ (x i + (if x i ≠ 0 then (1 : ℝ) else 0) - 1) ^ 2))
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, fun ic ↦ ?_⟩
      rcases ic with ⟨i, c⟩
      fin_cases c <;> by_cases hxi : x i = 0 <;> simp [sparseBinaryProg, y, hxi]
    · simp only [sparseBinaryProg, fstProj_pairEmb, pairEmb_apply_inr, y, l0Norm_def]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if x i ≠ 0 then (1 : ℝ) else 0) = (if x i ≠ 0 then (1 : ℝ) else 0) ^ 2
      split_ifs <;> norm_num
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have hsum_le : (l0Norm x : ℝ) ≤ ∑ i : Fin n, y' (Sum.inl i) ^ 2 := by
        rw [l0Norm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc0 := hy'.2.2 (i, 0); have hc1 := hy'.2.2 (i, 1); have hc2 := hy'.2.2 (i, 2)
        simp only [sparseBinaryProg, pairEmb_apply_inl, pairEmb_apply_inr] at hc0 hc1 hc2
        exact binary_indicator_le_sq hc0 hc1 hc2
      simp only [sparseBinaryProg, fstProj_pairEmb, pairEmb_apply_inr]; nlinarith

end Helpers

/-! ### 2. Example 4.1: Sparse Least Squares `‖A x - b‖² + λ ‖x‖₀` -/

section Example4_1

/-- Sparse least-squares objective `f(x) = ‖A x - b‖² + λ ‖x‖₀` from Example 4.1. -/
noncomputable def ex4_1_f {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + lam * (l0Norm x : ℝ)

theorem ex4_1_f_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4_1_f A b lam x =
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + lam * (l0Norm x : ℝ) := by rfl

/-- Weak uniform CN form of Example 4.1 over `ℝⁿ × ℝ^{2n}` with `3n` equality constraints
grouped by `(i, c) : Fin n × Fin 3`. -/
noncomputable def ex4_1_P {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n × Fin 3) Empty :=
  sparseBinaryProg (fun x ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2) lam

theorem ex4_1_P_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    ex4_1_P A b lam =
      sparseBinaryProg (fun x ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2) lam := by rfl

private lemma norm_sq_mulVec_sub_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 =
      ∑ k : Fin m, ((∑ j : Fin n, A k j * x j) - b k) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]

/-- **Example 4.1(a)**: for `0 < n` and `0 < λ`, `ex4_1_P A b lam` is a weak uniform CN form
of `f(x) = ‖A x - b‖² + λ ‖x‖₀` on `ℝⁿ`. -/
theorem ex4_1_isWeakUniformCNFormOn {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    IsWeakUniformCNFormOn (ex4_1_P A b lam) univ univ (ex4_1_f A b lam) := by
  have hconv : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      ‖WithLp.toLp 2 (A *ᵥ (fstProj z).ofLp) - b‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
        ‖WithLp.toLp 2 (A *ᵥ (fstProj z).ofLp) - b‖ ^ 2) =
        fun z ↦ ∑ k : Fin m, ((∑ j : Fin n, A k j • coordLinMap (Sum.inl j)) z - b k) ^ 2 := by
      ext z; rw [norm_sq_mulVec_sub_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [fstProj_apply]
    rw [heq]; exact convexOn_finset_sum fun k _ ↦
      convexOn_affine_sq_univ (∑ j : Fin n, A k j • coordLinMap (Sum.inl j)) (b k)
  have hdiff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      ‖WithLp.toLp 2 (A *ᵥ (fstProj z).ofLp) - b‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
        ‖WithLp.toLp 2 (A *ᵥ (fstProj z).ofLp) - b‖ ^ 2) =
        fun z ↦ ∑ k : Fin m, ((∑ j : Fin n, A k j * z (Sum.inl j)) - b k) ^ 2 := by
      ext z; rw [norm_sq_mulVec_sub_eq_sum]; simp [fstProj_apply]
    rw [heq]; exact Differentiable.fun_sum fun k _ ↦
      ((Differentiable.fun_sum fun j _ ↦
        (differentiable_coordFn (Sum.inl j)).const_mul (A k j)).sub_const (b k)).pow 2
  exact sparseBinaryProg_isWeakUniformCNFormOn hn hconv hdiff hlam

/-- Block projection `w_i = (x_i, y_i, y_{i+n})` for `i : Fin n` in Example 4.1. -/
def ex4_1_block {n : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) (i : Fin n) :
    ℝ × ℝ × ℝ :=
  (z (Sum.inl i), z (Sum.inr (Sum.inl i)), z (Sum.inr (Sum.inr i)))

/-- Coordinate index set `{x_i, y_i, y_{i+n}}` of the `i`-th block in Example 4.1. -/
def ex4_1_blockCoords {n : ℕ} (i : Fin n) : Set (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  {Sum.inl i, Sum.inr (Sum.inl i), Sum.inr (Sum.inr i)}

/-- Local 3-component constraint map `g_i(w_i)` of block `i` in Example 4.1. -/
def ex4_1_blockCon (w : ℝ × ℝ × ℝ) (c : Fin 3) : ℝ :=
  match c with
  | 0 => (w.1 + w.2.1 - 1) ^ 2 - w.2.2
  | 1 => w.1 ^ 2 + (w.2.1 - 1) ^ 2 - w.2.2
  | 2 => w.2.1 ^ 2 - w.2.1

/-- **Example 4.1(b)**: `ex4_1_P` decomposes into `n` disjoint 3-variable blocks `w_i` with
independent block constraints `g_i(w_i) = 0`. -/
theorem ex4_1_block_decomposable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    (∀ i j : Fin n, i ≠ j → Disjoint (ex4_1_blockCoords i) (ex4_1_blockCoords j)) ∧
    ((⋃ i : Fin n, ex4_1_blockCoords i) = univ) ∧
    (∀ (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) (i : Fin n) (c : Fin 3),
      (ex4_1_P A b lam).eqCon (i, c) z = ex4_1_blockCon (ex4_1_block z i) c) ∧
    (∀ z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)),
      z ∈ cnFeasibleSet (ex4_1_P A b lam) univ univ ↔
        ∀ i : Fin n, ∀ c : Fin 3, ex4_1_blockCon (ex4_1_block z i) c = 0) := by
  refine ⟨?_, ?_, fun _ _ c ↦ by fin_cases c <;> rfl, fun z ↦ ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; intro k hk1 hk2
    simp only [ex4_1_blockCoords, mem_insert_iff, mem_singleton_iff] at hk1 hk2
    rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with h | h | h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> exact hij h
  · ext k; simp only [mem_iUnion, ex4_1_blockCoords, mem_insert_iff, mem_singleton_iff, mem_univ,
      iff_true]
    rcases k with i | i | i
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, Or.inr (Or.inr rfl)⟩
  · rw [mem_cnFeasibleSet_iff]; simp only [mem_univ, true_and, Prod.forall]; rfl

end Example4_1

/-! ### 3. Example 4.2: Two-Block Decomposable Fractional-Norm Problem -/

section Example4_2

/-- Nonsmooth objective `f(x₁, x₂) = (x₁ + x₂ - 1)² + λ (|x₁|^{1/2} + |x₂|^{1/2})`
from Example 4.2 (matching `ex2_6_f`). -/
noncomputable def ex4_2_f (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ex2_6_f lam x

theorem ex4_2_f_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex4_2_f lam x =
      (x 0 + x 1 - 1) ^ 2 + lam * (|x 0| ^ ((1 : ℝ) / 2) + |x 1| ^ ((1 : ℝ) / 2)) :=
  ex2_6_f_def lam x

@[simp]
theorem ex4_2_f_zero (lam : ℝ) : ex4_2_f lam 0 = 1 := by simp [ex4_2_f_def]

/-- **Example 4.2(a)**: for `λ > 2`, `(x₁*, x₂*) = (0, 0)` is the unique global optimal solution
of `ex4_2_f lam` on `ℝ²`, with optimal value `ex4_2_f lam 0 = 1`. -/
theorem ex4_2_unique_globalOpt {lam : ℝ} (hlam : 2 < lam) :
    IsGlobalOptCNO (ex4_2_f lam) 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ex4_2_f lam 0 < ex4_2_f lam x := by
  refine unique_zero_globalOpt_of_strict fun x hx ↦ ?_
  rw [ex4_2_f_zero, ex4_2_f_def]
  set a : ℝ := |x 0| ^ ((1 : ℝ) / 2); set b : ℝ := |x 1| ^ ((1 : ℝ) / 2)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have ha_sq : a ^ 2 = |x 0| := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hb_sq : b ^ 2 = |x 1| := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hu_pos : 0 < a + b := by
    rcases hx_ne with h0 | h1
    · linarith [Real.rpow_pos_of_pos (abs_pos.mpr h0) ((1 : ℝ) / 2)]
    · linarith [Real.rpow_pos_of_pos (abs_pos.mpr h1) ((1 : ℝ) / 2)]
  set u : ℝ := a + b
  by_cases hu1 : 1 ≤ u
  · have hlam_u : 2 * u < lam * u := mul_lt_mul_of_pos_right hlam hu_pos
    nlinarith [sq_nonneg (x 0 + x 1 - 1)]
  · push Not at hu1
    have hsum_le : x 0 + x 1 ≤ u ^ 2 := by
      have h0 := le_abs_self (x 0); have h1 := le_abs_self (x 1)
      have hab : 0 ≤ a * b := mul_nonneg ha_nn hb_nn; dsimp [u]; nlinarith
    have hsq_ge : (1 - u ^ 2) ^ 2 ≤ (x 0 + x 1 - 1) ^ 2 := by
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      calc (1 - u ^ 2) ^ 2 ≤ (1 - (x 0 + x 1)) ^ 2 := by nlinarith
        _ = (x 0 + x 1 - 1) ^ 2 := by ring
    have hlam_u : 2 * u < lam * u := mul_lt_mul_of_pos_right hlam hu_pos
    have hcub : 0 < u * (2 * (1 - u) + u ^ 3) := mul_pos hu_pos (by nlinarith [sq_nonneg u])
    linarith

/-- Two-block decomposable weak uniform exact CN form `(Ex4.2)` with objective
`(x₁ + x₂ - 1)² + λ (y₂² + y₅²)` and 6 equality constraints. -/
def ex4_2_P (lam : ℝ) : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) (Fin 6) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + lam * (z (Sum.inr 1) ^ 2 + z (Sum.inr 4) ^ 2)
  eqCon i z :=
    match i with
    | 0 => z (Sum.inr 0) ^ 4 - z (Sum.inr 2)
    | 1 => z (Sum.inl 0) ^ 2 - z (Sum.inr 2)
    | 2 => z (Sum.inr 1) ^ 2 - z (Sum.inr 0)
    | 3 => z (Sum.inr 3) ^ 4 - z (Sum.inr 5)
    | 4 => z (Sum.inl 1) ^ 2 - z (Sum.inr 5)
    | 5 => z (Sum.inr 4) ^ 2 - z (Sum.inr 3)
  ineqCon j := j.elim

@[simp]
theorem ex4_2_P_obj_apply (lam : ℝ) (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) :
    (ex4_2_P lam).obj z =
      (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 +
        lam * (z (Sum.inr 1) ^ 2 + z (Sum.inr 4) ^ 2) := by rfl

/-- **Example 4.2(b)**: for `λ > 0`, `ex4_2_P lam` is a weak uniform exact CN form of `ex4_2_f lam`
on `ℝ²`. -/
theorem ex4_2_isWeakUniformExactCNFormOn {lam : ℝ} (hlam : 0 < lam) :
    IsExactCNFormOn (ex4_2_P lam) univ univ (ex4_2_f lam) ∧
      IsWeakUniformConvexOn (jointSet univ univ) (ex4_2_P lam).obj := by
  have hobj_conv : ConvexOn ℝ univ (ex4_2_P lam).obj := by
    exact (convexOn_affine_sq_univ
      (coordLinMap (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 6) + coordLinMap (Sum.inl (1 : Fin 2))) 1).add
      ((((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (coordLinMap (Sum.inr (1 : Fin 6) : Fin 2 ⊕ Fin 6))).add
        ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
          (coordLinMap (Sum.inr (4 : Fin 6) : Fin 2 ⊕ Fin 6)))).smul hlam.le)
  have hobj_diff : Differentiable ℝ (ex4_2_P lam).obj :=
    ((((differentiable_coordFn (Sum.inl 0)).add
      (differentiable_coordFn (Sum.inl 1))).sub_const 1).pow 2).add
      ((((differentiable_coordFn (Sum.inr 1)).pow 2).add
        ((differentiable_coordFn (Sum.inr 4)).pow 2)).const_mul lam)
  have hw_obj : IsWeakUniformConvexOn (jointSet univ univ) (ex4_2_P lam).obj := by
    rw [jointSet_univ_univ]; exact isWeakUniformConvexOn_of_convex_diff hobj_conv hobj_diff
  have hcon_conv : ∀ i : Fin 6, ConvexOn ℝ (jointSet univ univ) ((ex4_2_P lam).eqCon i) := by
    rw [jointSet_univ_univ]; intro i; fin_cases i
    · exact convexOn_coord_even_pow_sub (Sum.inr 0) (Sum.inr 2) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inl 0) (Sum.inr 2) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inr 1) (Sum.inr 0) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inr 3) (Sum.inr 5) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inl 1) (Sum.inr 5) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inr 4) (Sum.inr 3) (by decide)
  have hrpow4 : ∀ a : ℝ, (|a| ^ (2⁻¹ : ℝ)) ^ 4 = a ^ 2 := fun a ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hrpow2 : ∀ a : ℝ, (|a| ^ (4⁻¹ : ℝ)) ^ 2 = |a| ^ (2⁻¹ : ℝ) := fun a ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  refine ⟨?_, hw_obj⟩; rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, hw_obj.convexOn, hcon_conv,
    fun x _ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · let y : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2
      ![|x 0| ^ (2⁻¹ : ℝ), |x 0| ^ (4⁻¹ : ℝ), x 0 ^ 2,
        |x 1| ^ (2⁻¹ : ℝ), |x 1| ^ (4⁻¹ : ℝ), x 1 ^ 2]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;> simp [ex4_2_P, y, hrpow4, hrpow2]
    · simp [ex4_2_f_def, ex4_2_P_obj_apply, y, hrpow2, one_div]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have hy0 := fourth_root_rpow_half (hy'.2.2 0) (hy'.2.2 1) (hy'.2.2 2)
      have hy3 := fourth_root_rpow_half (hy'.2.2 3) (hy'.2.2 4) (hy'.2.2 5)
      have hc2 := sub_eq_zero.mp (hy'.2.2 2); have hc5 := sub_eq_zero.mp (hy'.2.2 5)
      simp only [pairEmb_apply_inl, pairEmb_apply_inr] at hy0 hy3 hc2 hc5
      simp [ex4_2_f_def, ex4_2_P_obj_apply, hc2, hc5, hy0, hy3]
  · rw [mem_cnFeasibleSet_iff] at hz
    have hz0 := fourth_root_rpow_half (hz.2.2 0) (hz.2.2 1) (hz.2.2 2)
    have hz3 := fourth_root_rpow_half (hz.2.2 3) (hz.2.2 4) (hz.2.2 5)
    have hc2 := sub_eq_zero.mp (hz.2.2 2); have hc5 := sub_eq_zero.mp (hz.2.2 5)
    simp [ex4_2_f_def, ex4_2_P_obj_apply, fstProj_apply, hc2, hc5, hz0, hz3]

/-- First 4-variable block `w₁ = (x₁, y₁, y₂, y₃)` in Example 4.2. -/
def ex4_2_block1 (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) : ℝ × ℝ × ℝ × ℝ :=
  (z (Sum.inl 0), z (Sum.inr 0), z (Sum.inr 1), z (Sum.inr 2))

/-- Second 4-variable block `w₂ = (x₂, y₄, y₅, y₆)` in Example 4.2. -/
def ex4_2_block2 (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) : ℝ × ℝ × ℝ × ℝ :=
  (z (Sum.inl 1), z (Sum.inr 3), z (Sum.inr 4), z (Sum.inr 5))

/-- Local 3-component block constraint `(u₁⁴ - u₃, u₀² - u₃, u₂² - u₁)` of `(Ex4.2)₁` and
`(Ex4.2)₂`. -/
def ex4_2_blockCon (w : ℝ × ℝ × ℝ × ℝ) (c : Fin 3) : ℝ :=
  match c with
  | 0 => w.2.1 ^ 4 - w.2.2.2
  | 1 => w.1 ^ 2 - w.2.2.2
  | 2 => w.2.2.1 ^ 2 - w.2.1

/-- **Example 4.2(c)**: `(Ex4.2)` decomposes into two independent 4-variable blocks
`w₁ = (x₁, y₁, y₂, y₃)` and `w₂ = (x₂, y₄, y₅, y₆)` with disjoint variable sets and decoupled
block constraints `g₁(w₁) = 0` and `g₂(w₂) = 0`. -/
theorem ex4_2_two_block_decomposable (lam : ℝ) :
    Disjoint ({Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2} : Set (Fin 2 ⊕ Fin 6))
      ({Sum.inl 1, Sum.inr 3, Sum.inr 4, Sum.inr 5} : Set (Fin 2 ⊕ Fin 6)) ∧
    (∀ (z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)) (c : Fin 3),
      (ex4_2_P lam).eqCon (Fin.castAdd 3 c) z = ex4_2_blockCon (ex4_2_block1 z) c ∧
      (ex4_2_P lam).eqCon (Fin.natAdd 3 c) z = ex4_2_blockCon (ex4_2_block2 z) c) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 6),
      z ∈ cnFeasibleSet (ex4_2_P lam) univ univ ↔
        (∀ c : Fin 3, ex4_2_blockCon (ex4_2_block1 z) c = 0) ∧
        (∀ c : Fin 3, ex4_2_blockCon (ex4_2_block2 z) c = 0)) := by
  refine ⟨?_, fun _ c ↦ by fin_cases c <;> exact ⟨rfl, rfl⟩, fun z ↦ ?_⟩
  · rw [Set.disjoint_left]; intro k hk1 hk2
    simp only [mem_insert_iff, mem_singleton_iff] at hk1 hk2
    rcases hk1 with rfl | rfl | rfl | rfl <;> simp at hk2
  · rw [mem_cnFeasibleSet_iff]; simp only [mem_univ, true_and]
    refine ⟨fun h ↦ ⟨fun c ↦ ?_, fun c ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · fin_cases c <;> [exact h 0; exact h 1; exact h 2]
    · fin_cases c <;> [exact h 3; exact h 4; exact h 5]
    · fin_cases i <;> [exact h1 0; exact h1 1; exact h1 2; exact h2 0; exact h2 1; exact h2 2]

end Example4_2

/-! ### 4. Example 4.3: Weighted Sparse Optimization `(∑_{i=1}^n i x_i - 2 n)² + λ ‖x‖₀` -/

section Example4_3

/-- Weighted sparse objective `f_n(x) = (∑_{i=1}^n i x_i - 2 n)² + λ ‖x‖₀` from Example 4.3. -/
noncomputable def ex4_3_f (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i) - 2 * (n : ℝ)) ^ 2 + lam * (l0Norm x : ℝ)

theorem ex4_3_f_def (n : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4_3_f n lam x =
      ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i) - 2 * (n : ℝ)) ^ 2 + lam * (l0Norm x : ℝ) := by
  rfl

@[simp]
theorem ex4_3_f_zero (n : ℕ) (lam : ℝ) : ex4_3_f n lam 0 = 4 * (n : ℝ) ^ 2 := by
  have hcard : (l0Norm (0 : EuclideanSpace ℝ (Fin n)) : ℝ) = 0 := by
    simp [l0Norm_def]
  simp [ex4_3_f_def, hcard]; ring

/-- **Example 4.3(a)**: for `λ > 4 n²`, `x* = 0` (`‖x*‖₀ = 0`, `f_n(0) = 4 n²`) is the unique
global optimal solution of `ex4_3_f n lam` on `ℝⁿ`. -/
theorem ex4_3_unique_globalOpt (n : ℕ) {lam : ℝ} (hlam : 4 * (n : ℝ) ^ 2 < lam) :
    IsGlobalOptCNO (ex4_3_f n lam) 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ex4_3_f n lam 0 < ex4_3_f n lam x := by
  refine unique_zero_globalOpt_of_strict fun x hx ↦ ?_
  rw [ex4_3_f_zero, ex4_3_f_def]
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have hsupp_ge : (1 : ℝ) ≤ (l0Norm x : ℝ) := by
    rw [l0Norm_def]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; exact h i)
    calc (1 : ℝ) = if x i₀ ≠ 0 then (1 : ℝ) else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun i : Fin n ↦ if x i ≠ 0 then (1 : ℝ) else 0)
          (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
  have hmul : lam ≤ lam * (l0Norm x : ℝ) := by nlinarith
  nlinarith [sq_nonneg ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i) - 2 * (n : ℝ))]

/-- Weak uniform CN form of Example 4.3 over `ℝⁿ × ℝ^{2n}` with `3n` equality constraints. -/
noncomputable def ex4_3_P (n : ℕ) (lam : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n × Fin 3) Empty :=
  sparseBinaryProg (fun x ↦ ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i) - 2 * (n : ℝ)) ^ 2) lam

theorem ex4_3_P_def (n : ℕ) (lam : ℝ) :
    ex4_3_P n lam =
      sparseBinaryProg
        (fun x ↦ ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i) - 2 * (n : ℝ)) ^ 2) lam := by rfl

/-- **Example 4.3(b)**: for `0 < n` and `0 < λ`, `ex4_3_P n lam` is a weak uniform CN form
of `ex4_3_f n lam` on `ℝⁿ`. -/
theorem ex4_3_isWeakUniformCNFormOn {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    IsWeakUniformCNFormOn (ex4_3_P n lam) univ univ (ex4_3_f n lam) := by
  have hconv : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * (fstProj z) i) - 2 * (n : ℝ)) ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
        ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * (fstProj z) i) - 2 * (n : ℝ)) ^ 2) =
        fun z ↦ ((∑ i : Fin n, (((i : ℕ) + 1 : ℝ) • coordLinMap (Sum.inl i))) z -
          2 * (n : ℝ)) ^ 2 := by ext z; simp [fstProj_apply]
    rw [heq]; exact convexOn_affine_sq_univ
      (∑ i : Fin n, (((i : ℕ) + 1 : ℝ) • coordLinMap (Sum.inl i))) (2 * (n : ℝ))
  have hdiff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
      ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * (fstProj z) i) - 2 * (n : ℝ)) ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) ↦
        ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * (fstProj z) i) - 2 * (n : ℝ)) ^ 2) =
        fun z ↦ ((∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * z (Sum.inl i)) - 2 * (n : ℝ)) ^ 2 := by
      ext z; simp [fstProj_apply]
    rw [heq]; exact ((Differentiable.fun_sum fun (i : Fin n) _ ↦
      (differentiable_coordFn (Sum.inl i)).const_mul (((i : ℕ) + 1 : ℝ))).sub_const
      (2 * (n : ℝ))).pow 2
  exact sparseBinaryProg_isWeakUniformCNFormOn hn hconv hdiff hlam

/-- Global coordinate index `e * j + t` in `Fin (e * p)` for block `j : Fin p` and offset
`t : Fin e`. -/
def blockIdx {e p : ℕ} (j : Fin p) (t : Fin e) : Fin (e * p) :=
  ⟨e * j.val + t.val, by
    calc e * j.val + t.val < e * j.val + e := Nat.add_lt_add_left t.isLt _
      _ = e * (j.val + 1) := by ring
      _ ≤ e * p := Nat.mul_le_mul_left e (Nat.succ_le_of_lt j.isLt)⟩

private lemma blockIdx_inj {e p : ℕ} {j₁ j₂ : Fin p} {t₁ t₂ : Fin e}
    (h : blockIdx j₁ t₁ = blockIdx j₂ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  have hval : e * j₁.val + t₁.val = e * j₂.val + t₂.val := congrArg Fin.val h
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 t₁)
  have hj : j₁.val = j₂.val := by
    have h1 := congrArg (· / e) hval
    rw [Nat.mul_add_div he, Nat.mul_add_div he, Nat.div_eq_of_lt t₁.isLt,
      Nat.div_eq_of_lt t₂.isLt, add_zero, add_zero] at h1; exact h1
  have ht : t₁.val = t₂.val := by
    have hmul : e * j₁.val = e * j₂.val := congrArg (e * ·) hj; omega
  exact ⟨Fin.ext hj, Fin.ext ht⟩

private lemma exists_blockIdx {e p : ℕ} (he : 0 < e) (i : Fin (e * p)) :
    ∃ (j : Fin p) (t : Fin e), blockIdx j t = i :=
  ⟨⟨i.val / e, (Nat.div_lt_iff_lt_mul he).mpr (by simp [Nat.mul_comm, i.isLt])⟩,
    ⟨i.val % e, Nat.mod_lt i.val he⟩, Fin.ext (by simp [blockIdx, Nat.div_add_mod])⟩

/-- Coordinate index set of the `j`-th `3e`-variable block `w_j` for `n = e * p` in
Example 4.3. -/
def ex4_3_blockCoords (e p : ℕ) (j : Fin p) :
    Set (Fin (e * p) ⊕ (Fin (e * p) ⊕ Fin (e * p))) :=
  ⋃ t : Fin e,
    {Sum.inl (blockIdx j t), Sum.inr (Sum.inl (blockIdx j t)), Sum.inr (Sum.inr (blockIdx j t))}

/-- **Example 4.3(c)**: for `n = e * p` (`0 < e`), the `p` blocks `w_0, ..., w_{p-1}` partition
all `3n` variables into pairwise disjoint blocks of size `3e`, and `cnFeasibleSet` factors into
the `p` independent block constraint systems `(Ex4.3)_j`. -/
theorem ex4_3_block_decomposable (e p : ℕ) (he : 0 < e) (lam : ℝ) :
    (∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
      Disjoint (ex4_3_blockCoords e p j₁) (ex4_3_blockCoords e p j₂)) ∧
    ((⋃ j : Fin p, ex4_3_blockCoords e p j) = univ) ∧
    (∀ z : EuclideanSpace ℝ (Fin (e * p) ⊕ (Fin (e * p) ⊕ Fin (e * p))),
      z ∈ cnFeasibleSet (ex4_3_P (e * p) lam) univ univ ↔
        ∀ (j : Fin p) (t : Fin e) (c : Fin 3),
          (ex4_3_P (e * p) lam).eqCon (blockIdx j t, c) z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hj; rw [Set.disjoint_left]; intro k hk1 hk2
    simp only [ex4_3_blockCoords, mem_iUnion, mem_insert_iff, mem_singleton_iff] at hk1 hk2
    rcases hk1 with ⟨t₁, ht1⟩; rcases hk2 with ⟨t₂, ht2⟩
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> exact hj (blockIdx_inj h).1
  · ext k; simp only [mem_iUnion, ex4_3_blockCoords, mem_insert_iff, mem_singleton_iff, mem_univ,
      iff_true]
    rcases k with i | i | i <;> obtain ⟨j, t, rfl⟩ := exists_blockIdx he i
    · exact ⟨j, t, Or.inl rfl⟩
    · exact ⟨j, t, Or.inr (Or.inl rfl)⟩
    · exact ⟨j, t, Or.inr (Or.inr rfl)⟩
  · intro z; rw [mem_cnFeasibleSet_iff]; simp only [mem_univ, true_and, Prod.forall]
    refine ⟨fun h j t c ↦ h (blockIdx j t) c, fun h i c ↦ ?_⟩
    obtain ⟨j, t, rfl⟩ := exists_blockIdx he i; exact h j t c

end Example4_3

/-! ### 5. Example 4.4: Bagirov Nonsmooth Max-Abs Problem -/

section Example4_4

/-- Bagirov nonsmooth objective `f_n(x) = n max_i |x_i| - ∑_{i=1}^n |x_i|` from Example 4.4. -/
noncomputable def ex4_4_f (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) * (⨆ i : Fin n, |x i|) - ∑ i : Fin n, |x i|

theorem ex4_4_f_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4_4_f n x = (n : ℝ) * (⨆ i : Fin n, |x i|) - ∑ i : Fin n, |x i| := by rfl

/-- **Example 4.4(a)**: `0 ≤ f_n(x)` for all `x ∈ ℝⁿ`, and `f_n(x) = 0` if and only if
`|x_i| = max_j |x_j|` for all `i`. -/
theorem ex4_4_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ex4_4_f n x := by
  rw [ex4_4_f_def]
  have hle : ∑ i : Fin n, |x i| ≤ (n : ℝ) * (⨆ j : Fin n, |x j|) :=
    calc ∑ i : Fin n, |x i| ≤ ∑ _ : Fin n, (⨆ j : Fin n, |x j|) :=
          Finset.sum_le_sum fun i _ ↦ le_ciSup (Finite.bddAbove_range fun j : Fin n ↦ |x j|) i
      _ = (n : ℝ) * (⨆ j : Fin n, |x j|) := by simp
  linarith

theorem ex4_4_eq_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4_4_f n x = 0 ↔ ∀ i : Fin n, |x i| = ⨆ j : Fin n, |x j| := by
  rw [ex4_4_f_def]
  have hrew : (n : ℝ) * (⨆ j : Fin n, |x j|) - ∑ i : Fin n, |x i| =
      ∑ i : Fin n, ((⨆ j : Fin n, |x j|) - |x i|) := by rw [Finset.sum_sub_distrib]; simp
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (le_ciSup (Finite.bddAbove_range fun j : Fin n ↦ |x j|) i)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Example 4.4(b)**: every sign-symmetric vector `x* = (±α, ..., ±α)` satisfies `f_n(x*) = 0`
and is globally optimal for `(Ex4.4)`. -/
theorem ex4_4_sign_pattern_globalOpt (n : ℕ) (s : Fin n → ℝ) (hs : ∀ i, |s i| = 1) (α : ℝ) :
    let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ s i * α
    ex4_4_f n xStar = 0 ∧ IsGlobalOptCNO (ex4_4_f n) xStar := by
  intro xStar
  have habs : ∀ i : Fin n, |xStar i| = |α| := fun i ↦ by simp [xStar, abs_mul, hs i]
  have h0 : ex4_4_f n xStar = 0 := by
    by_cases hn : n = 0
    · subst hn; simp [ex4_4_f_def]
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      rw [ex4_4_eq_zero_iff]; intro i; simp [habs, ciSup_const]
  refine ⟨h0, ?_⟩; rw [isGlobalOptCNO_iff, h0]; exact ex4_4_nonneg n

/-- Convex auxiliary constraint set `S₂ = {y ∈ ℝ^{2n+1} | 0 ≤ y_i ≤ y_{2n+1}, i = 1, ..., n}`
in Example 4.4. -/
def ex4_4_S₂ (n : ℕ) : Set (EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin 1)) :=
  {y | ∀ i : Fin n, 0 ≤ y (Sum.inl (Sum.inl i)) ∧ y (Sum.inl (Sum.inl i)) ≤ y (Sum.inr 0)}

theorem convex_ex4_4_S₂ (n : ℕ) : Convex ℝ (ex4_4_S₂ n) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
  obtain ⟨h1a, h1b⟩ := hy₁ i; obtain ⟨h2a, h2b⟩ := hy₂ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

/-- CN program `[n y_{2n+1} - ∑_{i=1}^n y_i : y_i² - y_{i+n}, x_i² - y_{i+n}]`
from Example 4.4. -/
def ex4_4_P (n : ℕ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ ((Fin n ⊕ Fin n) ⊕ Fin 1)))
      (Fin n × Fin 2) Empty where
  obj z := (n : ℝ) * z (Sum.inr (Sum.inr 0)) - ∑ i : Fin n, z (Sum.inr (Sum.inl (Sum.inl i)))
  eqCon ic z :=
    match ic.2 with
    | 0 => z (Sum.inr (Sum.inl (Sum.inl ic.1))) ^ 2 - z (Sum.inr (Sum.inl (Sum.inr ic.1)))
    | 1 => z (Sum.inl ic.1) ^ 2 - z (Sum.inr (Sum.inl (Sum.inr ic.1)))
  ineqCon j := j.elim

@[simp]
theorem ex4_4_P_obj_apply (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n ⊕ ((Fin n ⊕ Fin n) ⊕ Fin 1))) :
    (ex4_4_P n).obj z =
      (n : ℝ) * z (Sum.inr (Sum.inr 0)) - ∑ i : Fin n, z (Sum.inr (Sum.inl (Sum.inl i))) := by
  rfl

/-- **Example 4.4(c)**: for `0 < n`, `ex4_4_P n` is a weak uniform CN form of `ex4_4_f n` on
`ℝⁿ × S₂`. -/
theorem ex4_4_isWeakUniformCNFormOn {n : ℕ} (hn : 0 < n) :
    IsWeakUniformCNFormOn (ex4_4_P n) univ (ex4_4_S₂ n) (ex4_4_f n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hobj_conv_univ : ConvexOn ℝ univ (ex4_4_P n).obj := by
    rw [show (ex4_4_P n).obj =
        fun z ↦ (n : ℝ) * z (Sum.inr (Sum.inr 0)) +
          ∑ i : Fin n, (-1 : ℝ) * z (Sum.inr (Sum.inl (Sum.inl i))) from
      funext fun z ↦ by simp [sub_eq_add_neg]]
    exact (convexOn_coord_mul (n : ℝ) _).add
      (convexOn_finset_sum fun i _ ↦ convexOn_coord_mul (-1) _)
  have hobj_diff : Differentiable ℝ (ex4_4_P n).obj :=
    ((differentiable_coordFn (Sum.inr (Sum.inr 0))).const_mul (n : ℝ)).sub
      (Differentiable.fun_sum fun i _ ↦ differentiable_coordFn (Sum.inr (Sum.inl (Sum.inl i))))
  have hw_obj : IsWeakUniformConvexOn (jointSet univ (ex4_4_S₂ n)) (ex4_4_P n).obj :=
    isWeakUniformConvexOn_of_convex_diff
      (hobj_conv_univ.subset (subset_univ _) (convex_jointSet convex_univ (convex_ex4_4_S₂ n)))
      hobj_diff
  rw [isWeakUniformCNFormOn_def]; refine ⟨?_, hw_obj⟩; rw [isCNFormOn_def]
  refine ⟨convex_univ, convex_ex4_4_S₂ n, inferInstance, hw_obj.convexOn, fun ic ↦ ?_,
    fun x _ ↦ ?_⟩
  · rcases ic with ⟨i, c⟩
    refine (?_ : ConvexOn ℝ univ ((ex4_4_P n).eqCon (i, c))).subset
      (subset_univ _) (convex_jointSet convex_univ (convex_ex4_4_S₂ n))
    fin_cases c
    · exact convexOn_coord_even_pow_sub (Sum.inr (Sum.inl (Sum.inl i)))
        (Sum.inr (Sum.inl (Sum.inr i))) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inl i) (Sum.inr (Sum.inl (Sum.inr i))) (by decide)
  · let y : EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (Sum.elim (fun i ↦ |x i|) (fun i ↦ x i ^ 2))
        (fun _ ↦ ⨆ j : Fin n, |x j|))
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, fun i ↦ ?_, fun ic ↦ ?_⟩
      · simp only [y, sndProj_pairEmb]
        exact ⟨abs_nonneg _, le_ciSup (Finite.bddAbove_range fun j : Fin n ↦ |x j|) i⟩
      · rcases ic with ⟨i, c⟩; fin_cases c <;> simp [ex4_4_P, y, sq_abs]
    · simp [ex4_4_f_def, ex4_4_P_obj_apply, y]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff, sndProj_pairEmb] at hy'
      have hy'_eq : ∀ i : Fin n, y' (Sum.inl (Sum.inl i)) = |x i| := fun i ↦ by
        have hc0 := hy'.2.2 (i, 0); have hc1 := hy'.2.2 (i, 1)
        simp only [ex4_4_P, pairEmb_apply_inl, pairEmb_apply_inr, sub_eq_zero] at hc0 hc1
        have hsq : y' (Sum.inl (Sum.inl i)) ^ 2 = |x i| ^ 2 := by rw [hc0, ← hc1, sq_abs]
        have hyi_nn : 0 ≤ y' (Sum.inl (Sum.inl i)) := (hy'.2.1 i).1
        have hxi_nn : 0 ≤ |x i| := abs_nonneg _; nlinarith
      have hM_le : (⨆ j : Fin n, |x j|) ≤ y' (Sum.inr 0) :=
        ciSup_le fun i ↦ by rw [← hy'_eq i]; exact (hy'.2.1 i).2
      simp only [ex4_4_f_def, ex4_4_P_obj_apply, pairEmb_apply_inr, hy'_eq]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

end Example4_4

/-! ### 6. Example 4.5: Chained Nonsmooth Problem and Adjacent-Block Overlap `{x_{ej+1}}` -/

section Example4_5

/-- First chain index `i` in `Fin n` for `i : Fin (n - 1)`. -/
def chainIdx0 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

/-- Second chain index `i + 1` in `Fin n` for `i : Fin (n - 1)`. -/
def chainIdx1 {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

/-- Chained nonsmooth objective
`f_n(x) = ∑_{i=1}^{n-1} (-x_i + 2(x_i² + x_{i+1}² - 1) + 1.75 |x_i² + x_{i+1}² - 1|)`
from Example 4.5. -/
noncomputable def ex4_5_f (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    (-x (chainIdx0 i) + 2 * (x (chainIdx0 i) ^ 2 + x (chainIdx1 i) ^ 2 - 1) +
      (7 / 4 : ℝ) * |x (chainIdx0 i) ^ 2 + x (chainIdx1 i) ^ 2 - 1|)

theorem ex4_5_f_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ex4_5_f n x = ∑ i : Fin (n - 1),
      (-x (chainIdx0 i) + 2 * (x (chainIdx0 i) ^ 2 + x (chainIdx1 i) ^ 2 - 1) +
        (7 / 4 : ℝ) * |x (chainIdx0 i) ^ 2 + x (chainIdx1 i) ^ 2 - 1|) := by rfl

/-- Convex auxiliary box/orthant domain
`S₂ = {y | y_i ≥ -1, y_{i+n} ≥ 0, y_{i+2n} ≥ 0, i = 1, ..., n}` from Example 4.5. -/
def ex4_5_S₂ (n : ℕ) : Set (EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) :=
  {y | ∀ i : Fin n, -1 ≤ y (Sum.inl i) ∧ 0 ≤ y (Sum.inr (Sum.inl i)) ∧ 0 ≤ y (Sum.inr (Sum.inr i))}

theorem convex_ex4_5_S₂ (n : ℕ) : Convex ℝ (ex4_5_S₂ n) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
  obtain ⟨h1a, h1b, h1c⟩ := hy₁ i; obtain ⟨h2a, h2b, h2c⟩ := hy₂ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hneg : -(a + b) = -1 := by rw [hab]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Weak uniform exact CN form of Example 4.5 with `3n` auxiliary variables
`(y_i, y_{i+n}, y_{i+2n})` and `3(n - 1)` equality constraints. -/
noncomputable def ex4_5_P (n : ℕ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))))
      (Fin (n - 1) × Fin 3) Empty where
  obj z := ∑ i : Fin (n - 1),
    (-z (Sum.inl (chainIdx0 i)) + 2 * z (Sum.inr (Sum.inl (chainIdx0 i))) +
      (7 / 4 : ℝ) * z (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i)))))
  eqCon ic z :=
    match ic.2 with
    | 0 => z (Sum.inl (chainIdx0 ic.1)) ^ 2 + z (Sum.inl (chainIdx1 ic.1)) ^ 2 - 1 -
        z (Sum.inr (Sum.inl (chainIdx0 ic.1)))
    | 1 => z (Sum.inr (Sum.inr (Sum.inl (chainIdx0 ic.1)))) ^ 2 -
        z (Sum.inr (Sum.inr (Sum.inr (chainIdx0 ic.1))))
    | 2 => z (Sum.inr (Sum.inl (chainIdx0 ic.1))) ^ 2 -
        z (Sum.inr (Sum.inr (Sum.inr (chainIdx0 ic.1))))
  ineqCon j := j.elim

@[simp]
theorem ex4_5_P_obj_apply (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n)))) :
    (ex4_5_P n).obj z = ∑ i : Fin (n - 1),
      (-z (Sum.inl (chainIdx0 i)) + 2 * z (Sum.inr (Sum.inl (chainIdx0 i))) +
        (7 / 4 : ℝ) * z (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i))))) := by rfl

private lemma chain_abs_eq {a b c d e : ℝ}
    (h0 : a ^ 2 + b ^ 2 - 1 - c = 0) (h1 : d ^ 2 - e = 0) (h2 : c ^ 2 - e = 0) (hd : 0 ≤ d) :
    c = a ^ 2 + b ^ 2 - 1 ∧ d = |a ^ 2 + b ^ 2 - 1| := by
  have hc : c = a ^ 2 + b ^ 2 - 1 := by linarith
  have hsq : d ^ 2 = |c| ^ 2 := by rw [sub_eq_zero.mp h1, ← sub_eq_zero.mp h2, sq_abs]
  have hd_eq : d = |c| := by nlinarith [abs_nonneg c]
  exact ⟨hc, hd_eq.trans (congrArg abs hc)⟩

/-- **Example 4.5(a)**: for `2 ≤ n`, `ex4_5_P n` is a weak uniform exact CN form of `ex4_5_f n`
on `ℝⁿ × S₂`. -/
theorem ex4_5_isWeakUniformExactCNFormOn {n : ℕ} (hn : 2 ≤ n) :
    IsExactCNFormOn (ex4_5_P n) univ (ex4_5_S₂ n) (ex4_5_f n) ∧
      IsWeakUniformConvexOn (jointSet univ (ex4_5_S₂ n)) (ex4_5_P n).obj := by
  have : Nonempty (Fin (n - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have hobj_conv_univ : ConvexOn ℝ univ (ex4_5_P n).obj := by
    rw [show (ex4_5_P n).obj =
        fun z ↦ ∑ i : Fin (n - 1),
          ((-1 : ℝ) * z (Sum.inl (chainIdx0 i)) +
            (2 : ℝ) * z (Sum.inr (Sum.inl (chainIdx0 i))) +
            (7 / 4 : ℝ) * z (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i))))) from
      funext fun z ↦ by simp [add_assoc]]
    exact convexOn_finset_sum fun i _ ↦
      ((convexOn_coord_mul (-1) _).add (convexOn_coord_mul 2 _)).add (convexOn_coord_mul (7 / 4) _)
  have hobj_diff : Differentiable ℝ (ex4_5_P n).obj := by
    change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ↦
      ∑ i : Fin (n - 1),
        (-z (Sum.inl (chainIdx0 i)) + 2 * z (Sum.inr (Sum.inl (chainIdx0 i))) +
          (7 / 4 : ℝ) * z (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i))))))
    exact Differentiable.fun_sum fun i _ ↦
      ((differentiable_coordFn (Sum.inl (chainIdx0 i))).neg.add
        ((differentiable_coordFn (Sum.inr (Sum.inl (chainIdx0 i)))).const_mul (2 : ℝ))).add
        ((differentiable_coordFn (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i))))).const_mul
          (7 / 4 : ℝ))
  have hw_obj : IsWeakUniformConvexOn (jointSet univ (ex4_5_S₂ n)) (ex4_5_P n).obj :=
    isWeakUniformConvexOn_of_convex_diff
      (hobj_conv_univ.subset (subset_univ _) (convex_jointSet convex_univ (convex_ex4_5_S₂ n)))
      hobj_diff
  have hcon_conv : ∀ ic : Fin (n - 1) × Fin 3,
      ConvexOn ℝ (jointSet univ (ex4_5_S₂ n)) ((ex4_5_P n).eqCon ic) := by
    rintro ⟨i, c⟩
    refine (?_ : ConvexOn ℝ univ ((ex4_5_P n).eqCon (i, c))).subset
      (subset_univ _) (convex_jointSet convex_univ (convex_ex4_5_S₂ n))
    fin_cases c
    · dsimp only [ex4_5_P]
      rw [show (fun z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ↦
          z (Sum.inl (chainIdx0 i)) ^ 2 + z (Sum.inl (chainIdx1 i)) ^ 2 - 1 -
            z (Sum.inr (Sum.inl (chainIdx0 i)))) =
          ((fun z ↦ (coordLinMap (Sum.inl (chainIdx0 i)) z - 0) ^ 2) +
            (fun z ↦ (coordLinMap (Sum.inl (chainIdx1 i)) z - 0) ^ 2)) +
            ⇑(-coordLinMap (Sum.inr (Sum.inl (chainIdx0 i)))) + fun _ ↦ (-1 : ℝ) from
          funext fun z ↦ by simp; ring]
      exact (((convexOn_affine_sq_univ _ 0).add (convexOn_affine_sq_univ _ 0)).add
        ((-coordLinMap _).convexOn convex_univ)).add (convexOn_const (-1) convex_univ)
    · exact convexOn_coord_even_pow_sub (Sum.inr (Sum.inr (Sum.inl (chainIdx0 i))))
        (Sum.inr (Sum.inr (Sum.inr (chainIdx0 i)))) (by decide)
    · exact convexOn_coord_even_pow_sub (Sum.inr (Sum.inl (chainIdx0 i)))
        (Sum.inr (Sum.inr (Sum.inr (chainIdx0 i)))) (by decide)
  refine ⟨?_, hw_obj⟩; rw [isExactCNFormOn_def, isCNFormOn_def]
  refine ⟨⟨convex_univ, convex_ex4_5_S₂ n, inferInstance, hw_obj.convexOn, hcon_conv,
    fun x _ ↦ ?_⟩, fun z hz ↦ ?_⟩
  · let q : Fin n → ℝ := fun k ↦
      if hk : k.val < n - 1 then x k ^ 2 + x ⟨k.val + 1, by omega⟩ ^ 2 - 1 else 0
    let y : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) :=
      WithLp.toLp 2 (Sum.elim q (Sum.elim (fun k ↦ |q k|) (fun k ↦ q k ^ 2)))
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, fun k ↦ ?_, fun ic ↦ ?_⟩
      · simp only [y, sndProj_pairEmb]; refine ⟨?_, abs_nonneg _, sq_nonneg _⟩
        dsimp [q]; split_ifs
        · nlinarith [sq_nonneg (x k), sq_nonneg (x ⟨k.val + 1, by omega⟩)]
        · norm_num
      · rcases ic with ⟨i, c⟩
        have hq : q (chainIdx0 i) = x (chainIdx0 i) ^ 2 + x (chainIdx1 i) ^ 2 - 1 := by
          simp [q, chainIdx0, chainIdx1, i.isLt]
        fin_cases c <;> simp [ex4_5_P, y, hq, sq_abs]
    · simp only [ex4_5_f_def, ex4_5_P_obj_apply, pairEmb_apply_inl, pairEmb_apply_inr, y]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [q, chainIdx0, chainIdx1, i.isLt]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff, sndProj_pairEmb] at hy'
      simp only [ex4_5_f_def, ex4_5_P_obj_apply, pairEmb_apply_inl, pairEmb_apply_inr]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc0 := hy'.2.2 (i, 0); have hc1 := hy'.2.2 (i, 1); have hc2 := hy'.2.2 (i, 2)
      simp only [ex4_5_P, pairEmb_apply_inl, pairEmb_apply_inr] at hc0 hc1 hc2
      obtain ⟨h1, h2⟩ := chain_abs_eq hc0 hc1 hc2 (hy'.2.1 (chainIdx0 i)).2.1; rw [h1, h2]
  · rw [mem_cnFeasibleSet_iff] at hz
    simp only [ex4_5_f_def, ex4_5_P_obj_apply, fstProj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc0 := hz.2.2 (i, 0); have hc1 := hz.2.2 (i, 1); have hc2 := hz.2.2 (i, 2)
    have hnn := (hz.2.1 (chainIdx0 i)).2.1
    simp only [ex4_5_P, sndProj_apply] at hc0 hc1 hc2 hnn
    obtain ⟨h1, h2⟩ := chain_abs_eq hc0 hc1 hc2 hnn; rw [h1, h2]

/-- Nominal `4e`-variable block `w_j` for `j : Fin p` and `n = e * p` in Example 4.5. -/
def ex4_5_nominalBlockCoords (e p : ℕ) (j : Fin p) :
    Set (Fin (e * p) ⊕ (Fin (e * p) ⊕ (Fin (e * p) ⊕ Fin (e * p)))) :=
  ⋃ t : Fin e,
    {Sum.inl (blockIdx j t), Sum.inr (Sum.inl (blockIdx j t)),
      Sum.inr (Sum.inr (Sum.inl (blockIdx j t))), Sum.inr (Sum.inr (Sum.inr (blockIdx j t)))}

/-- Effective variable set of subproblem `(Ex4.5)_j` including the boundary coupling coordinate
`x_{e(j+1)+1}` from the `t = e` constraint when `j + 1 < p`. -/
def ex4_5_subproblemVars (e p : ℕ) (he : 0 < e) (j : Fin p) :
    Set (Fin (e * p) ⊕ (Fin (e * p) ⊕ (Fin (e * p) ⊕ Fin (e * p)))) :=
  ex4_5_nominalBlockCoords e p j ∪
    if hj : j.val + 1 < p then {Sum.inl (blockIdx ⟨j.val + 1, hj⟩ ⟨0, he⟩)} else ∅

/-- **Example 4.5(b)**: for `n = e * p` (`0 < e`), adjacent subproblems `(Ex4.5)_{j-1}` and
`(Ex4.5)_j` (`1 ≤ j < p`) share the single overlapping primal variable `{x_{ej+1}}`
(represented in 0-based indexing by `Sum.inl (blockIdx j ⟨0, he⟩)`). -/
theorem ex4_5_adjacent_block_overlap (e p : ℕ) (he : 0 < e) (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    ex4_5_subproblemVars e p he ⟨j - 1, by omega⟩ ∩ ex4_5_subproblemVars e p he ⟨j, hjp⟩ =
      {Sum.inl (blockIdx ⟨j, hjp⟩ ⟨0, he⟩)} := by
  have hprev : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
  have hprev_lt : (j - 1) + 1 < p := by omega
  have hidx_eq : (⟨(j - 1) + 1, hprev_lt⟩ : Fin p) = ⟨j, hjp⟩ := Fin.ext hprev
  ext k
  simp only [ex4_5_subproblemVars, ex4_5_nominalBlockCoords, mem_inter_iff, mem_union,
    mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hk1, hk2⟩
    rcases hk1 with ⟨t₁, ht1⟩ | hk1
    · exfalso; rcases hk2 with ⟨t₂, ht2⟩ | hk2
      · rcases ht1 with rfl | rfl | rfl | rfl <;> rcases ht2 with h | h | h | h <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
        all_goals
          have : j - 1 = j := congrArg Fin.val (blockIdx_inj h).1; omega
      · split_ifs at hk2 with hjp1
        · simp only [mem_singleton_iff] at hk2; subst hk2
          rcases ht1 with h | h | h | h <;> simp only [Sum.inl.injEq, reduceCtorEq] at h
          have : j + 1 = j - 1 := congrArg Fin.val (blockIdx_inj h).1; omega
        · simp at hk2
    · split_ifs at hk1; simp only [mem_singleton_iff, hidx_eq] at hk1; exact hk1
  · rintro rfl; exact ⟨Or.inr (by split_ifs; simp [hidx_eq]), Or.inl ⟨⟨0, he⟩, Or.inl rfl⟩⟩

end Example4_5

end Papers.arxiv_2202_07316
