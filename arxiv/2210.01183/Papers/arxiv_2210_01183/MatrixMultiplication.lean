module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Papers.arxiv_2210_01183.Defs
public import Papers.arxiv_2210_01183.MatrixMultiplicationCircuits

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Complexity and Traditional Tensor Rank

This module formalizes the main theorems of Section 3 of *Notions of Tensor Rank*
(`arXiv:2210.01183`, `main.tex`), bridging `matMulTensor` with
`Cslib.Tensor.mm` and establishing the characterizations of the matrix multiplication exponent
$\omega$ via traditional rank and multiplicative complexity over arbitrary fields.

## Main definitions

* `Papers.arxiv_2210_01183.matMulTensor`: the matrix multiplication $3$-tensor
  $\langle k, m, n \rangle$ (`main.tex:327-329`).

## Main results

* `Papers.arxiv_2210_01183.traditionalRank_matMulTensor_le_iff_cslibRank`: exact equivalence
  between `traditionalRank (matMulTensor F k m n) ≤ r` and
  `Cslib.Tensor.Rank r (Cslib.Tensor.mm k m n)`.
* `Papers.arxiv_2210_01183.two_le_matMulExponent`,
  `Papers.arxiv_2210_01183.matMulExponent_le_three`: $2 \le \omega \le 3$ (`main.tex:322`).
* `Papers.arxiv_2210_01183.traditionalRank_le_two_mul_multComplexity`,
  `Papers.arxiv_2210_01183.multComplexity_le_traditionalRank`:
  $\frac{1}{2}\mathrm{TR}(\langle n \rangle) \le \mathcal{M}(n) \le \mathrm{TR}(\langle n \rangle)$
  over any field (`main.tex:347`).
* `Papers.arxiv_2210_01183.matMulExponent_eq_inf_traditionalRank`: Theorem `t:mm-rank`
  (`main.tex:333-337`) over any field.
* `Papers.arxiv_2210_01183.matMulExponent_eq_inf_multComplexity`:
  $\omega = \inf\{\tau : \mathcal{M}(n) = O(n^\tau)\}$ (`main.tex:350`).
* `Papers.arxiv_2210_01183.matMulExponent_eq_cslib_omega`: agreement with
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega` over infinite fields.
* `Papers.arxiv_2210_01183.counterexample_mm_tr_ub_literal`: counterexample to the literal
  statement of Theorem `t:mm-tr-ub` (`main.tex:355-357`, missing the factor of $3$).
* `Papers.arxiv_2210_01183.matMulExponent_le_three_mul_logb`: repaired Theorem `t:mm-tr-ub`
  ($2 \le kmn \implies \mathrm{TR}(\langle k,m,n \rangle) \le r \implies
  \omega \le 3 \log_{kmn} r$, `main.tex:355-361`).
* `Papers.arxiv_2210_01183.traditionalRank_matMulTensor_two_le_seven`,
  `Papers.arxiv_2210_01183.matMulExponent_le_logb_two_seven`: Strassen's bound
  $\mathrm{TR}(\langle 2 \rangle) \le 7$ and $\omega \le \log_2 7$ (`main.tex:359-361`).
-/

public section

namespace Papers.arxiv_2210_01183

open Cslib.Circuits Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication

/-! ### The matrix multiplication tensor $\langle k, m, n \rangle$ and `Cslib.Tensor.mm` -/

section MatMulTensor

/-- The matrix multiplication $3$-tensor $\langle k, m, n \rangle$ as a `DTensor`,
whose structure constants are `Cslib.Tensor.mm k m n` (`main.tex:327-329`). -/
def matMulTensor (F : Type*) [CommSemiring F] (k m n : ℕ) :
    DTensor F ![k * m, m * n, k * n] :=
  tensorOfArray fun a ↦
    Cslib.Tensor.mm k m n
      (finProdFinEquiv.symm (a 0))
      (finProdFinEquiv.symm (a 1))
      (finProdFinEquiv.symm (a 2))

private lemma mm_entry_eq {F : Type*} [CommSemiring F] (k m n : ℕ)
    (a : Fin k × Fin m) (b : Fin m × Fin n) (c : Fin k × Fin n) :
    matMulTensor F k m n
      (fun idx : Fin 3 ↦ match idx with
        | 0 => Pi.single (finProdFinEquiv a) 1
        | 1 => Pi.single (finProdFinEquiv b) 1
        | 2 => Pi.single (finProdFinEquiv c) 1) =
    Cslib.Tensor.mm k m n a b c := by
  let idx0 : (i : Fin 3) → Fin (![k * m, m * n, k * n] i) :=
    fun i ↦ match i with
      | 0 => finProdFinEquiv a
      | 1 => finProdFinEquiv b
      | 2 => finProdFinEquiv c
  have h := arrayOfTensor_tensorOfArray
    (fun idx : (i : Fin 3) → Fin (![k * m, m * n, k * n] i) ↦
      (Cslib.Tensor.mm k m n (finProdFinEquiv.symm (idx 0))
        (finProdFinEquiv.symm (idx 1)) (finProdFinEquiv.symm (idx 2)) : F))
  have h0 := congrFun h idx0
  rw [arrayOfTensor_apply] at h0
  change matMulTensor F k m n (fun i ↦ Pi.single (idx0 i) 1) =
    Cslib.Tensor.mm k m n (finProdFinEquiv.symm (finProdFinEquiv a))
      (finProdFinEquiv.symm (finProdFinEquiv b)) (finProdFinEquiv.symm (finProdFinEquiv c)) at h0
  simp only [Equiv.symm_apply_apply] at h0
  have harg : (fun idx : Fin 3 ↦ (match idx with
      | 0 => Pi.single (finProdFinEquiv a) (1 : F)
      | 1 => Pi.single (finProdFinEquiv b) (1 : F)
      | 2 => Pi.single (finProdFinEquiv c) (1 : F) :
        Fin (![k * m, m * n, k * n] idx) → F)) =
      (fun i : Fin 3 ↦ Pi.single (idx0 i) (1 : F)) := by
    funext i; fin_cases i <;> rfl
  rw [harg]
  exact h0

/-- Over any field, `traditionalRank (matMulTensor F k m n) ≤ r` is equivalent to
`Cslib.Tensor.Rank r (Cslib.Tensor.mm k m n)`. -/
theorem traditionalRank_matMulTensor_le_iff_cslibRank {F : Type*} [Field F] {k m n r : ℕ} :
    traditionalRank (matMulTensor F k m n) ≤ r ↔
      Cslib.Tensor.Rank r (Cslib.Tensor.mm k m n : Cslib.Tensor F _ _ _) := by
  classical
  constructor
  · intro hr
    obtain ⟨Ts, h1, hsum⟩ := exists_traditionalRank_decomp (by decide) (matMulTensor F k m n)
    choose f hf using h1
    let r₀ := traditionalRank (matMulTensor F k m n)
    let α : Matrix (Fin r₀) (Fin k × Fin m) F :=
      Matrix.of fun t a ↦ f t 0 (Pi.single (finProdFinEquiv a) 1)
    let β : Matrix (Fin r₀) (Fin m × Fin n) F :=
      Matrix.of fun t b ↦ f t 1 (Pi.single (finProdFinEquiv b) 1)
    let γ : Matrix (Fin k × Fin n) (Fin r₀) F :=
      Matrix.of fun c t ↦ f t 2 (Pi.single (finProdFinEquiv c) 1)
    have hrank0 : Cslib.Tensor.Rank r₀ (Cslib.Tensor.mm k m n : Cslib.Tensor F _ _ _) := by
      refine ⟨α, β, γ, ?_⟩
      ext a b c
      rw [Cslib.Tensor.restrict_unit, ← mm_entry_eq (F := F) k m n a b c]
      have hev := congrFun (congrArg DFunLike.coe hsum)
        (fun idx : Fin 3 ↦ match idx with
          | 0 => Pi.single (finProdFinEquiv a) 1
          | 1 => Pi.single (finProdFinEquiv b) 1
          | 2 => Pi.single (finProdFinEquiv c) 1)
      rw [hev]
      have hsum_apply : ∀ (s : Finset (Fin r₀)),
          (∑ t ∈ s, Ts t) (fun idx : Fin 3 ↦ match idx with
            | 0 => Pi.single (finProdFinEquiv a) 1
            | 1 => Pi.single (finProdFinEquiv b) 1
            | 2 => Pi.single (finProdFinEquiv c) 1) =
          ∑ t ∈ s, Ts t (fun idx : Fin 3 ↦ match idx with
            | 0 => Pi.single (finProdFinEquiv a) 1
            | 1 => Pi.single (finProdFinEquiv b) 1
            | 2 => Pi.single (finProdFinEquiv c) 1) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, add_apply, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hf t, Fin.prod_univ_three]
      rfl
    exact hrank0.mono hr
  · rintro ⟨α, β, γ, h⟩
    let α' (t : Fin r) (a : Fin k × Fin m) : F := α t a
    let β' (t : Fin r) (b : Fin m × Fin n) : F := β t b
    let γ' (c : Fin k × Fin n) (t : Fin r) : F := γ c t
    let f : Fin r → (idx : Fin 3) → (Fin (![k * m, m * n, k * n] idx) → F) →ₗ[F] F :=
      fun t idx ↦ match idx with
        | 0 =>
          { toFun := fun u ↦ ∑ a : Fin k × Fin m, α' t a * u (finProdFinEquiv a)
            map_add' := fun u v ↦ by
              change ∑ a, α' t a * (u (finProdFinEquiv a) + v (finProdFinEquiv a)) = _
              simp only [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c u ↦ by
              change ∑ a, α' t a * (c * u (finProdFinEquiv a)) = c * _
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring }
        | 1 =>
          { toFun := fun v ↦ ∑ b : Fin m × Fin n, β' t b * v (finProdFinEquiv b)
            map_add' := fun u v ↦ by
              change ∑ b, β' t b * (u (finProdFinEquiv b) + v (finProdFinEquiv b)) = _
              simp only [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c u ↦ by
              change ∑ b, β' t b * (c * u (finProdFinEquiv b)) = c * _
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring }
        | 2 =>
          { toFun := fun w ↦ ∑ c : Fin k × Fin n, γ' c t * w (finProdFinEquiv c)
            map_add' := fun u v ↦ by
              change ∑ c, γ' c t * (u (finProdFinEquiv c) + v (finProdFinEquiv c)) = _
              simp only [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c u ↦ by
              change ∑ d, γ' d t * (c * u (finProdFinEquiv d)) = c * _
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    refine traditionalRank_le_of_sum (fun t ↦ prodLinearForms (f t))
      (fun t ↦ isTraditionalRankOne_prodLinearForms (f t)) ?_
    have hsum_apply : ∀ (x : (idx : Fin 3) → Fin (![k * m, m * n, k * n] idx) → F)
        (s : Finset (Fin r)),
        (∑ t ∈ s, prodLinearForms (f t)) x = ∑ t ∈ s, prodLinearForms (f t) x := by
      intro x s
      induction s using Finset.induction with
      | empty => simp
      | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, add_apply, ih]
    ext x
    rw [hsum_apply]
    simp only [matMulTensor, tensorOfArray_apply, prodLinearForms_apply, Fin.prod_univ_three]
    let Q := ((Fin k × Fin m) × (Fin m × Fin n)) × (Fin k × Fin n)
    let e : ((idx : Fin 3) → Fin (![k * m, m * n, k * n] idx)) ≃ Q :=
      { toFun := fun p ↦ ((finProdFinEquiv.symm (p 0), finProdFinEquiv.symm (p 1)),
          finProdFinEquiv.symm (p 2))
        invFun := fun q idx ↦ match idx with
          | 0 => finProdFinEquiv q.1.1
          | 1 => finProdFinEquiv q.1.2
          | 2 => finProdFinEquiv q.2
        left_inv := fun p ↦ by
          funext idx
          fin_cases idx
          · change finProdFinEquiv (finProdFinEquiv.symm (p 0 : Fin (k * m))) = p 0
            exact Equiv.apply_symm_apply _ _
          · change finProdFinEquiv (finProdFinEquiv.symm (p 1 : Fin (m * n))) = p 1
            exact Equiv.apply_symm_apply _ _
          · change finProdFinEquiv (finProdFinEquiv.symm (p 2 : Fin (k * n))) = p 2
            exact Equiv.apply_symm_apply _ _
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
    have hlhs : ∑ p : (idx : Fin 3) → Fin (![k * m, m * n, k * n] idx),
        Cslib.Tensor.mm k m n (finProdFinEquiv.symm (p 0)) (finProdFinEquiv.symm (p 1))
          (finProdFinEquiv.symm (p 2)) * (x 0 (p 0) * x 1 (p 1) * x 2 (p 2)) =
        ∑ q : Q, Cslib.Tensor.mm k m n q.1.1 q.1.2 q.2 *
          (x 0 (finProdFinEquiv q.1.1) * x 1 (finProdFinEquiv q.1.2) *
            x 2 (finProdFinEquiv q.2)) := by
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, c⟩ _ ↦ by
        simp only [e, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
    rw [hlhs]
    have hcoeff (q : Q) :
        (Cslib.Tensor.mm k m n q.1.1 q.1.2 q.2 : F) =
          ∑ t : Fin r, α' t q.1.1 * β' t q.1.2 * γ' q.2 t := by
      have heq := congrFun (congrFun (congrFun h q.1.1) q.1.2) q.2
      rw [Cslib.Tensor.restrict_unit] at heq
      exact heq.symm
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ∑ q : Q, α' t q.1.1 * β' t q.1.2 * γ' q.2 t *
        (x 0 (finProdFinEquiv q.1.1) * x 1 (finProdFinEquiv q.1.2) * x 2 (finProdFinEquiv q.2)) =
      (∑ a, α' t a * x 0 (finProdFinEquiv a)) *
        (∑ b, β' t b * x 1 (finProdFinEquiv b)) *
        (∑ c, γ' c t * x 2 (finProdFinEquiv c))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- The trivial upper bound $\mathrm{TR}(\langle k, m, n \rangle) \le kmn$. -/
theorem traditionalRank_matMulTensor_le_mul {F : Type*} [Field F] (k m n : ℕ) :
    traditionalRank (matMulTensor F k m n) ≤ k * m * n :=
  traditionalRank_matMulTensor_le_iff_cslibRank.mpr (Cslib.Tensor.rank_mm k m n)

/-- Lower bound $km \le \mathrm{TR}(\langle k, m, n \rangle)$ whenever $n \ge 1$. -/
theorem mul_le_traditionalRank_matMulTensor {F : Type*} [Field F] {k m n : ℕ} (hn : 1 ≤ n) :
    k * m ≤ traditionalRank (matMulTensor F k m n) := by
  classical
  set r := traditionalRank (matMulTensor F k m n)
  obtain ⟨α, β, γ, h⟩ := traditionalRank_matMulTensor_le_iff_cslibRank.mp (le_refl r)
  let c0 : Fin n := ⟨0, hn⟩
  let φ : (Fin r → F) →ₗ[F] (Fin k × Fin m → F) :=
    { toFun := fun w a ↦ ∑ t : Fin r, w t * α t a
      map_add' := fun u v ↦ by funext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        funext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨fun t ↦ ∑ a₀ : Fin k × Fin m, v a₀ * (β t (a₀.2, c0) * γ (a₀.1, c0) t), ?_⟩
    funext a
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (a₀ : Fin k × Fin m) :
        ∑ t : Fin r, v a₀ * (β t (a₀.2, c0) * γ (a₀.1, c0) t) * α t a =
          if a = a₀ then v a₀ else 0 := by
      have heq := congrFun (congrFun (congrFun h a) (a₀.2, c0)) (a₀.1, c0)
      rw [Cslib.Tensor.restrict_unit, Cslib.Tensor.mm_apply] at heq
      have hcond : (a.1 = a₀.1 ∧ a.2 = a₀.2 ∧ c0 = c0) ↔ a = a₀ := by
        cases a; cases a₀; simp [Prod.ext_iff]
      rw [if_congr hcond rfl rfl] at heq
      calc ∑ t : Fin r, v a₀ * (β t (a₀.2, c0) * γ (a₀.1, c0) t) * α t a
          = v a₀ * ∑ t : Fin r, α t a * β t (a₀.2, c0) * γ (a₀.1, c0) t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = v a₀ * (if a = a₀ then 1 else 0) := by rw [heq]
        _ = if a = a₀ then v a₀ else 0 := by split_ifs <;> ring
    simp_rw [hinner]
    simp
  have hle : Module.finrank F (Fin k × Fin m → F) ≤ Module.finrank F (Fin r → F) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hL : Module.finrank F (Fin k × Fin m → F) = k * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  have hR : Module.finrank F (Fin r → F) = r := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one]
  omega

private lemma rank_of_reindex {F X Y Z X' Y' Z' : Type*} [CommSemiring F] {r : ℕ}
    {e₁ : X ≃ X'} {e₂ : Y ≃ Y'} {e₃ : Z ≃ Z'} {T : Cslib.Tensor F X Y Z}
    (h : Cslib.Tensor.Rank r (Cslib.Tensor.reindex e₁ e₂ e₃ T)) :
    Cslib.Tensor.Rank r T := by
  have h' := h.reindex e₁.symm e₂.symm e₃.symm
  rwa [Cslib.Tensor.reindex_symm_reindex] at h'

/-- Cyclic symmetrization of rectangular matrix multiplication: if
$\mathrm{TR}(\langle k, m, n \rangle) \le r$, then
$\mathrm{TR}(\langle kmn, kmn, kmn \rangle) \le r^3$. -/
theorem cslibRank_mm_symm_cube {F : Type*} [CommSemiring F] {k m n r : ℕ}
    (h : Cslib.Tensor.Rank r (Cslib.Tensor.mm k m n : Cslib.Tensor F _ _ _)) :
    Cslib.Tensor.Rank (r ^ 3)
      (Cslib.Tensor.mm (k * m * n) (k * m * n) (k * m * n) : Cslib.Tensor F _ _ _) := by
  have h_nmk : Cslib.Tensor.Rank r (Cslib.Tensor.mm n m k : Cslib.Tensor F _ _ _) := by
    have h1 := h.swap12
    rw [Cslib.Tensor.swap12_mm] at h1
    exact rank_of_reindex h1
  have h_nkm : Cslib.Tensor.Rank r (Cslib.Tensor.mm n k m : Cslib.Tensor F _ _ _) := by
    have h1 := h_nmk.swap13
    rw [Cslib.Tensor.swap13_mm] at h1
    exact rank_of_reindex h1
  have h_knm : Cslib.Tensor.Rank r (Cslib.Tensor.mm k n m : Cslib.Tensor F _ _ _) := by
    have h1 := h.swap13
    rw [Cslib.Tensor.swap13_mm] at h1
    exact rank_of_reindex h1
  have h_mnk : Cslib.Tensor.Rank r (Cslib.Tensor.mm m n k : Cslib.Tensor F _ _ _) := by
    have h1 := h_knm.swap12
    rw [Cslib.Tensor.swap12_mm] at h1
    exact rank_of_reindex h1
  have h12 : Cslib.Tensor.Rank (r * r)
      (Cslib.Tensor.mm (k * m) (m * n) (n * k) : Cslib.Tensor F _ _ _) := by
    have ht := h.tprod h_mnk
    rw [Cslib.Tensor.tprod_mm_mm] at ht
    exact rank_of_reindex ht
  have h123 : Cslib.Tensor.Rank (r * r * r)
      (Cslib.Tensor.mm (k * m * n) (m * n * k) (n * k * m) : Cslib.Tensor F _ _ _) := by
    have ht := h12.tprod h_nkm
    rw [Cslib.Tensor.tprod_mm_mm] at ht
    exact rank_of_reindex ht
  have hcube : r * r * r = r ^ 3 := by ring
  rw [hcube] at h123
  exact h123.of_isRestriction (Cslib.Tensor.isRestriction_mm_of_eq rfl (by ring) (by ring))

private def strassenAlpha : Matrix (Fin 7) (Fin 2 × Fin 2) ℤ := Matrix.of fun t a ↦
  match t.val, a.1.val, a.2.val with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => 1
  | 2, 0, 0 => 1
  | 3, 1, 1 => 1
  | 4, 0, 0 => 1 | 4, 0, 1 => 1
  | 5, 1, 0 => 1 | 5, 0, 0 => -1
  | 6, 0, 1 => 1 | 6, 1, 1 => -1
  | _, _, _ => 0

private def strassenBeta : Matrix (Fin 7) (Fin 2 × Fin 2) ℤ := Matrix.of fun t b ↦
  match t.val, b.1.val, b.2.val with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1
  | 1, 0, 0 => 1
  | 2, 0, 1 => 1 | 2, 1, 1 => -1
  | 3, 1, 0 => 1 | 3, 0, 0 => -1
  | 4, 1, 1 => 1
  | 5, 0, 0 => 1 | 5, 0, 1 => 1
  | 6, 1, 0 => 1 | 6, 1, 1 => 1
  | _, _, _ => 0

private def strassenGamma : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ := Matrix.of fun c t ↦
  match c.1.val, c.2.val, t.val with
  | 0, 0, 0 => 1 | 0, 0, 3 => 1 | 0, 0, 4 => -1 | 0, 0, 6 => 1
  | 0, 1, 2 => 1 | 0, 1, 4 => 1
  | 1, 0, 1 => 1 | 1, 0, 3 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => -1 | 1, 1, 2 => 1 | 1, 1, 5 => 1
  | _, _, _ => 0

private lemma strassen_int_eq (a b c : Fin 2 × Fin 2) :
    ∑ t : Fin 7, strassenAlpha t a * strassenBeta t b * strassenGamma c t =
      (Cslib.Tensor.mm 2 2 2 a b c : ℤ) := by
  decide +revert

/-- **Strassen's $2 \times 2$ algorithm (`main.tex:359-360`)**:
$\mathrm{TR}(\langle 2, 2, 2 \rangle) \le 7$ over every field. -/
theorem traditionalRank_matMulTensor_two_le_seven (F : Type*) [Field F] :
    traditionalRank (matMulTensor F 2 2 2) ≤ 7 := by
  rw [traditionalRank_matMulTensor_le_iff_cslibRank]
  refine ⟨strassenAlpha.map (Int.castRingHom F), strassenBeta.map (Int.castRingHom F),
    strassenGamma.map (Int.castRingHom F), ?_⟩
  ext a b c
  rw [Cslib.Tensor.restrict_unit]
  have hZ := congrArg (Int.castRingHom F) (strassen_int_eq a b c)
  simpa only [map_sum, map_mul, Matrix.map_apply, Cslib.Tensor.mm_apply,
    apply_ite (Int.castRingHom F), map_one, map_zero] using hZ

end MatMulTensor

/-! ### Main theorems of Section 3 (`def:exponent`, `t:mm-rank`, `t:mm-tr-ub`, Strassen) -/

section MainTheorems

/-- **Multiplicative complexity upper bound (`main.tex:347`)**:
$\mathcal{M}(n) \le \mathrm{TR}(\langle n \rangle)$ over every field. -/
theorem multComplexity_le_traditionalRank (F : Type*) [Field F] (n : ℕ) :
    multComplexity F n ≤ traditionalRank (matMulTensor F n n n) := by
  have hr : Cslib.Tensor.Rank (traditionalRank (matMulTensor F n n n))
      (Cslib.Tensor.mm n n n : Cslib.Tensor F _ _ _) :=
    traditionalRank_matMulTensor_le_iff_cslibRank.mp le_rfl
  obtain ⟨C, hC, hcost⟩ := exists_poly_circuit_nonscalar_of_rank hr
  exact (multComplexity_le_of_circuit hC).trans hcost

/-- **Multiplicative complexity lower bound (`main.tex:347`)**:
$\mathrm{TR}(\langle n \rangle) \le 2 \mathcal{M}(n)$ over every field (equivalently
$\frac{1}{2}\mathrm{TR}(\langle n \rangle) \le \mathcal{M}(n)$). -/
theorem traditionalRank_le_two_mul_multComplexity (F : Type*) [Field F] (n : ℕ) :
    traditionalRank (matMulTensor F n n n) ≤ 2 * multComplexity F n := by
  obtain ⟨C, hC, hcost⟩ := exists_multComplexity_circuit F n
  have hr : Cslib.Tensor.Rank (2 * nonscalarMulCount C)
      (Cslib.Tensor.mm n n n : Cslib.Tensor F _ _ _) :=
    rank_mm_le_two_mul_nonscalarMulCount hC
  exact (traditionalRank_matMulTensor_le_iff_cslibRank.mpr hr).trans (Nat.mul_le_mul_left 2 hcost)

/-- $\mathcal{M}(n) \le \mathcal{A}(n)$ over every field. -/
theorem multComplexity_le_arithComplexity (F : Type*) [Field F] (n : ℕ) :
    multComplexity F n ≤ arithComplexity F n := by
  obtain ⟨C, hC, hsize⟩ := exists_arithComplexity_circuit F n
  exact (multComplexity_le_of_circuit hC).trans ((nonscalarMulCount_le_size C).trans hsize)

/-- $\mathrm{TR}(\langle n \rangle) \le 2 \mathcal{A}(n)$ over every field. -/
theorem traditionalRank_le_two_mul_arithComplexity (F : Type*) [Field F] (n : ℕ) :
    traditionalRank (matMulTensor F n n n) ≤ 2 * arithComplexity F n :=
  (traditionalRank_le_two_mul_multComplexity F n).trans
    (Nat.mul_le_mul_left 2 (multComplexity_le_arithComplexity F n))

private lemma admissibleExponent_of_isBigOPow_arith {F : Type*} [CommSemiring F] {τ : ℝ}
    (h : IsBigOPow (arithComplexity F) τ) : AdmissibleExponent F τ := by
  obtain ⟨c, hc, hf⟩ := h
  intro ε hε
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, hsize⟩ := exists_arithComplexity_circuit F n
  refine ⟨C, hC.computesMatMul, ?_⟩
  calc (C.size : ℝ) ≤ (arithComplexity F n : ℝ) := by exact_mod_cast hsize
    _ ≤ c * (n : ℝ) ^ τ := hf n hn
    _ ≤ c * (n : ℝ) ^ (τ + ε) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) hc.le

/-- The trivial bound $\mathcal{A}(n) = O(n^3)$ (`main.tex:322-323`). -/
theorem isBigOPow_arithComplexity_three (F : Type*) [CommSemiring F] :
    IsBigOPow (arithComplexity F) 3 := by
  refine ⟨3, by norm_num, fun n hn ↦ ?_⟩
  have hle : arithComplexity F n ≤ 2 * n ^ 3 + 1 := arithComplexity_le_trivial F n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := one_le_pow₀ (by exact_mod_cast hn)
  calc (arithComplexity F n : ℝ) ≤ ((2 * n ^ 3 + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (n : ℝ) ^ (3 : ℕ) + 1 := by push_cast; ring
    _ ≤ 3 * (n : ℝ) ^ (3 : ℕ) := by linarith
    _ = 3 * (n : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Every exponent $\tau$ with $\mathcal{A}(n) = O(n^\tau)$ satisfies $2 \le \tau$. -/
theorem two_le_of_isBigOPow_arith {F : Type*} [CommSemiring F] [Nontrivial F] {τ : ℝ}
    (h : IsBigOPow (arithComplexity F) τ) : 2 ≤ τ :=
  two_le_of_admissibleExponent (admissibleExponent_of_isBigOPow_arith h)

/-- **Lower bound (`main.tex:322`)**: $2 \le \omega$ over every field. -/
theorem two_le_matMulExponent (F : Type*) [Field F] : 2 ≤ matMulExponent F :=
  le_matMulExponent ⟨3, isBigOPow_arithComplexity_three F⟩ fun _ h ↦ two_le_of_isBigOPow_arith h

/-- **Upper bound (`main.tex:322`)**: $\omega \le 3$ over every field. -/
theorem matMulExponent_le_three (F : Type*) [Field F] : matMulExponent F ≤ 3 :=
  matMulExponent_le ⟨2, fun _ h ↦ two_le_of_isBigOPow_arith h⟩ (isBigOPow_arithComplexity_three F)

/-- **Agreement with `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`**: over any infinite
field, `matMulExponent F = Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F`. -/
theorem matMulExponent_eq_cslib_omega (F : Type*) [Field F] [Infinite F] :
    matMulExponent F = Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F := by
  apply le_antisymm
  · refine le_csInf ⟨3, admissibleExponent_three (K := F)⟩ fun τ hτ ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc, hC⟩ := hτ ε hε
    have hbig : IsBigOPow (arithComplexity F) (τ + ε) := by
      refine ⟨c, hc, fun n hn ↦ ?_⟩
      obtain ⟨C, hcomp, hsize⟩ := hC n hn
      have hpoly : ComputesMatMulPoly F C :=
        (computesMatMulPoly_iff_computesMatMul C).mpr hcomp
      have hle : arithComplexity F n ≤ C.size := arithComplexity_le_of_circuit hpoly
      exact (Nat.cast_le.mpr hle).trans hsize
    exact matMulExponent_le ⟨2, fun _ h ↦ two_le_of_isBigOPow_arith h⟩ hbig
  · refine le_matMulExponent ⟨3, isBigOPow_arithComplexity_three F⟩ fun τ hτ ↦ ?_
    exact omega_le_of_admissibleExponent (admissibleExponent_of_isBigOPow_arith hτ)

/-- **Theorem `t:mm-rank` (`main.tex:333-337`)**: over ANY field $\mathbb{F}$,
$\omega = \inf\{\tau \in \mathbb{R} : \mathrm{TR}(\langle n \rangle) = O(n^\tau)\}$. -/
theorem matMulExponent_eq_inf_traditionalRank (F : Type*) [Field F] :
    matMulExponent F =
      sInf {τ : ℝ | IsBigOPow (fun n ↦ traditionalRank (matMulTensor F n n n)) τ} := by
  have htr_lb : ∀ τ, IsBigOPow (fun n ↦ traditionalRank (matMulTensor F n n n)) τ → 2 ≤ τ := by
    intro τ hτ
    obtain ⟨c, hc, hle⟩ := hτ
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 2 - τ with hδ_def
    have hδ : 0 < δ := by linarith
    have hbound (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ δ ≤ c := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hlb : (n * n : ℕ) ≤ traditionalRank (matMulTensor F n n n) :=
        mul_le_traditionalRank_matMulTensor hn
      have hmul : (n : ℝ) ^ δ * (n : ℝ) ^ τ ≤ c * (n : ℝ) ^ τ := by
        rw [← Real.rpow_add hn0, show δ + τ = 2 by linarith, Real.rpow_two]
        calc (n : ℝ) ^ 2 = ((n * n : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (traditionalRank (matMulTensor F n n n) : ℝ) := by exact_mod_cast hlb
          _ ≤ c * (n : ℝ) ^ τ := hle n hn
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn0 _)
    set n : ℕ := ⌈c ^ (1 / δ)⌉₊ + 1
    have hcn : c ^ (1 / δ) < n := by
      rw [Nat.cast_add, Nat.cast_one]; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hgt : c < (n : ℝ) ^ δ := by
      calc c = (c ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hc.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ < (n : ℝ) ^ δ := Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hcn hδ
    exact absurd (hbound n (by omega)) (not_le.mpr hgt)
  have htr_bdd : BddBelow
      {τ : ℝ | IsBigOPow (fun n ↦ traditionalRank (matMulTensor F n n n)) τ} :=
    ⟨2, htr_lb⟩
  have htr_ne :
      {τ : ℝ | IsBigOPow (fun n ↦ traditionalRank (matMulTensor F n n n)) τ}.Nonempty := by
    refine ⟨3, 1, by norm_num, fun n _ ↦ ?_⟩
    have h := traditionalRank_matMulTensor_le_mul (F := F) n n n
    have h3 : (n * n * n : ℕ) = n ^ 3 := by ring
    rw [h3] at h
    calc (traditionalRank (matMulTensor F n n n) : ℝ)
        ≤ ((n ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
      _ = 1 * (n : ℝ) ^ (3 : ℝ) := by
          rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  apply le_antisymm
  · refine le_csInf htr_ne fun τ hτ ↦ ?_
    obtain ⟨c, hc, hle⟩ := hτ
    have h2le : 2 ≤ τ := htr_lb τ ⟨c, hc, hle⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / 2 with hδ_def
    have hδ : 0 < δ := half_pos hε
    set v : ℕ := max 2 (⌈c ^ (1 / δ)⌉₊ + 1)
    have hv2 : 2 ≤ v := le_max_left _ _
    have hcv : c ≤ (v : ℝ) ^ δ := by
      have h1 : c ^ (1 / δ) ≤ (v : ℝ) := by
        have hlt : c ^ (1 / δ) < ((⌈c ^ (1 / δ)⌉₊ + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
        exact hlt.le.trans (by exact_mod_cast le_max_right 2 _)
      calc c = (c ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hc.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (v : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) h1 hδ.le
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have hr_bound : (traditionalRank (matMulTensor F v v v) : ℝ) ≤ (v : ℝ) ^ (τ + δ) := by
      calc (traditionalRank (matMulTensor F v v v) : ℝ)
          ≤ c * (v : ℝ) ^ τ := hle v (by omega)
        _ ≤ (v : ℝ) ^ δ * (v : ℝ) ^ τ := mul_le_mul_of_nonneg_right hcv (by positivity)
        _ = (v : ℝ) ^ (τ + δ) := by rw [← Real.rpow_add hv0, add_comm]
    have hrank : Cslib.Tensor.Rank (traditionalRank (matMulTensor F v v v))
        (Cslib.Tensor.mm v v v : Cslib.Tensor F _ _ _) :=
      traditionalRank_matMulTensor_le_iff_cslibRank.mp le_rfl
    have hbig : IsBigOPow (arithComplexity F) (τ + ε) := by
      have h := isBigOPow_arithComplexity_of_rank (F := F) hv2 hrank hr_bound (by linarith) hδ
      rwa [show τ + δ + δ = τ + ε by linarith] at h
    exact matMulExponent_le ⟨2, fun _ h ↦ two_le_of_isBigOPow_arith h⟩ hbig
  · refine le_matMulExponent ⟨3, isBigOPow_arithComplexity_three F⟩ fun τ hτ ↦ ?_
    obtain ⟨c, hc, hf⟩ := hτ
    have htr : IsBigOPow (fun n ↦ traditionalRank (matMulTensor F n n n)) τ := by
      refine ⟨2 * c, by positivity, fun n hn ↦ ?_⟩
      calc (traditionalRank (matMulTensor F n n n) : ℝ)
          ≤ ((2 * arithComplexity F n : ℕ) : ℝ) :=
            by exact_mod_cast traditionalRank_le_two_mul_arithComplexity F n
        _ = 2 * (arithComplexity F n : ℝ) := by push_cast; rfl
        _ ≤ 2 * (c * (n : ℝ) ^ τ) := mul_le_mul_of_nonneg_left (hf n hn) (by norm_num)
        _ = (2 * c) * (n : ℝ) ^ τ := by ring
    exact csInf_le htr_bdd htr

/-- **Multiplicative complexity characterization (`main.tex:350`)**: over any field $\mathbb{F}$,
$\omega = \inf\{\tau \in \mathbb{R} : \mathcal{M}(n) = O(n^\tau)\}$. -/
theorem matMulExponent_eq_inf_multComplexity (F : Type*) [Field F] :
    matMulExponent F = sInf {τ : ℝ | IsBigOPow (multComplexity F) τ} := by
  rw [matMulExponent_eq_inf_traditionalRank F]
  congr 1
  ext τ
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    exact (Nat.cast_le.mpr (multComplexity_le_traditionalRank F n)).trans (h n hn)
  · rintro ⟨c, hc, h⟩
    refine ⟨2 * c, by positivity, fun n hn ↦ ?_⟩
    calc (traditionalRank (matMulTensor F n n n) : ℝ)
        ≤ ((2 * multComplexity F n : ℕ) : ℝ) :=
          by exact_mod_cast traditionalRank_le_two_mul_multComplexity F n
      _ = 2 * (multComplexity F n : ℝ) := by push_cast; rfl
      _ ≤ 2 * (c * (n : ℝ) ^ τ) := mul_le_mul_of_nonneg_left (h n hn) (by norm_num)
      _ = (2 * c) * (n : ℝ) ^ τ := by ring

/-- **Counterexample to the literal statement of Theorem `t:mm-tr-ub` (`main.tex:355-357`)**:
the literal statement "$\mathrm{TR}(\langle k, m, n \rangle) \le r \implies \omega \le
\log_{kmn} r$" omits the factor of $3$ (which the paper itself restores on `main.tex:361` when
writing $\omega \le 3\log_8 7 = \log_2 7$). For $k = m = n = 2$ and $r = 8$, we have
$\mathrm{TR}(\langle 2, 2, 2 \rangle) \le 8$ yet $\log_8 8 = 1 < 2 \le \omega$. -/
theorem counterexample_mm_tr_ub_literal (F : Type*) [Field F] :
    ∃ k m n r : ℕ, 2 ≤ k * m * n ∧ traditionalRank (matMulTensor F k m n) ≤ r ∧
      ¬ (matMulExponent F ≤ Real.logb ((k * m * n : ℕ) : ℝ) (r : ℝ)) := by
  refine ⟨2, 2, 2, 8, by norm_num, traditionalRank_matMulTensor_le_mul 2 2 2, ?_⟩
  have hlog : Real.logb ((2 * 2 * 2 : ℕ) : ℝ) ((8 : ℕ) : ℝ) = 1 := by
    norm_num [Real.logb_self_eq_one]
  have h2 := two_le_matMulExponent F
  linarith

/-- **Repaired Theorem `t:mm-tr-ub` (`main.tex:355-361`)**: over any field $\mathbb{F}$, if
$k m n \ge 2$ and $\mathrm{TR}(\langle k, m, n \rangle) \le r$, then
$\omega \le 3 \log_{kmn} r$. -/
theorem matMulExponent_le_three_mul_logb (F : Type*) [Field F] {k m n r : ℕ}
    (hkmn : 2 ≤ k * m * n) (hr : traditionalRank (matMulTensor F k m n) ≤ r) :
    matMulExponent F ≤ 3 * Real.logb ((k * m * n : ℕ) : ℝ) (r : ℝ) := by
  set v := k * m * n
  have hv2 : 2 ≤ v := hkmn
  have hv1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast hv2
  have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
  have hrank : Cslib.Tensor.Rank (r ^ 3) (Cslib.Tensor.mm v v v : Cslib.Tensor F _ _ _) :=
    cslibRank_mm_symm_cube (traditionalRank_matMulTensor_le_iff_cslibRank.mp hr)
  have hv2_le_r3 : v * v ≤ r ^ 3 :=
    (mul_le_traditionalRank_matMulTensor (F := F) (by omega : 1 ≤ v)).trans
      (traditionalRank_matMulTensor_le_iff_cslibRank.mpr hrank)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp at hv2_le_r3; nlinarith
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  set τ₀ : ℝ := 3 * Real.logb (v : ℝ) (r : ℝ)
  have hpow : (v : ℝ) ^ τ₀ = ((r ^ 3 : ℕ) : ℝ) := by
    dsimp only [τ₀]
    rw [mul_comm, Real.rpow_mul hv0.le, Real.rpow_logb hv0 hv1.ne' hr_pos]
    norm_cast
  have h2le : 2 ≤ τ₀ := by
    by_contra hlt
    push Not at hlt
    have hstrict : (v : ℝ) ^ τ₀ < (v : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hv1 hlt
    rw [hpow, Real.rpow_two, Nat.cast_pow] at hstrict
    have hge : (v : ℝ) * (v : ℝ) ≤ (r : ℝ) ^ 3 := by
      have : ((v * v : ℕ) : ℝ) ≤ ((r ^ 3 : ℕ) : ℝ) := by exact_mod_cast hv2_le_r3
      push_cast at this
      exact this
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / 2 with hδ_def
  have hδ : 0 < δ := half_pos hε
  have hbound : ((r ^ 3 : ℕ) : ℝ) ≤ (v : ℝ) ^ (τ₀ + δ) := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
  have hbig : IsBigOPow (arithComplexity F) (τ₀ + ε) := by
    have h := isBigOPow_arithComplexity_of_rank (F := F) hv2 hrank hbound (by linarith) hδ
    rwa [show τ₀ + δ + δ = τ₀ + ε by linarith] at h
  exact matMulExponent_le ⟨2, fun _ h ↦ two_le_of_isBigOPow_arith h⟩ hbig

/-- **Strassen's exponent bound (`main.tex:361`)**: $\omega \le \log_2 7$ over every field. -/
theorem matMulExponent_le_logb_two_seven (F : Type*) [Field F] :
    matMulExponent F ≤ Real.logb 2 7 := by
  have h := matMulExponent_le_three_mul_logb F (k := 2) (m := 2) (n := 2) (r := 7) (by norm_num)
    (traditionalRank_matMulTensor_two_le_seven F)
  have hlog : 3 * Real.logb ((2 * 2 * 2 : ℕ) : ℝ) ((7 : ℕ) : ℝ) = Real.logb 2 7 := by
    rw [show ((2 * 2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num,
      Real.logb, Real.logb, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    field_simp [hlog2]
  rwa [hlog] at h

end MainTheorems

end Papers.arxiv_2210_01183
