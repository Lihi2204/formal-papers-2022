module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Coefficient Size Bounds in Algebraic Proofs (Appendix A)

Formalizes Appendix A (`main.tex:1844-1897`):
- `exists_int_mulVec_eq_small`: small integer solution bound for linear systems `A *ᵥ x = b` over
  `ℤ` via Cramer-kernel reduction modulo `|det(A_{I, J})|`.
- `theorem_sa_coeff_ub` (Theorem A.1, `main.tex:1850-1862`): every degree-`d` real Sherali–Adams
  refutation of a CNF `φ` on `n` variables converts to a degree-`d` integral Sherali–Adams
  refutation (`UnarySARefutation φ`) with every coefficient bounded by `exp(n^{O(d)})`.
- `theorem_ns_coeff_ub` (Theorem A.2, `main.tex:1868-1886`): every degree-`d` `ℤ`-Nullstellensatz
  refutation (`UnaryNSRefutation φ`) on `n` variables converts to a degree-`d` `ℤ`-Nullstellensatz
  refutation with every coefficient bounded by `exp(n^{O(d)})`.
- `corollary_revres_width_size_ub` (Corollary A.3, `main.tex:1893-1897`): every width-`d` `RevRes`
  (resp. `RevResT`) refutation of `φ` on `n` variables yields a width-`O(d)`, size-`exp(n^{O(d)})`
  `RevRes` (resp. `RevResT`) refutation of `φ`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString
open scoped Nat Matrix

public section

/-! ## Small integer solutions of integer linear systems (Cramer-kernel reduction) -/

/-- For any finite type `V`, the number of subsets of `V` of cardinality at most `d` is at most
`(Fintype.card V + 1) ^ d`. -/
public theorem card_finset_card_le {V : Type*} [Fintype V] (d : ℕ) :
    Fintype.card { S : Finset V // S.card ≤ d } ≤ (Fintype.card V + 1) ^ d := by
  classical
  -- Map each `S` of size `≤ d` injectively into `Fin d → Option V` by listing its elements and
  -- padding with `none`.
  let f : { S : Finset V // S.card ≤ d } → (Fin d → Option V) := fun S i =>
    if h : i.val < S.1.toList.length then some (S.1.toList.get ⟨i.val, h⟩) else none
  have hf : Function.Injective f := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    ext v
    have hmem : ∀ (S : { S : Finset V // S.card ≤ d }),
        v ∈ S.1 ↔ ∃ i : Fin d, f S i = some v := by
      intro S
      constructor
      · intro hv
        have hlv : v ∈ S.1.toList := Finset.mem_toList.mpr hv
        rcases List.get_of_mem hlv with ⟨idx, hidx⟩
        have hlen : S.1.toList.length ≤ d := by simpa [Finset.length_toList] using S.2
        refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hlen⟩, ?_⟩
        simp only [f, idx.isLt, ↓reduceDIte]
        exact congrArg some hidx
      · rintro ⟨i, hi⟩
        dsimp only [f] at hi
        split_ifs at hi with hlt
        · injection hi with hveq
          rw [← hveq]
          exact Finset.mem_toList.mp (List.get_mem _ _)
    rw [hmem S₁, hmem S₂, hEq]
  calc Fintype.card { S : Finset V // S.card ≤ d }
      ≤ Fintype.card (Fin d → Option V) := Fintype.card_le_of_injective f hf
    _ = (Fintype.card V + 1) ^ d := by simp [Fintype.card_option]

/-- Cardinality of disjoint pairs `(P, N)` of subsets of `V` with `|P| + |N| ≤ d` is at most
`(2 * Fintype.card V + 1) ^ d`. -/
public theorem card_disjoint_pairs_le {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) :
    Fintype.card { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d } ≤
      (2 * Fintype.card V + 1) ^ d := by
  classical
  let toLitSet :
      { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d } →
      { S : Finset (Literal V) // S.card ≤ d } := fun p =>
    ⟨p.1.1.image (·, true) ∪ p.1.2.image (·, false), by
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (p.1.1.image (fun v : V => (v, true))).card ≤ p.1.1.card := Finset.card_image_le
      have h2 : (p.1.2.image (fun v : V => (v, false))).card ≤ p.1.2.card := Finset.card_image_le
      have := p.2.2
      omega⟩
  have hinj : Function.Injective toLitSet := by
    intro p₁ p₂ hEq
    have hset : p₁.1.1.image (·, true) ∪ p₁.1.2.image (·, false) =
        p₂.1.1.image (·, true) ∪ p₂.1.2.image (·, false) := congrArg Subtype.val hEq
    apply Subtype.ext; apply Prod.ext
    · ext v
      have := congrArg (fun S => (v, true) ∈ S) hset
      simpa [Finset.mem_union, Finset.mem_image] using this
    · ext v
      have := congrArg (fun S => (v, false) ∈ S) hset
      simpa [Finset.mem_union, Finset.mem_image] using this
  calc Fintype.card { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d }
      ≤ Fintype.card { S : Finset (Literal V) // S.card ≤ d } :=
        Fintype.card_le_of_injective toLitSet hinj
    _ ≤ (Fintype.card (Literal V) + 1) ^ d := card_finset_card_le d
    _ = (2 * Fintype.card V + 1) ^ d := by
        simp [Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- **Small integer solutions of integer linear systems**: if `A *ᵥ x = b` has an integer solution
`x : n → ℤ` and every entry of `A` and `b` has magnitude at most `B`, then there is an integer
solution `y : n → ℤ` with `A *ᵥ y = b` and
`|y j| ≤ (card n + 1) * (card m)! * B ^ (card m)` for all `j`. -/
public theorem exists_int_mulVec_eq_small {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    {x : n → ℤ} (hAx : A *ᵥ x = b) :
    ∃ y : n → ℤ, A *ᵥ y = b ∧
      ∀ j, |y j| ≤ ((Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m : ℕ) := by
  classical
  -- Degenerate case `B = 0`: `A = 0` and `b = 0`, so `y = 0` solves the system.
  by_cases hB0 : B = 0
  · refine ⟨0, ?_, fun j => by rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _⟩
    have hA0 : A = 0 := by
      ext i j; exact abs_eq_zero.mp (le_antisymm (by simpa [hB0] using hA i j) (abs_nonneg _))
    funext i
    have hbi : b i = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hB0] using hb i) (abs_nonneg _))
    simp [hA0, hbi]
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
  let AQ : Matrix m n ℚ := A.map (Int.cast : ℤ → ℚ)
  -- Pick a maximal linearly independent subset `I ⊆ m` of rows of `AQ` over `ℚ`.
  let rowIndepSet : Finset (Finset m) :=
    Finset.univ.filter fun I => LinearIndepOn ℚ (fun i : m => AQ i) (I : Set m)
  have hrow_ne : rowIndepSet.Nonempty := ⟨∅, by simp [rowIndepSet]⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image rowIndepSet Finset.card hrow_ne
  have hI_ind : LinearIndepOn ℚ (fun i : m => AQ i) (I : Set m) :=
    (Finset.mem_filter.mp hI_mem).2
  have hI_span : ∀ i₀ : m, AQ i₀ ∈ Submodule.span ℚ ((fun i : m => AQ i) '' (I : Set m)) := by
    intro i₀
    by_cases hi₀ : i₀ ∈ I
    · exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    · by_contra hnot
      have hind' : LinearIndepOn ℚ (fun i : m => AQ i) (↑(insert i₀ I) : Set m) := by
        rw [Finset.coe_insert]
        exact hI_ind.insert hnot
      have hcard_le := hI_max (insert i₀ I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
      rw [Finset.card_insert_of_notMem hi₀] at hcard_le
      omega
  -- Pick a maximal linearly independent subset `J ⊆ n` of columns of `AQ` restricted to rows `I`.
  let colI : n → (I → ℚ) := fun j i => AQ i.1 j
  let colIndepSet : Finset (Finset n) :=
    Finset.univ.filter fun J => LinearIndepOn ℚ colI (J : Set n)
  have hcol_ne : colIndepSet.Nonempty := ⟨∅, by simp [colIndepSet]⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image colIndepSet Finset.card hcol_ne
  have hJ_ind : LinearIndepOn ℚ colI (J : Set n) := (Finset.mem_filter.mp hJ_mem).2
  have hJ_span : ∀ j₀ : n, colI j₀ ∈ Submodule.span ℚ (colI '' (J : Set n)) := by
    intro j₀
    by_cases hj₀ : j₀ ∈ J
    · exact Submodule.subset_span ⟨j₀, hj₀, rfl⟩
    · by_contra hnot
      have hind' : LinearIndepOn ℚ colI (↑(insert j₀ J) : Set n) := by
        rw [Finset.coe_insert]
        exact hJ_ind.insert hnot
      have hcard_le := hJ_max (insert j₀ J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
      rw [Finset.card_insert_of_notMem hj₀] at hcard_le
      omega
  -- Prove `I.card = J.card`.
  have hJ_le_I : J.card ≤ I.card := by
    have hli : LinearIndependent ℚ (fun j : J => colI j.1) := hJ_ind
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hle
    simpa using hle
  have hI_le_J : I.card ≤ J.card := by
    let L : (I → ℚ) →ₗ[ℚ] (J → ℚ) := {
      toFun := fun v j => ∑ i : I, v i * colI j.1 i
      map_add' := fun u v => by
        funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext j; simp [mul_assoc, Finset.mul_sum]
    }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      -- `v` is orthogonal to every column in `J`, hence to every column in `n`.
      have horth_all : ∀ k : n, (∑ i : I, v i * colI k i) = 0 := by
        intro k
        have hmem := hJ_span k
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, hj, rfl⟩
          exact congrFun hv ⟨j, hj⟩
        · simp
        · intro a b _ _ ha hb
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
        · intro c a _ ha
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha, mul_zero]
      have hsum0 : (∑ i : I, v i • AQ i.1) = 0 := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact horth_all k
      have hli : LinearIndependent ℚ (fun i : I => AQ i.1) := hI_ind
      have hv0 := Fintype.linearIndependent_iff.mp hli v hsum0
      funext i
      exact hv0 i
    have hle := LinearMap.finrank_le_finrank_of_injective hLinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    simpa using hle
  have hIJ_card : Fintype.card I = Fintype.card J := by
    simp [le_antisymm hI_le_J hJ_le_I]
  let e : I ≃ J := Fintype.equivOfCardEq hIJ_card
  -- Square nonsingular integer submatrix `M = A_{I, J}`.
  let M : Matrix I I ℤ := Matrix.of fun i₁ i₂ => A i₁.1 (e i₂).1
  let MQ : Matrix I I ℚ := M.map (Int.cast : ℤ → ℚ)
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    have hMQ0 : MQ.det = 0 := by
      have hcast : ((M.det : ℤ) : ℚ) = MQ.det := (Int.castRingHom ℚ).map_det M
      rw [← hcast, hdet0, Int.cast_zero]
    obtain ⟨w, hw_ne, hMQw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ0
    apply hw_ne
    have hsum0 : (∑ i₂ : I, w i₂ • colI (e i₂).1) = 0 := by
      funext i₁
      have hi := congrFun hMQw i₁
      simp only [MQ, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colI, AQ] at hi ⊢
      simpa [mul_comm] using hi
    have hli : LinearIndependent ℚ (fun i₂ : I => colI (e i₂).1) :=
      (hJ_ind : LinearIndependent ℚ (fun j : J => colI j.1)).comp e e.injective
    funext i₂
    exact Fintype.linearIndependent_iff.mp hli w hsum0 i₂
  -- Helper bound on determinants of `I × I` integer matrices with entries bounded by `B`.
  let Dmax : ℕ := (Fintype.card I)! * B ^ Fintype.card I
  have hdet_le : ∀ (N : Matrix I I ℤ), (∀ i₁ i₂, |N i₁ i₂| ≤ B) → |N.det| ≤ (Dmax : ℤ) := by
    intro N hN
    simpa [Dmax] using Matrix.det_le (abv := AbsoluteValue.abs) hN
  have hM_entries : ∀ i₁ i₂ : I, |M i₁ i₂| ≤ B := fun i₁ i₂ => hA i₁.1 (e i₂).1
  have hΔ_le : |M.det| ≤ (Dmax : ℤ) := hdet_le M hM_entries
  have hcramer_le : ∀ (v : I → ℤ), (∀ i, |v i| ≤ B) → ∀ i₀ : I,
      |Matrix.cramer M v i₀| ≤ (Dmax : ℤ) := by
    intro v hv i₀
    rw [Matrix.cramer_apply]
    refine hdet_le _ fun i₁ i₂ => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hv i₁
    · exact hM_entries i₁ i₂
  -- Kernel vector `w k` for each non-basic column `k ∉ J`.
  let w (k : n) : n → ℤ := fun j =>
    if hj : j ∈ J then -Matrix.cramer M (fun i => A i.1 k) (e.symm ⟨j, hj⟩)
    else if j = k then M.det else 0
  have hAw : ∀ k : n, k ∉ J → A *ᵥ w k = 0 := by
    intro k hk
    -- First show `(A *ᵥ w k) i = 0` for all `i ∈ I`.
    have hAw_I : ∀ i : I, (A *ᵥ w k) i.1 = 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, w]
      have hJ_sum : (∑ j : n, A i.1 j *
            (if hj : j ∈ J then -Matrix.cramer M (fun i' => A i'.1 k) (e.symm ⟨j, hj⟩)
             else if j = k then M.det else 0)) =
          -(∑ i₂ : I, M i i₂ * Matrix.cramer M (fun i' => A i'.1 k) i₂) + A i.1 k * M.det := by
        have h1 : (∑ j : n, A i.1 j *
              (if hj : j ∈ J then -Matrix.cramer M (fun i' => A i'.1 k) (e.symm ⟨j, hj⟩)
               else if j = k then M.det else 0)) =
            (∑ j : J, A i.1 j.1 * (-Matrix.cramer M (fun i' => A i'.1 k) (e.symm j))) +
            A i.1 k * M.det := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
          congr 1
          · have hfilt : Finset.univ.filter (· ∈ J) = J := by ext j; simp
            rw [hfilt, ← Finset.sum_coe_sort J]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [j.2]
          · rw [Finset.sum_eq_single k]
            · simp [hk]
            · intro j hj hne
              have hjJ : j ∉ J := (Finset.mem_filter.mp hj).2
              simp [hjJ, hne]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hnot
        rw [h1]
        congr 1
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply, mul_neg, Finset.sum_neg_distrib, M, Matrix.of_apply]
      rw [hJ_sum]
      have hcr := congrFun (Matrix.mulVec_cramer M (fun i' => A i'.1 k)) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcr
      rw [hcr]
      ring
    -- Lift from `I` to all `i₀ : m` via row span over `ℚ`.
    funext i₀
    apply Int.cast_injective (α := ℚ)
    have hcast : (((A *ᵥ w k) i₀ : ℤ) : ℚ) = dotProduct (AQ i₀) (fun j => (w k j : ℚ)) := by
      simp [Matrix.mulVec, dotProduct, AQ]
    rw [hcast, Pi.zero_apply, Int.cast_zero]
    have hmem := hI_span i₀
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, hi, rfl⟩
      have h0 : (((A *ᵥ w k) i : ℤ) : ℚ) = 0 := by rw [hAw_I ⟨i, hi⟩, Int.cast_zero]
      simpa [Matrix.mulVec, dotProduct, AQ] using h0
    · simp [dotProduct]
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_dotProduct, smul_eq_mul, ha, mul_zero]
  -- Reduce every non-basic coordinate `x k` (`k ∉ J`) modulo `|M.det|`.
  let q (k : n) : ℤ := if 0 < M.det then x k / M.det else -(x k / (-M.det))
  let nonBasic : Finset n := Finset.univ.filter (· ∉ J)
  let y : n → ℤ := x - ∑ k ∈ nonBasic, q k • w k
  have hAy : A *ᵥ y = b := by
    have hlin : A *ᵥ (∑ k ∈ nonBasic, q k • w k) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Matrix.mulVec_smul, hAw k (Finset.mem_filter.mp hk).2, smul_zero]
    rw [show y = x - ∑ k ∈ nonBasic, q k • w k from rfl, Matrix.mulVec_sub, hAx, hlin, sub_zero]
  have hy_nonBasic : ∀ k : n, k ∉ J → |y k| < |M.det| := by
    intro k hk
    have hk_mem : k ∈ nonBasic := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hsum_k : (∑ k' ∈ nonBasic, q k' • w k') k = q k * M.det := by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [w, hk]
      · intro k' hk' hne
        simp [w, hk, Ne.symm hne]
      · intro hnot; exact absurd hk_mem hnot
    have hyk : y k = x k - q k * M.det := by
      rw [show y k = x k - (∑ k' ∈ nonBasic, q k' • w k') k from rfl, hsum_k]
    rw [hyk]
    rcases lt_or_gt_of_ne hM_det_ne with hneg | hpos
    · have hpos' : 0 < -M.det := neg_pos.mpr hneg
      have hq : q k = -(x k / (-M.det)) := ite_eq_right (by omega)
      rw [hq, abs_of_neg hneg]
      have hmod_eq : x k - -(x k / (-M.det)) * M.det = x k % (-M.det) := by
        have hdm := Int.mul_ediv_add_emod (x k) (-M.det)
        linarith
      rw [hmod_eq, abs_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos'))]
      exact Int.emod_lt_of_pos (x k) hpos'
    · have hq : q k = x k / M.det := ite_eq_left hpos
      rw [hq, abs_of_pos hpos]
      have hmod_eq : x k - (x k / M.det) * M.det = x k % M.det := by
        have hdm := Int.mul_ediv_add_emod (x k) M.det
        linarith
      rw [hmod_eq, abs_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
      exact Int.emod_lt_of_pos (x k) hpos
  have hDmax_le : Dmax ≤ (Fintype.card m)! * B ^ Fintype.card m := by
    have hIm : Fintype.card I ≤ Fintype.card m := by
      simpa using Finset.card_le_univ I
    exact Nat.mul_le_mul (Nat.factorial_le hIm) (Nat.pow_le_pow_right hB1 hIm)
  refine ⟨y, hAy, fun j => ?_⟩
  by_cases hj : j ∈ J
  · -- Basic variable `j ∈ J`: solve `M *ᵥ y_J = b_I - ∑_{k ∉ J} y k • col_k` by Cramer's rule.
    let i₀ : I := e.symm ⟨j, hj⟩
    have hj_eq : (e i₀).1 = j := by simp [i₀]
    let rhs : I → ℤ := fun i => b i.1 - ∑ k ∈ nonBasic, A i.1 k * y k
    have hMy : M *ᵥ (fun i₂ : I => y (e i₂).1) = rhs := by
      funext i
      have hAi := congrFun hAy i.1
      simp only [Matrix.mulVec, dotProduct] at hAi ⊢
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)] at hAi
      have hJpart : (∑ j' ∈ Finset.univ.filter (· ∈ J), A i.1 j' * y j') =
          ∑ i₂ : I, M i i₂ * y (e i₂).1 := by
        have hfilt : Finset.univ.filter (· ∈ J) = J := by ext a; simp
        rw [hfilt, ← Finset.sum_coe_sort J, ← Equiv.sum_comp e]
        rfl
      rw [hJpart] at hAi
      dsimp only [rhs, nonBasic]
      linarith
    have hcramer_y : M.det * y j = Matrix.cramer M rhs i₀ := by
      have h1 : Matrix.cramer M rhs = M.det • (fun i₂ : I => y (e i₂).1) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, ← hMy, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 := congrFun h1 i₀
      simpa [hj_eq, Pi.smul_apply, smul_eq_mul] using h2.symm
    have hcr_rhs : Matrix.cramer M rhs i₀ =
        Matrix.cramer M (fun i => b i.1) i₀ -
        ∑ k ∈ nonBasic, y k * Matrix.cramer M (fun i => A i.1 k) i₀ := by
      have hrhs_eq : rhs = (fun i => b i.1) - ∑ k ∈ nonBasic, y k • (fun i => A i.1 k) := by
        funext i
        simp only [rhs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hrhs_eq, map_sub, map_sum]
      simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have habs_prod : |M.det| * |y j| ≤ |M.det| * ((Fintype.card n + 1) * (Dmax : ℤ)) := by
      have h1 : |M.det| * |y j| = |Matrix.cramer M rhs i₀| := by
        rw [← abs_mul, hcramer_y]
      rw [h1, hcr_rhs]
      have htri : |Matrix.cramer M (fun i => b i.1) i₀ -
            ∑ k ∈ nonBasic, y k * Matrix.cramer M (fun i => A i.1 k) i₀| ≤
          |Matrix.cramer M (fun i => b i.1) i₀| +
          ∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀| := by
        have hsub_abs : ∀ a b : ℤ, |a - b| ≤ |a| + |b| := fun a b => by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        refine le_trans (hsub_abs _ _) (add_le_add_right ?_ _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun k _ => by rw [abs_mul]
      have hdet1 : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hM_det_ne
      have hb_le : |Matrix.cramer M (fun i => b i.1) i₀| ≤ |M.det| * (Dmax : ℤ) := by
        have hcb := hcramer_le (fun i => b i.1) (fun i => hb i.1) i₀
        have hD0 : (0 : ℤ) ≤ Dmax := Nat.cast_nonneg _
        nlinarith
      have hsum_le : (∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀|) ≤
          (Fintype.card n : ℤ) * (|M.det| * (Dmax : ℤ)) := by
        have hterm : ∀ k ∈ nonBasic,
            |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀| ≤ |M.det| * (Dmax : ℤ) := by
          intro k hk
          have hyk := le_of_lt (hy_nonBasic k (Finset.mem_filter.mp hk).2)
          have hck := hcramer_le (fun i => A i.1 k) (fun i => hA i.1 k) i₀
          exact mul_le_mul hyk hck (abs_nonneg _) (abs_nonneg _)
        calc (∑ k ∈ nonBasic, |y k| * |Matrix.cramer M (fun i => A i.1 k) i₀|)
            ≤ ∑ _k ∈ nonBasic, (|M.det| * (Dmax : ℤ)) := Finset.sum_le_sum hterm
          _ = (nonBasic.card : ℤ) * (|M.det| * (Dmax : ℤ)) := by simp
          _ ≤ (Fintype.card n : ℤ) * (|M.det| * (Dmax : ℤ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
              exact_mod_cast Finset.card_le_univ nonBasic
      linarith
    have hdet_pos : (0 : ℤ) < |M.det| := abs_pos.mpr hM_det_ne
    have hy_le : |y j| ≤ (Fintype.card n + 1) * (Dmax : ℤ) :=
      le_of_mul_le_mul_left habs_prod hdet_pos
    refine le_trans hy_le ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDmax_le) (by positivity)
  · -- Non-basic variable `j ∉ J`: `|y j| < |M.det| ≤ Dmax ≤ (card n + 1) * (card m)! * B^m`.
    have hlt := hy_nonBasic j hj
    have h1 : |y j| ≤ (Dmax : ℤ) := le_trans (le_of_lt hlt) hΔ_le
    refine le_trans h1 ?_
    have h2 : Dmax ≤ (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m := by
      calc Dmax ≤ (Fintype.card m)! * B ^ Fintype.card m := hDmax_le
        _ = 1 * ((Fintype.card m)! * B ^ Fintype.card m) := (one_mul _).symm
        _ ≤ (Fintype.card n + 1) * ((Fintype.card m)! * B ^ Fintype.card m) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (Fintype.card n + 1) * (Fintype.card m)! * B ^ Fintype.card m := by ring
    exact_mod_cast h2

/-! ## Canonical conjunctions and `{-1, 0, 1}` coefficient bounds for `termML` -/

/-- Canonical conjunction multilinear polynomial `∏_{v ∈ P} x_v · ∏_{v ∈ N} (1 - x_v)` for disjoint
`P, N : Finset V`. -/
@[expose] public noncomputable def conjML {V R : Type*} [DecidableEq V] [CommRing R]
    (P N : Finset V) : MLPoly V R :=
  N.powerset.sum fun T => Finsupp.single (P ∪ T) ((-1 : R) ^ T.card)

public theorem evalML_conjML {V R : Type*} [DecidableEq V] [CommRing R]
    {P N : Finset V} (_hdisj : Disjoint P N) (x : V → Bool) :
    evalML (conjML (R := R) P N) x =
      if (∀ v ∈ P, x v = true) ∧ (∀ v ∈ N, x v = false) then 1 else 0 := by
  classical
  unfold conjML
  rw [evalML_sum]
  by_cases hP : ∀ v ∈ P, x v = true
  · let N₁ : Finset V := N.filter fun v => x v = true
    have hsum : (∑ T ∈ N.powerset,
          evalML (Finsupp.single (P ∪ T) ((-1 : R) ^ T.card)) x) =
        ∑ T ∈ N₁.powerset, (-1 : R) ^ T.card := by
      rw [← Finset.sum_subset
        (Finset.powerset_mono.mpr (Finset.filter_subset (fun v => x v = true) N))]
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [evalML_single]
        have hT1 : ∀ v ∈ P ∪ T, x v = true := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvP | hvT
          · exact hP v hvP
          · exact (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT) hvT)).2
        rw [ite_eq_left hT1, mul_one]
      · intro T hT hTnot
        rw [evalML_single]
        have hnot : ¬ ∀ v ∈ P ∪ T, x v = true := by
          intro hall
          apply hTnot
          rw [Finset.mem_powerset]
          intro v hv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mp hT hv, hall v (Finset.mem_union_right P hv)⟩
        rw [ite_eq_right hnot, mul_zero]
    rw [hsum]
    by_cases hN : ∀ v ∈ N, x v = false
    · have hN1 : N₁ = ∅ := by
        ext v; simp only [N₁, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv; rw [hN v hv]; decide
      rw [hN1, ite_eq_left ⟨hP, hN⟩]
      simp
    · have hN1_ne : N₁.Nonempty := by
        push Not at hN
        rcases hN with ⟨v, hvN, hvne⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hvN, Bool.eq_true_of_not_eq_false hvne⟩⟩
      rcases hN1_ne with ⟨v₀, hv₀⟩
      have hzero : (∑ T ∈ N₁.powerset, (-1 : R) ^ T.card) = 0 := by
        let N' := N₁.erase v₀
        have hN1_eq : N₁ = insert v₀ N' := (Finset.insert_erase hv₀).symm
        have hv₀_not : v₀ ∉ N' := Finset.notMem_erase v₀ N₁
        rw [hN1_eq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun T hT => ?_
            have hvT : v₀ ∉ T := fun h => hv₀_not (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem hvT, pow_succ]
            ring
          · intro A hA B hB hAB
            have hvA : v₀ ∉ A := fun h => hv₀_not (Finset.mem_powerset.mp hA h)
            have hvB : v₀ ∉ B := fun h => hv₀_not (Finset.mem_powerset.mp hB h)
            simpa [Finset.erase_insert hvA, Finset.erase_insert hvB] using
              congrArg (fun S => S.erase v₀) hAB
        · rw [Finset.disjoint_left]
          intro A hA hAim
          rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
          exact hv₀_not (Finset.mem_powerset.mp hA (Finset.mem_insert_self v₀ B))
      rw [hzero, ite_eq_right (fun h => hN h.2)]
  · have hzero : (∑ T ∈ N.powerset,
        evalML (Finsupp.single (P ∪ T) ((-1 : R) ^ T.card)) x) = 0 := by
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [evalML_single]
      have hnot : ¬ ∀ v ∈ P ∪ T, x v = true := fun hall =>
        hP (fun v hv => hall v (Finset.mem_union_left T hv))
      rw [ite_eq_right hnot, mul_zero]
    rw [hzero, ite_eq_right (fun h => hP h.1)]

public theorem conjML_coeff_abs_le_one {V : Type*} [DecidableEq V]
    {P N : Finset V} (hdisj : Disjoint P N) (S : Finset V) :
    |conjML (R := ℤ) P N S| ≤ 1 := by
  classical
  unfold conjML
  have happly : ∀ (s : Finset (Finset V)) (f : Finset V → MLPoly V ℤ),
      (∑ T ∈ s, f T) S = ∑ T ∈ s, f T S := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [happly]
  by_cases hS : P ⊆ S ∧ S ⊆ P ∪ N
  · let T₀ : Finset V := S \ P
    have hT₀_mem : T₀ ∈ N.powerset := by
      rw [Finset.mem_powerset]
      intro v hv
      have hvS := (Finset.mem_sdiff.mp hv).1
      have hvP := (Finset.mem_sdiff.mp hv).2
      exact (Finset.mem_union.mp (hS.2 hvS)).resolve_left hvP
    have hT₀_eq : P ∪ T₀ = S := Finset.union_sdiff_of_subset hS.1
    rw [Finset.sum_eq_single T₀]
    · simp [hT₀_eq]
    · intro T hT hne
      rw [Finsupp.single_apply]
      split_ifs with hEq
      · exfalso; apply hne
        have hTN : T ⊆ N := Finset.mem_powerset.mp hT
        ext v; simp only [T₀, Finset.mem_sdiff]
        constructor
        · intro hvT
          refine ⟨hEq ▸ Finset.mem_union_right P hvT, fun hvP => ?_⟩
          exact Finset.disjoint_left.mp hdisj hvP (hTN hvT)
        · rintro ⟨hvS, hvP⟩
          rw [← hEq] at hvS
          exact (Finset.mem_union.mp hvS).resolve_left hvP
      · rfl
    · intro hnot; exact absurd hT₀_mem hnot
  · have h0 : (∑ T ∈ N.powerset, (Finsupp.single (P ∪ T) ((-1 : ℤ) ^ T.card)) S) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [Finsupp.single_apply]
      split_ifs with hEq
      · exfalso; apply hS
        rw [← hEq]
        exact ⟨Finset.subset_union_left,
          Finset.union_subset_union_right (Finset.mem_powerset.mp hT)⟩
      · rfl
    rw [h0]; simp

public theorem degML_conjML_le {V R : Type*} [DecidableEq V] [CommRing R]
    (P N : Finset V) : degML (conjML (R := R) P N) ≤ P.card + N.card := by
  classical
  rw [degML_le_iff]
  intro S hS
  unfold conjML at hS
  rw [Finsupp.mem_support_iff] at hS
  have happly : (∑ T ∈ N.powerset, Finsupp.single (P ∪ T) ((-1 : R) ^ T.card)) S =
      ∑ T ∈ N.powerset, (Finsupp.single (P ∪ T) ((-1 : R) ^ T.card)) S := by
    induction N.powerset using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [happly] at hS
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with hEq
  · rw [← hEq]
    exact le_trans (Finset.card_union_le P T)
      (Nat.add_le_add_left (Finset.card_le_card (Finset.mem_powerset.mp hT)) _)
  · exact absurd rfl hne

public theorem conjML_eq_termML_list {V R : Type*} [DecidableEq V] [CommRing R]
    {P N : Finset V} (hdisj : Disjoint P N) :
    conjML (R := R) P N =
      termML (R := R) (P.toList.map (·, true) ++ N.toList.map (·, false)) := by
  apply eq_of_evalML_eq
  intro x
  rw [evalML_conjML hdisj, evalML_termML]
  have hiff : ((∀ v ∈ P, x v = true) ∧ (∀ v ∈ N, x v = false)) ↔
      (∀ l ∈ P.toList.map (·, true) ++ N.toList.map (·, false), Literal.eval x l = true) := by
    simp only [List.mem_append, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨hP, hN⟩ l (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · simp [Literal.eval, hP v hv]
      · simp [Literal.eval, hN v hv]
    · intro hall
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have h := hall (v, true) (Or.inl ⟨v, hv, rfl⟩)
        simpa [Literal.eval] using h
      · have h := hall (v, false) (Or.inr ⟨v, hv, rfl⟩)
        simpa [Literal.eval] using h
  by_cases h : (∀ v ∈ P, x v = true) ∧ (∀ v ∈ N, x v = false)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Every term `t : List (Literal V)` either has contradictory literals (`termML t = 0`) or equals
`conjML P N` for disjoint `P, N` with `P.card + N.card ≤ t.length`. -/
public theorem termML_eq_zero_or_conjML {V R : Type*} [DecidableEq V] [CommRing R]
    (t : List (Literal V)) :
    termML (R := R) t = 0 ∨
    ∃ P N : Finset V, Disjoint P N ∧ P.card + N.card ≤ t.length ∧
      termML (R := R) t = conjML (R := R) P N := by
  classical
  let P : Finset V := (t.filter (fun l => l.2)).map Prod.fst |>.toFinset
  let N : Finset V := (t.filter (fun l => !l.2)).map Prod.fst |>.toFinset
  by_cases hdisj : Disjoint P N
  · right
    refine ⟨P, N, hdisj, ?_, ?_⟩
    · have hlen : ∀ xs : List (Literal V),
          (xs.filter (fun l => l.2)).length +
          (xs.filter (fun l => !l.2)).length = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons l tl ih =>
          rcases l with ⟨v, b⟩
          cases b
          · change (tl.filter (fun l => l.2)).length +
              ((v, false) :: tl.filter (fun l => !l.2)).length = tl.length + 1
            rw [List.length_cons, ← Nat.add_assoc, ih]
          · change ((v, true) :: tl.filter (fun l => l.2)).length +
              (tl.filter (fun l => !l.2)).length = tl.length + 1
            rw [List.length_cons, Nat.add_right_comm, ih]
      have hlen_t := hlen t
      have hP : P.card ≤ (t.filter (fun l => l.2)).length :=
        le_trans (List.toFinset_card_le _) (by simp)
      have hN : N.card ≤ (t.filter (fun l => !l.2)).length :=
        le_trans (List.toFinset_card_le _) (by simp)
      omega
    · apply eq_of_evalML_eq; intro x
      rw [evalML_termML, evalML_conjML hdisj]
      have hiff : (∀ l ∈ t, Literal.eval x l = true) ↔
          ((∀ v ∈ P, x v = true) ∧ (∀ v ∈ N, x v = false)) := by
        simp only [P, N, List.mem_toFinset, List.mem_map, List.mem_filter,
          Bool.not_eq_true']
        constructor
        · intro hall
          refine ⟨?_, ?_⟩
          · rintro v ⟨⟨w, b⟩, ⟨hmem, rfl⟩, rfl⟩
            simpa [Literal.eval] using hall (w, true) hmem
          · rintro v ⟨⟨w, b⟩, ⟨hmem, rfl⟩, rfl⟩
            simpa [Literal.eval] using hall (w, false) hmem
        · rintro ⟨hP, hN⟩ ⟨v, b⟩ hmem
          cases b
          · simp only [Literal.eval, beq_false, Bool.not_eq_true']
            exact hN v ⟨(v, false), ⟨hmem, rfl⟩, rfl⟩
          · simp only [Literal.eval, beq_true]
            exact hP v ⟨(v, true), ⟨hmem, rfl⟩, rfl⟩
      by_cases h : ∀ l ∈ t, Literal.eval x l = true
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  · left
    apply eq_of_evalML_eq; intro x
    rw [evalML_termML, evalML_zero]
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨v, hvP, hvN⟩
    simp only [P, N, List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.not_eq_true'] at hvP hvN
    rcases hvP with ⟨⟨v1, b1⟩, ⟨hmem1, hb1⟩, rfl⟩
    rcases hvN with ⟨⟨v2, b2⟩, ⟨hmem2, hb2⟩, hveq⟩
    dsimp only at hb1 hb2 hveq; subst hb1; subst hb2; subst hveq
    have hnot : ¬ ∀ l ∈ t, Literal.eval x l = true := by
      intro hall
      have h1 := hall (v2, true) hmem1
      have h2 := hall (v2, false) hmem2
      simp only [Literal.eval, beq_iff_eq] at h1 h2
      rw [h1] at h2; exact Bool.false_ne_true h2.symm
    rw [ite_eq_right hnot]

/-- Multiplying a single monomial `x_S` by `conjML P N` yields either `0` (if `S` meets `N`) or
`conjML (S ∪ P) N` (still having all coefficients in `{-1, 0, 1}`). -/
public theorem mulML_single_conjML_coeff_abs_le_one {V : Type*} [DecidableEq V]
    (S P N : Finset V) (hdisj : Disjoint P N) (U : Finset V) :
    |mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) P N) U| ≤ 1 := by
  by_cases hSN : Disjoint S N
  · have hEq : mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) P N) =
        conjML (R := ℤ) (S ∪ P) N := by
      apply eq_of_evalML_eq; intro x
      rw [evalML_mulML, evalML_single, evalML_conjML hdisj,
        evalML_conjML (Finset.disjoint_union_left.mpr ⟨hSN, hdisj⟩)]
      simp only [one_mul]
      by_cases hS : ∀ v ∈ S, x v = true
      · by_cases hPN : (∀ v ∈ P, x v = true) ∧ (∀ v ∈ N, x v = false)
        · have hall : (∀ v ∈ S ∪ P, x v = true) ∧ (∀ v ∈ N, x v = false) :=
            ⟨fun v hv => (Finset.mem_union.mp hv).elim (hS v) (hPN.1 v), hPN.2⟩
          rw [ite_eq_left hS, ite_eq_left hPN, ite_eq_left hall, one_mul]
        · have hnot : ¬ ((∀ v ∈ S ∪ P, x v = true) ∧ (∀ v ∈ N, x v = false)) := by
            rintro ⟨h1, h2⟩; exact hPN ⟨fun v hv => h1 v (Finset.mem_union_right S hv), h2⟩
          rw [ite_eq_left hS, ite_eq_right hPN, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ ((∀ v ∈ S ∪ P, x v = true) ∧ (∀ v ∈ N, x v = false)) := by
          rintro ⟨h1, _⟩; exact hS (fun v hv => h1 v (Finset.mem_union_left P hv))
        rw [ite_eq_right hS, ite_eq_right hnot, zero_mul]
    rw [hEq]
    exact conjML_coeff_abs_le_one (Finset.disjoint_union_left.mpr ⟨hSN, hdisj⟩) U
  · have h0 : mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) P N) = 0 := by
      apply eq_of_evalML_eq; intro x
      rw [evalML_mulML, evalML_single, evalML_conjML hdisj, evalML_zero]
      rw [Finset.not_disjoint_iff] at hSN
      rcases hSN with ⟨v, hvS, hvN⟩
      by_cases hS : ∀ w ∈ S, x w = true
      · have hN : ¬ ∀ w ∈ N, x w = false := fun hall => by
          have := hS v hvS; rw [hall v hvN] at this; exact Bool.false_ne_true this
        simp [hN]
      · simp [hS]
    rw [h0]; simp

/-- Lifting `MLPoly V ℤ` to `MLPoly V ℝ` via coefficient cast. -/
@[expose] public noncomputable def mapMLIntToReal {V : Type*} (p : MLPoly V ℤ) : MLPoly V ℝ :=
  p.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero

public theorem mapMLIntToReal_eq_mapRange {V : Type*} (p : MLPoly V ℤ) :
    mapMLIntToReal p = p.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero := rfl

public theorem mapMLIntToReal_conjML {V : Type*} [DecidableEq V] (P N : Finset V) :
    mapMLIntToReal (conjML (R := ℤ) P N) = conjML (R := ℝ) P N := by
  apply eq_of_evalML_eq; intro x
  unfold mapMLIntToReal
  have hev : ∀ (p : MLPoly V ℤ), evalML (p.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) x =
      ((evalML p x : ℤ) : ℝ) := by
    intro p
    simp only [evalML_eq_sum]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hev]
  unfold conjML
  rw [evalML_sum, evalML_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [evalML_single, evalML_single]
  split_ifs <;> simp

public theorem mapMLIntToReal_clauseNegML {V : Type*} [DecidableEq V] (c : Clause V) :
    mapMLIntToReal (clauseNegML (R := ℤ) c) = clauseNegML (R := ℝ) c := by
  apply eq_of_evalML_eq; intro x
  have hev : ∀ (p : MLPoly V ℤ), evalML (mapMLIntToReal p) x = ((evalML p x : ℤ) : ℝ) := by
    intro p; simp only [mapMLIntToReal, evalML_eq_sum]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hev, evalML_clauseNegML, evalML_clauseNegML]
  split_ifs <;> simp

public theorem mapMLIntToReal_mulML_single {V : Type*} [DecidableEq V]
    (S : Finset V) (p : MLPoly V ℤ) :
    mapMLIntToReal (mulML (Finsupp.single S 1) p) =
      mulML (Finsupp.single S 1) (mapMLIntToReal p) := by
  apply eq_of_evalML_eq; intro x
  have hev : ∀ (q : MLPoly V ℤ), evalML (mapMLIntToReal q) x = ((evalML q x : ℤ) : ℝ) := by
    intro q; simp only [mapMLIntToReal, evalML_eq_sum]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
  rw [hev, evalML_mulML, evalML_mulML, hev, evalML_single, evalML_single]
  split_ifs <;> simp

public theorem eval_toBoolPoly_eq_evalML_clauseNegML {V R : Type*} [DecidableEq V] [CommRing R]
    (c : Clause V) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (c.toBoolPoly R) = evalML (clauseNegML (R := R) c) x := by
  rw [evalML_clauseNegML]
  induction c with
  | nil => simp [Clause.toBoolPoly_nil, Clause.eval]
  | cons l tl ih =>
    rw [Clause.toBoolPoly_cons, map_mul, map_sub, map_one, ih]
    have hlit : MvPolynomial.eval (bitPoint x) (l.truthPoly R) =
        if Literal.eval x l then 1 else 0 := by
      cases l with
      | mk v b =>
        cases b <;> cases hx : x v <;>
          simp [Literal.truthPoly, Literal.eval, bitPoint, bitVal, hx]
    rw [hlit]
    simp only [Clause.eval, List.any_cons]
    by_cases hlv : Literal.eval x l = true <;> by_cases htl : tl.any (Literal.eval x) = true <;>
      simp [hlv, htl]

public theorem conjML_ne_zero {V : Type*} [DecidableEq V] {P N : Finset V}
    (hdisj : Disjoint P N) : conjML (R := ℤ) P N ≠ 0 := by
  intro h0
  let z : V → Bool := fun v => decide (v ∈ P)
  have hev := congrArg (fun p => evalML p z) h0
  rw [evalML_conjML hdisj, evalML_zero] at hev
  have hcond : (∀ v ∈ P, z v = true) ∧ (∀ v ∈ N, z v = false) := by
    refine ⟨fun v hv => by simp [z, hv], fun v hv => ?_⟩
    have hnot : v ∉ P := fun hp => Finset.disjoint_left.mp hdisj hp hv
    simp [z, hnot]
  rw [ite_eq_left hcond] at hev
  exact one_ne_zero hev

public theorem finsupp_finset_sum_eval {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → (β →₀ M)) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Any degree-`≤ d` integer multilinear polynomial with coefficients of magnitude `≤ B` has unary
norm at most `(Fintype.card V + 1) ^ d * B`. -/
public theorem unaryNormML_le_of_degML_le_coeff_le {V : Type*} [Fintype V]
    {q : MLPoly V ℤ} {d B : ℕ} (hdeg : degML q ≤ d) (hb : ∀ U : Finset V, |q U| ≤ (B : ℤ)) :
    unaryNormML q ≤ (Fintype.card V + 1) ^ d * B := by
  classical
  simp only [unaryNormML_eq_sum]
  have hsub : q.support ⊆
      (Finset.univ : Finset { S : Finset V // S.card ≤ d }).image Subtype.val := by
    intro S hS
    exact Finset.mem_image.mpr ⟨⟨S, degML_le_iff.mp hdeg S hS⟩, Finset.mem_univ _, rfl⟩
  have hcard : q.support.card ≤ (Fintype.card V + 1) ^ d := by
    calc q.support.card
        ≤ ((Finset.univ : Finset { S : Finset V // S.card ≤ d }).image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset { S : Finset V // S.card ≤ d }).card := Finset.card_image_le
      _ = Fintype.card { S : Finset V // S.card ≤ d } := Finset.card_univ
      _ ≤ (Fintype.card V + 1) ^ d := card_finset_card_le d
  calc ∑ S ∈ q.support, (q S).natAbs
      ≤ ∑ _S ∈ q.support, B := Finset.sum_le_sum fun S _ => by
        have h1 := hb S
        exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact h1)
    _ = q.support.card * B := by simp
    _ ≤ (Fintype.card V + 1) ^ d * B := Nat.mul_le_mul_right B hcard

end

end Papers.arxiv_2205_02168
