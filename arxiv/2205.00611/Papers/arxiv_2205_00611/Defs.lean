module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", arXiv:2205.00611,
   https://arxiv.org/abs/2205.00611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinear
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProd
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Core Definitions, Rank Multiplicativity, Normalization, and Uniform Sign Probability

Core definitions and foundational lemmas for the Lean 4 formalization of Deepanshu Kush and
Shubhangi Saraf, *Improved Low-Depth Set-Multilinear Circuit Lower Bounds* (`arXiv:2205.00611`).

## Main definitions

* `Papers.arxiv_2205_00611.nwPoly`: the Nisan–Wigderson polynomial `NW_{n,d}` over an arbitrary
  commutative semiring `K` and finite field `E` (Definition 1, `def:NW`, `main.tex:160-169`).
* `Papers.arxiv_2205_00611.nwPolyFin`: the canonical `NW_{2^k, d}` polynomial on
  `Fin d × Fin (2 ^ k)` using `GaloisField 2 k`.
* `Papers.arxiv_2205_00611.paddedNwPoly`: the degree-`n` set-multilinear polynomial `P_N` on
  `N = n ^ 2` variables for arbitrary `n ≥ 2` (Theorems 1 and 2, `main.tex:109-133`).
* `Papers.arxiv_2205_00611.IsSemSetMultilinear`: semantic set-multilinearity of an unbounded
  fan-in arithmetic formula (`main.tex:61-62`).
* `Papers.arxiv_2205_00611.signVal`, `Papers.arxiv_2205_00611.wordOfSign`,
  `Papers.arxiv_2205_00611.probUniform`: uniform probability over `{-1, 1}^d` (and `{-k, k}^d`).

## Main results

* `Papers.arxiv_2205_00611.rank_kronecker_eq`,
  `Papers.arxiv_2205_00611.relRank_prod_eq`: exact multiplicativity of relative rank
  (Claim 1(3), `clm:rk-props`, `main.tex:198-207`).
* `Papers.arxiv_2205_00611.claim_relRank_properties`: all three parts of Claim 1
  (`clm:rk-props`).
* `Papers.arxiv_2205_00611.exists_isSetMultilinear_of_isSemSetMultilinear`: semantic-to-syntactic
  normalization for set-multilinear formulas over a field without increasing size, leaf size, or
  product-depth.
* `Papers.arxiv_2205_00611.probUniform_disjoint_pi`: independence of uniform sign events on
  pairwise disjoint block subsets.
* `Papers.arxiv_2205_00611.probUniform_sum_eq_zero_le`,
  `Papers.arxiv_2205_00611.probUniform_balanced_ge`: upper and lower bounds on balanced sign sums.
-/

public section

namespace Papers.arxiv_2205_00611

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial
open scoped Kronecker Matrix

/-! ### Nisan–Wigderson Polynomials (Definition 1, `def:NW`) -/

section NisanWigderson

variable {K E : Type*}

/-- The polynomial `∑ r, c r * X ^ r` of degree strictly less than `m` associated to a coefficient
vector `c : Fin m → E`. -/
noncomputable def polyOfCoeffs [CommSemiring E] {m : ℕ} (c : Fin m → E) : Polynomial E :=
  ((Polynomial.degreeLTEquiv E m).symm c).1

/-- `polyOfCoeffs c` has degree strictly less than `m`. -/
theorem degree_polyOfCoeffs_lt [CommSemiring E] {m : ℕ} (c : Fin m → E) :
    (polyOfCoeffs c).degree < m :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv E m).symm c).2

/-- Every polynomial of degree strictly less than `m` is `polyOfCoeffs c` for a unique `c`. -/
theorem existsUnique_polyOfCoeffs [CommSemiring E] {m : ℕ} {f : Polynomial E}
    (hf : f.degree < m) : ∃! c : Fin m → E, polyOfCoeffs c = f := by
  refine ⟨Polynomial.degreeLTEquiv E m ⟨f, Polynomial.mem_degreeLT.mpr hf⟩, ?_, ?_⟩
  · simp [polyOfCoeffs]
  · intro c hc
    have hsub : ((Polynomial.degreeLTEquiv E m).symm c) = ⟨f, Polynomial.mem_degreeLT.mpr hf⟩ :=
      Subtype.ext hc
    exact (LinearEquiv.symm_apply_eq _).mp hsub

/-- Two polynomials of degree strictly less than `m ≤ d` agreeing on `d` distinct points are
equal. -/
theorem polyOfCoeffs_eval_injective [Field E] {d m : ℕ} (hm : m ≤ d) (emb : Fin d ↪ E) :
    Function.Injective (fun c : Fin m → E => fun j : Fin d => (polyOfCoeffs c).eval (emb j)) := by
  intro c₁ c₂ h
  have hdeg₁ : (polyOfCoeffs c₁).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_lt_of_le (degree_polyOfCoeffs_lt c₁) (WithBot.coe_le_coe.mpr hm)
  have hdeg₂ : (polyOfCoeffs c₂).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_lt_of_le (degree_polyOfCoeffs_lt c₂) (WithBot.coe_le_coe.mpr hm)
  have hpoly : polyOfCoeffs c₁ = polyOfCoeffs c₂ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin d))
      (fun _ _ _ _ heq => emb.injective heq) hdeg₁ hdeg₂ fun j _ => congrFun h j
  have hsub : ((Polynomial.degreeLTEquiv E m).symm c₁) = (Polynomial.degreeLTEquiv E m).symm c₂ :=
    Subtype.ext hpoly
  exact (Polynomial.degreeLTEquiv E m).symm.injective hsub

/-- **Nisan–Wigderson polynomial** `NW_{n, d}` (Definition 1, `def:NW`, `main.tex:160-169`):
given a finite field `E` of size `n` and an injective indexing `emb : Fin d ↪ E`,
`nwPoly K emb = ∑_{deg(f) < d/2} ∏_{j ∈ Fin d} X_{(j, f(emb j))}`, where `deg(f) < d / 2` in `ℝ`
is equivalently `f.degree < ((d + 1) / 2 : ℕ)`. -/
noncomputable def nwPoly (K : Type*) [CommSemiring K] {E : Type*} [Field E] [Fintype E]
    {d : ℕ} (emb : Fin d ↪ E) : MvPolynomial (Fin d × E) K :=
  ∑ c : Fin ((d + 1) / 2) → E,
    ∏ j : Fin d, MvPolynomial.X (j, (polyOfCoeffs c).eval (emb j))

/-- `nwPoly K emb` is set-multilinear on all `d` blocks (where block `j` is `{j} × E`). -/
theorem isSetMultilinear_nwPoly [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) :
    MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (nwPoly K emb) := by
  refine MvPolynomial.IsSetMultilinear.sum Finset.univ fun c _ => ?_
  have hprod := MvPolynomial.IsSetMultilinear.prod (K := K) (blk := (Prod.fst : Fin d × E → Fin d))
    (s := (Finset.univ : Finset (Fin d))) (T := fun j => {j})
    (fun j₁ _ j₂ _ hne => Finset.disjoint_singleton.mpr hne)
    (fun j _ => MvPolynomial.isSetMultilinear_X Prod.fst (j, (polyOfCoeffs c).eval (emb j)))
  simpa using hprod

/-- The coefficient of a set-multilinear monomial `y : Fin d → E` in `nwPoly K emb` is `1` when
`y` is the evaluation table of a polynomial of degree `< (d + 1) / 2`. -/
theorem coeff_nwPoly_blockMonomial_eq_one [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) (y : Fin d → E)
    (hy : ∃ f : Polynomial E, f.degree < ((d + 1) / 2 : ℕ) ∧ ∀ j, f.eval (emb j) = y j) :
    (nwPoly K emb).coeff (blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ y)) =
      1 := by
  classical
  have hmd : (d + 1) / 2 ≤ d := by omega
  obtain ⟨f, hfdeg, hfeval⟩ := hy
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_polyOfCoeffs hfdeg
  rw [nwPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.prod_X_eq_monomial_blockMonomial_ofProd, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single c₀]
  · rw [ite_eq_left]
    congr 2
    funext j
    rw [hc₀, hfeval j]
  · intro c _ hne
    rw [ite_eq_right]
    intro h
    apply hne
    have h' := BlockChoice.ofProd_injective (blockMonomial_injective _ _ h)
    apply polyOfCoeffs_eval_injective hmd emb
    funext j
    dsimp only
    rw [congrFun h' j, hc₀, hfeval j]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

/-- The coefficient of a set-multilinear monomial `y : Fin d → E` in `nwPoly K emb` is `0` when
no polynomial of degree `< (d + 1) / 2` evaluates to `y`. -/
theorem coeff_nwPoly_blockMonomial_eq_zero [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) (y : Fin d → E)
    (hy : ¬ ∃ f : Polynomial E, f.degree < ((d + 1) / 2 : ℕ) ∧ ∀ j, f.eval (emb j) = y j) :
    (nwPoly K emb).coeff (blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ y)) =
      0 := by
  classical
  rw [nwPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.prod_X_eq_monomial_blockMonomial_ofProd, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [ite_eq_right]
  intro h
  have h' := BlockChoice.ofProd_injective (blockMonomial_injective _ _ h)
  exact hy ⟨polyOfCoeffs c, degree_polyOfCoeffs_lt c, fun j => congrFun h' j⟩

/-- Canonical `Fintype` instance on `GaloisField 2 k`. -/
@[instance_reducible]
noncomputable def galoisField2Fintype (k : ℕ) : Fintype (GaloisField 2 k) :=
  Fintype.ofFinite (GaloisField 2 k)

/-- The cardinality of `GaloisField 2 k` for `k ≥ 1` is `2 ^ k`. -/
theorem card_galoisField2 {k : ℕ} (hk : 1 ≤ k) :
    @Fintype.card (GaloisField 2 k) (galoisField2Fintype k) = 2 ^ k := by
  let _ := galoisField2Fintype k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 k (by omega)

/-- Canonical bijection `GaloisField 2 k ≃ Fin (2 ^ k)` for `k ≥ 1`. -/
noncomputable def galoisField2EquivFin {k : ℕ} (hk : 1 ≤ k) :
    GaloisField 2 k ≃ Fin (2 ^ k) :=
  let _ := galoisField2Fintype k
  (Fintype.equivFin (GaloisField 2 k)).trans (finCongr (card_galoisField2 hk))

/-- Canonical embedding `Fin d ↪ GaloisField 2 k` when `1 ≤ k` and `d ≤ 2 ^ k`. -/
noncomputable def galoisField2Emb {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) :
    Fin d ↪ GaloisField 2 k :=
  (Fin.castLEEmb hd).trans (galoisField2EquivFin hk).symm.toEmbedding

/-- Canonical Nisan–Wigderson polynomial `NW_{2^k, d}` over `K` with variables in
`Fin d × Fin (2 ^ k)`. -/
noncomputable def nwPolyFin (K : Type*) [CommSemiring K] {k d : ℕ} (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) : MvPolynomial (Fin d × Fin (2 ^ k)) K :=
  let _ := galoisField2Fintype k
  MvPolynomial.rename (Equiv.prodCongr (Equiv.refl (Fin d)) (galoisField2EquivFin hk))
    (nwPoly K (galoisField2Emb hk hd))

/-- `nwPolyFin` is set-multilinear on all `d` blocks. -/
theorem isSetMultilinear_nwPolyFin [CommSemiring K] {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) :
    MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (nwPolyFin K hk hd) := by
  classical
  let _ := galoisField2Fintype k
  have hnw := isSetMultilinear_nwPoly (K := K) (galoisField2Emb hk hd)
  intro m hm
  rw [nwPolyFin, MvPolynomial.mem_support_iff] at hm
  let e : Fin d × GaloisField 2 k ≃ Fin d × Fin (2 ^ k) :=
    Equiv.prodCongr (Equiv.refl (Fin d)) (galoisField2EquivFin hk)
  have hmap_cancel : Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) = m := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hpre : (nwPoly K (galoisField2Emb hk hd)).coeff (Finsupp.mapDomain e.symm m) ≠ 0 := by
    rw [← MvPolynomial.coeff_rename_mapDomain (f := e) e.injective, hmap_cancel]
    exact hm
  obtain ⟨x, hx⟩ := hnw _ (MvPolynomial.mem_support_iff.mpr hpre)
  refine ⟨blockChoiceCongr (blk := Prod.fst) (blk' := Prod.fst) e (fun _ => by simp [e])
    Finset.univ x, ?_⟩
  rw [blockMonomial_blockChoiceCongr, hx, hmap_cancel]

/-- Explicit padded Nisan–Wigderson polynomial `P_N` over `N = n ^ 2` variables (`Fin n × Fin n`)
of degree `n` for arbitrary `n ≥ 2`: it places `NW_{n', n'}` (with `n' = 2 ^ ⌊log₂ n⌋`) on the
first `n'` blocks and multiplies by `x_{j, 0}` on the remaining `n - n'` blocks. -/
noncomputable def paddedNwPoly (K : Type*) [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) :
    MvPolynomial (Fin n × Fin n) K :=
  let k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  let emb : Fin (2 ^ k) × Fin (2 ^ k) → Fin n × Fin n :=
    fun p => (Fin.castLE hle p.1, Fin.castLE hle p.2)
  MvPolynomial.rename emb (nwPolyFin K hk le_rfl) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ^ k ≤ j.val),
      MvPolynomial.X (j, (⟨0, by omega⟩ : Fin n))

/-- `paddedNwPoly K n hn` is set-multilinear on all `n` blocks of `Fin n × Fin n`. -/
theorem isSetMultilinear_paddedNwPoly [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) :
    MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (paddedNwPoly K n hn) := by
  classical
  set k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  set S₁ : Finset (Fin n) := Finset.univ.filter fun j => (j : ℕ) < 2 ^ k
  set S₂ : Finset (Fin n) := Finset.univ.filter fun j => 2 ^ k ≤ (j : ℕ)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hemb_inj : Function.Injective (fun p : Fin (2 ^ k) × Fin (2 ^ k) =>
      (Fin.castLE hle p.1, Fin.castLE hle p.2)) := fun p q hpq => by
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    exact Prod.ext (Fin.castLE_injective hle h1) (Fin.castLE_injective hle h2)
  have h1 : MvPolynomial.IsSetMultilinear Prod.fst S₁
      (MvPolynomial.rename (fun p : Fin (2 ^ k) × Fin (2 ^ k) =>
        (Fin.castLE hle p.1, Fin.castLE hle p.2)) (nwPolyFin K hk le_rfl)) := by
    have hnw := isSetMultilinear_nwPolyFin (K := K) hk le_rfl
    intro m hm
    rw [MvPolynomial.support_rename_of_injective hemb_inj] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨x, rfl⟩ := hnw m₀ hm₀
    refine ⟨fun i =>
      let j : Fin (2 ^ k) := ⟨(i : Fin n).1, (Finset.mem_filter.mp i.2).2⟩
      ⟨(Fin.castLE hle (x ⟨j, Finset.mem_univ j⟩).1.1,
        Fin.castLE hle (x ⟨j, Finset.mem_univ j⟩).1.2), by
        have hx := (x ⟨j, Finset.mem_univ j⟩).2
        ext
        simpa [j] using congrArg Fin.val hx⟩, ?_⟩
    rw [blockMonomial, blockMonomial, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single]
    refine Finset.sum_bij (fun i _ => ⟨⟨(i : Fin n).1, (Finset.mem_filter.mp i.2).2⟩,
        Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      ext
      simpa using congrArg (fun t : (Finset.univ : Finset (Fin (2 ^ k))) => t.1.1) hab
    · intro ⟨j, _⟩ _
      refine ⟨⟨Fin.castLE hle j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
        Finset.mem_univ _, ?_⟩
      ext
      rfl
    · intro _ _
      rfl
  have h2 : MvPolynomial.IsSetMultilinear Prod.fst S₂
      (∏ j ∈ S₂, (MvPolynomial.X (j, (⟨0, by omega⟩ : Fin n)) :
        MvPolynomial (Fin n × Fin n) K)) := by
    have hprod := MvPolynomial.IsSetMultilinear.prod (K := K)
      (blk := (Prod.fst : Fin n × Fin n → Fin n))
      (s := S₂) (T := fun j => {j})
      (fun j₁ _ j₂ _ hne => Finset.disjoint_singleton.mpr hne)
      (fun j _ => MvPolynomial.isSetMultilinear_X Prod.fst (j, (⟨0, by omega⟩ : Fin n)))
    simpa using hprod
  have hgoal := h1.mul h2 hdisj
  rw [hunion] at hgoal
  exact hgoal

/-- **Trivial depth-2 (`productDepth ≤ 1`) set-multilinear formula computing `nwPoly`**:
sum over all degree-`< (d+1)/2` polynomials of the product of their `d` variables. -/
noncomputable def nwFormula (K : Type*) [One K] {E : Type*} [Field E] [Fintype E]
    {d : ℕ} (emb : Fin d ↪ E) : SPFormula K (d * Fintype.card E) :=
  let eV : Fin (d * Fintype.card E) ≃ Fin d × E :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin E).symm)
  let eC := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_fun, Fintype.card_fin] :
      Fintype.card (Fin ((d + 1) / 2) → E) = Fintype.card E ^ ((d + 1) / 2))
  SPFormula.add (m := Fintype.card E ^ ((d + 1) / 2)) (fun _ => 1) fun idx =>
    SPFormula.mul fun j : Fin d =>
      .input (eV.symm (j, (polyOfCoeffs (eC.symm idx)).eval (emb j)))

/-- `nwFormula` has product-depth at most `1`. -/
theorem productDepth_nwFormula_le [One K] [Field E] [Fintype E] {d : ℕ} (emb : Fin d ↪ E) :
    (nwFormula K emb).productDepth ≤ 1 := by
  rw [nwFormula, SPFormula.productDepth_add]
  exact Finset.sup_le fun _ _ => by simp

/-- `nwFormula` is syntactically set-multilinear on all `d` blocks. -/
theorem isSetMultilinear_nwFormula [One K] [Field E] [Fintype E] {d : ℕ} (emb : Fin d ↪ E) :
    (nwFormula K emb).IsSetMultilinear
      (fun v => (finProdFinEquiv.symm v).1) Finset.univ := by
  refine .add _ _ _ fun _ => SPFormula.isSetMultilinear_mul_iff.mpr ?_
  refine ⟨fun j => {j}, fun _ _ h => Finset.disjoint_singleton.mpr h, fun j => ?_, by simp⟩
  exact SPFormula.isSetMultilinear_input_iff.mpr (by simp)

/-- `nwFormula` computes `nwPoly K emb` under the canonical variable bijection. -/
theorem rename_polynomial_nwFormula [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) :
    MvPolynomial.rename
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin E).symm))
      (nwFormula K emb).polynomial = nwPoly K emb := by
  rw [nwFormula, SPFormula.polynomial_add, map_sum, nwPoly]
  let eC := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_fun, Fintype.card_fin] :
      Fintype.card (Fin ((d + 1) / 2) → E) = Fintype.card E ^ ((d + 1) / 2))
  refine Fintype.sum_equiv eC.symm _ _ fun idx => ?_
  simp [eC]

/-- Relative rank of `nwPolyFin K hk hd` equals that of `nwPoly K (galoisField2Emb hk hd)`. -/
theorem relRank_nwPolyFin_eq [Field K] {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k)
    (A B : Finset (Fin d)) :
    relRank Prod.fst A B (nwPolyFin K hk hd) =
      let _ := galoisField2Fintype k
      relRank Prod.fst A B (nwPoly K (galoisField2Emb hk hd)) := by
  let _ := galoisField2Fintype k
  rw [nwPolyFin,
    relRank_rename (blk := Prod.fst)
      (Equiv.prodCongr (Equiv.refl (Fin d)) (galoisField2EquivFin hk)) (fun _ => rfl)]

/-- Restricting `paddedNwPoly K n hn` by keeping variables in the first `2 ^ k × 2 ^ k` grid and
setting `(j, 0)` with `j ≥ 2 ^ k` to `1` recovers `nwPolyFin K hk le_rfl`. -/
theorem aeval_paddedNwPoly_restrict [CommSemiring K] {n k : ℕ} (hk : 1 ≤ k) (hle : 2 ^ k ≤ n)
    (hk_eq : k = Nat.log 2 n) (hn : 2 ≤ n)
    (evalMap : Fin n × Fin n → MvPolynomial (Fin (2 ^ k) × Fin (2 ^ k)) K)
    (hkeep : ∀ p : Fin (2 ^ k) × Fin (2 ^ k),
      evalMap (Fin.castLE hle p.1, Fin.castLE hle p.2) = MvPolynomial.X p)
    (hone : ∀ j : Fin n, 2 ^ k ≤ j.val →
      evalMap (j, ⟨0, lt_of_lt_of_le (Nat.two_pow_pos _) hle⟩) = 1) :
    MvPolynomial.aeval evalMap (paddedNwPoly K n hn) = nwPolyFin K hk le_rfl := by
  subst hk_eq
  rw [paddedNwPoly, map_mul, MvPolynomial.aeval_rename, map_prod]
  have hfirst : MvPolynomial.aeval
      (evalMap ∘ fun p : Fin (2 ^ Nat.log 2 n) × Fin (2 ^ Nat.log 2 n) =>
        (Fin.castLE hle p.1, Fin.castLE hle p.2))
      (nwPolyFin K hk le_rfl) = nwPolyFin K hk le_rfl := by
    have hid : (MvPolynomial.aeval
        (evalMap ∘ fun p : Fin (2 ^ Nat.log 2 n) × Fin (2 ^ Nat.log 2 n) =>
          (Fin.castLE hle p.1, Fin.castLE hle p.2)) :
        MvPolynomial (Fin (2 ^ Nat.log 2 n) × Fin (2 ^ Nat.log 2 n)) K →ₐ[K] _) =
        AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun p => ?_
      simp only [AlgHom.id_apply, MvPolynomial.aeval_X, Function.comp_apply]
      exact hkeep p
    rw [hid, AlgHom.id_apply]
  have hsecond : ∏ j ∈ Finset.univ.filter (fun j : Fin n => 2 ^ Nat.log 2 n ≤ j.val),
      MvPolynomial.aeval evalMap
        (MvPolynomial.X (j, (⟨0, by omega⟩ : Fin n)) : MvPolynomial (Fin n × Fin n) K) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [MvPolynomial.aeval_X]
    exact hone j (Finset.mem_filter.mp hj).2
  rw [hfirst, hsecond, mul_one]

/-- Explicit syntactically set-multilinear formula of product-depth `≤ 1` computing
`nwPolyFin K hk hd`. -/
noncomputable def nwPolyFinFormula (K : Type*) [One K] {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) :
    SPFormula K (d * 2 ^ k) :=
  let _ := galoisField2Fintype k
  let eC := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_fun, Fintype.card_fin, card_galoisField2 hk] :
      Fintype.card (Fin ((d + 1) / 2) → GaloisField 2 k) = (2 ^ k) ^ ((d + 1) / 2))
  SPFormula.add (m := (2 ^ k) ^ ((d + 1) / 2)) (fun _ => 1) fun idx =>
    SPFormula.mul fun j : Fin d =>
      .input (finProdFinEquiv
        (j, galoisField2EquivFin hk ((polyOfCoeffs (eC.symm idx)).eval (galoisField2Emb hk hd j))))

/-- `nwPolyFinFormula` is syntactically set-multilinear, has product-depth `≤ 1`, and computes
`nwPolyFin K hk hd`. -/
theorem nwPolyFinFormula_spec [CommSemiring K] {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 ^ k) :
    (nwPolyFinFormula K hk hd).IsSetMultilinear (fun v => (finProdFinEquiv.symm v).1) Finset.univ ∧
      (nwPolyFinFormula K hk hd).productDepth ≤ 1 ∧
      MvPolynomial.rename finProdFinEquiv.symm (nwPolyFinFormula K hk hd).polynomial =
        nwPolyFin K hk hd := by
  let _ := galoisField2Fintype k
  refine ⟨?_, ?_, ?_⟩
  · refine .add _ _ _ fun _ => SPFormula.isSetMultilinear_mul_iff.mpr ?_
    refine ⟨fun j => {j}, fun _ _ h => Finset.disjoint_singleton.mpr h, fun j => ?_, by simp⟩
    exact SPFormula.isSetMultilinear_input_iff.mpr (by simp)
  · rw [nwPolyFinFormula, SPFormula.productDepth_add]
    exact Finset.sup_le fun _ _ => by simp
  · rw [nwPolyFinFormula, SPFormula.polynomial_add, map_sum, nwPolyFin, nwPoly, map_sum]
    let eC := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_fun, Fintype.card_fin, card_galoisField2 hk] :
        Fintype.card (Fin ((d + 1) / 2) → GaloisField 2 k) = (2 ^ k) ^ ((d + 1) / 2))
    refine Fintype.sum_equiv eC.symm _ _ fun idx => ?_
    simp [eC]

/-- Explicit syntactically set-multilinear formula of product-depth `≤ 1` computing
`paddedNwPoly K n hn`. -/
noncomputable def paddedNwPolyFormula (K : Type*) [One K] (n : ℕ) (hn : 2 ≤ n) :
    SPFormula K (n * n) :=
  let k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  let _ := galoisField2Fintype k
  let eC := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_fun, Fintype.card_fin, card_galoisField2 hk] :
      Fintype.card (Fin ((2 ^ k + 1) / 2) → GaloisField 2 k) = (2 ^ k) ^ ((2 ^ k + 1) / 2))
  SPFormula.add (m := (2 ^ k) ^ ((2 ^ k + 1) / 2)) (fun _ => 1) fun idx =>
    SPFormula.mul fun j : Fin n =>
      if hj : j.val < 2 ^ k then
        .input (finProdFinEquiv
          (j, Fin.castLE hle (galoisField2EquivFin hk
            ((polyOfCoeffs (eC.symm idx)).eval (galoisField2Emb hk le_rfl ⟨j.val, hj⟩)))))
      else
        .input (finProdFinEquiv (j, ⟨0, by omega⟩))

/-- `paddedNwPolyFormula` is syntactically set-multilinear, has product-depth `≤ 1`, and computes
`paddedNwPoly K n hn`. -/
theorem paddedNwPolyFormula_spec [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) :
    (paddedNwPolyFormula K n hn).IsSetMultilinear
        (fun v => (finProdFinEquiv.symm v).1) Finset.univ ∧
      (paddedNwPolyFormula K n hn).productDepth ≤ 1 ∧
      MvPolynomial.rename finProdFinEquiv.symm (paddedNwPolyFormula K n hn).polynomial =
        paddedNwPoly K n hn := by
  set k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  let _ := galoisField2Fintype k
  refine ⟨?_, ?_, ?_⟩
  · refine .add _ _ _ fun _ => SPFormula.isSetMultilinear_mul_iff.mpr ?_
    refine ⟨fun j => {j}, fun _ _ h => Finset.disjoint_singleton.mpr h, fun j => ?_, by simp⟩
    split_ifs <;> exact SPFormula.isSetMultilinear_input_iff.mpr (by simp)
  · rw [paddedNwPolyFormula, SPFormula.productDepth_add]
    refine Finset.sup_le fun _ _ => ?_
    rw [SPFormula.productDepth_mul]
    exact Nat.add_le_add_right (Finset.sup_le fun _ _ => by split_ifs <;> simp) 1
  · rw [paddedNwPolyFormula, SPFormula.polynomial_add, map_sum, paddedNwPoly, nwPolyFin, nwPoly,
      map_sum, map_sum, Finset.sum_mul]
    let eC := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_fun, Fintype.card_fin, card_galoisField2 hk] :
        Fintype.card (Fin ((2 ^ k + 1) / 2) → GaloisField 2 k) = (2 ^ k) ^ ((2 ^ k + 1) / 2))
    refine Fintype.sum_equiv eC.symm _ _ fun idx => ?_
    simp only [SPFormula.polynomial_mul, map_one, one_mul, map_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.val < 2 ^ k)]
    congr 1
    · refine Finset.prod_bij (fun (j : Fin n) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ :
        Fin (2 ^ k))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        ext
        exact congrArg (Fin.val : Fin (2 ^ k) → ℕ) hab
      · intro j _
        refine ⟨Fin.castLE hle j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, ?_⟩
        ext
        rfl
      · intro j hj
        have hjlt : j.val < 2 ^ Nat.log 2 n := (Finset.mem_filter.mp hj).2
        simp [hjlt, eC, Fin.castLE]
    · refine Finset.prod_congr ?_ fun j hj => ?_
      · ext j
        simp [k]
      · have hjge : ¬ j.val < 2 ^ Nat.log 2 n := by
          have := (Finset.mem_filter.mp hj).2
          omega
        simp [hjge]

end NisanWigderson

/-! ### Exact Rank Multiplicativity for Kronecker Products and Relative Rank (Claim 1) -/

section KroneckerRank

/-- **Exact rank of a Kronecker product over a field**: `(A ⊗ₖ B).rank = A.rank * B.rank`. -/
theorem rank_kronecker_eq {K l m n p : Type*} [Field K] [Finite l] [Fintype m] [Finite n]
    [Fintype p] (A : Matrix l m K) (B : Matrix n p K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  have := Fintype.ofFinite l
  have := Fintype.ofFinite n
  refine le_antisymm (Matrix.rank_kronecker_le A B) ?_
  obtain ⟨C₁, D₁, hA⟩ := A.exists_eq_mul_rank
  obtain ⟨C₂, D₂, hB⟩ := B.exists_eq_mul_rank
  have hD₁ : D₁.rank = Fintype.card (Fin A.rank) :=
    le_antisymm D₁.rank_le_card_height <| by
      calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
        _ = (C₁ * D₁).rank := congrArg Matrix.rank hA
        _ ≤ D₁.rank := Matrix.rank_mul_le_right C₁ D₁
  have hC₁ : C₁ᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm C₁.rank_le_card_width ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (C₁ * D₁).rank := congrArg Matrix.rank hA
      _ ≤ C₁.rank := Matrix.rank_mul_le_left C₁ D₁
  have hD₂ : D₂.rank = Fintype.card (Fin B.rank) :=
    le_antisymm D₂.rank_le_card_height <| by
      calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
        _ = (C₂ * D₂).rank := congrArg Matrix.rank hB
        _ ≤ D₂.rank := Matrix.rank_mul_le_right C₂ D₂
  have hC₂ : C₂ᵀ.rank = Fintype.card (Fin B.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm C₂.rank_le_card_width ?_
    calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
      _ = (C₂ * D₂).rank := congrArg Matrix.rank hB
      _ ≤ C₂.rank := Matrix.rank_mul_le_left C₂ D₂
  obtain ⟨F₁, hF₁⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hD₁
  obtain ⟨E₁, hE₁⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hC₁
  obtain ⟨F₂, hF₂⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hD₂
  obtain ⟨E₂, hE₂⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hC₂
  have hE₁' : E₁ᵀ * C₁ = 1 := by
    rw [← Matrix.transpose_transpose C₁, ← Matrix.transpose_mul, hE₁, Matrix.transpose_one]
  have hE₂' : E₂ᵀ * C₂ = 1 := by
    rw [← Matrix.transpose_transpose C₂, ← Matrix.transpose_mul, hE₂, Matrix.transpose_one]
  have hA1 : E₁ᵀ * A * F₁ = 1 := by
    calc E₁ᵀ * A * F₁ = E₁ᵀ * (C₁ * D₁) * F₁ := congrArg (fun M => E₁ᵀ * M * F₁) hA
      _ = (E₁ᵀ * C₁) * D₁ * F₁ := by rw [← Matrix.mul_assoc E₁ᵀ]
      _ = D₁ * F₁ := by rw [hE₁', Matrix.one_mul]
      _ = 1 := hF₁
  have hB1 : E₂ᵀ * B * F₂ = 1 := by
    calc E₂ᵀ * B * F₂ = E₂ᵀ * (C₂ * D₂) * F₂ := congrArg (fun M => E₂ᵀ * M * F₂) hB
      _ = (E₂ᵀ * C₂) * D₂ * F₂ := by rw [← Matrix.mul_assoc E₂ᵀ]
      _ = D₂ * F₂ := by rw [hE₂', Matrix.one_mul]
      _ = 1 := hF₂
  have hone : (E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B) * (F₁ ⊗ₖ F₂) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA1, hB1,
      Matrix.one_kronecker_one]
  calc A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) := by simp
    _ = (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K).rank := by
        rw [Matrix.rank_one]
    _ = ((E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B) * (F₁ ⊗ₖ F₂)).rank := by rw [hone]
    _ ≤ ((E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- Equivalence splitting `BlockChoice blk A` into
`BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T)` when `S` and `T` are disjoint and cover `A`. -/
def blockChoiceSplitEquiv {σ : Type*} {d : ℕ} {blk : σ → Fin d} {A S T : Finset (Fin d)}
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) :
    BlockChoice blk A ≃ BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T) where
  toFun r :=
    (BlockChoice.restrict Finset.inter_subset_left r,
      BlockChoice.restrict Finset.inter_subset_left r)
  invFun p i :=
    if h : (i : Fin d) ∈ S then p.1 ⟨i, Finset.mem_inter.mpr ⟨i.2, h⟩⟩
    else p.2 ⟨i, Finset.mem_inter.mpr ⟨i.2, (Finset.mem_union.mp (hA i.2)).resolve_left h⟩⟩
  left_inv r := by
    funext i
    by_cases h : (i : Fin d) ∈ S
    · simp [h, BlockChoice.restrict]
    · simp [h, BlockChoice.restrict]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext i
    · have hiS : (i : Fin d) ∈ S := (Finset.mem_inter.mp i.2).2
      simp [BlockChoice.restrict, hiS]
    · have hiT : (i : Fin d) ∈ T := (Finset.mem_inter.mp i.2).2
      have hiS : (i : Fin d) ∉ S := Finset.disjoint_right.mp hST hiT
      simp [BlockChoice.restrict, hiS]

/-- **Exact rank multiplicativity, binary case**: for set-multilinear polynomials on disjoint
block sets covering `A` and `B`, the rank of the product's relative-rank matrix is the product
of the ranks of the factors' matrices. -/
theorem rank_relMatrix_mul_eq {σ K : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : MvPolynomial.IsSetMultilinear blk S f) (hg : MvPolynomial.IsSetMultilinear blk T g)
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    (relMatrix blk A B (f * g)).rank =
      (relMatrix blk (A ∩ S) (B ∩ S) f).rank * (relMatrix blk (A ∩ T) (B ∩ T) g).rank := by
  classical
  have hmat : relMatrix blk A B (f * g) =
      (relMatrix blk (A ∩ S) (B ∩ S) f ⊗ₖ relMatrix blk (A ∩ T) (B ∩ T) g).submatrix
        (blockChoiceSplitEquiv hST hA) (blockChoiceSplitEquiv hST hB) :=
    relMatrix_mul hf hg hST hA hB
  rw [hmat, Matrix.rank_submatrix, rank_kronecker_eq]

/-- **Exact relative-rank multiplicativity, binary case** (Claim 1(3), `clm:rk-props`). -/
theorem relRank_mul_eq {σ K : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : MvPolynomial.IsSetMultilinear blk S f) (hg : MvPolynomial.IsSetMultilinear blk T g)
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    relRank blk A B (f * g) =
      relRank blk (A ∩ S) (B ∩ S) f * relRank blk (A ∩ T) (B ∩ T) g := by
  rw [relRank, relRank, relRank, div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _),
    rank_relMatrix_mul_eq hf hg hST hA hB, Nat.cast_mul]
  congr 2
  rw [card_blockChoice_inter_mul blk hST hA, card_blockChoice_inter_mul blk hST hB]
  push_cast
  ring

/-- **Exact relative-rank multiplicativity for finite products** (Claim 1(3), `clm:rk-props`,
`main.tex:202-205`). -/
theorem relRank_prod_eq {σ K ι : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B : Finset (Fin d)} (s : Finset ι) {f : ι → MvPolynomial σ K}
    {T : ι → Finset (Fin d)} (hT : (s : Set ι).PairwiseDisjoint T)
    (hf : ∀ i ∈ s, MvPolynomial.IsSetMultilinear blk (T i) (f i))
    (hA : A ⊆ s.biUnion T) (hB : B ⊆ s.biUnion T) :
    relRank blk A B (∏ i ∈ s, f i) = ∏ i ∈ s, relRank blk (A ∩ T i) (B ∩ T i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hA hB
    subst hA; subst hB
    have hcard : Fintype.card (BlockChoice blk (∅ : Finset (Fin d))) = 1 := by simp
    have hmat : relMatrix blk (∅ : Finset (Fin d)) ∅ (1 : MvPolynomial σ K) = 1 := by
      ext r c
      have hrc : r = c := Subsingleton.elim r c
      subst hrc
      have hm : blockMonomial blk (∅ : Finset (Fin d)) r = 0 := by
        simp [blockMonomial]
      simp [relMatrix_apply, hm]
    rw [relRank, hmat, Matrix.rank_one, hcard]
    norm_num
  | insert a s ha ih =>
    have hT' : (s : Set ι).PairwiseDisjoint T :=
      hT.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hf' : ∀ i ∈ s, MvPolynomial.IsSetMultilinear blk (T i) (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (T a) (s.biUnion T) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hT
        (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Finset.biUnion_insert] at hA hB
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      relRank_mul_eq (hf a (Finset.mem_insert_self a s))
        (MvPolynomial.IsSetMultilinear.prod s hT' hf') hdisj hA hB,
      ih hT' hf' Finset.inter_subset_right Finset.inter_subset_right]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsub : T i ⊆ s.biUnion T := Finset.subset_biUnion_of_mem T hi
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 hsub, Finset.inter_assoc,
      Finset.inter_eq_right.2 hsub]

/-- **Claim 1 (`clm:rk-props`, `main.tex:198-207`)**: the three properties of the relative rank
measure for a word `w` with block sizes `2 ^ |w_i|`:
1. (Imbalance) `relrk_w(f) ≤ 2 ^ (-|w_[d]| / 2)`.
2. (Sub-additivity) `relrk_w(f + g) ≤ relrk_w(f) + relrk_w(g)`.
3. (Multiplicativity) `relrk_w(∏_{i ∈ s} f_i) = ∏_{i ∈ s} relrk_{w|_{T_i}}(f_i)` for any
   partition `(T_i)_{i ∈ s}` of `[d]`. -/
theorem claim_relRank_properties {σ K : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    (w : Fin d → ℤ) (hblk : ∀ i, Fintype.card {x : σ // blk x = i} = 2 ^ (w i).natAbs) :
    (∀ f : MvPolynomial σ K,
      relRank blk (wordPos w) (wordNeg w) f ≤ 2 ^ (-(|∑ i, (w i : ℝ)| / 2))) ∧
    (∀ f g : MvPolynomial σ K,
      relRank blk (wordPos w) (wordNeg w) (f + g) ≤
        relRank blk (wordPos w) (wordNeg w) f + relRank blk (wordPos w) (wordNeg w) g) ∧
    (∀ (t : ℕ) (T : Fin t → Finset (Fin d)) (f : Fin t → MvPolynomial σ K),
      Pairwise (Disjoint on T) → Finset.univ.biUnion T = Finset.univ →
      (∀ i, MvPolynomial.IsSetMultilinear blk (T i) (f i)) →
      relRank blk (wordPos w) (wordNeg w) (∏ i, f i) =
        ∏ i, relRank blk (wordPos w ∩ T i) (wordNeg w ∩ T i) (f i)) := by
  refine ⟨fun f => ?_, fun f g => relRank_add_le blk _ _ f g, fun t T f hT hU hf => ?_⟩
  · simpa [Finset.inter_univ] using relRank_le_two_rpow_abs_sum w hblk Finset.univ f
  · exact relRank_prod_eq Finset.univ (hT.set_pairwise _) (fun i _ => hf i)
      (hU.symm ▸ Finset.subset_univ _) (hU.symm ▸ Finset.subset_univ _)

end KroneckerRank

/-! ### Semantic Set-Multilinearity and Normalization (`main.tex:61-62`) -/

section SemanticNormalization

variable {K : Type*} {N d : ℕ}

/-- **Semantic set-multilinearity** (`main.tex:61-62`): an unbounded fan-in algebraic formula is
semantically set-multilinear with respect to `blk : Fin N → Fin d` if every internal gate computes
a polynomial that is set-multilinear on some subset of the blocks. -/
def IsSemSetMultilinear [CommSemiring K] (blk : Fin N → Fin d) : SPFormula K N → Prop
  | .input _ => True
  | .gate op args =>
      (∃ S : Finset (Fin d),
        MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (Formula.gate op args)))
      ∧ ∀ j, IsSemSetMultilinear blk (args j)

/-- Every syntactically set-multilinear formula is semantically set-multilinear. -/
theorem isSemSetMultilinear_of_isSetMultilinear [CommSemiring K] {blk : Fin N → Fin d}
    {F : SPFormula K N} {S : Finset (Fin d)} (h : F.IsSetMultilinear blk S) :
    IsSemSetMultilinear blk F := by
  induction h with
  | input _ => exact trivial
  | const a => exact ⟨⟨∅, isSetMultilinear_C blk a⟩, fun j => j.elim0⟩
  | add c F S hF ih =>
    refine ⟨⟨S, (SPFormula.IsSetMultilinear.add c F S hF).isSetMultilinear_polynomial⟩, ih⟩
  | mul F T hT hF ih =>
    refine ⟨⟨Finset.univ.biUnion T,
      (SPFormula.IsSetMultilinear.mul F T hT hF).isSetMultilinear_polynomial⟩, ih⟩

/-- Helper: two block sets on which a nonzero polynomial is set-multilinear must coincide. -/
private theorem blockSet_eq_of_isSetMultilinear_ne_zero [CommSemiring K] {σ : Type*}
    {blk : σ → Fin d} {S₁ S₂ : Finset (Fin d)} {f : MvPolynomial σ K}
    (hf : f ≠ 0) (h₁ : MvPolynomial.IsSetMultilinear blk S₁ f)
    (h₂ : MvPolynomial.IsSetMultilinear blk S₂ f) : S₁ = S₂ := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
  have hm₁ : m.mapDomain blk = ∑ i ∈ S₁, Finsupp.single i 1 :=
    (MvPolynomial.mem_range_blockMonomial_iff (blk := blk) (S := S₁)).mp (h₁ m hm)
  have hm₂ : m.mapDomain blk = ∑ i ∈ S₂, Finsupp.single i 1 :=
    (MvPolynomial.mem_range_blockMonomial_iff (blk := blk) (S := S₂)).mp (h₂ m hm)
  ext i
  have hval := DFunLike.congr_fun (hm₁.symm.trans hm₂) i
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hval
  by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂ <;> simp_all

/-- Helper: if nonzero polynomials `f j` are set-multilinear on `T j` over an integral domain and
their product is set-multilinear on `S`, then `T` is pairwise disjoint with union `S`. -/
private theorem pairwiseDisjoint_and_biUnion_of_prod_isSetMultilinear [CommRing K] [IsDomain K]
    {σ : Type*} {blk : σ → Fin d} {m : ℕ} {T : Fin m → Finset (Fin d)}
    {f : Fin m → MvPolynomial σ K} {S : Finset (Fin d)}
    (hne : ∀ j, f j ≠ 0) (hT : ∀ j, MvPolynomial.IsSetMultilinear blk (T j) (f j))
    (hprod : MvPolynomial.IsSetMultilinear blk S (∏ j, f j)) :
    Pairwise (Disjoint on T) ∧ S = Finset.univ.biUnion T := by
  classical
  have hprod_ne : (∏ j, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have hwh_j : ∀ j, (f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ i ∈ T j, Finsupp.single i 1) :=
    fun j => (MvPolynomial.isSetMultilinear_iff_isWeightedHomogeneous (blk := blk)).mp (hT j)
  have hwh_prod : (∏ j, f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ j, ∑ i ∈ T j, Finsupp.single i 1) :=
    MvPolynomial.IsWeightedHomogeneous.prod Finset.univ f _ fun j _ => hwh_j j
  have hwh_S : (∏ j, f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ i ∈ S, Finsupp.single i 1) :=
    (MvPolynomial.isSetMultilinear_iff_isWeightedHomogeneous (blk := blk)).mp hprod
  obtain ⟨mon, hmon⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have h1 := hwh_S (MvPolynomial.mem_support_iff.mp hmon)
  have h2 := hwh_prod (MvPolynomial.mem_support_iff.mp hmon)
  have heq : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) = ∑ j, ∑ i ∈ T j, Finsupp.single i 1 :=
    h1.symm.trans h2
  have hpt : ∀ i : Fin d, (if i ∈ S then (1 : ℕ) else 0) =
      ∑ j : Fin m, if i ∈ T j then 1 else 0 := fun i => by
    have := DFunLike.congr_fun heq i
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
  constructor
  · intro j₁ j₂ hne_j
    change Disjoint (T j₁) (T j₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hsum := hpt i
    have hge : 2 ≤ ∑ j : Fin m, if i ∈ T j then 1 else 0 := by
      have hpair : ({j₁, j₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun j => if i ∈ T j then 1 else 0) hpair
      rw [Finset.sum_pair hne_j, ite_eq_left hi₁, ite_eq_left hi₂] at hle
      exact hle
    by_cases hiS : i ∈ S
    · rw [ite_eq_left hiS] at hsum; omega
    · rw [ite_eq_right hiS] at hsum; omega
  · ext i
    have hsum := hpt i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hiS
      rw [ite_eq_left hiS] at hsum
      by_contra hall
      push Not at hall
      have hzero : (∑ j : Fin m, if i ∈ T j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (hall j)
      omega
    · rintro ⟨j₀, hj₀⟩
      by_contra hiS
      rw [ite_eq_right hiS] at hsum
      have hpos : 1 ≤ ∑ j : Fin m, if i ∈ T j then 1 else 0 := by
        have hle := Finset.single_le_sum (f := fun j => if i ∈ T j then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
      omega

/-- **Semantic-to-syntactic normalization for set-multilinear formulas**: over any field (in fact
any integral domain), every semantically set-multilinear `SPFormula` computing a polynomial
set-multilinear on `S` can be transformed into a syntactically set-multilinear `SPFormula` on `S`
computing the same polynomial without increasing `nodeCount`, `leafSize`, or `productDepth`. -/
theorem exists_isSetMultilinear_of_isSemSetMultilinear [CommRing K] [IsDomain K]
    {blk : Fin N → Fin d} {F : SPFormula K N} {S : Finset (Fin d)}
    (hsem : IsSemSetMultilinear blk F)
    (hS : MvPolynomial.IsSetMultilinear blk S F.polynomial) :
    ∃ F' : SPFormula K N,
      F'.IsSetMultilinear blk S ∧
      F'.polynomial = F.polynomial ∧
      F'.nodeCount ≤ F.nodeCount ∧
      F'.leafSize ≤ F.leafSize ∧
      F'.productDepth ≤ F.productDepth := by
  classical
  induction F generalizing S with
  | input i =>
    have hne : (MvPolynomial.X i : MvPolynomial (Fin N) K) ≠ 0 := MvPolynomial.X_ne_zero i
    have hSeq : S = {blk i} :=
      blockSet_eq_of_isSetMultilinear_ne_zero hne hS (MvPolynomial.isSetMultilinear_X blk i)
    subst hSeq
    exact ⟨.input i, .input i, rfl, le_rfl, le_rfl, le_rfl⟩
  | gate op args ih =>
    by_cases hzero : SPFormula.polynomial (Formula.gate op args) = 0
    · refine ⟨SPFormula.zero, SPFormula.isSetMultilinear_zero S,
        SPFormula.polynomial_zero.trans hzero.symm, ?_, ?_, ?_⟩
      · rw [SPFormula.nodeCount_zero]
        exact Formula.nodeCount_pos _
      · simp [SPFormula.zero, Formula.leafSize_gate]
      · rw [SPFormula.productDepth_zero]
        exact Nat.zero_le _
    · cases op with
      | const a =>
        have hSeq : S = ∅ :=
          blockSet_eq_of_isSetMultilinear_ne_zero hzero hS (MvPolynomial.isSetMultilinear_C blk a)
        subst hSeq
        have heq : Formula.gate (SigmaPiOp.const a) args = SPFormula.const a := by
          congr 1
          exact Subsingleton.elim args Fin.elim0
        rw [heq]
        exact ⟨SPFormula.const a, .const a, rfl, le_rfl, le_rfl, le_rfl⟩
      | add m c =>
        have hargs_sem : ∀ j, IsSemSetMultilinear blk (args j) := hsem.2
        set J : Finset (Fin m) :=
          Finset.univ.filter fun j =>
            SPFormula.polynomial (args j) ≠ 0 ∧
              MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (args j))
        have hchild : ∀ j : J,
            ∃ G : SPFormula K N,
              G.IsSetMultilinear blk S ∧
              G.polynomial = SPFormula.polynomial (args j.1) ∧
              G.nodeCount ≤ (args j.1).nodeCount ∧
              G.leafSize ≤ (args j.1).leafSize ∧
              G.productDepth ≤ SPFormula.productDepth (args j.1) := fun j =>
          ih j.1 (hargs_sem j.1) (Finset.mem_filter.mp j.2).2.2
        choose G hGsm hGpoly hGnode hGleaf hGdepth using hchild
        let eJ := J.equivFin
        let F' : SPFormula K N :=
          SPFormula.add (fun r : Fin J.card => c (eJ.symm r).1) fun r => G (eJ.symm r)
        refine ⟨F', .add _ _ S fun r => hGsm (eJ.symm r), ?_, ?_, ?_, ?_⟩
        · have hproj : smProj blk S (SPFormula.polynomial (Formula.gate (SigmaPiOp.add m c) args)) =
              SPFormula.polynomial (Formula.gate (SigmaPiOp.add m c) args) :=
            MvPolynomial.smProj_eq_self_iff.mpr hS
          rw [← hproj]
          change (∑ r : Fin J.card,
              MvPolynomial.C (c (eJ.symm r).1) * (G (eJ.symm r)).polynomial) =
            smProj blk S (∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j))
          rw [map_sum]
          have hterm : ∀ j : Fin m,
              smProj blk S (MvPolynomial.C (c j) * SPFormula.polynomial (args j)) =
                if j ∈ J then MvPolynomial.C (c j) * SPFormula.polynomial (args j) else 0 :=
            fun j => by
              rw [MvPolynomial.C_mul', map_smul]
              by_cases hj : j ∈ J
              · rw [ite_eq_left hj,
                  MvPolynomial.smProj_eq_self_iff.mpr (Finset.mem_filter.mp hj).2.2]
              · rw [ite_eq_right hj]
                by_cases hj0 : SPFormula.polynomial (args j) = 0
                · simp [hj0]
                · have hnotS : ¬ MvPolynomial.IsSetMultilinear blk S
                      (SPFormula.polynomial (args j)) := by
                    intro hsmS
                    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hsmS⟩)
                  have hexT : ∃ T, MvPolynomial.IsSetMultilinear blk T
                      (SPFormula.polynomial (args j)) := by
                    cases hgj : args j with
                    | input v => exact ⟨{blk v}, MvPolynomial.isSetMultilinear_X blk v⟩
                    | gate op' args' =>
                      have := hargs_sem j
                      rw [hgj] at this
                      exact this.1
                  obtain ⟨T, hT⟩ := hexT
                  have hneST : S ≠ T := by
                    rintro rfl
                    exact hnotS hT
                  rw [hT.smProj_eq_zero hneST, smul_zero]
          simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← Finset.sum_coe_sort J (fun j =>
            MvPolynomial.C (c j) * SPFormula.polynomial (args j))]
          refine Fintype.sum_equiv eJ.symm _ _ fun r => ?_
          rw [hGpoly]
        · rw [Formula.nodeCount_gate, Formula.nodeCount_gate]
          refine Nat.add_le_add_right ?_ 1
          calc ∑ r : Fin J.card, (G (eJ.symm r)).nodeCount
              ≤ ∑ r : Fin J.card, (args (eJ.symm r).1).nodeCount :=
                Finset.sum_le_sum fun r _ => hGnode (eJ.symm r)
            _ = ∑ j ∈ J, (args j).nodeCount := by
                rw [← Finset.sum_coe_sort J (fun j => (args j).nodeCount)]
                exact Fintype.sum_equiv eJ.symm _ _ fun _ => rfl
            _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ J)
        · rw [Formula.leafSize_gate, Formula.leafSize_gate]
          calc ∑ r : Fin J.card, (G (eJ.symm r)).leafSize
              ≤ ∑ r : Fin J.card, (args (eJ.symm r).1).leafSize :=
                Finset.sum_le_sum fun r _ => hGleaf (eJ.symm r)
            _ = ∑ j ∈ J, (args j).leafSize := by
                rw [← Finset.sum_coe_sort J (fun j => (args j).leafSize)]
                exact Fintype.sum_equiv eJ.symm _ _ fun _ => rfl
            _ ≤ ∑ j : Fin m, (args j).leafSize :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ J)
        · rw [SPFormula.productDepth_add, SPFormula.productDepth_add]
          refine Finset.sup_le fun r _ => ?_
          exact (hGdepth (eJ.symm r)).trans
            (Finset.le_sup (f := fun j => SPFormula.productDepth (args j))
              (Finset.mem_univ (eJ.symm r).1))
      | mul m =>
        have hargs_sem : ∀ j, IsSemSetMultilinear blk (args j) := hsem.2
        have hargs_ne : ∀ j : Fin m, SPFormula.polynomial (args j) ≠ 0 := by
          intro j hj
          apply hzero
          change ∏ i : Fin m, SPFormula.polynomial (args i) = 0
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj
        have hexT : ∀ j : Fin m,
            ∃ T, MvPolynomial.IsSetMultilinear blk T (SPFormula.polynomial (args j)) := by
          intro j
          cases hgj : args j with
          | input v => exact ⟨{blk v}, MvPolynomial.isSetMultilinear_X blk v⟩
          | gate op' args' =>
            have := hargs_sem j
            rw [hgj] at this
            exact this.1
        choose T hT using hexT
        obtain ⟨hdisj, hSU⟩ :=
          pairwiseDisjoint_and_biUnion_of_prod_isSetMultilinear hargs_ne hT hS
        have hchild : ∀ j : Fin m,
            ∃ G : SPFormula K N,
              G.IsSetMultilinear blk (T j) ∧
              G.polynomial = SPFormula.polynomial (args j) ∧
              G.nodeCount ≤ (args j).nodeCount ∧
              G.leafSize ≤ (args j).leafSize ∧
              G.productDepth ≤ SPFormula.productDepth (args j) :=
          fun j => ih j (hargs_sem j) (hT j)
        choose G hGsm hGpoly hGnode hGleaf hGdepth using hchild
        refine ⟨SPFormula.mul G, hSU ▸ SPFormula.IsSetMultilinear.mul G T hdisj hGsm, ?_, ?_,
          ?_, ?_⟩
        · simp [hGpoly]
        · rw [Formula.nodeCount_gate, Formula.nodeCount_gate]
          exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hGnode j) 1
        · rw [Formula.leafSize_gate, Formula.leafSize_gate]
          exact Finset.sum_le_sum fun j _ => hGleaf j
        · rw [SPFormula.productDepth_mul, SPFormula.productDepth_mul]
          exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => hGdepth j) 1

end SemanticNormalization

/-! ### Uniform Sign-Word Probability and Binomial Bounds -/

section UniformSignProb

/-- Map a Boolean sign to `±1 : ℤ` (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Map a Boolean sign vector `σ : Fin d → Bool` to a symmetric word `w ∈ {k, -k}^d`. -/
def wordOfSign (k : ℕ) {d : ℕ} (σ : Fin d → Bool) : Fin d → ℤ :=
  fun i => if σ i then (k : ℤ) else -(k : ℤ)

/-- Every real-cast entry of `wordOfSign k σ` has absolute value `k`. -/
theorem abs_wordOfSign_eq (k : ℕ) {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    |(wordOfSign k σ i : ℝ)| = (k : ℝ) := by
  cases h : σ i <;> simp [wordOfSign, h]

/-- Every entry of `wordOfSign k σ` equals `k * signVal (σ i)`. -/
theorem wordOfSign_eq_mul_signVal (k : ℕ) {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    wordOfSign k σ i = (k : ℤ) * signVal (σ i) := by
  cases h : σ i <;> simp [wordOfSign, signVal, h]

/-- The positive blocks of `wordOfSign k σ` for `k ≥ 1` are `{i | σ i = true}`. -/
theorem wordPos_wordOfSign {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    wordPos (wordOfSign k σ) = Finset.univ.filter (fun i => σ i = true) := by
  ext i
  cases h : σ i
  · simp [wordPos, wordOfSign, h]; omega
  · simp [wordPos, wordOfSign, h]

/-- The negative blocks of `wordOfSign k σ` for `k ≥ 1` are `{i | σ i = false}`. -/
theorem wordNeg_wordOfSign {k d : ℕ} (hk : 1 ≤ k) (σ : Fin d → Bool) :
    wordNeg (wordOfSign k σ) = Finset.univ.filter (fun i => σ i = false) := by
  ext i
  cases h : σ i
  · simp [wordNeg, wordOfSign, h]; omega
  · simp [wordNeg, wordOfSign, h]

/-- Every entry of `wordOfSign k σ` has absolute value `k`. -/
theorem natAbs_wordOfSign (k : ℕ) {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    (wordOfSign k σ i).natAbs = k := by
  cases h : σ i <;> simp [wordOfSign, h]

/-- Uniform probability of an event `P` over `σ : Fin d → Bool` (equivalently `w ~ {-1, 1}^d`). -/
noncomputable def probUniform {d : ℕ} (P : (Fin d → Bool) → Prop) : ℝ :=
  ((@Finset.filter (Fin d → Bool) P (Classical.decPred P) Finset.univ).card : ℝ) / (2 : ℝ) ^ d

/-- Rewrite `probUniform P` using any `DecidablePred P` instance. -/
theorem probUniform_eq_card_div {d : ℕ} (P : (Fin d → Bool) → Prop) [DecidablePred P] :
    probUniform P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ d := by
  unfold probUniform
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Uniform probability is nonnegative. -/
theorem probUniform_nonneg {d : ℕ} (P : (Fin d → Bool) → Prop) : 0 ≤ probUniform P := by
  unfold probUniform
  positivity

/-- Uniform probability is at most `1`. -/
theorem probUniform_le_one {d : ℕ} (P : (Fin d → Bool) → Prop) : probUniform P ≤ 1 := by
  classical
  rw [probUniform_eq_card_div, div_le_one (by positivity)]
  have hcard : (Finset.univ.filter P).card ≤ Fintype.card (Fin d → Bool) :=
    Finset.card_le_univ _
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- Uniform probability is monotone under implication. -/
theorem probUniform_mono {d : ℕ} {P Q : (Fin d → Bool) → Prop} (h : ∀ σ, P σ → Q σ) :
    probUniform P ≤ probUniform Q := by
  classical
  rw [probUniform_eq_card_div P, probUniform_eq_card_div Q]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun σ hσ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h σ (Finset.mem_filter.mp hσ).2⟩

/-- Complement law for uniform probability. -/
theorem probUniform_not {d : ℕ} (P : (Fin d → Bool) → Prop) :
    probUniform (fun σ => ¬ P σ) = 1 - probUniform P := by
  classical
  rw [probUniform_eq_card_div P, probUniform_eq_card_div (fun σ => ¬ P σ)]
  have hadd : (Finset.univ.filter P).card + (Finset.univ.filter fun σ => ¬ P σ).card = 2 ^ d := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hR : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter fun σ => ¬ P σ).card : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast hadd
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hR, div_self hpos.ne']

/-- Finite union bound for uniform probability. -/
theorem probUniform_exists_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin d → Bool) → Prop) :
    probUniform (fun σ => ∃ i ∈ s, P i σ) ≤ ∑ i ∈ s, probUniform (P i) := by
  classical
  rw [probUniform_eq_card_div]
  simp_rw [probUniform_eq_card_div]
  rw [← Finset.sum_div]
  gcongr
  have hsub : (Finset.univ.filter fun σ => ∃ i ∈ s, P i σ) ⊆
      s.biUnion fun i => Finset.univ.filter (P i) := by
    intro σ hσ
    obtain ⟨i, hi, hP⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- If `probUniform (¬ P) < probUniform Q`, then `P` and `Q` hold simultaneously for some `σ`. -/
theorem exists_and_of_probUniform_lt {d : ℕ} {P Q : (Fin d → Bool) → Prop}
    (h : probUniform (fun σ => ¬ P σ) < probUniform Q) : ∃ σ, P σ ∧ Q σ := by
  classical
  by_contra hall
  push Not at hall
  have hle : probUniform Q ≤ probUniform (fun σ => ¬ P σ) :=
    probUniform_mono fun σ hQ hP => hall σ hP hQ
  linarith

/-- Uniform probability on pairwise disjoint block subsets factors as a product (independence). -/
theorem probUniform_disjoint_pi {d m : ℕ} {S : Fin m → Finset (Fin d)}
    (hS : Pairwise (Disjoint on S)) (P : ∀ j : Fin m, (S j → Bool) → Prop) :
    probUniform (fun σ => ∀ j : Fin m, P j (fun i => σ i.1)) =
      ∏ j : Fin m, probUniform (fun σ => P j (fun i => σ i.1)) := by
  classical
  set U : Finset (Fin d) := Finset.univ.biUnion S
  have hcardU : U.card = ∑ j : Fin m, (S j).card := Finset.card_biUnion (hS.set_pairwise _)
  have hcount : ∀ (T : Finset (Fin d)) (Q : (T → Bool) → Prop),
      Fintype.card {σ : Fin d → Bool // Q (fun i => σ i.1)} =
        Fintype.card {p : T → Bool // Q p} * 2 ^ (d - T.card) := fun T Q => by
    let e : {σ : Fin d → Bool // Q (fun i => σ i.1)} ≃
        {p : T → Bool // Q p} × ((Tᶜ : Finset (Fin d)) → Bool) :=
      { toFun := fun σ => (⟨fun i => σ.1 i.1, σ.2⟩, fun i => σ.1 i.1)
        invFun := fun p =>
          ⟨fun i => if h : i ∈ T then p.1.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩, by
            have harg : (fun i : T =>
                if h : i.1 ∈ T then p.1.1 ⟨i.1, h⟩ else p.2 ⟨i.1, Finset.mem_compl.mpr h⟩) =
                p.1.1 := funext fun i => dite_eq_left i.2
            rw [harg]
            exact p.1.2⟩
        left_inv := fun σ => Subtype.ext <| funext fun i => by
          by_cases h : i ∈ T <;> simp [h]
        right_inv := fun ⟨⟨p₁, hp₁⟩, p₂⟩ => Prod.ext
          (Subtype.ext <| funext fun i => dite_eq_left i.2)
          (funext fun i => dite_eq_right (Finset.mem_compl.mp i.2)) }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hex : ∀ i ∈ U, ∃ j : Fin m, i ∈ S j ∧ ∀ j' : Fin m, i ∈ S j' → j' = j := fun i hi => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hi
    refine ⟨j, hj, fun j' hj' => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hS hne) hj' hj
  have hbijAll : Fintype.card {σ : Fin d → Bool // ∀ j : Fin m, P j (fun i => σ i.1)} =
      (∏ j : Fin m, Fintype.card {p : S j → Bool // P j p}) * 2 ^ (d - U.card) := by
    let eAll : {σ : Fin d → Bool // ∀ j : Fin m, P j (fun i => σ i.1)} ≃
        ((j : Fin m) → {p : S j → Bool // P j p}) × ((Uᶜ : Finset (Fin d)) → Bool) :=
      { toFun := fun σ => (fun j => ⟨fun i => σ.1 i.1, σ.2 j⟩, fun i => σ.1 i.1)
        invFun := fun p =>
          ⟨fun i =>
            if h : i ∈ U then
              let j := (hex i h).choose
              (p.1 j).1 ⟨i, (hex i h).choose_spec.1⟩
            else p.2 ⟨i, Finset.mem_compl.mpr h⟩, fun j => by
            have harg : (fun i : S j =>
                if h : i.1 ∈ U then
                  (p.1 (hex i.1 h).choose).1 ⟨i.1, (hex i.1 h).choose_spec.1⟩
                else p.2 ⟨i.1, Finset.mem_compl.mpr h⟩) = (p.1 j).1 := by
              funext i
              have hiU : i.1 ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, i.2⟩
              have hj : (hex i.1 hiU).choose = j := ((hex i.1 hiU).choose_spec.2 j i.2).symm
              rw [dite_eq_left hiU]
              have hdep : ∀ (j' : Fin m) (hj' : i.1 ∈ S j'), j' = j →
                  (p.1 j').1 ⟨i.1, hj'⟩ = (p.1 j).1 i := by
                rintro _ hj' rfl
                rfl
              exact hdep _ _ hj
            rw [harg]
            exact (p.1 j).2⟩
        left_inv := fun σ => Subtype.ext <| funext fun i => by
          by_cases h : i ∈ U <;> simp [h]
        right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
          (funext fun j => Subtype.ext <| funext fun i => by
            dsimp only
            have hiU : i.1 ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, i.2⟩
            have hj : (hex i.1 hiU).choose = j := ((hex i.1 hiU).choose_spec.2 j i.2).symm
            rw [dite_eq_left hiU]
            have hdep : ∀ (j' : Fin m) (hj' : i.1 ∈ S j'), j' = j →
                (p₁ j').1 ⟨i.1, hj'⟩ = (p₁ j).1 i := by
              rintro _ hj' rfl
              rfl
            exact hdep _ _ hj)
          (funext fun i => by
            dsimp only
            exact dite_eq_right (Finset.mem_compl.mp i.2)) }
    rw [Fintype.card_congr eAll, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [probUniform_eq_card_div, ← Fintype.card_subtype]
  simp_rw [probUniform_eq_card_div, ← Fintype.card_subtype]
  rw [hbijAll]
  have hrhs : ∀ j : Fin m,
      (Fintype.card {σ : Fin d → Bool // P j (fun i => σ i.1)} : ℝ) / (2 : ℝ) ^ d =
        (Fintype.card {p : S j → Bool // P j p} : ℝ) / (2 : ℝ) ^ (S j).card := fun j => by
    rw [hcount (S j) (P j)]
    have hle : (S j).card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
    have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (S j).card * (2 : ℝ) ^ (d - (S j).card) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp
  simp_rw [hrhs]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← hcardU]
  have hleU : U.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
  have hpowU : (2 : ℝ) ^ d = (2 : ℝ) ^ U.card * (2 : ℝ) ^ (d - U.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hleU]
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, hpowU]
  field_simp

/-- Elementary upper bound on central binomial coefficients:
`centralBinom m ^ 2 * (3 * m + 1) ≤ 16 ^ m`. -/
theorem centralBinom_sq_mul_le (m : ℕ) :
    Nat.centralBinom m ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hstep : ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      rw [hrec]
      have hpoly : (2 * (2 * m + 1)) ^ 2 * (3 * (m + 1) + 1) ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) := by
        nlinarith
      calc (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (3 * (m + 1) + 1)
          = (2 * (2 * m + 1)) ^ 2 * (3 * (m + 1) + 1) * Nat.centralBinom m ^ 2 := by ring
        _ ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) * Nat.centralBinom m ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 16 * (m + 1) ^ 2 * (Nat.centralBinom m ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ]; ring
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    rw [mul_pow, mul_assoc] at hstep
    exact Nat.le_of_mul_le_mul_left hstep hpos

/-- Real-valued upper bound on the central binomial probability:
`(centralBinom m : ℝ) / 4 ^ m ≤ 1 / √(3 * m + 1)`. -/
theorem centralBinom_div_four_pow_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m ≤ 1 / √(3 * (m : ℝ) + 1) := by
  have h1 : ((Nat.centralBinom m : ℝ)) ^ 2 * (3 * (m : ℝ) + 1) ≤ (16 : ℝ) ^ m := by
    exact_mod_cast centralBinom_sq_mul_le m
  have h16 : (16 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h16] at h1
  have hden : 0 < √(3 * (m : ℝ) + 1) := by positivity
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h4 hden, one_mul]
  have hsq : ((Nat.centralBinom m : ℝ) * √(3 * (m : ℝ) + 1)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.centralBinom m)) hden.le, h4]

/-- Upper bound on the probability that a uniform `±1` sum on a nonempty subset `S` equals zero:
`Pr[∑_{i ∈ S} signVal (σ i) = 0] ≤ 1 / √|S|`. -/
theorem probUniform_sum_eq_zero_le {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    probUniform (fun σ : Fin d → Bool => ∑ i ∈ S, signVal (σ i) = 0) ≤ 1 / √(S.card : ℝ) := by
  classical
  have hbal : ∀ σ : Fin d → Bool,
      (∑ i ∈ S, signVal (σ i) = 0) ↔ 2 * (S.filter fun i => σ i = true).card = S.card := by
    intro σ
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not S (fun i => σ i = true) (fun i => signVal (σ i))
    have hpos : ∑ i ∈ S.filter (fun i => σ i = true), signVal (σ i) =
        ((S.filter fun i => σ i = true).card : ℤ) := by
      have : ∀ i ∈ S.filter (fun i => σ i = true), signVal (σ i) = 1 := fun i hi => by
        simp [signVal, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg : ∑ i ∈ S.filter (fun i => ¬ σ i = true), signVal (σ i) =
        -((S.filter fun i => ¬ σ i = true).card : ℤ) := by
      have : ∀ i ∈ S.filter (fun i => ¬ σ i = true), signVal (σ i) = -1 := fun i hi => by
        simp [signVal, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hcard := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => σ i = true)
    omega
  by_cases heven : Even S.card
  · obtain ⟨m, hm⟩ := heven
    have hm_pos : 1 ≤ m := by
      have := hS.card_pos
      omega
    have hcard_on_S : (Finset.univ.filter fun τ : S → Bool =>
        (Finset.univ.filter fun i : S => τ i = true).card = m).card = S.card.choose m := by
      have hbij : (Finset.univ.filter fun τ : S → Bool =>
          (Finset.univ.filter fun i : S => τ i = true).card = m).card =
          (S.powersetCard m).card := by
        refine Finset.card_bij (fun τ _ => S.filter fun i => ∃ h : i ∈ S, τ ⟨i, h⟩ = true)
          ?_ ?_ ?_
        · intro τ hτ
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          have hcardτ : (Finset.univ.filter fun i : S => τ i = true).card = m :=
            (Finset.mem_filter.mp hτ).2
          rw [← hcardτ]
          refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨_, hiS, hτi⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτi⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Subtype.val h
          · intro ⟨i, hiS⟩ h
            exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hiS, (Finset.mem_filter.mp h).2⟩, rfl⟩
        · intro τ₁ _ τ₂ _ heq
          funext ⟨i, hiS⟩
          have hmem := Finset.ext_iff.mp heq i
          simp only [Finset.mem_filter, hiS, true_and, exists_true_left] at hmem
          cases h1 : τ₁ ⟨i, hiS⟩ <;> cases h2 : τ₂ ⟨i, hiS⟩ <;> simp_all
        · intro A hA
          rw [Finset.mem_powersetCard] at hA
          refine ⟨fun i => decide (i.1 ∈ A), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            rw [← hA.2]
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi
              exact (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h
              exact Subtype.ext h
            · intro a ha
              exact ⟨⟨a, hA.1 ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
          · ext a
            simp only [Finset.mem_filter, decide_eq_true_eq]
            exact ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨hA.1 ha, hA.1 ha, ha⟩⟩
      rw [hbij, Finset.card_powersetCard]
    have hprob_eq : probUniform (fun σ : Fin d → Bool => ∑ i ∈ S, signVal (σ i) = 0) =
        (S.card.choose m : ℝ) / (2 : ℝ) ^ S.card := by
      have h1 : (fun σ : Fin d → Bool => ∑ i ∈ S, signVal (σ i) = 0) =
          (fun σ : Fin d → Bool =>
            (Finset.univ.filter fun i : S => σ i.1 = true).card = m) := by
        funext σ
        rw [hbal σ, hm]
        have hce : (Finset.univ.filter fun i : S => σ i.1 = true).card =
            (S.filter fun i => σ i = true).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h
            exact Subtype.ext h
          · intro i hi
            exact ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
        rw [hce]
        exact propext ⟨fun h => by omega, fun h => by omega⟩
      rw [h1, probUniform_eq_card_div]
      have hcount : (Finset.univ.filter fun σ : Fin d → Bool =>
          (Finset.univ.filter fun i : S => σ i.1 = true).card = m).card =
          S.card.choose m * 2 ^ (d - S.card) := by
        rw [← hcard_on_S]
        let e : (Fin d → Bool) ≃ (S → Bool) × ((Sᶜ : Finset (Fin d)) → Bool) :=
          { toFun := fun σ => (fun i => σ i.1, fun i => σ i.1)
            invFun := fun p i =>
              if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
            left_inv := fun σ => by
              funext i
              by_cases h : i ∈ S <;> simp [h]
            right_inv := fun ⟨p₁, p₂⟩ => by
              ext i
              · simp [i.2]
              · simp [Finset.mem_compl.mp i.2] }
        have hbij : (Finset.univ.filter fun σ : Fin d → Bool =>
            (Finset.univ.filter fun i : S => σ i.1 = true).card = m).card =
            ((Finset.univ.filter fun τ : S → Bool =>
              (Finset.univ.filter fun i : S => τ i = true).card = m) ×ˢ
              (Finset.univ : Finset ((Sᶜ : Finset (Fin d)) → Bool))).card := by
          refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
          · intro σ hσ
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact (Finset.mem_filter.mp hσ).2
          · intro σ₁ _ σ₂ _ h
            exact e.injective h
          · intro p hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hp' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            have harg : ∀ i : S, e.symm p i.1 = p.1 i := fun i => by simp [e, i.2]
            simpa only [harg] using hp'
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      rw [hcount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hle : S.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
      have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ S.card * (2 : ℝ) ^ (d - S.card) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow]
      field_simp
    rw [hprob_eq, hm, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [pow_mul]
      norm_num
    rw [h4]
    refine (centralBinom_div_four_pow_le m).trans ?_
    gcongr
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    push_cast
    linarith
  · have hempty : (Finset.univ.filter fun σ : Fin d → Bool =>
        ∑ i ∈ S, signVal (σ i) = 0) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hbal σ]
      intro h
      exact heven ⟨(S.filter fun i => σ i = true).card, by omega⟩
    rw [probUniform_eq_card_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- Lower bound on the probability of a balanced (or near-balanced for odd `d`) sign vector:
`1 / (d + 1) ≤ Pr[|{i | σ i = true}| = (d + 1) / 2]`. -/
theorem probUniform_balanced_ge (d : ℕ) :
    (1 : ℝ) / (d + 1 : ℝ) ≤
      probUniform (fun σ : Fin d → Bool =>
        (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2) := by
  classical
  have hcard : (Finset.univ.filter fun σ : Fin d → Bool =>
      (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2).card =
      d.choose ((d + 1) / 2) := by
    have hbij : (Finset.univ.filter fun σ : Fin d → Bool =>
        (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2).card =
        ((Finset.univ : Finset (Fin d)).powersetCard ((d + 1) / 2)).card := by
      refine Finset.card_bij (fun σ _ => Finset.univ.filter fun i : Fin d => σ i = true)
        ?_ ?_ ?_
      · intro σ hσ
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
      · intro σ₁ _ σ₂ _ heq
        funext i
        have hmem := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have : (Finset.univ.filter fun i : Fin d => i ∈ A) = A := by ext i; simp
          rw [this, hA.2]
        · ext i
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmid : d.choose ((d + 1) / 2) = d.choose (d / 2) := by
    by_cases he : Even d
    · obtain ⟨m, rfl⟩ := he
      have : (m + m + 1) / 2 = (m + m) / 2 := by omega
      rw [this]
    · have hsub : d - (d + 1) / 2 = d / 2 := by omega
      rw [← Nat.choose_symm (by omega : (d + 1) / 2 ≤ d), hsub]
  have hsum : 2 ^ d ≤ (d + 1) * d.choose ((d + 1) / 2) := by
    rw [← Nat.sum_range_choose d, hmid]
    calc ∑ r ∈ Finset.range (d + 1), d.choose r
        ≤ ∑ _ ∈ Finset.range (d + 1), d.choose (d / 2) :=
          Finset.sum_le_sum fun r _ => Nat.choose_le_middle r d
      _ = (d + 1) * d.choose (d / 2) := by simp
  rw [probUniform_eq_card_div, hcard]
  have hpos1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, one_mul, mul_comm]
  exact_mod_cast hsum

end UniformSignProb

end Papers.arxiv_2205_00611
