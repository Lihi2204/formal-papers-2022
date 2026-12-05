module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v2), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.LinearAlgebra.Basis.SubspaceComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom

/-!
# Linear Independence and Basis Extension over `ZMod d`

This module formalizes the linear-algebraic preliminaries over `ZMod d` for
"Counting stabiliser codes for arbitrary dimension" (`arXiv:2209.01449v2`), proving all
results under standard Lean axioms:

- Definition of linear independence over `ZMod d` (`defn:LI`, `eq:LI`,
  `linearIndependent_zmod_iff`) and its matrix-kernel formulation.
- Corollary `Cor:LI` (i)–(iv) and Appendix B (`subsec:app1`, `subsec:app2`, `subsec:app3`):
  * Any `n` linearly independent vectors in `Fin n → ZMod d` span `⊤` and form a
    `Module.Basis` (and an invertible matrix in `GL (Fin n) (ZMod d)`).
  * Any `m` linearly independent vectors generate a submodule linearly isomorphic to
    `Fin m → ZMod d` of cardinality `d ^ m` and rank `m`.
  * Any `m ≤ n` linearly independent vectors extend to a `Module.Basis` of `Fin n → ZMod d`
    and form the first `m` columns of an invertible matrix in `GL (Fin n) (ZMod d)` (via CRT
    and prime-power mod-`p` lifting).
  * For `2 ≤ d` and an `n × m` matrix `M` with linearly independent columns, `m ≤ n`, the
    transpose map `x ↦ Mᵀ *ᵥ x` is surjective onto `Fin m → ZMod d`
    (`range_transpose_mulVecLin_eq_top`), and its kernel is linearly isomorphic to
    `Fin (n - m) → ZMod d` of cardinality `d ^ (n - m)` and rank `n - m`.
- Remark `rem:Gross` and Appendix E (`app:sec:Gross_proof`): the additive group contrast
  between `ZMod (p ^ m) × ZMod (p ^ m)` and `GaloisField p m × GaloisField p m` for prime `p`
  and `2 ≤ m`, the explicit witness `![2, 0, 0, 0, 0, 0] : Fin 6 → ZMod 4`, and a general
  composite `d ≥ 2` witness.
-/

public section

namespace Papers.arxiv_2209_01449

open Matrix

/-! ### Definition of Linear Independence over `ZMod d` -/

/-- Equivalence between `LinearIndependent (ZMod d) a` and the triviality of every homogeneous
linear combination `∑ i, x i • a i = 0`. -/
theorem linearIndependent_zmod_iff (d m n : ℕ) (a : Fin m → Fin n → ZMod d) :
    LinearIndependent (ZMod d) a ↔
      ∀ x : Fin m → ZMod d, (∑ i, x i • a i) = 0 → ∀ i, x i = 0 :=
  Fintype.linearIndependent_iff

private theorem mulVecLin_eq_sum_cols {d m n : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod d))
    (x : Fin m → ZMod d) :
    Matrix.mulVecLin M x = ∑ j, x j • (fun i ↦ M i j) := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A matrix `M` has linearly independent columns over `ZMod d` if and only if
`Matrix.mulVecLin M` has trivial kernel. -/
theorem linearIndependent_cols_iff_ker_mulVecLin_eq_bot {d m n : ℕ}
    (M : Matrix (Fin n) (Fin m) (ZMod d)) :
    LinearIndependent (ZMod d) (fun j i ↦ M i j) ↔ LinearMap.ker (Matrix.mulVecLin M) = ⊥ := by
  rw [linearIndependent_zmod_iff, LinearMap.ker_eq_bot']
  refine ⟨fun h x hx ↦ funext (h x ?_), fun h x hx i ↦ ?_⟩
  · simpa only [mulVecLin_eq_sum_cols] using hx
  · have hx' : Matrix.mulVecLin M x = 0 := by
      simpa only [mulVecLin_eq_sum_cols] using hx
    exact congrFun (h x hx') i

/-- For `2 ≤ d`, any `m` linearly independent vectors in `Fin n → ZMod d` satisfy `m ≤ n`. -/
theorem le_of_linearIndependent_zmod {d m n : ℕ} (hd : 2 ≤ d) (a : Fin m → Fin n → ZMod d)
    (ha : LinearIndependent (ZMod d) a) : m ≤ n := by
  have : NeZero d := ⟨by omega⟩
  let f : (Fin m → ZMod d) → (Fin n → ZMod d) := fun x ↦ ∑ i, x i • a i
  have hf : Function.Injective f := by
    intro x y hxy
    have hsub : (∑ i, (x i - y i) • a i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hxy
    have hzero := (linearIndependent_zmod_iff d m n a).mp ha (x - y) hsub
    exact funext fun i ↦ sub_eq_zero.mp (hzero i)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < d)).mp hcard

/-! ### Corollary (i): `n` Linearly Independent Vectors Form a Basis -/

/-- Any `n` linearly independent vectors in `Fin n → ZMod d` (`[NeZero d]`) span `⊤`. -/
theorem span_eq_top_of_linearIndependent (d n : ℕ) [NeZero d] (a : Fin n → Fin n → ZMod d)
    (ha : LinearIndependent (ZMod d) a) :
    Submodule.span (ZMod d) (Set.range a) = ⊤ := by
  let f : (Fin n → ZMod d) →ₗ[ZMod d] (Fin n → ZMod d) := Matrix.mulVecLin (Matrix.of a)ᵀ
  have hker : LinearMap.ker f = ⊥ := by
    rw [← linearIndependent_cols_iff_ker_mulVecLin_eq_bot]
    simpa [Matrix.transpose_apply] using ha
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hinj).2
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hsurj y
  rw [mulVecLin_eq_sum_cols]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨j, ?_⟩
  ext i
  simp

/-- The `Module.Basis` formed by `n` linearly independent vectors in `Fin n → ZMod d`. -/
noncomputable def basisOfLinearIndependent (d n : ℕ) [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    Module.Basis (Fin n) (ZMod d) (Fin n → ZMod d) :=
  Module.Basis.mk ha (le_of_eq (span_eq_top_of_linearIndependent d n a ha).symm)

/-- Unapplied definitional equation for `basisOfLinearIndependent`. -/
theorem basisOfLinearIndependent_def (d n : ℕ) [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    basisOfLinearIndependent d n a ha =
      Module.Basis.mk ha (le_of_eq (span_eq_top_of_linearIndependent d n a ha).symm) := by
  rfl

/-- Applying `basisOfLinearIndependent` to index `i` returns `a i`. -/
@[simp]
theorem basisOfLinearIndependent_apply (d n : ℕ) [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (i : Fin n) :
    basisOfLinearIndependent d n a ha i = a i :=
  Module.Basis.mk_apply ha _ i

/-- The matrix whose columns are `n` linearly independent vectors in `Fin n → ZMod d` has unit
determinant. -/
theorem isUnit_det_of_linearIndependent {d n : ℕ} [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    IsUnit (Matrix.of a)ᵀ.det := by
  let b := basisOfLinearIndependent d n a ha
  let e : (Fin n → ZMod d) ≃ₗ[ZMod d] (Fin n → ZMod d) := b.equivFun.symm
  have hmat : LinearMap.toMatrix (Pi.basisFun (ZMod d) (Fin n)) (Pi.basisFun (ZMod d) (Fin n))
      (e : (Fin n → ZMod d) →ₗ[ZMod d] (Fin n → ZMod d)) = (Matrix.of a)ᵀ := by
    have hcol : ∀ j : Fin n, e (Pi.basisFun (ZMod d) (Fin n) j) = a j := by
      intro j
      simp [e, b, Pi.single_apply]
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hcol]
    simp
  simpa only [hmat] using
    LinearEquiv.isUnit_det e (Pi.basisFun (ZMod d) (Fin n)) (Pi.basisFun (ZMod d) (Fin n))

/-- The element of `GL (Fin n) (ZMod d)` whose columns are `n` linearly independent vectors
in `Fin n → ZMod d`. -/
noncomputable def glOfLinearIndependent {d n : ℕ} [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    GL (Fin n) (ZMod d) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of a)ᵀ (isUnit_det_of_linearIndependent a ha)

/-- Unapplied definitional equation for `glOfLinearIndependent`. -/
theorem glOfLinearIndependent_def {d n : ℕ} [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    glOfLinearIndependent a ha =
      Matrix.GeneralLinearGroup.mk'' (Matrix.of a)ᵀ (isUnit_det_of_linearIndependent a ha) := by
  rfl

/-- The `(i, j)` entry of `glOfLinearIndependent a ha` is `a j i`. -/
@[simp]
theorem glOfLinearIndependent_apply {d n : ℕ} [NeZero d]
    (a : Fin n → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (i j : Fin n) :
    (glOfLinearIndependent a ha : Matrix (Fin n) (Fin n) (ZMod d)) i j = a j i := by
  rfl

/-! ### Corollary (ii): Span of `m` Linearly Independent Vectors -/

/-- Basis of `Submodule.span (ZMod d) (Set.range a)` for `m` linearly independent vectors `a`. -/
noncomputable def spanBasisOfLinearIndependent (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    Module.Basis (Fin m) (ZMod d) (Submodule.span (ZMod d) (Set.range a)) :=
  Module.Basis.span ha

/-- Unapplied definitional equation for `spanBasisOfLinearIndependent`. -/
theorem spanBasisOfLinearIndependent_def (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    spanBasisOfLinearIndependent d m n a ha = Module.Basis.span ha := by
  rfl

/-- The `i`-th basis vector of `spanBasisOfLinearIndependent` coerces to `a i`. -/
@[simp]
theorem spanBasisOfLinearIndependent_apply (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (i : Fin m) :
    ((spanBasisOfLinearIndependent d m n a ha i :
      Submodule.span (ZMod d) (Set.range a)) : Fin n → ZMod d) = a i := by
  simp [spanBasisOfLinearIndependent_def, Module.Basis.span_apply]

/-- Linear isomorphism `T : span {a_j} ≃ₗ[ZMod d] (Fin m → ZMod d)` sending `∑ x_j a_j` to `x`. -/
noncomputable def spanLinearEquivFun (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    Submodule.span (ZMod d) (Set.range a) ≃ₗ[ZMod d] (Fin m → ZMod d) :=
  (spanBasisOfLinearIndependent d m n a ha).equivFun

/-- Unapplied definitional equation for `spanLinearEquivFun`. -/
theorem spanLinearEquivFun_def (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    spanLinearEquivFun d m n a ha = (spanBasisOfLinearIndependent d m n a ha).equivFun := by
  rfl

/-- Inverse action of `spanLinearEquivFun` on coordinates `x : Fin m → ZMod d`. -/
@[simp]
theorem spanLinearEquivFun_symm_apply (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (x : Fin m → ZMod d) :
    ((spanLinearEquivFun d m n a ha).symm x : Fin n → ZMod d) = ∑ i, x i • a i := by
  rw [spanLinearEquivFun_def, Module.Basis.equivFun_symm_apply]
  simp

/-- Forward action of `spanLinearEquivFun` on a linear combination `∑ i, x i • a i`. -/
@[simp]
theorem spanLinearEquivFun_linearCombination (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (x : Fin m → ZMod d) :
    spanLinearEquivFun d m n a ha
      ⟨∑ i, x i • a i, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩ = x := by
  have h : (⟨∑ i, x i • a i, Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩ :
      Submodule.span (ZMod d) (Set.range a)) =
      (spanLinearEquivFun d m n a ha).symm x := by
    ext j
    exact congrFun (spanLinearEquivFun_symm_apply d m n a ha x).symm j
  rw [h, LinearEquiv.apply_symm_apply]

/-- The span of `m` linearly independent vectors in `Fin n → ZMod d` has cardinality `d ^ m`. -/
theorem natCard_span_of_linearIndependent (d m n : ℕ)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    Nat.card (Submodule.span (ZMod d) (Set.range a)) = d ^ m := by
  rw [Nat.card_congr (spanLinearEquivFun d m n a ha).toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `2 ≤ d`, the span of `m` linearly independent vectors in `Fin n → ZMod d` has rank `m`. -/
theorem finrank_span_of_linearIndependent (d m n : ℕ) (hd : 2 ≤ d)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    Module.finrank (ZMod d) (Submodule.span (ZMod d) (Set.range a)) = m := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rw [(spanLinearEquivFun d m n a ha).finrank_eq, Module.finrank_fin_fun]

/-! ### Corollary (iii): Extending `m ≤ n` Linearly Independent Vectors -/

private theorem linearIndependent_zmod_prime_of_primePow {p k m n : ℕ} [Fact p.Prime]
    (hk : 0 < k) (a : Fin m → Fin n → ZMod (p ^ k))
    (ha : LinearIndependent (ZMod (p ^ k)) a) :
    LinearIndependent (ZMod p)
      (fun j i ↦ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (a j i)) := by
  rw [linearIndependent_zmod_iff] at ha ⊢
  intro y hy
  have hmul : p * p ^ (k - 1) = p ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  let ι : ZMod p →+ ZMod (p ^ k) := ZMod.mulCastHom (p ^ (k - 1)) hmul
  have hsum : (∑ j, ι (y j) • a j) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hi : ∑ j, ι (y j) * a j i =
        ι (∑ j, y j * ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (a j i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (ι (y j)) (a j i), mul_comm (y j)]
      exact (ZMod.mulCastHom_castHom_mul (p ^ (k - 1)) hmul (a j i) (y j)).symm
    have hyi := congrFun hy i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hyi
    rw [hi, hyi, map_zero]
  have hzero := ha (fun j ↦ ι (y j)) hsum
  have hinj : Function.Injective ι :=
    ZMod.mulCastHom_injective (p ^ (k - 1)) hmul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact fun j ↦ hinj (by simpa only [map_zero] using hzero j)

private theorem exists_gl_extending_primePow {p k m n : ℕ} [Fact p.Prime] (hk : 0 < k)
    (hm : m ≤ n) (a : Fin m → Fin n → ZMod (p ^ k))
    (ha : LinearIndependent (ZMod (p ^ k)) a) :
    ∃ A : GL (Fin n) (ZMod (p ^ k)),
      ∀ j : Fin m, ∀ i : Fin n,
        (A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i (Fin.castLE hm j) = a j i := by
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  let ā : Fin m → Fin n → ZMod p := fun j i ↦ π (a j i)
  have hā : LinearIndependent (ZMod p) ā := linearIndependent_zmod_prime_of_primePow hk a ha
  let S : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) (Set.range ā)
  let bS : Module.Basis (Fin m) (ZMod p) S := Module.Basis.span hā
  let bRaw := S.extendBasis bS
  have hrank : Module.finrank (ZMod p) (Fin n → ZMod p) = n := Module.finrank_fin_fun (ZMod p)
  let bExt : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) := bRaw.reindex (finCongr hrank)
  have hbExt_le : ∀ j : Fin m, bExt (Fin.castLE hm j) = ā j := by
    intro j
    have h1 : (finCongr hrank).symm (Fin.castLE hm j) =
        Fin.castLE (hm.trans_eq hrank.symm) j := by
      ext
      rfl
    simp only [bExt, bRaw, Module.Basis.reindex_apply, h1, Submodule.extendBasis_castLE]
    dsimp only [bS]
    rw [Module.Basis.span_apply]
  let B : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) :=
    fun i j ↦ if h : (j : ℕ) < m then a ⟨j, h⟩ i else ((bExt j i).val : ZMod (p ^ k))
  have hBmap : B.map π = (Matrix.of bExt)ᵀ := by
    ext i j
    change π (B i j) = bExt j i
    dsimp only [B]
    split_ifs with h
    · have hj : Fin.castLE hm ⟨j, h⟩ = j := by
        ext
        rfl
      have hā_eq := congrFun (hbExt_le ⟨j, h⟩) i
      simpa only [hj, ā] using hā_eq.symm
    · rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet_ne : (Matrix.of bExt)ᵀ.det ≠ 0 := by
    let e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) := bExt.equivFun.symm
    have hmat : LinearMap.toMatrix (Pi.basisFun (ZMod p) (Fin n))
        (Pi.basisFun (ZMod p) (Fin n)) (e : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) =
        (Matrix.of bExt)ᵀ := by
      have hcol : ∀ j : Fin n, e (Pi.basisFun (ZMod p) (Fin n) j) = bExt j := by
        intro j
        simp [e, Pi.single_apply]
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hcol]
      simp
    have hunit := LinearEquiv.isUnit_det e (Pi.basisFun (ZMod p) (Fin n))
      (Pi.basisFun (ZMod p) (Fin n))
    rw [hmat] at hunit
    exact hunit.ne_zero
  have hcast_det : π B.det ≠ 0 := by
    rw [RingHom.map_det]
    change (B.map π).det ≠ 0
    rw [hBmap]
    exact hdet_ne
  have hunit : IsUnit B.det :=
    (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk B.det).mpr hcast_det
  refine ⟨Matrix.GeneralLinearGroup.mk'' B hunit, fun j i ↦ ?_⟩
  change B i (Fin.castLE hm j) = a j i
  dsimp only [B]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

private theorem linearIndependent_primeFactor_proj {d m n : ℕ} [NeZero d]
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) (p : d.primeFactors) :
    LinearIndependent (ZMod (p ^ d.factorization p))
      (fun j i ↦ ZMod.castHom (Nat.ordProj_dvd d p) (ZMod (p ^ d.factorization p)) (a j i)) := by
  let e := ZMod.equivPi d (NeZero.ne d)
  rw [linearIndependent_zmod_iff] at ha ⊢
  intro x hx
  classical
  let x' : Fin m → ZMod d :=
    fun j ↦ e.symm (fun q ↦
      if h : q = p then ZMod.castHom (by rw [h]) (ZMod (q ^ d.factorization q)) (x j) else 0)
  have hxp : ∀ j, (e (x' j)) p = x j := by
    intro j
    dsimp only [x']
    rw [e.apply_symm_apply]
    simp only [↓reduceDIte, ZMod.castHom_self, RingHom.id_apply]
  have hxq : ∀ q ≠ p, ∀ j, (e (x' j)) q = 0 := by
    intro q hqp j
    dsimp only [x']
    rw [e.apply_symm_apply]
    split_ifs with h
    · exact absurd h hqp
    · rfl
  have hsum : (∑ j, x' j • a j) = 0 := by
    ext i
    apply e.injective
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum, map_mul,
      map_zero]
    by_cases hqp : q = p
    · subst hqp
      have hlhs : ∑ j, (e (x' j) * e (a j i)) q = ∑ j, x j * (e (a j i)) q := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.mul_apply, hxp j]
      rw [hlhs]
      dsimp only [e]
      simp only [ZMod.equivPi_apply]
      have hxi := congrFun hx i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hxi
    · have hzero : ∑ j, (e (x' j) * e (a j i)) q = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Pi.mul_apply, hxq q hqp j, zero_mul]
      exact hzero
  have hx' := ha x' hsum
  intro j
  have h0 := congrArg (fun z ↦ (e z) p) (hx' j)
  rw [hxp j, map_zero, Pi.zero_apply] at h0
  exact h0

/-- For `[NeZero d]` and `m ≤ n`, any `m` linearly independent vectors in `Fin n → ZMod d`
form the first `m` columns of an invertible matrix in `GL (Fin n) (ZMod d)`. -/
theorem exists_gl_extending_linearIndependent {d m n : ℕ} [NeZero d] (hm : m ≤ n)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    ∃ A : GL (Fin n) (ZMod d),
      ∀ j : Fin m, ∀ i : Fin n,
        (A : Matrix (Fin n) (Fin n) (ZMod d)) i (Fin.castLE hm j) = a j i := by
  have hd0 : d ≠ 0 := NeZero.ne d
  let e := ZMod.equivPi d hd0
  have hcomp : ∀ p : d.primeFactors,
      ∃ A : GL (Fin n) (ZMod (p ^ d.factorization p)),
        ∀ j : Fin m, ∀ i : Fin n,
          (A : Matrix (Fin n) (Fin n) (ZMod (p ^ d.factorization p))) i (Fin.castLE hm j) =
            ZMod.castHom (Nat.ordProj_dvd d p) _ (a j i) := by
    intro p
    have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp_prime⟩
    have hfac : 0 < d.factorization p :=
      hp_prime.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors p.2)
    exact exists_gl_extending_primePow hfac hm _ (linearIndependent_primeFactor_proj a ha p)
  choose Ap hAp using hcomp
  let Mp : ∀ p : d.primeFactors, Matrix (Fin n) (Fin n) (ZMod (p ^ d.factorization p)) :=
    fun p ↦ (Ap p : Matrix (Fin n) (Fin n) _)
  let Np : ∀ p : d.primeFactors, Matrix (Fin n) (Fin n) (ZMod (p ^ d.factorization p)) :=
    fun p ↦ ((Ap p)⁻¹ : GL (Fin n) (ZMod (p ^ d.factorization p)))
  let M : Matrix (Fin n) (Fin n) (ZMod d) := fun i j ↦ e.symm (fun p ↦ Mp p i j)
  let N : Matrix (Fin n) (Fin n) (ZMod d) := fun i j ↦ e.symm (fun p ↦ Np p i j)
  have hMN : M * N = 1 := by
    ext i j
    apply e.injective
    ext p
    have hprod : (Mp p * Np p) i j = (1 : Matrix (Fin n) (Fin n) _) i j := by
      dsimp only [Mp, Np]
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.mul_apply, Matrix.one_apply] at hprod
    simp only [map_sum, map_mul, M, N, e.apply_symm_apply]
    split_ifs with hij
    · subst hij
      simpa using hprod
    · simpa [hij] using hprod
  have hNM : N * M = 1 := by
    ext i j
    apply e.injective
    ext p
    have hprod : (Np p * Mp p) i j = (1 : Matrix (Fin n) (Fin n) _) i j := by
      dsimp only [Mp, Np]
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.mul_apply, Matrix.one_apply] at hprod
    simp only [map_sum, map_mul, M, N, e.apply_symm_apply]
    split_ifs with hij
    · subst hij
      simpa using hprod
    · simpa [hij] using hprod
  refine ⟨⟨M, N, hMN, hNM⟩, fun j i ↦ ?_⟩
  apply e.injective
  ext p
  simp only [M, Mp, e.apply_symm_apply]
  dsimp only [e]
  rw [ZMod.equivPi_apply]
  exact hAp p j i

/-- Any `m ≤ n` linearly independent vectors in `Fin n → ZMod d` (`[NeZero d]`) extend to a
`Module.Basis (Fin n) (ZMod d) (Fin n → ZMod d)`. -/
theorem exists_basis_extending_linearIndependent {d m n : ℕ} [NeZero d] (hm : m ≤ n)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    ∃ b : Module.Basis (Fin n) (ZMod d) (Fin n → ZMod d),
      ∀ j : Fin m, b (Fin.castLE hm j) = a j := by
  obtain ⟨A, hA⟩ := exists_gl_extending_linearIndependent hm a ha
  let eA : (Fin n → ZMod d) ≃ₗ[ZMod d] (Fin n → ZMod d) :=
    { toLinearMap := Matrix.mulVecLin (A : Matrix (Fin n) (Fin n) (ZMod d))
      invFun := Matrix.mulVecLin ((A⁻¹ : GL (Fin n) (ZMod d)) : Matrix (Fin n) (Fin n) (ZMod d))
      left_inv := fun x ↦ by
        simp [Matrix.mulVec_mulVec]
      right_inv := fun x ↦ by
        simp [Matrix.mulVec_mulVec] }
  refine ⟨(Pi.basisFun (ZMod d) (Fin n)).map eA, fun j ↦ ?_⟩
  ext i
  simp [eA, Matrix.mulVec_single, hA j i]

/-- Variant of `exists_basis_extending_linearIndependent` for strict inequality `m < n`. -/
theorem exists_basis_extending_linearIndependent_of_lt {d m n : ℕ} [NeZero d] (hm : m < n)
    (a : Fin m → Fin n → ZMod d) (ha : LinearIndependent (ZMod d) a) :
    ∃ b : Module.Basis (Fin n) (ZMod d) (Fin n → ZMod d),
      ∀ j : Fin m, b (Fin.castLE hm.le j) = a j :=
  exists_basis_extending_linearIndependent hm.le a ha

/-! ### Corollary (iv): Range and Kernel of Transpose Map -/

private noncomputable def glTransposeEquiv {d n : ℕ} (A : GL (Fin n) (ZMod d)) :
    (Fin n → ZMod d) ≃ₗ[ZMod d] (Fin n → ZMod d) :=
  { toLinearMap := Matrix.mulVecLin (A : Matrix (Fin n) (Fin n) (ZMod d))ᵀ
    invFun := Matrix.mulVecLin ((A⁻¹ : GL (Fin n) (ZMod d)) : Matrix (Fin n) (Fin n) (ZMod d))ᵀ
    left_inv := fun x ↦ by
      simp
    right_inv := fun x ↦ by
      simp }

private def projLE {d m n : ℕ} (hm : m ≤ n) :
    (Fin n → ZMod d) →ₗ[ZMod d] (Fin m → ZMod d) :=
  { toFun := fun y j ↦ y (Fin.castLE hm j)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem projLE_surjective {d m n : ℕ} (hm : m ≤ n) :
    Function.Surjective (projLE (d := d) hm) := by
  intro z
  refine ⟨fun i ↦ if h : (i : ℕ) < m then z ⟨i, h⟩ else 0, ?_⟩
  ext j
  simp [projLE, j.isLt]

private def kerProjLEEquiv {d m n : ℕ} (hm : m ≤ n) :
    LinearMap.ker (projLE (d := d) hm) ≃ₗ[ZMod d] (Fin (n - m) → ZMod d) :=
  { toFun := fun y k ↦ y.1 (Fin.cast (Nat.add_sub_cancel' hm) (Fin.natAdd m k))
    invFun := fun w ↦
      ⟨fun i ↦ if h : m ≤ (i : ℕ) then w ⟨i - m, by omega⟩ else 0, by
        rw [LinearMap.mem_ker]
        ext j
        simp [projLE, show ¬ m ≤ (j : ℕ) from by omega]⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun y ↦ by
      ext i
      by_cases hi : m ≤ (i : ℕ)
      · simp [hi]
      · have hy := congrFun (LinearMap.mem_ker.mp y.2) ⟨i, by omega⟩
        have hle : Fin.castLE hm ⟨i, by omega⟩ = i := by
          ext
          rfl
        simpa [hi, projLE, hle] using hy.symm
    right_inv := fun w ↦ by
      ext k
      simp [Fin.natAdd] }

/-- For `2 ≤ d` and an `n × m` matrix `M` with linearly independent columns, `x ↦ Mᵀ *ᵥ x` is
surjective. -/
theorem surjective_transpose_mulVec_of_linearIndependent_cols {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Function.Surjective (fun x : Fin n → ZMod d ↦ Mᵀ *ᵥ x) := by
  have : NeZero d := ⟨by omega⟩
  have hm : m ≤ n := le_of_linearIndependent_zmod hd _ hM
  obtain ⟨A, hA⟩ := exists_gl_extending_linearIndependent hm _ hM
  have hcomp : Matrix.mulVecLin Mᵀ = (projLE hm).comp (glTransposeEquiv A).toLinearMap := by
    ext x j
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      glTransposeEquiv, projLE, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA j i]
  intro z
  obtain ⟨y, hy⟩ := projLE_surjective (d := d) hm z
  refine ⟨(glTransposeEquiv A).symm y, ?_⟩
  change Matrix.mulVecLin Mᵀ ((glTransposeEquiv A).symm y) = z
  rw [hcomp]
  simpa using hy

/-- For `2 ≤ d` and an `n × m` matrix `M` with linearly independent columns, the range of
`Matrix.mulVecLin Mᵀ` is `⊤`. -/
theorem range_transpose_mulVecLin_eq_top {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    LinearMap.range (Matrix.mulVecLin Mᵀ) = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_transpose_mulVec_of_linearIndependent_cols hd M hM)

/-- Linear equivalence `LinearMap.range (Matrix.mulVecLin Mᵀ) ≃ₗ[ZMod d] (Fin m → ZMod d)`. -/
noncomputable def rangeTransposeMulVecEquiv {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    LinearMap.range (Matrix.mulVecLin Mᵀ) ≃ₗ[ZMod d] (Fin m → ZMod d) :=
  (LinearEquiv.ofEq (LinearMap.range (Matrix.mulVecLin Mᵀ)) ⊤
    (range_transpose_mulVecLin_eq_top hd M hM)).trans Submodule.topEquiv

/-- Unapplied definitional equation for `rangeTransposeMulVecEquiv`. -/
theorem rangeTransposeMulVecEquiv_def {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    rangeTransposeMulVecEquiv hd M hM =
      (LinearEquiv.ofEq (LinearMap.range (Matrix.mulVecLin Mᵀ)) ⊤
        (range_transpose_mulVecLin_eq_top hd M hM)).trans Submodule.topEquiv := by
  rfl

/-- Applying `rangeTransposeMulVecEquiv` returns the underlying vector. -/
@[simp]
theorem rangeTransposeMulVecEquiv_apply {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j))
    (y : LinearMap.range (Matrix.mulVecLin Mᵀ)) :
    rangeTransposeMulVecEquiv hd M hM y = (y : Fin m → ZMod d) := by
  rfl

/-- The range of `Matrix.mulVecLin Mᵀ` has cardinality `d ^ m`. -/
theorem natCard_range_transpose_mulVecLin {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Nat.card (LinearMap.range (Matrix.mulVecLin Mᵀ)) = d ^ m := by
  have : NeZero d := ⟨by omega⟩
  rw [Nat.card_congr (rangeTransposeMulVecEquiv hd M hM).toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The range of `Matrix.mulVecLin Mᵀ` has rank `m`. -/
theorem finrank_range_transpose_mulVecLin {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Module.finrank (ZMod d) (LinearMap.range (Matrix.mulVecLin Mᵀ)) = m := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rw [(rangeTransposeMulVecEquiv hd M hM).finrank_eq, Module.finrank_fin_fun]

/-- For `2 ≤ d` and an `n × m` matrix `M` with linearly independent columns, the kernel of
`Matrix.mulVecLin Mᵀ` is linearly isomorphic to `Fin (n - m) → ZMod d`. -/
theorem nonempty_ker_transpose_mulVecLin_linearEquiv {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Nonempty (LinearMap.ker (Matrix.mulVecLin Mᵀ) ≃ₗ[ZMod d] (Fin (n - m) → ZMod d)) := by
  have : NeZero d := ⟨by omega⟩
  have hm : m ≤ n := le_of_linearIndependent_zmod hd _ hM
  obtain ⟨A, hA⟩ := exists_gl_extending_linearIndependent hm _ hM
  let Φ := glTransposeEquiv A
  have hcomp : Matrix.mulVecLin Mᵀ = (projLE hm).comp Φ.toLinearMap := by
    ext x j
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, Φ,
      glTransposeEquiv, projLE, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA j i]
  let eKer : LinearMap.ker (Matrix.mulVecLin Mᵀ) ≃ₗ[ZMod d] LinearMap.ker (projLE (d := d) hm) :=
    { toFun := fun x ↦ ⟨Φ x.1, by
        have hx0 : Matrix.mulVecLin Mᵀ x.1 = 0 := x.2
        have hx1 := congrArg (fun f : (Fin n → ZMod d) →ₗ[ZMod d] (Fin m → ZMod d) ↦ f x.1) hcomp
        rw [LinearMap.mem_ker]
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using hx1.symm.trans hx0⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        exact y.2⟩
      map_add' := fun x₁ x₂ ↦ by
        ext i
        simp
      map_smul' := fun c x ↦ by
        ext i
        simp
      left_inv := fun x ↦ by
        ext i
        simp
      right_inv := fun y ↦ by
        ext i
        simp }
  exact ⟨eKer.trans (kerProjLEEquiv hm)⟩

/-- Linear equivalence between `LinearMap.ker (Matrix.mulVecLin Mᵀ)` and
`Fin (n - m) → ZMod d`. -/
noncomputable def kerTransposeMulVecEquiv {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    LinearMap.ker (Matrix.mulVecLin Mᵀ) ≃ₗ[ZMod d] (Fin (n - m) → ZMod d) :=
  Classical.choice (nonempty_ker_transpose_mulVecLin_linearEquiv hd M hM)

/-- Unapplied definitional equation for `kerTransposeMulVecEquiv`. -/
theorem kerTransposeMulVecEquiv_def {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    kerTransposeMulVecEquiv hd M hM =
      Classical.choice (nonempty_ker_transpose_mulVecLin_linearEquiv hd M hM) := by
  rfl

/-- The kernel of `Matrix.mulVecLin Mᵀ` has cardinality `d ^ (n - m)`. -/
theorem natCard_ker_transpose_mulVecLin {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Nat.card (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = d ^ (n - m) := by
  have : NeZero d := ⟨by omega⟩
  rw [Nat.card_congr (kerTransposeMulVecEquiv hd M hM).toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The kernel of `Matrix.mulVecLin Mᵀ` is a free `ZMod d`-module. -/
theorem free_ker_transpose_mulVecLin {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Module.Free (ZMod d) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) :=
  Module.Free.of_equiv (kerTransposeMulVecEquiv hd M hM).symm

/-- The kernel of `Matrix.mulVecLin Mᵀ` has rank `n - m`. -/
theorem finrank_ker_transpose_mulVecLin {d m n : ℕ} (hd : 2 ≤ d)
    (M : Matrix (Fin n) (Fin m) (ZMod d))
    (hM : LinearIndependent (ZMod d) (fun j i ↦ M i j)) :
    Module.finrank (ZMod d) (LinearMap.ker (Matrix.mulVecLin Mᵀ)) = n - m := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rw [(kerTransposeMulVecEquiv hd M hM).finrank_eq, Module.finrank_fin_fun]

/-! ### Remark `rem:Gross` and Appendix E: Contrast with `GaloisField` -/

/-- Every element of `GaloisField p m` is annihilated by scalar multiplication by `p`. -/
theorem galoisField_prime_smul_eq_zero (p m : ℕ) [Fact p.Prime] (x : GaloisField p m) :
    p • x = 0 := by
  have hp : (p : GaloisField p m) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (GaloisField p m)) p, ZMod.natCast_self, map_zero]
  rw [nsmul_eq_mul, hp, zero_mul]

/-- For prime `p` and `2 ≤ m`, `ZMod (p ^ m) × ZMod (p ^ m)` is not additively isomorphic to
`GaloisField p m × GaloisField p m`. -/
theorem not_nonempty_addEquiv_zmod_pow_galoisField (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    ¬ Nonempty (ZMod (p ^ m) × ZMod (p ^ m) ≃+ GaloisField p m × GaloisField p m) := by
  rintro ⟨e⟩
  have he : e (p • ((1 : ZMod (p ^ m)), (0 : ZMod (p ^ m)))) = 0 := by
    rw [map_nsmul]
    ext <;> exact galoisField_prime_smul_eq_zero p m _
  have hzero : p • ((1 : ZMod (p ^ m)), (0 : ZMod (p ^ m))) = 0 := e.injective (by simpa using he)
  have hp0 : (p : ZMod (p ^ m)) = 0 := by
    have hfst := congrArg Prod.fst hzero
    simpa [nsmul_eq_mul] using hfst
  have hdvd : p ^ m ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ m)).mp hp0
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hlt : p < p ^ m := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega : 1 < m)
  exact (Nat.le_of_dvd hp_pos hdvd).not_gt hlt

/-- For prime `p` and `2 ≤ m`, `Multiplicative (ZMod (p ^ m) × ZMod (p ^ m))` is not
group-isomorphic to `Multiplicative (GaloisField p m × GaloisField p m)` (the additive groups
of `ZMod (p ^ m)^2` and `GaloisField p m ^ 2`). -/
theorem not_nonempty_mulEquiv_multiplicative_zmod_pow_galoisField (p m : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) :
    ¬ Nonempty
      (Multiplicative (ZMod (p ^ m) × ZMod (p ^ m)) ≃*
        Multiplicative (GaloisField p m × GaloisField p m)) := by
  rintro ⟨e⟩
  exact not_nonempty_addEquiv_zmod_pow_galoisField p m hm ⟨AddEquiv.toMultiplicative.symm e⟩

/-- For prime `p` and `m ≠ 0`, `GaloisField p m × GaloisField p m` is additively isomorphic to
`(Fin m → ZMod p) × (Fin m → ZMod p)`. -/
theorem nonempty_addEquiv_galoisField_pi (p m : ℕ) [Fact p.Prime] (hm : m ≠ 0) :
    Nonempty (GaloisField p m × GaloisField p m ≃+ (Fin m → ZMod p) × (Fin m → ZMod p)) := by
  have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm
  have hfin : Finite (GaloisField p m) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  have hnat := Module.natCard_eq_pow_finrank (K := ZMod p) (V := GaloisField p m)
  rw [Nat.card_zmod, hcard] at hnat
  have hrank : Module.finrank (ZMod p) (GaloisField p m) = m :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt hnat.symm
  let b := (Module.finBasis (ZMod p) (GaloisField p m)).reindex (finCongr hrank)
  let e1 : GaloisField p m ≃+ (Fin m → ZMod p) := b.equivFun.toAddEquiv
  exact ⟨e1.prodCongr e1⟩

/-- For prime `p` and `m ≠ 0`, `Multiplicative (GaloisField p m × GaloisField p m)` is
group-isomorphic to `Multiplicative ((Fin m → ZMod p) × (Fin m → ZMod p))`. -/
theorem nonempty_mulEquiv_multiplicative_galoisField_pi (p m : ℕ) [Fact p.Prime] (hm : m ≠ 0) :
    Nonempty
      (Multiplicative (GaloisField p m × GaloisField p m) ≃*
        Multiplicative ((Fin m → ZMod p) × (Fin m → ZMod p))) := by
  obtain ⟨e⟩ := nonempty_addEquiv_galoisField_pi p m hm
  exact ⟨AddEquiv.toMultiplicative e⟩

/-- When `m = 1`, `ZMod (p ^ 1) × ZMod (p ^ 1)` is additively isomorphic to
`GaloisField p 1 × GaloisField p 1`. -/
theorem nonempty_addEquiv_zmod_galoisField_one (p : ℕ) [Fact p.Prime] :
    Nonempty (ZMod (p ^ 1) × ZMod (p ^ 1) ≃+ GaloisField p 1 × GaloisField p 1) := by
  obtain ⟨e⟩ := nonempty_addEquiv_galoisField_pi p 1 one_ne_zero
  let e1 : ZMod (p ^ 1) ≃+ (Fin 1 → ZMod p) :=
    { toFun := fun x _ ↦ ZMod.castHom (by rw [pow_one]) (ZMod p) x
      invFun := fun f ↦ ZMod.castHom (by rw [pow_one]) (ZMod (p ^ 1)) (f 0)
      left_inv := fun x ↦ by simp [ZMod.castHom_apply]
      right_inv := fun f ↦ by
        ext i
        fin_cases i
        simp [ZMod.castHom_apply]
      map_add' := fun _ _ ↦ by
        ext
        simp }
  exact ⟨(e1.prodCongr e1).trans e.symm⟩

/-- When `m = 1`, `Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1))` is group-isomorphic to
`Multiplicative (GaloisField p 1 × GaloisField p 1)`. -/
theorem nonempty_mulEquiv_multiplicative_zmod_galoisField_one (p : ℕ) [Fact p.Prime] :
    Nonempty
      (Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1)) ≃*
        Multiplicative (GaloisField p 1 × GaloisField p 1)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_zmod_galoisField_one p
  exact ⟨AddEquiv.toMultiplicative e⟩

/-- Concrete Appendix E witness vector `![2, 0, 0, 0, 0, 0] : Fin 6 → ZMod 4`. -/
def grossCounterexampleVec : Fin 6 → ZMod 4 := ![2, 0, 0, 0, 0, 0]

/-- Unapplied definitional equation for `grossCounterexampleVec`. -/
theorem grossCounterexampleVec_def :
    grossCounterexampleVec = ![2, 0, 0, 0, 0, 0] := by
  rfl

/-- Entrywise evaluation of `grossCounterexampleVec`. -/
@[simp]
theorem grossCounterexampleVec_apply (i : Fin 6) :
    grossCounterexampleVec i = ![2, 0, 0, 0, 0, 0] i := by
  rfl

/-- `grossCounterexampleVec` is nonzero in `Fin 6 → ZMod 4`. -/
theorem grossCounterexampleVec_ne_zero : grossCounterexampleVec ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [grossCounterexampleVec_def, Matrix.cons_val_zero, Pi.zero_apply] at h0
  revert h0
  decide

/-- `(2 : ZMod 4) • grossCounterexampleVec = 0` in `Fin 6 → ZMod 4`. -/
theorem two_smul_grossCounterexampleVec :
    (2 : ZMod 4) • grossCounterexampleVec = 0 := by
  ext i
  fin_cases i <;> decide

/-- `![grossCounterexampleVec]` is not linearly independent over `ZMod 4`. -/
theorem not_linearIndependent_grossCounterexampleVec :
    ¬ LinearIndependent (ZMod 4) ![grossCounterexampleVec] := by
  rw [linearIndependent_zmod_iff]
  intro h
  have hsum : (∑ i : Fin 1, (fun _ : Fin 1 ↦ (2 : ZMod 4)) i •
      ![grossCounterexampleVec] i) = 0 := by
    simpa using two_smul_grossCounterexampleVec
  have h2 := h (fun _ ↦ 2) hsum 0
  revert h2
  decide

/-- For any composite `d ≥ 2` and `0 < n`, there exists a nonzero vector `a : Fin n → ZMod d`
and a nonzero scalar `x : ZMod d` with `x • a = 0`, so `![a]` is not linearly independent. -/
theorem exists_nonzero_not_linearIndependent_of_composite {d n : ℕ} (hd : 2 ≤ d)
    (hd_comp : ¬ d.Prime) (hn : 0 < n) :
    ∃ (a : Fin n → ZMod d) (x : ZMod d),
      a ≠ 0 ∧ x ≠ 0 ∧ x • a = 0 ∧ ¬ LinearIndependent (ZMod d) ![a] := by
  let p := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  have hp_gt : 1 < p := hp_prime.one_lt
  have hp_lt : p < d := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hd_comp (h ▸ hp_prime)
  let q := d / p
  have hpq : p * q = d := Nat.mul_div_cancel' hp_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hq_lt : q < d := by
    calc q = 1 * q := (one_mul q).symm
      _ < p * q := Nat.mul_lt_mul_of_pos_right hp_gt hq_pos
      _ = d := hpq
  let i0 : Fin n := ⟨0, hn⟩
  let a : Fin n → ZMod d := fun i ↦ if i = i0 then (q : ZMod d) else 0
  let x : ZMod d := (p : ZMod d)
  have ha0 : a ≠ 0 := by
    intro h
    have hi := congrFun h i0
    simp only [a, ↓reduceIte, Pi.zero_apply] at hi
    have hdvd : d ∣ q := (ZMod.natCast_eq_zero_iff q d).mp hi
    exact (Nat.le_of_dvd hq_pos hdvd).not_gt hq_lt
  have hx0 : x ≠ 0 := by
    intro h
    have hdvd : d ∣ p := (ZMod.natCast_eq_zero_iff p d).mp h
    exact (Nat.le_of_dvd hp_prime.pos hdvd).not_gt hp_lt
  have hxa : x • a = 0 := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a, x]
    split_ifs
    · rw [← Nat.cast_mul, hpq, ZMod.natCast_self]
    · simp
  have hnot : ¬ LinearIndependent (ZMod d) ![a] := by
    rw [linearIndependent_zmod_iff]
    intro h
    have hsum : (∑ i : Fin 1, (fun _ : Fin 1 ↦ x) i • ![a] i) = 0 := by
      simpa using hxa
    exact hx0 (h (fun _ ↦ x) hsum 0)
  exact ⟨a, x, ha0, hx0, hxa, hnot⟩

end Papers.arxiv_2209_01449
