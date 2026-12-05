module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Papers.arxiv_2212_10952.WRepresentation

import PaperLib.RepresentationTheory.Symmetric.Branching
import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Strictly Monotone Hurwitz Factorizations and Jucys--Murphy Polynomials

Formalizes the Jucys--Murphy strictly monotone Hurwitz generating identity underlying the
enumerative geometry of $Z({\bf t}, {\bf s})$ and $Z_{-n}({\bf t})$ in Section 3 of
`arXiv:2212.10952v1`:

* `Papers.arxiv_2212_10952.strictlyMonotoneTupleSet`,
  `Papers.arxiv_2212_10952.transpTupleProd`,
  `Papers.arxiv_2212_10952.strictlyMonotoneFactorCount`:
  strictly monotone `k`-step transposition factorizations `(a_0, b_0) ... (a_{k-1}, b_{k-1})`
  in `S_d` (`a_i < b_i` and `b_0 < b_1 < ... < b_{k-1}`).
* `Papers.arxiv_2212_10952.jucysMurphyEval_esymm_eq_sum_strictlyMonotoneFactorCount`:
  evaluating `esymm (Fin d) R k` at `(J_0, ..., J_{d-1})` counts strictly monotone
  transposition factorizations.
* `Papers.arxiv_2212_10952.sum_strictlyMonotoneFactorCount_mul_spechtChar`:
  character pairing `∑ σ, strictlyMonotoneFactorCount k σ * χ^λ(σ) = dim(S^λ) * e_k(contents(λ))`.
* `Papers.arxiv_2212_10952.jucysMurphyProd_add_eq_sum_orbitCount`,
  `Papers.arxiv_2212_10952.pow_orbitCount_eq_sum_strictlyMonotoneFactorCount`,
  `Papers.arxiv_2212_10952.jucysMurphyProd_spechtChar_eq_diagramRisingFactorial_gen`:
  Jucys--Murphy generating product `∏ (N + J_k) = ∑ N^{orbitCount σ} [σ] = ∑ N^{d-k} e_k(J)`
  and character evaluation `[N]^λ`.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Jucys--Murphy
strictly-monotone-Hurwitz machinery for Eqs. (9)–(10).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial TauCeti
open YoungDiagram (ofPartition)
open scoped MonoidAlgebra

/-! ### 1. Strictly monotone Hurwitz factorizations and Jucys--Murphy `e_k(J)` -/

section StrictlyMonotoneHurwitz

/-- Set of strictly monotone `k`-step transposition sequences in `S_d`: tuples
`i ↦ (a_i, b_i)` (`Fin k → Fin d × Fin d`) with `a_i < b_i` and strictly increasing upper indices
`b_0 < b_1 < ... < b_{k-1}`. -/
def strictlyMonotoneTupleSet (d k : ℕ) : Finset (Fin k → Fin d × Fin d) :=
  Finset.univ.filter fun f ↦
    (∀ i : Fin k, (f i).1 < (f i).2) ∧ StrictMono (fun i : Fin k ↦ (f i).2)

/-- Product `(a_0, b_0) * ... * (a_{k-1}, b_{k-1})` of a `k`-tuple of transpositions in `S_d`. -/
def transpTupleProd {d k : ℕ} (f : Fin k → Fin d × Fin d) : Equiv.Perm (Fin d) :=
  (List.ofFn fun i : Fin k ↦ Equiv.swap (f i).1 (f i).2).prod

/-- Number of strictly monotone `k`-step transposition sequences in `S_d` multiplying to `σ`. -/
def strictlyMonotoneFactorCount {d : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin d)) : ℕ :=
  ((strictlyMonotoneTupleSet d k).filter fun f ↦ transpTupleProd f = σ).card

lemma strictlyMonotoneFactorCount_def {d : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin d)) :
    strictlyMonotoneFactorCount k σ =
      ((strictlyMonotoneTupleSet d k).filter fun f ↦ transpTupleProd f = σ).card := by
  rfl

@[simp] theorem strictlyMonotoneFactorCount_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    strictlyMonotoneFactorCount 0 σ = if σ = 1 then 1 else 0 := by
  classical
  unfold strictlyMonotoneFactorCount strictlyMonotoneTupleSet transpTupleProd
  have h1 : ∀ f : Fin 0 → Fin d × Fin d,
      (List.ofFn fun i : Fin 0 ↦ Equiv.swap (f i).1 (f i).2).prod = 1 := fun _ ↦ by simp
  simp only [h1]
  by_cases hσ : σ = 1
  · subst hσ
    rw [ite_eq_left rfl]
    have huniv : (Finset.univ.filter fun f : Fin 0 → Fin d × Fin d ↦
        ((∀ i : Fin 0, (f i).1 < (f i).2) ∧ StrictMono fun i : Fin 0 ↦ (f i).2) ∧
          (1 : Equiv.Perm (Fin d)) = 1) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨fun i ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i⟩, trivial⟩
    rw [Finset.filter_filter, huniv, Finset.card_univ, Fintype.card_unique]
  · rw [ite_eq_right hσ]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f _ ↦ ?_)
    exact Ne.symm hσ

@[simp] theorem strictlyMonotoneFactorCount_of_lt {d k : ℕ} (hdk : d < k)
    (σ : Equiv.Perm (Fin d)) :
    strictlyMonotoneFactorCount k σ = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf ↦ ?_)
  have hstrict : StrictMono (fun i : Fin k ↦ (f i).2) := (Finset.mem_filter.mp hf).2.2
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin d) :=
    Fintype.card_le_of_injective _ hstrict.injective
  simp only [Fintype.card_fin] at hle
  exact False.elim (Nat.not_le_of_gt hdk hle)

private lemma finset_prod_eq_list_ofFn_prod {M : Type*} [CommMonoid M] (k : ℕ) (g : Fin k → M) :
    (∏ i : Fin k, g i) = (List.ofFn g).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ih]

private lemma list_ofFn_prod_sum {d : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (b : Fin k → Fin d) :
    (List.ofFn fun i : Fin k ↦ Equiv.Perm.jucysMurphy R (b i)).prod =
      ∑ a ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.univ.filter (· < b i)),
        MonoidAlgebra.single (transpTupleProd fun i : Fin k ↦ (a i, b i)) (1 : R) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    have hpi : (Fintype.piFinset fun i : Fin 0 ↦ Finset.univ.filter (· < b i)) = Finset.univ := by
      ext a; simp
    rw [hpi]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    simp [transpTupleProd]
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hj0 : Equiv.Perm.jucysMurphy R (b 0) =
        ∑ a₀ ∈ Finset.univ.filter (· < b 0),
          MonoidAlgebra.single (Equiv.swap a₀ (b 0)) (1 : R) :=
      Equiv.Perm.jucysMurphy_def R (b 0)
    have htail : (List.ofFn fun i : Fin k ↦ Equiv.Perm.jucysMurphy R (b i.succ)).prod =
        ∑ a ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.univ.filter (· < b i.succ)),
          MonoidAlgebra.single (transpTupleProd fun i : Fin k ↦ (a i, b i.succ)) (1 : R) :=
      ih (fun i ↦ b i.succ)
    rw [hj0, htail, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ hEq ↦ ?_) (fun a ha ↦ ?_) (fun p _ ↦ ?_)
    · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr fun i ↦ Fin.cases hp₁
        (fun j ↦ Fintype.mem_piFinset.mp hp₂ j) i
    · have h0 : p₁.1 = p₂.1 := by simpa using congrFun hEq 0
      have htail' : p₁.2 = p₂.2 := funext fun j ↦ by simpa using congrFun hEq j.succ
      exact Prod.ext h0 htail'
    · refine ⟨(a 0, a ∘ Fin.succ), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp ha 0,
        Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp ha j.succ⟩, ?_⟩
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    · congr 1
      simp only [transpTupleProd, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

private def powersetCardEquivStrictMono (d k : ℕ) :
    {s : Finset (Fin d) // s.card = k} ≃ {b : Fin k → Fin d // StrictMono b} where
  toFun t := ⟨fun j ↦ (t.1.orderIsoOfFin t.2 j : Fin d),
    fun _ _ hij ↦ Subtype.mk_lt_mk.mp ((t.1.orderIsoOfFin t.2).strictMono hij)⟩
  invFun b := ⟨Finset.univ.image b.1,
    by rw [Finset.card_image_of_injective _ b.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  left_inv t := Subtype.ext <| by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.1.orderIsoOfFin t.2 j).2
    · intro hx
      exact ⟨(t.1.orderIsoOfFin t.2).symm ⟨x, hx⟩,
        congrArg Subtype.val ((t.1.orderIsoOfFin t.2).apply_symm_apply ⟨x, hx⟩)⟩
  right_inv b := Subtype.ext <| by
    let s := Finset.univ.image b.1
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ b.2.injective, Finset.card_univ, Fintype.card_fin]
    let f₁ : Fin k → Fin d := fun j ↦ (s.orderIsoOfFin hs j : Fin d)
    have hf₁ : StrictMono f₁ := fun _ _ hij ↦
      Subtype.mk_lt_mk.mp ((s.orderIsoOfFin hs).strictMono hij)
    have hrange : Set.range f₁ = Set.range b.1 := by
      ext x
      simp only [Set.mem_range, f₁]
      constructor
      · rintro ⟨j, rfl⟩
        have hmem := (s.orderIsoOfFin hs j).2
        simp only [s, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        exact hmem
      · rintro ⟨j, rfl⟩
        have hmem : b.1 j ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        exact ⟨(s.orderIsoOfFin hs).symm ⟨b.1 j, hmem⟩,
          congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨b.1 j, hmem⟩)⟩
    exact (hf₁.range_inj_of_wellFoundedLT b.2).mp hrange

/-- **Jucys--Murphy strictly monotone Hurwitz theorem**: evaluating `esymm (Fin d) R k` at the
Jucys--Murphy elements `(J_0, ..., J_{d-1})` yields
`∑ σ : S_d, (strictlyMonotoneFactorCount k σ : R) • [σ]`. -/
theorem jucysMurphyEval_esymm_eq_sum_strictlyMonotoneFactorCount (R : Type*) [CommRing R]
    (d k : ℕ) :
    TauCeti.jucysMurphyEval R d (MvPolynomial.esymm (Fin d) R k) =
      ∑ σ : Equiv.Perm (Fin d),
        (strictlyMonotoneFactorCount k σ : R) • MonoidAlgebra.single σ (1 : R) := by
  classical
  let B := Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := d)))
  have hcomm : IsMulCommutative B := Algebra.isMulCommutative_adjoin R
    (s := Set.range (Equiv.Perm.jucysMurphy R (n := d)))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact Equiv.Perm.commute_jucysMurphy R i j)
  let _ : IsMulCommutative B := hcomm
  let _ : CommSemiring B :=
    { toSemiring := inferInstance
      mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  let f : Fin d → B := fun i ↦ ⟨Equiv.Perm.jucysMurphy R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  rw [TauCeti.jucysMurphyEval_def]
  change B.val (MvPolynomial.aeval f (MvPolynomial.esymm (Fin d) R k)) = _
  rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
  have hsum_b : (∑ t : {s : Finset (Fin d) // s.card = k},
      B.val (MvPolynomial.aeval f
        (∏ i ∈ (t : Finset (Fin d)), (MvPolynomial.X i : MvPolynomial (Fin d) R)))) =
      ∑ b : {b : Fin k → Fin d // StrictMono b}, B.val (∏ i : Fin k, f (b.1 i)) := by
    refine Fintype.sum_equiv (powersetCardEquivStrictMono d k)
      (fun t : {s : Finset (Fin d) // s.card = k} ↦
        B.val (MvPolynomial.aeval f
          (∏ i ∈ (t : Finset (Fin d)), (MvPolynomial.X i : MvPolynomial (Fin d) R))))
      (fun b : {b : Fin k → Fin d // StrictMono b} ↦ B.val (∏ i : Fin k, f (b.1 i)))
      fun t ↦ ?_
    congr 1
    rw [map_prod]
    simp_rw [MvPolynomial.aeval_X]
    rw [← Finset.prod_coe_sort t.1]
    exact (Fintype.prod_equiv (t.1.orderIsoOfFin t.2).toEquiv
      (fun j : Fin k ↦ f ((powersetCardEquivStrictMono d k t).1 j))
      (fun x : t.1 ↦ f x.1)
      fun _ ↦ rfl).symm
  rw [map_sum, hsum_b]
  have hterm : ∀ b : {b : Fin k → Fin d // StrictMono b},
      B.val (∏ i : Fin k, f (b.1 i)) =
        ∑ a ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.univ.filter (· < b.1 i)),
          MonoidAlgebra.single (transpTupleProd fun i : Fin k ↦ (a i, b.1 i)) (1 : R) := fun b ↦ by
    rw [finset_prod_eq_list_ofFn_prod (M := B), map_list_prod]
    simp only [List.map_ofFn]
    exact list_ofFn_prod_sum k b.1
  simp_rw [hterm]
  have hsigma : (∑ b : {b : Fin k → Fin d // StrictMono b},
      ∑ a ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.univ.filter (· < b.1 i)),
        MonoidAlgebra.single (transpTupleProd fun i : Fin k ↦ (a i, b.1 i)) (1 : R)) =
      ∑ f ∈ strictlyMonotoneTupleSet d k, MonoidAlgebra.single (transpTupleProd f) (1 : R) := by
    refine Eq.trans (Finset.sum_sigma' (s := Finset.univ)
      (t := fun b : {b : Fin k → Fin d // StrictMono b} ↦
        Fintype.piFinset (fun i : Fin k ↦ Finset.univ.filter (· < b.1 i)))
      (f := fun b a ↦ MonoidAlgebra.single
        (transpTupleProd fun i : Fin k ↦ (a i, b.1 i)) (1 : R))) ?_
    refine Finset.sum_bij (fun p _ ↦ fun i : Fin k ↦ (p.2 i, p.1.1 i))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ rfl)
    · have ha := (Finset.mem_sigma.mp hp).2
      rw [Fintype.mem_piFinset] at ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp (ha i)).2,
        p.1.2⟩
    · have hb : p₁.1 = p₂.1 := Subtype.ext (funext fun i ↦ congrArg Prod.snd (congrFun hEq i))
      have ha : p₁.2 = p₂.2 := funext fun i ↦ congrArg Prod.fst (congrFun hEq i)
      exact Sigma.ext hb (heq_of_eq ha)
    · have hg' := (Finset.mem_filter.mp hg).2
      refine ⟨⟨⟨fun i ↦ (g i).2, hg'.2⟩, fun i ↦ (g i).1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'.1 i⟩⟩, ?_⟩
      ext i <;> simp
  rw [hsigma]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := strictlyMonotoneTupleSet d k)
    (t := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (g := transpTupleProd) (fun _ _ ↦ Finset.mem_univ _)
    (fun f ↦ MonoidAlgebra.single (transpTupleProd f) (1 : R))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hconst : (∑ f ∈ (strictlyMonotoneTupleSet d k).filter (fun f ↦ transpTupleProd f = σ),
      MonoidAlgebra.single (transpTupleProd f) (1 : R)) =
      ∑ _ ∈ (strictlyMonotoneTupleSet d k).filter (fun f ↦ transpTupleProd f = σ),
        MonoidAlgebra.single σ (1 : R) :=
    Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, strictlyMonotoneFactorCount]

/-- Evaluating any polynomial `P ∈ MvPolynomial (Fin d) ℝ` at the Jucys--Murphy elements in
`TauCeti.spechtOrthogonalRep lam` acts diagonally on every standard Young tableau basis vector
`e_T`, with eigenvalue `MvPolynomial.eval c_T P` where `c_T(k) = cellContent(T⁻¹(k))`. -/
private lemma spechtOrthogonalRep_jucysMurphyEval_basisFun {d : ℕ} (lam : d.Partition)
    (P : MvPolynomial (Fin d) ℝ)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (TauCeti.spechtOrthogonalRep lam).asAlgebraHom (TauCeti.jucysMurphyEval ℝ d P)
        (EuclideanSpace.basisFun _ ℝ T) =
      (MvPolynomial.eval
          (fun k : Fin d ↦ (YoungDiagram.cellContent
            (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ))
          P) •
        EuclideanSpace.basisFun _ ℝ T := by
  let ρ := TauCeti.spechtOrthogonalRep lam
  let V := EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] (V →ₗ[ℝ] V) :=
    ρ.asAlgebraHom.comp (TauCeti.jucysMurphyEval ℝ d)
  let cT : Fin d → ℝ := fun k ↦ (YoungDiagram.cellContent
    (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ)
  change φ P (EuclideanSpace.basisFun _ ℝ T) = MvPolynomial.eval cT P • _
  induction P using MvPolynomial.induction_on with
  | C a =>
    have ha : MvPolynomial.C a = a • (1 : MvPolynomial (Fin d) ℝ) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    rw [ha, map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul, MvPolynomial.eval_C, map_one, mul_one]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_apply_eq_comp]
    have hk : φ (MvPolynomial.X k) (EuclideanSpace.basisFun _ ℝ T) =
        cT k • EuclideanSpace.basisFun _ ℝ T := by
      change ρ.asAlgebraHom (TauCeti.jucysMurphyEval ℝ d (MvPolynomial.X k)) _ = _
      rw [TauCeti.jucysMurphyEval_X]
      exact TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun lam T k
    rw [hk, map_smul, hp, smul_smul, mul_comm (MvPolynomial.eval cT p)]

/-- Evaluating a symmetric polynomial `P ∈ MvPolynomial (Fin d) ℝ` at `c_T(k) = cellContent(T⁻¹(k))`
is independent of the standard Young tableau `T` and equals `MvPolynomial.eval c₀ P` for any fixed
indexing `e : Fin d ≃ (ofPartition lam).cells`. -/
private lemma eval_cellContent_eq_of_isSymmetric {d : ℕ} (lam : d.Partition)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.IsSymmetric)
    (e₁ e₂ : Fin d ≃ (ofPartition lam).cells) :
    MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e₁ k).1 : ℝ)) P =
      MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e₂ k).1 : ℝ)) P := by
  let σ : Equiv.Perm (Fin d) := e₂.trans e₁.symm
  have hcomp : (fun k : Fin d ↦ (YoungDiagram.cellContent (e₂ k).1 : ℝ)) =
      (fun k : Fin d ↦ (YoungDiagram.cellContent (e₁ k).1 : ℝ)) ∘ σ := by
    ext k
    simp [σ]
  rw [hcomp, ← MvPolynomial.eval_rename]
  exact congrArg (MvPolynomial.eval _) (hP σ).symm

/-- For any symmetric polynomial `P ∈ MvPolynomial (Fin d) ℝ` and any bijection
`e : Fin d ≃ (ofPartition lam).cells`, the central operator `jucysMurphyEval ℝ d P` acts on the
Specht module `S^λ` by the scalar `MvPolynomial.eval (fun k ↦ cellContent (e k)) P`, and its
character pairing satisfies
`∑ σ : S_d, coeff_σ(P(J)) * χ^λ(σ) = dim(S^λ) * P(contents(λ))`. -/
theorem sum_jucysMurphyEval_coeff_mul_spechtChar {d : ℕ} (lam : d.Partition)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.IsSymmetric)
    (e : Fin d ≃ (ofPartition lam).cells) :
    ∑ σ : Equiv.Perm (Fin d),
        ((TauCeti.jucysMurphyEval ℝ d P).coeff σ) * (TauCeti.spechtChar lam σ : ℝ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) *
        MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : ℝ)) P := by
  classical
  let ρ := TauCeti.spechtOrthogonalRep lam
  let V := EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))
  let μ : ℝ := MvPolynomial.eval (fun k : Fin d ↦ (YoungDiagram.cellContent (e k).1 : ℝ)) P
  let op : V →ₗ[ℝ] V := ρ.asAlgebraHom (TauCeti.jucysMurphyEval ℝ d P)
  have hop_id : op = μ • LinearMap.id := by
    let b :=
      (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
    refine b.ext fun T ↦ ?_
    simp only [b, OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply, op]
    rw [spechtOrthogonalRep_jucysMurphyEval_basisFun]
    congr 1
    let eT : Fin d ≃ (ofPartition lam).cells :=
      (Fin.castOrderIso (YoungDiagram.card_ofPartition lam).symm).toEquiv.trans T.toTableau.symm
    exact eval_cellContent_eq_of_isSymmetric lam P hP eT e
  have htr1 : LinearMap.trace ℝ V op = (Module.finrank ℝ V : ℝ) * μ := by
    rw [hop_id, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  obtain ⟨eIso⟩ := TauCeti.nonempty_equiv_spechtOrthogonalRep lam
  have hfinV : Module.finrank ℝ V = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
    rw [← TauCeti.finrank_spechtModuleℝ lam]
    exact eIso.toLinearEquiv.finrank_eq
  have hchar : ∀ σ : Equiv.Perm (Fin d),
      LinearMap.trace ℝ V (ρ σ) = (TauCeti.spechtChar lam σ : ℝ) := fun σ ↦ by
    have h1 : LinearMap.trace ℝ V (ρ σ) = ρ.character σ := rfl
    have h2 := congrFun (Representation.char_iso eIso) σ
    rw [h1, h2, ← TauCeti.character_spechtModuleℝ_intCast]
    rfl
  have hdecomp : TauCeti.jucysMurphyEval ℝ d P =
      ∑ σ : Equiv.Perm (Fin d),
        ((TauCeti.jucysMurphyEval ℝ d P).coeff σ) • MonoidAlgebra.single σ (1 : ℝ) := by
    ext τ
    symm
    change (∑ σ : Equiv.Perm (Fin d),
        ((TauCeti.jucysMurphyEval ℝ d P).coeff σ) • MonoidAlgebra.single σ (1 : ℝ)).coeff τ =
      (TauCeti.jucysMurphyEval ℝ d P).coeff τ
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have ht : ∀ σ : Equiv.Perm (Fin d),
        ((TauCeti.jucysMurphyEval ℝ d P).coeff σ • MonoidAlgebra.single σ (1 : ℝ) :
          MonoidAlgebra ℝ (Equiv.Perm (Fin d))).coeff τ =
          if σ = τ then (TauCeti.jucysMurphyEval ℝ d P).coeff τ else 0 := fun σ ↦ by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
      by_cases h : σ = τ
      · subst h; rw [ite_eq_left rfl, Finsupp.single_eq_same]
      · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]
    rw [Finset.sum_congr rfl fun σ _ ↦ ht σ, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ τ)]
  have htr2 : LinearMap.trace ℝ V op =
      ∑ σ : Equiv.Perm (Fin d),
        ((TauCeti.jucysMurphyEval ℝ d P).coeff σ) * (TauCeti.spechtChar lam σ : ℝ) := by
    dsimp only [op]
    conv_lhs => rw [hdecomp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, Representation.asAlgebraHom_single, one_smul, map_smul, smul_eq_mul, hchar]
  rw [← htr2, htr1, hfinV]

/-- Character pairing for strictly monotone Hurwitz factorizations:
`∑ σ : S_d, strictlyMonotoneFactorCount k σ * χ^λ(σ) = dim(S^λ) * e_k(contents(λ))`. -/
theorem sum_strictlyMonotoneFactorCount_mul_spechtChar (R : Type*) [CommRing R] [Algebra ℝ R]
    {d : ℕ} (lam : d.Partition) (k : ℕ) (e : Fin d ≃ (ofPartition lam).cells) :
    ∑ σ : Equiv.Perm (Fin d),
        (strictlyMonotoneFactorCount k σ : R) * (TauCeti.spechtChar lam σ : R) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
        MvPolynomial.eval
          (fun i : Fin d ↦ (YoungDiagram.cellContent (e i).1 : R))
          (MvPolynomial.esymm (Fin d) R k) := by
  have hreal := sum_jucysMurphyEval_coeff_mul_spechtChar lam (MvPolynomial.esymm (Fin d) ℝ k)
    (MvPolynomial.esymm_isSymmetric (Fin d) ℝ k) e
  have hcoeff : ∀ σ : Equiv.Perm (Fin d),
      (TauCeti.jucysMurphyEval ℝ d (MvPolynomial.esymm (Fin d) ℝ k)).coeff σ =
        (strictlyMonotoneFactorCount k σ : ℝ) := fun σ ↦ by
    rw [jucysMurphyEval_esymm_eq_sum_strictlyMonotoneFactorCount]
    change (∑ τ : Equiv.Perm (Fin d),
        (strictlyMonotoneFactorCount k τ : ℝ) • MonoidAlgebra.single τ (1 : ℝ)).coeff σ = _
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have ht : ∀ τ : Equiv.Perm (Fin d),
        ((strictlyMonotoneFactorCount k τ : ℝ) • MonoidAlgebra.single τ (1 : ℝ) :
          MonoidAlgebra ℝ (Equiv.Perm (Fin d))).coeff σ =
          if τ = σ then (strictlyMonotoneFactorCount k σ : ℝ) else 0 := fun τ ↦ by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
      by_cases h : τ = σ
      · subst h; rw [ite_eq_left rfl, Finsupp.single_eq_same]
      · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]
    rw [Finset.sum_congr rfl fun τ _ ↦ ht τ, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ)]
  simp_rw [hcoeff] at hreal
  have hr := congrArg (algebraMap ℝ R) hreal
  simp only [map_sum, map_mul, map_natCast, map_intCast] at hr
  have hev : algebraMap ℝ R
      (MvPolynomial.eval (fun i : Fin d ↦ (YoungDiagram.cellContent (e i).1 : ℝ))
        (MvPolynomial.esymm (Fin d) ℝ k)) =
      MvPolynomial.eval (fun i : Fin d ↦ (YoungDiagram.cellContent (e i).1 : R))
        (MvPolynomial.esymm (Fin d) R k) := by
    have hmap : MvPolynomial.map (algebraMap ℝ R) (MvPolynomial.esymm (Fin d) ℝ k) =
        MvPolynomial.esymm (Fin d) R k := by
      simp [MvPolynomial.map_esymm]
    rw [← hmap, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom]
    change ((algebraMap ℝ R).comp (MvPolynomial.eval
      (fun i : Fin d ↦ (YoungDiagram.cellContent (e i).1 : ℝ))))
      (MvPolynomial.esymm (Fin d) ℝ k) =
      (MvPolynomial.eval₂Hom (algebraMap ℝ R)
        (fun i : Fin d ↦ (YoungDiagram.cellContent (e i).1 : R)))
      (MvPolynomial.esymm (Fin d) ℝ k)
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp))
      (MvPolynomial.esymm (Fin d) ℝ k)
  rwa [hev] at hr

/-- **Jucys--Murphy generating product over `R`**:
`((List.finRange d).map fun k ↦ N • 1 + J_k).prod = ∑ σ : S_d, N^{orbitCount σ} • [σ]`. -/
theorem jucysMurphyProd_add_eq_sum_orbitCount (R : Type*) [CommRing R] (N d : ℕ) :
    ((List.finRange d).map fun k : Fin d ↦
        (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ σ : Equiv.Perm (Fin d),
        (N : R) ^ TauCeti.orbitCount σ • MonoidAlgebra.single σ 1 := by
  induction d with
  | zero =>
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [List.finRange_zero, List.map_nil, List.prod_nil, huniv, Finset.sum_singleton,
      TauCeti.orbitCount_one, Nat.card_fin, pow_zero, one_smul]
    rfl
  | succ d ih =>
    have hfinRange :
        List.finRange (d + 1) = (List.finRange d).map Fin.castSucc ++ [Fin.last d] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_finRange] at hi
      by_cases h : i < d
      · rw [List.getElem_append_left (by simpa using h)]
        simp
      · have hi_eq : i = d := by omega
        subst hi_eq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [hfinRange, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_map]
    let ι : MonoidAlgebra R (Equiv.Perm (Fin d)) →ₐ[R]
        MonoidAlgebra R (Equiv.Perm (Fin (d + 1))) :=
      MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
    have hmap :
        ((List.finRange d).map ((fun k : Fin (d + 1) ↦
            (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin (d + 1)))) +
              Equiv.Perm.jucysMurphy R k) ∘ Fin.castSucc)).prod =
          ι (((List.finRange d).map fun k : Fin d ↦
            (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
              Equiv.Perm.jucysMurphy R k).prod) := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [map_add, map_smul, map_one]
      congr 1
      rw [show ι = MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d) from rfl,
        Equiv.Perm.finCastSuccHom_def]
      exact (TauCeti.mapDomainAlgHom_finSumPerm_jucysMurphy R k).symm
    rw [hmap, ih, map_sum]
    simp_rw [map_smul, ι, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    have hj : Equiv.Perm.jucysMurphy R (Fin.last d) =
        ∑ a : Fin d, MonoidAlgebra.single (Equiv.swap a.castSucc (Fin.last d)) (1 : R) := by
      symm
      rw [Equiv.Perm.jucysMurphy_def]
      refine Finset.sum_bij (fun a _ ↦ (a : Fin d).castSucc)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last a⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)
        (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hj, mul_add, mul_smul_comm, mul_one, Finset.sum_mul]
    simp_rw [Finset.smul_sum, Finset.mul_sum]
    have hmul_s : ∀ (σ τ : Equiv.Perm (Fin (d + 1))) (c : R),
        (c • MonoidAlgebra.single σ (1 : R)) * MonoidAlgebra.single τ (1 : R) =
          c • MonoidAlgebra.single (σ * τ) (1 : R) := fun σ τ c ↦ by
      rw [Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    have hsplit : (∑ π : Equiv.Perm (Fin (d + 1)),
          (N : R) ^ TauCeti.orbitCount π • MonoidAlgebra.single π (1 : R)) =
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (d + 1)) ↦
            π (Fin.last d) = Fin.last d),
          (N : R) ^ TauCeti.orbitCount π • MonoidAlgebra.single π (1 : R)) +
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (d + 1)) ↦
            π (Fin.last d) ≠ Fin.last d),
          (N : R) ^ TauCeti.orbitCount π • MonoidAlgebra.single π (1 : R) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have horbit_cast : ∀ σ : Equiv.Perm (Fin d),
        TauCeti.orbitCount (Equiv.Perm.finCastSuccHom d σ) = TauCeti.orbitCount σ + 1 := fun σ ↦ by
      have hinj : Function.Injective (Fin.castSucc : Fin d → Fin (d + 1)) :=
        Fin.castSucc_injective d
      have hne : ∀ x : Fin d, x.castSucc ≠ Fin.last d := Fin.castSucc_ne_last
      have hsurj : ∀ y : Fin (d + 1), y ≠ Fin.last d → ∃ x : Fin d, x.castSucc = y :=
        fun y hy ↦
          ⟨⟨y.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) fun h ↦ hy (Fin.ext h)⟩, Fin.ext rfl⟩
      have hsemi : Function.Semiconj (Fin.castSucc : Fin d → Fin (d + 1)) σ
          (Equiv.Perm.finCastSuccHom d σ) :=
        fun i ↦ (Equiv.Perm.finCastSuccHom_apply_castSucc σ i).symm
      exact (TauCeti.orbitCount_add_one_eq_of_semiconj hinj hne hsurj hsemi).symm
    have horbit_swap : ∀ (σ : Equiv.Perm (Fin d)) (a : Fin d),
        TauCeti.orbitCount (Equiv.Perm.finCastSuccHom d σ * Equiv.swap a.castSucc (Fin.last d)) =
          TauCeti.orbitCount σ := fun σ a ↦ by
      have hp : Equiv.Perm.finCastSuccHom d σ (Fin.last d) = Fin.last d :=
        Equiv.Perm.finCastSuccHom_apply_last σ
      have h := TauCeti.orbitCount_mul_swap_add_one hp (Fin.castSucc_ne_last a)
      rw [horbit_cast] at h
      omega
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun σ _ ↦ Equiv.Perm.finCastSuccHom d σ)
        (fun σ _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Equiv.Perm.finCastSuccHom_apply_last σ⟩)
        (fun _ _ _ _ h ↦ Equiv.Perm.finCastSuccHom_injective d h)
        (fun π hπ ↦ ?_)
        (fun σ _ ↦ ?_)
      · have hmem : π ∈ Equiv.Perm.finLastStabilizer d :=
          Equiv.Perm.mem_finLastStabilizer_iff.mpr (Finset.mem_filter.mp hπ).2
        exact ⟨(Equiv.Perm.finCastSuccRangeEquiv d).symm ⟨π, hmem⟩, Finset.mem_univ _,
          Equiv.Perm.finCastSuccHom_finCastSuccRangeEquiv_symm ⟨π, hmem⟩⟩
      · rw [horbit_cast, pow_succ, mul_smul, smul_comm (N : R),
          Nat.cast_smul_eq_nsmul R N]
    · rw [Finset.sum_comm]
      have hbij : (∑ p : Fin d × Equiv.Perm (Fin d),
            ((N : R) ^ TauCeti.orbitCount p.2 •
              MonoidAlgebra.single (Equiv.Perm.finCastSuccHom d p.2) (1 : R)) *
              MonoidAlgebra.single (Equiv.swap p.1.castSucc (Fin.last d)) (1 : R)) =
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (d + 1)) ↦
              π (Fin.last d) ≠ Fin.last d),
            (N : R) ^ TauCeti.orbitCount π • MonoidAlgebra.single π (1 : R) := by
        refine Finset.sum_bij
          (fun p _ ↦ Equiv.Perm.finCastSuccHom d p.2 * Equiv.swap p.1.castSucc (Fin.last d))
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Equiv.Perm.mul_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
              Fin.castSucc_ne_last]⟩)
          (fun ⟨a₁, σ₁⟩ _ ⟨a₂, σ₂⟩ _ hEq ↦ ?_)
          (fun π hπ ↦ ?_)
          (fun ⟨a, σ⟩ _ ↦ by rw [hmul_s, horbit_swap])
        · have hinv := congrArg (fun (τ : Equiv.Perm (Fin (d + 1))) ↦ τ⁻¹ (Fin.last d)) hEq
          change (Equiv.swap a₁.castSucc (Fin.last d))⁻¹
              ((Equiv.Perm.finCastSuccHom d σ₁)⁻¹ (Fin.last d)) =
            (Equiv.swap a₂.castSucc (Fin.last d))⁻¹
              ((Equiv.Perm.finCastSuccHom d σ₂)⁻¹ (Fin.last d)) at hinv
          rw [← map_inv (Equiv.Perm.finCastSuccHom d), ← map_inv (Equiv.Perm.finCastSuccHom d),
            Equiv.Perm.finCastSuccHom_apply_last, Equiv.Perm.finCastSuccHom_apply_last,
            Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_apply_right, Equiv.swap_apply_right] at hinv
          have ha : a₁ = a₂ := Fin.castSucc_injective d hinv
          subst ha
          have hσ_cast : Equiv.Perm.finCastSuccHom d σ₁ = Equiv.Perm.finCastSuccHom d σ₂ :=
            mul_right_cancel hEq
          have hσ : σ₁ = σ₂ := Equiv.Perm.finCastSuccHom_injective d hσ_cast
          exact Prod.ext rfl hσ
        · have hne : π (Fin.last d) ≠ Fin.last d := (Finset.mem_filter.mp hπ).2
          have hinv_ne : π⁻¹ (Fin.last d) ≠ Fin.last d := fun h ↦
            hne (by calc π (Fin.last d) = π (π⁻¹ (Fin.last d)) := by rw [h]
              _ = Fin.last d := by simp)
          let a : Fin d := ⟨(π⁻¹ (Fin.last d)).val, by
            have hlt : (π⁻¹ (Fin.last d)).val < d + 1 := (π⁻¹ (Fin.last d)).isLt
            have hne_val : (π⁻¹ (Fin.last d)).val ≠ d := fun h ↦ hinv_ne (Fin.ext h)
            omega⟩
          have ha_eq : a.castSucc = π⁻¹ (Fin.last d) := Fin.ext rfl
          let τ := π * Equiv.swap a.castSucc (Fin.last d)
          have hτ_last : τ (Fin.last d) = Fin.last d := by
            simp [τ, Equiv.Perm.mul_apply, ha_eq]
          have hmem : τ ∈ Equiv.Perm.finLastStabilizer d :=
            Equiv.Perm.mem_finLastStabilizer_iff.mpr hτ_last
          let σ : Equiv.Perm (Fin d) := (Equiv.Perm.finCastSuccRangeEquiv d).symm ⟨τ, hmem⟩
          have hσ_eq : Equiv.Perm.finCastSuccHom d σ = τ :=
            Equiv.Perm.finCastSuccHom_finCastSuccRangeEquiv_symm ⟨τ, hmem⟩
          refine ⟨(a, σ), Finset.mem_univ _, ?_⟩
          rw [hσ_eq]
          simp [τ, mul_assoc]
      rw [← Fintype.sum_prod_type', hbij]

/-- Character evaluation for `∏_{k < d} (N + J_k)`:
`∑ σ : S_d, N^{orbitCount σ} * χ^λ(σ) = dim(S^λ) * [N]^λ`. -/
theorem jucysMurphyProd_spechtChar_eq_diagramRisingFactorial (N d : ℕ) (lam : d.Partition) :
    ∑ σ : Equiv.Perm (Fin d), (N : ℝ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℝ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) *
        YoungDiagram.diagramRisingFactorial (N : ℝ) (ofPartition lam) := by
  let P : MvPolynomial (Fin d) ℝ := ∏ k : Fin d, (MvPolynomial.C (N : ℝ) + MvPolynomial.X k)
  have hP_sym : P.IsSymmetric := by
    intro σ
    rw [map_prod]
    simp only [map_add, MvPolynomial.rename_C, MvPolynomial.rename_X]
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hP_eval : TauCeti.jucysMurphyEval ℝ d P =
      ((List.finRange d).map fun k : Fin d ↦
        (N : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy ℝ k).prod := by
    dsimp only [P]
    have hcomm :
        IsMulCommutative (Algebra.adjoin ℝ (Set.range (Equiv.Perm.jucysMurphy ℝ (n := d)))) :=
      Algebra.isMulCommutative_adjoin ℝ
        (s := Set.range (Equiv.Perm.jucysMurphy ℝ (n := d)))
        (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact Equiv.Perm.commute_jucysMurphy ℝ i j)
    let B := Algebra.adjoin ℝ (Set.range (Equiv.Perm.jucysMurphy ℝ (n := d)))
    let _ : IsMulCommutative B := hcomm
    let _ : CommSemiring B :=
      { toSemiring := inferInstance
        mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
    let f : Fin d → B := fun i ↦ ⟨Equiv.Perm.jucysMurphy ℝ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    rw [TauCeti.jucysMurphyEval_def]
    change B.val (MvPolynomial.aeval f
      (∏ k : Fin d, (MvPolynomial.C (N : ℝ) + MvPolynomial.X k))) = _
    rw [map_prod, finset_prod_eq_list_ofFn_prod (M := B), map_list_prod]
    have hofFn : (List.ofFn fun k : Fin d ↦
          MvPolynomial.aeval f (MvPolynomial.C (N : ℝ) + MvPolynomial.X k)).map B.val =
        (List.finRange d).map fun k : Fin d ↦
          (N : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin d))) +
            Equiv.Perm.jucysMurphy ℝ k := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange]
      simp only [map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one, f]
      rfl
    exact congrArg List.prod hofFn
  classical
  let e : Fin d ≃ (ofPartition lam).cells :=
    ((Fintype.equivFinOfCardEq (by simp)).symm)
  have hchar := sum_jucysMurphyEval_coeff_mul_spechtChar lam P hP_sym e
  rw [hP_eval, jucysMurphyProd_add_eq_sum_orbitCount] at hchar
  have hcoeff : ∀ σ : Equiv.Perm (Fin d),
      (∑ τ : Equiv.Perm (Fin d),
          (N : ℝ) ^ TauCeti.orbitCount τ • MonoidAlgebra.single τ (1 : ℝ)).coeff σ =
        (N : ℝ) ^ TauCeti.orbitCount σ := fun σ ↦ by
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have ht : ∀ τ : Equiv.Perm (Fin d),
        ((N : ℝ) ^ TauCeti.orbitCount τ • MonoidAlgebra.single τ (1 : ℝ) :
          MonoidAlgebra ℝ (Equiv.Perm (Fin d))).coeff σ =
          if τ = σ then (N : ℝ) ^ TauCeti.orbitCount σ else 0 := fun τ ↦ by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
      by_cases h : τ = σ
      · subst h; rw [ite_eq_left rfl, Finsupp.single_eq_same]
      · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]
    rw [Finset.sum_congr rfl fun τ _ ↦ ht τ, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ)]
  simp_rw [hcoeff] at hchar
  rw [hchar]
  congr 1
  dsimp only [P]
  rw [map_prod, YoungDiagram.diagramRisingFactorial_def]
  simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, YoungDiagram.cellContent_def,
    Int.cast_sub, Int.cast_natCast]
  have hprod : (∏ x : Fin d, ((N : ℝ) + ((e x).1.2 : ℝ) - ((e x).1.1 : ℝ))) =
      ∏ c ∈ (ofPartition lam).cells, ((N : ℝ) + (c.2 : ℝ) - (c.1 : ℝ)) := by
    rw [← Finset.prod_coe_sort (ofPartition lam).cells]
    exact Fintype.prod_equiv e (fun x ↦ (N : ℝ) + ((e x).1.2 : ℝ) - ((e x).1.1 : ℝ))
      (fun c ↦ (N : ℝ) + (c.1.2 : ℝ) - (c.1.1 : ℝ)) fun k ↦ rfl
  rw [← hprod]
  refine Finset.prod_congr rfl fun k _ ↦ by ring

/-- For arbitrary `R` with `[CommRing R] [Algebra ℚ R]` and any `N : R`, evaluating `∏ (N + c)`
over `c ∈ lam` equals `diagramRisingFactorial N (ofPartition lam)` via polynomial extrapolation
in `N`. -/
theorem jucysMurphyProd_spechtChar_eq_diagramRisingFactorial_gen (R : Type*) [CommRing R]
    [Algebra ℚ R] (N : R) (d : ℕ) (lam : d.Partition) :
    ∑ σ : Equiv.Perm (Fin d),
        N ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : R) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
  let P : Polynomial ℚ :=
    ∑ σ : Equiv.Perm (Fin d),
      Polynomial.C (TauCeti.spechtChar lam σ : ℚ) * Polynomial.X ^ TauCeti.orbitCount σ
  let Q : Polynomial ℚ :=
    Polynomial.C (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) *
      ∏ c ∈ (ofPartition lam).cells,
        (Polynomial.X + Polynomial.C ((c.2 : ℚ) - (c.1 : ℚ)))
  have hPQ_nat : ∀ n : ℕ, Polynomial.eval (n : ℚ) P = Polynomial.eval (n : ℚ) Q := fun n ↦ by
    have hreal := jucysMurphyProd_spechtChar_eq_diagramRisingFactorial n d lam
    have h1 : Polynomial.eval (n : ℚ) P =
        ∑ σ : Equiv.Perm (Fin d),
          (n : ℚ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℚ) := by
      rw [← Polynomial.coe_aeval_eq_eval]
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        eq_ratCast, Rat.cast_intCast, mul_comm]
    have h2 : Polynomial.eval (n : ℚ) Q =
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) *
          YoungDiagram.diagramRisingFactorial (n : ℚ) (ofPartition lam) := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X, YoungDiagram.diagramRisingFactorial_def]
      congr 1
      refine Finset.prod_congr rfl fun c _ ↦ by ring
    have h3 : algebraMap ℚ ℝ (Polynomial.eval (n : ℚ) P) =
        algebraMap ℚ ℝ (Polynomial.eval (n : ℚ) Q) := by
      rw [h1, h2, map_sum, map_mul, map_natCast]
      have hlhs : (∑ σ : Equiv.Perm (Fin d),
            algebraMap ℚ ℝ ((n : ℚ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℚ))) =
          ∑ σ : Equiv.Perm (Fin d),
            (n : ℝ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℝ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [map_mul, map_pow, map_natCast, map_intCast]
      have hrf : algebraMap ℚ ℝ (YoungDiagram.diagramRisingFactorial (n : ℚ) (ofPartition lam)) =
          YoungDiagram.diagramRisingFactorial (n : ℝ) (ofPartition lam) := by
        simpa using YoungDiagram.map_diagramRisingFactorial (algebraMap ℚ ℝ)
          (n : ℚ) (ofPartition lam)
      rw [hlhs, hrf]
      exact hreal
    exact RingHom.injective (algebraMap ℚ ℝ) h3
  have hinf : Set.Infinite {x : ℚ | Polynomial.eval x P = Polynomial.eval x Q} := by
    refine Set.Infinite.mono (fun x hx ↦ ?_) (Set.infinite_range_of_injective Nat.cast_injective)
    rcases hx with ⟨n, rfl⟩
    exact hPQ_nat n
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  have hR := congrArg (Polynomial.aeval N : Polynomial ℚ →ₐ[ℚ] R) hPQ
  have hL : Polynomial.aeval N P =
      ∑ σ : Equiv.Perm (Fin d),
        N ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : R) := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show ((TauCeti.spechtChar lam σ : ℤ) : ℚ) = algebraMap ℤ ℚ (TauCeti.spechtChar lam σ)
        by rfl,
      ← IsScalarTower.algebraMap_apply ℤ ℚ R, IsScalarTower.algebraMap_eq ℤ ℚ R]
    simp
  have hRR : Polynomial.aeval N Q =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
    simp only [Q, map_mul, map_prod, map_add, map_sub, Polynomial.aeval_X,
      map_natCast, YoungDiagram.diagramRisingFactorial_def]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ by
      simp [sub_eq_add_neg, add_assoc]
  rw [← hL, ← hRR, hR]

/-- **Jucys--Murphy elementary symmetric generating identity**: for every `N : R` and `d : ℕ`,
`∏_{m < d} (N + J_m) = ∑_{k ≤ d} N^{d - k} e_k(J_0, ..., J_{d-1})` in `R[S_d]`. -/
theorem jucysMurphyProd_add_eq_sum_esymm (R : Type*) [CommRing R] (N : R) (d : ℕ) :
    ((List.finRange d).map fun k : Fin d ↦
        N • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ k ∈ Finset.range (d + 1),
        N ^ (d - k) • TauCeti.jucysMurphyEval R d (MvPolynomial.esymm (Fin d) R k) := by
  classical
  let B := Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := d)))
  have hcomm : IsMulCommutative B := Algebra.isMulCommutative_adjoin R
    (s := Set.range (Equiv.Perm.jucysMurphy R (n := d)))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact Equiv.Perm.commute_jucysMurphy R i j)
  let _ : IsMulCommutative B := hcomm
  let _ : CommSemiring B :=
    { toSemiring := inferInstance
      mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  let f : Fin d → B := fun i ↦ ⟨Equiv.Perm.jucysMurphy R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hlhs : ((List.finRange d).map fun k : Fin d ↦
        N • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      B.val (∏ k : Fin d, (f k + algebraMap R B N)) := by
    rw [finset_prod_eq_list_ofFn_prod (M := B), map_list_prod]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.cast_mk]
    have hN : (algebraMap R (MonoidAlgebra R (Equiv.Perm (Fin d))) N) =
        N • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) :=
      Algebra.algebraMap_eq_smul_one N
    rw [map_add, B.val_apply, B.val_apply, Subalgebra.coe_algebraMap, hN, add_comm]
  have hexp : (∏ k : Fin d, (f k + algebraMap R B N)) =
      ∑ k ∈ Finset.range (d + 1),
        (algebraMap R B N) ^ (d - k) * MvPolynomial.aeval f (MvPolynomial.esymm (Fin d) R k) := by
    rw [Finset.prod_add f (fun _ ↦ algebraMap R B N) Finset.univ]
    have hfib : (∑ t ∈ Finset.univ.powerset,
          (∏ i ∈ t, f i) * ∏ _ ∈ Finset.univ \ t, algebraMap R B N) =
        ∑ k ∈ Finset.range (d + 1),
          ∑ t ∈ Finset.univ.powerset with t.card = k,
            (∏ i ∈ t, f i) * ∏ _ ∈ Finset.univ \ t, algebraMap R B N :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ.powerset)
        (t := Finset.range (d + 1)) (g := Finset.card)
        (fun (t : Finset (Fin d)) _ ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ t)))
        _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : (Finset.univ.powerset.filter fun t : Finset (Fin d) ↦ t.card = k) =
        (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
    rw [hset, MvPolynomial.esymm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
    have hc_card : (Finset.univ \ t).card = d - k := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hcard]
    rw [Finset.prod_const, hc_card, map_prod, mul_comm]
    simp_rw [MvPolynomial.aeval_X]
  rw [hlhs, hexp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, B.val_apply, Subalgebra.coe_algebraMap, ← map_pow, Algebra.smul_def,
    TauCeti.jucysMurphyEval_def]
  rfl

/-- **Strictly monotone Jucys--Murphy generating product**: for every `N : R` and `d : ℕ`,
`∏_{m < d} (N + J_m) = ∑_{k ≤ d} N^{d - k} ∑_{σ ∈ S_d} strictlyMonotoneFactorCount k σ [σ]`. -/
theorem jucysMurphyProd_add_eq_sum_strictlyMonotoneFactorCount (R : Type*) [CommRing R]
    (N : R) (d : ℕ) :
    ((List.finRange d).map fun k : Fin d ↦
        N • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ k ∈ Finset.range (d + 1), N ^ (d - k) •
        ∑ σ : Equiv.Perm (Fin d),
          (strictlyMonotoneFactorCount k σ : R) • MonoidAlgebra.single σ (1 : R) := by
  rw [jucysMurphyProd_add_eq_sum_esymm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jucysMurphyEval_esymm_eq_sum_strictlyMonotoneFactorCount]

/-- **Monotone Hurwitz generating identity for cycle counts**: for every commutative ring `R`,
`N : R`, and permutation `σ : S_d`,
`N^{orbitCount σ} = ∑_{k ≤ d} N^{d - k} * strictlyMonotoneFactorCount k σ`. -/
theorem pow_orbitCount_eq_sum_strictlyMonotoneFactorCount (R : Type*) [CommRing R] (N : R)
    {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    N ^ TauCeti.orbitCount σ =
      ∑ k ∈ Finset.range (d + 1),
        N ^ (d - k) * (strictlyMonotoneFactorCount k σ : R) := by
  have hnat : ∀ n : ℕ, (n : ℤ) ^ TauCeti.orbitCount σ =
      ∑ k ∈ Finset.range (d + 1),
        (n : ℤ) ^ (d - k) * (strictlyMonotoneFactorCount k σ : ℤ) := fun n ↦ by
    have h1 := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin d)) ↦ x.coeff σ)
      (jucysMurphyProd_add_eq_sum_orbitCount ℤ n d)
    have h2 := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin d)) ↦ x.coeff σ)
      (jucysMurphyProd_add_eq_sum_strictlyMonotoneFactorCount ℤ (n : ℤ) d)
    have heq := h1.symm.trans h2
    have hsingle : ∀ (c : ℤ) (τ : Equiv.Perm (Fin d)),
        (c • MonoidAlgebra.single τ (1 : ℤ) : MonoidAlgebra ℤ (Equiv.Perm (Fin d))).coeff σ =
          if τ = σ then c else 0 := fun c τ ↦ by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
      by_cases h : τ = σ
      · subst h; rw [ite_eq_left rfl, Finsupp.single_eq_same]
      · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]
    have hlhs : (∑ τ : Equiv.Perm (Fin d),
          (n : ℤ) ^ TauCeti.orbitCount τ • MonoidAlgebra.single τ (1 : ℤ)).coeff σ =
        (n : ℤ) ^ TauCeti.orbitCount σ := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_congr rfl fun τ _ ↦ hsingle ((n : ℤ) ^ TauCeti.orbitCount τ) τ,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ)]
    have hrhs : (∑ k ∈ Finset.range (d + 1), (n : ℤ) ^ (d - k) •
          ∑ τ : Equiv.Perm (Fin d),
            (strictlyMonotoneFactorCount k τ : ℤ) • MonoidAlgebra.single τ (1 : ℤ)).coeff σ =
        ∑ k ∈ Finset.range (d + 1),
          (n : ℤ) ^ (d - k) * (strictlyMonotoneFactorCount k σ : ℤ) := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((n : ℤ) ^ (d - k) • ∑ τ : Equiv.Perm (Fin d),
          (strictlyMonotoneFactorCount k τ : ℤ) • MonoidAlgebra.single τ (1 : ℤ)).coeff σ = _
      rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_congr rfl fun τ _ ↦ hsingle (strictlyMonotoneFactorCount k τ : ℤ) τ,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ)]
    rw [hlhs, hrhs] at heq
    exact heq
  let P : Polynomial ℤ := Polynomial.X ^ TauCeti.orbitCount σ
  let Q : Polynomial ℤ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (strictlyMonotoneFactorCount k σ : ℤ) * Polynomial.X ^ (d - k)
  have hPQ_nat : ∀ n : ℕ, Polynomial.eval (n : ℤ) P = Polynomial.eval (n : ℤ) Q := fun n ↦ by
    simp only [← Polynomial.coe_aeval_eq_eval]
    simp only [P, Q, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hnat n]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hinf : Set.Infinite {x : ℤ | Polynomial.eval x P = Polynomial.eval x Q} := by
    refine Set.Infinite.mono (fun x hx ↦ ?_) (Set.infinite_range_of_injective Nat.cast_injective)
    rcases hx with ⟨n, rfl⟩
    exact hPQ_nat n
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  have hR := congrArg (Polynomial.aeval N : Polynomial ℤ →ₐ[ℤ] R) hPQ
  have hL : Polynomial.aeval N P = N ^ TauCeti.orbitCount σ := by
    simp [P]
  have hRR : Polynomial.aeval N Q =
      ∑ k ∈ Finset.range (d + 1), N ^ (d - k) * (strictlyMonotoneFactorCount k σ : R) := by
    simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_C, eq_intCast, Int.cast_natCast, mul_comm]
  rw [← hL, ← hRR, hR]

/-- **General-`N` Jucys--Murphy generating product over `R`**: for every `[CommRing R]` and `N : R`,
`((List.finRange d).map fun k ↦ N • 1 + J_k).prod = ∑ σ : S_d, N^{orbitCount σ} • [σ]`. -/
theorem jucysMurphyProd_add_eq_sum_orbitCount_gen (R : Type*) [CommRing R] (N : R) (d : ℕ) :
    ((List.finRange d).map fun k : Fin d ↦
        N • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ σ : Equiv.Perm (Fin d),
        N ^ TauCeti.orbitCount σ • MonoidAlgebra.single σ 1 := by
  rw [jucysMurphyProd_add_eq_sum_strictlyMonotoneFactorCount]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_smul, pow_orbitCount_eq_sum_strictlyMonotoneFactorCount]

end StrictlyMonotoneHurwitz

end Papers.arxiv_2212_10952
