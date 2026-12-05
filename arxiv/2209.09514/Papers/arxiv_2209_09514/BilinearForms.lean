module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Normal Forms for Alternating and Symmetric Bilinear Forms

This module establishes the finite-dimensional normal forms for nondegenerate alternating
(`symplectic_basis_of_nondegenerate_isAlt`) and nondegenerate symmetric
(`orthogonal_basis_of_nondegenerate_isSymm` and `orthonormal_basis_of_isAlgClosed`) bilinear forms
over fields of characteristic `≠ 2`, used in the classification of finite-dimensional Heisenberg Lie
superalgebras in Section 2 of Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor
square of Lie superalgebras* (`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.symplectic_basis_of_nondegenerate_isAlt`: every finite-dimensional
  vector space equipped with a nondegenerate alternating bilinear form has even dimension `2 * m`
  and admits a symplectic basis `b : Module.Basis (Fin m ⊕ Fin m) F V` satisfying
  `B (b (Sum.inl i)) (b (Sum.inr j)) = δ_{ij}` and
  `B (b (Sum.inl i)) (b (Sum.inl j)) = B (b (Sum.inr i)) (b (Sum.inr j)) = 0`.
- `Papers.arxiv_2209_09514.orthogonal_basis_of_nondegenerate_isSymm`: over a field with `2 ≠ 0`,
  every finite-dimensional vector space equipped with a nondegenerate symmetric bilinear form admits
  an orthogonal basis `b : Module.Basis (Fin n) F V` with nonzero diagonal values
  `c : Fin n → Fˣ` satisfying `B (b i) (b j) = δ_{ij} * c i`.
- `Papers.arxiv_2209_09514.orthonormal_basis_of_isAlgClosed`: over an algebraically closed field
  with `2 ≠ 0`, the diagonal weights can be normalized to `1`, yielding an orthonormal basis.
- `Papers.arxiv_2209_09514.exists_isCompl_of_disjoint`: subspace complement helper
  (`Disjoint U W` extends `W` to a complement `W'` of `U` with `W ≤ W'`).

## Source correspondence

- Section 2, lines 149–191 of
  `main.tex` (`arXiv:2209.09514v1`).
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

section SubspaceComplement

/-- In any vector space `V` over a field `F`, any subspace `W` disjoint from `U` can be enlarged to
a complement `W'` of `U` with `W ≤ W'`. -/
theorem exists_isCompl_of_disjoint {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U W : Submodule F V) (hdisj : Disjoint U W) :
    ∃ W' : Submodule F V, W ≤ W' ∧ IsCompl U W' := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (U ⊔ W)
  refine ⟨W ⊔ K, le_sup_left, ?_⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxWK⟩
    rcases Submodule.mem_sup.mp hxWK with ⟨w, hw, k, hk, rfl⟩
    have hk' : k ∈ U ⊔ W := by
      have hU : w + k ∈ U := hxU
      have hUW : w + k ∈ U ⊔ W := Submodule.mem_sup_left hU
      have hwUW : w ∈ U ⊔ W := Submodule.mem_sup_right hw
      simpa using (U ⊔ W).sub_mem hUW hwUW
    have hk0 : k = 0 := by
      have hk_bot : k ∈ (U ⊔ W) ⊓ K := ⟨hk', hk⟩
      rwa [hK.inf_eq_bot, Submodule.mem_bot] at hk_bot
    rw [hk0, add_zero] at hxU ⊢
    exact (Submodule.disjoint_def.mp hdisj) w hxU hw
  · rw [eq_top_iff]
    intro x _
    have hx' : x ∈ (U ⊔ W) ⊔ K := hK.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx' with ⟨y, hy, k, hk, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
    rw [add_assoc]
    exact Submodule.add_mem_sup hu (Submodule.add_mem_sup hw hk)

end SubspaceComplement

section SymplecticNormalForm

private noncomputable def basisOfIsCompl {F V ι₁ ι₂ : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P W : Submodule F V} (hCompl : IsCompl P W)
    (bP : Module.Basis ι₁ F P) (bW : Module.Basis ι₂ F W) :
    Module.Basis (ι₁ ⊕ ι₂) F V :=
  (bP.prod bW).map (Submodule.prodEquivOfIsCompl P W hCompl)

@[simp] private lemma basisOfIsCompl_inl {F V ι₁ ι₂ : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P W : Submodule F V} (hCompl : IsCompl P W)
    (bP : Module.Basis ι₁ F P) (bW : Module.Basis ι₂ F W) (i : ι₁) :
    basisOfIsCompl hCompl bP bW (Sum.inl i) = (bP i : V) := by
  simp [basisOfIsCompl, Submodule.coe_prodEquivOfIsCompl']

@[simp] private lemma basisOfIsCompl_inr {F V ι₁ ι₂ : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P W : Submodule F V} (hCompl : IsCompl P W)
    (bP : Module.Basis ι₁ F P) (bW : Module.Basis ι₂ F W) (j : ι₂) :
    basisOfIsCompl hCompl bP bW (Sum.inr j) = (bW j : V) := by
  simp [basisOfIsCompl, Submodule.coe_prodEquivOfIsCompl']

private lemma symplectic_dim_induction (F : Type*) [Field F] :
    ∀ (d : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V),
      Module.finrank F V = d → B.IsAlt → B.Nondegenerate →
      ∃ m : ℕ, Module.finrank F V = 2 * m ∧
        ∃ b : Module.Basis (Fin m ⊕ Fin m) F V,
          (∀ i j : Fin m, B (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then 1 else 0) ∧
          (∀ i j : Fin m, B (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
          (∀ i j : Fin m, B (b (Sum.inr i)) (b (Sum.inr j)) = 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ B hd hAlt hND
    rcases d with _ | _ | d'
    · have : Subsingleton V := (Module.finrank_eq_zero_iff_of_free F V).mp hd
      refine ⟨0, hd, Module.Basis.empty V, ?_, ?_, ?_⟩
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
    · exfalso
      have h1 : Module.finrank F V = 1 := hd
      have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hspan : Submodule.span F {v} = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans h1.symm)
      have hB0 : ∀ w : V, B v w = 0 := by
        intro w
        have hw : w ∈ Submodule.span F {v} := hspan ▸ Submodule.mem_top
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [map_smul, smul_eq_mul, hAlt v, mul_zero]
      exact hv (hND.1 v hB0)
    · have hpos : 0 < Module.finrank F V := hd ▸ Nat.succ_pos _
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨u, hu0⟩ := exists_ne (0 : V)
      have hu_not_ker : ∃ v' : V, B u v' ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hu0 (hND.1 u hcon)
      obtain ⟨v', hv'⟩ := hu_not_ker
      let v : V := (B u v')⁻¹ • v'
      have huv : B u v = 1 := by
        simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hv']
      let P : Submodule F V := Submodule.span F {u, v}
      have huP : u ∈ P := Submodule.subset_span (Set.mem_insert u {v})
      have hvP : v ∈ P := Submodule.subset_span (Set.mem_insert_of_mem u rfl)
      let bP_vec : Fin 2 → P := fun i ↦ if i = 0 then ⟨u, huP⟩ else ⟨v, hvP⟩
      have hbP_indep : LinearIndependent F bP_vec := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h01 : c 0 • u + c 1 • v = 0 := by
          have hc' := congrArg Subtype.val hc
          simpa [bP_vec, Fin.sum_univ_two] using hc'
        have h1 : c 1 = 0 := by
          have hB := congrArg (B u) h01
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hAlt u, mul_zero,
            zero_add, huv, mul_one, map_zero] at hB
          exact hB
        have h0 : c 0 = 0 := by
          have hB := congrArg (fun x ↦ B x v) h01
          change B (c 0 • u + c 1 • v) v = B 0 v at hB
          rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
            LinearMap.BilinForm.smul_left, hAlt v, mul_zero, add_zero, huv, mul_one,
            LinearMap.BilinForm.zero_left] at hB
          exact hB
        intro i; fin_cases i <;> assumption
      have hbP_span : ⊤ ≤ Submodule.span F (Set.range bP_vec) := by
        rintro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span F {u, v} := hx
        rw [Submodule.mem_span_pair] at hx'
        rcases hx' with ⟨a, b, rfl⟩
        have hb0 : (⟨u, huP⟩ : P) ∈ Submodule.span F (Set.range bP_vec) :=
          Submodule.subset_span ⟨0, by simp [bP_vec]⟩
        have hb1 : (⟨v, hvP⟩ : P) ∈ Submodule.span F (Set.range bP_vec) :=
          Submodule.subset_span ⟨1, by simp [bP_vec]⟩
        exact Submodule.add_mem _ (Submodule.smul_mem _ a hb0) (Submodule.smul_mem _ b hb1)
      let bP : Module.Basis (Fin 2) F P := Module.Basis.mk hbP_indep hbP_span
      have hdimP : Module.finrank F P = 2 := by
        rw [Module.finrank_eq_card_basis bP, Fintype.card_fin]
      have hP_nondeg : (B.restrict P).Nondegenerate := by
        refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
        rintro ⟨x, hx⟩ hxp
        have hx' : x ∈ Submodule.span F {u, v} := hx
        rw [Submodule.mem_span_pair] at hx'
        obtain ⟨a, b, rfl⟩ := hx'
        have hb0 : b = 0 := by
          have h := hxp ⟨u, huP⟩
          simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, map_add,
            LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt u, mul_zero,
            zero_add, ← hAlt.neg_eq u v, huv, mul_neg, mul_one, neg_eq_zero] at h
          exact h
        have ha0 : a = 0 := by
          have h := hxp ⟨v, hvP⟩
          simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, map_add,
            LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt v, mul_zero,
            add_zero, huv, mul_one] at h
          exact h
        exact Subtype.ext (by simp [ha0, hb0])
      let W : Submodule F V := B.orthogonal P
      have hCompl : IsCompl P W :=
        LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hAlt.isRefl hP_nondeg
      have hW_dim : Module.finrank F W = d' := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
        rw [hd, hdimP] at hsum
        omega
      have hW_nondeg : (B.restrict W).Nondegenerate := by
        refine B.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl ?_
        have hWW : B.orthogonal W = P :=
          (LinearMap.BilinForm.orthogonal_orthogonal hND hAlt.isRefl P)
        rw [hWW]
        exact hCompl.disjoint.symm
      have hW_alt : (B.restrict W).IsAlt := fun ⟨w, _⟩ ↦ hAlt w
      obtain ⟨m', hm'_dim, bW, hW_symp, hW_ll, hW_rr⟩ :=
        ih d' (by omega) W (B.restrict W) hW_dim hW_alt hW_nondeg
      refine ⟨m' + 1, by rw [hd]; omega, ?_⟩
      let eIdx : (Fin (m' + 1) ⊕ Fin (m' + 1)) ≃ (Fin 2 ⊕ (Fin m' ⊕ Fin m')) :=
        { toFun := fun s ↦ match s with
            | Sum.inl i => Fin.cases (Sum.inl 0) (fun k ↦ Sum.inr (Sum.inl k)) i
            | Sum.inr j => Fin.cases (Sum.inl 1) (fun k ↦ Sum.inr (Sum.inr k)) j
          invFun := fun s ↦ match s with
            | Sum.inl 0 => Sum.inl 0
            | Sum.inl 1 => Sum.inr 0
            | Sum.inr (Sum.inl k) => Sum.inl k.succ
            | Sum.inr (Sum.inr k) => Sum.inr k.succ
          left_inv := fun s ↦ by
            rcases s with i | j
            · refine Fin.cases rfl (fun k ↦ rfl) i
            · refine Fin.cases rfl (fun k ↦ rfl) j
          right_inv := fun s ↦ by
            rcases s with i | (k | k)
            · fin_cases i <;> rfl
            · rfl
            · rfl }
      let b : Module.Basis (Fin (m' + 1) ⊕ Fin (m' + 1)) F V :=
        (basisOfIsCompl hCompl bP bW).reindex eIdx.symm
      have hb_inl0 : b (Sum.inl 0) = u := by
        simp [b, eIdx, basisOfIsCompl_inl, bP, bP_vec]
      have hb_inr0 : b (Sum.inr 0) = v := by
        simp [b, eIdx, basisOfIsCompl_inl, bP, bP_vec]
      have hb_inl_succ : ∀ k : Fin m', b (Sum.inl k.succ) = (bW (Sum.inl k) : V) := fun k ↦ by
        simp [b, eIdx, basisOfIsCompl_inr]
      have hb_inr_succ : ∀ k : Fin m', b (Sum.inr k.succ) = (bW (Sum.inr k) : V) := fun k ↦ by
        simp [b, eIdx, basisOfIsCompl_inr]
      have h_ortho_u : ∀ w ∈ W, B u w = 0 := fun w hw ↦ hw u huP
      have h_ortho_v : ∀ w ∈ W, B v w = 0 := fun w hw ↦ hw v hvP
      refine ⟨b, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [hb_inl0, hb_inr0, huv]
        · rw [hb_inl0, hb_inr_succ, h_ortho_u _ (bW (Sum.inr j')).2]
          exact (ite_eq_right (Fin.succ_ne_zero j').symm).symm
        · rw [hb_inl_succ, hb_inr0, ← hAlt.neg_eq v _, h_ortho_v _ (bW (Sum.inl i')).2, neg_zero]
          simp [Fin.succ_ne_zero]
        · rw [hb_inl_succ, hb_inr_succ]
          simpa using hW_symp i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hb_inl0, hAlt u]
        · rw [hb_inl0, hb_inl_succ, h_ortho_u _ (bW (Sum.inl j')).2]
        · rw [hb_inl_succ, hb_inl0, ← hAlt.neg_eq u _, h_ortho_u _ (bW (Sum.inl i')).2, neg_zero]
        · rw [hb_inl_succ, hb_inl_succ]; exact hW_ll i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hb_inr0, hAlt v]
        · rw [hb_inr0, hb_inr_succ, h_ortho_v _ (bW (Sum.inr j')).2]
        · rw [hb_inr_succ, hb_inr0, ← hAlt.neg_eq v _, h_ortho_v _ (bW (Sum.inr i')).2, neg_zero]
        · rw [hb_inr_succ, hb_inr_succ]; exact hW_rr i' j'

/-- Every finite-dimensional vector space `V` equipped with a nondegenerate alternating bilinear
form `B` has even dimension `2 * m` and admits a symplectic basis
`b : Module.Basis (Fin m ⊕ Fin m) F V`. -/
theorem symplectic_basis_of_nondegenerate_isAlt {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (B : LinearMap.BilinForm F V)
    (hAlt : B.IsAlt) (hND : B.Nondegenerate) :
    ∃ m : ℕ, Module.finrank F V = 2 * m ∧
      ∃ b : Module.Basis (Fin m ⊕ Fin m) F V,
        (∀ i j : Fin m, B (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then 1 else 0) ∧
        (∀ i j : Fin m, B (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
        (∀ i j : Fin m, B (b (Sum.inr i)) (b (Sum.inr j)) = 0) :=
  symplectic_dim_induction F (Module.finrank F V) V B rfl hAlt hND

end SymplecticNormalForm

section SymmetricNormalForm

/-- Over a field `F` with `(2 : F) ≠ 0`, every finite-dimensional vector space `V` equipped with a
nondegenerate symmetric bilinear form `B` admits an orthogonal basis with nonzero diagonal weights
`c : Fin (Module.finrank F V) → Fˣ`. -/
theorem orthogonal_basis_of_nondegenerate_isSymm {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (B : LinearMap.BilinForm F V)
    (hSymm : B.IsSymm) (hND : B.Nondegenerate) :
    ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V) (c : Fin (Module.finrank F V) → Fˣ),
      ∀ i j : Fin (Module.finrank F V),
        B (b i) (b j) = if i = j then (c i : F) else 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp hSymm)
  have hdiag : ∀ i : Fin (Module.finrank F V), B (b i) (b i) ≠ 0 :=
    (LinearMap.BilinForm.iIsOrtho.nondegenerate_iff_not_isOrtho_basis_self B b hb).mp hND
  refine ⟨b, fun i ↦ Units.mk0 (B (b i) (b i)) (hdiag i), fun i j ↦ ?_⟩
  split_ifs with hij
  · subst hij; rfl
  · exact hb hij

/-- Over an algebraically closed field `F` with `(2 : F) ≠ 0`, every finite-dimensional vector
space `V` equipped with a nondegenerate symmetric bilinear form `B` admits an orthonormal basis. -/
theorem orthonormal_basis_of_isAlgClosed (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hSymm : B.IsSymm) (hND : B.Nondegenerate) :
    ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
      ∀ i j : Fin (Module.finrank F V), B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b0, c, hc⟩ := orthogonal_basis_of_nondegenerate_isSymm B hSymm hND
  have hsq : ∀ i : Fin (Module.finrank F V), ∃ r : Fˣ, (r : F) * (r : F) = (c i : F) := by
    intro i
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (c i : F)
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact (c i).ne_zero hr
    exact ⟨Units.mk0 r hr0, hr.symm⟩
  choose r hr using hsq
  let b : Module.Basis (Fin (Module.finrank F V)) F V := b0.unitsSMul (fun i ↦ (r i)⁻¹)
  refine ⟨b, fun i j ↦ ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    Units.val_inv_eq_inv_val]
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hc]
  split_ifs with hij
  · subst hij
    rw [← hr i]
    have hri : (r i : F) ≠ 0 := (r i).ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  · simp

end SymmetricNormalForm

end Papers.arxiv_2209_09514
