module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingLogicIntegers

import TauCeti.ModelTheory.Semantics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Internal Lattice Vectors and Standard Embedding

Extracts the internal vector lattice (`ZVec`, `zvecEquiv`, `zvecAddCommGroup`, `zvecSmul`,
`castVec`) and vector-term realization lemmas from any model
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$.

## Main declarations

- `Papers.arxiv_2211_07140.zvecEquiv`, `Papers.arxiv_2211_07140.zvecAddCommGroup`,
  `Papers.arxiv_2211_07140.zvecAddEquiv`, `Papers.arxiv_2211_07140.zvecSmul`,
  `Papers.arxiv_2211_07140.castVec`, `Papers.arxiv_2211_07140.castVec_injective`:
  internal lattice module structure and standard embedding $\mathbb{Z}^d \hookrightarrow ZVec$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): internal lattice
    vector semantics in models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language

namespace Papers.arxiv_2211_07140

/-! ### Private Realization Helpers -/

section Helpers

private lemma realize_base_mem {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {σ : (TilingLang d).Sentence} (hσ : σ ∈ tilingBaseTheory d π hD) :
    M' ⊨ σ :=
  @Theory.Model.realize_of_mem (TilingLang d) M' _ (tilingBaseTheory d π hD) hM σ hσ

private lemma realize_rel1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M')
    (R : TilingRel 1) (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (@BoundedFormula.rel (TilingLang d) α n 1 R ![t]).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) R ![t.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := TilingLang d) R (fun i ↦ (![t] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap (L := TilingLang d) R) (funext fun i ↦ ?_))
  fin_cases i; rfl

private lemma realize_fun0 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 0) :
    (@Term.func (TilingLang d) α 0 f Fin.elim0).realize w =
      Structure.funMap (L := TilingLang d) f Fin.elim0 := by
  change Structure.funMap (L := TilingLang d) f
      (fun i ↦ (Fin.elim0 i : (TilingLang d).Term α).realize w) = _
  congr 1; ext i; exact Fin.elim0 i

private lemma realize_fun1 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 1) (t : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 1 f ![t]).realize w =
      Structure.funMap (L := TilingLang d) f ![t.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t] i).realize w) = _
  congr 1; ext i; fin_cases i; rfl

private lemma realize_fun2 {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (f : TilingFunc d 2) (t₁ t₂ : (TilingLang d).Term α) :
    (@Term.func (TilingLang d) α 2 f ![t₁, t₂]).realize w =
      Structure.funMap (L := TilingLang d) f ![t₁.realize w, t₂.realize w] := by
  change Structure.funMap (L := TilingLang d) f (fun i ↦ (![t₁, t₂] i).realize w) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_isIntF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isIntF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isInt ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isInt t

private lemma realize_isZVecF {d n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isZVecF t).Realize v xs ↔
      Structure.RelMap (L := TilingLang d) .isZVec ![t.realize (Sum.elim v xs)] :=
  realize_rel1 v xs .isZVec t

private lemma realize_coordT {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} (w : α → M') (i : Fin d) (t : (TilingLang d).Term α) :
    (coordT i t).realize w =
      Structure.funMap (L := TilingLang d) (.coord i) ![t.realize w] :=
  realize_fun1 w (.coord i) t

end Helpers

/-! ### Internal Vectors and Lattice Operations -/

section VectorsAndGroups

private def zvecMk {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (f : Fin d → ZRing d M') : ZVec d M' :=
  ⟨Structure.funMap (L := TilingLang d) .mkVec (fun i ↦ (f i).val), by
    have h := realize_base_mem hM
      (σ := (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
        isZVecF (mkVecT bvTerm)).alls)
      (zvecAxioms_subset π hD (by rw [zvecAxioms_def]; simp))
    have hf := (Sentence.realize_alls _).mp h (fun i ↦ (f i).val)
    simp only [BoundedFormula.realize_imp, realize_listConj, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_isIntF, realize_isZVecF, realize_bvTerm] at hf
    exact hf (fun i ↦ (f i).mem)⟩

private def zvecCoord {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (v : ZVec d M') (i : Fin d) : ZRing d M' :=
  ⟨Structure.funMap (L := TilingLang d) (.coord i) ![v.val], by
    have h := realize_base_mem hM
      (σ := ∀' (isZVecF (bv0 (n := 0)) ⟹
        listConj (List.ofFn fun i : Fin d ↦ isIntF (coordT i bv0))))
      (zvecAxioms_subset π hD (by rw [zvecAxioms_def]; simp))
    have hv := (Sentence.realize_alls _).mp h ![v.val]
    simp only [BoundedFormula.realize_imp, realize_listConj, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_isZVecF, realize_isIntF, realize_coordT,
      realize_bv0] at hv
    exact hv v.mem i⟩

private lemma zvecCoord_zvecMk {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (f : Fin d → ZRing d M') (i : Fin d) :
    zvecCoord hM (zvecMk hM f) i = f i := ZRing.ext <| by
  have hcm := realize_base_mem hM
    (σ := (listConj (List.ofFn fun i : Fin d ↦ isIntF (bvTerm i)) ⟹
      listConj (List.ofFn fun i : Fin d ↦ (coordT i (mkVecT bvTerm) =' bvTerm i))).alls)
    (zvecAxioms_subset π hD (by rw [zvecAxioms_def]; simp))
  have hf := (Sentence.realize_alls _).mp hcm (fun j ↦ (f j).val)
  simp only [BoundedFormula.realize_imp, realize_listConj, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_isIntF, BoundedFormula.realize_bdEqual,
    realize_coordT, realize_bvTerm] at hf
  exact hf (fun j ↦ (f j).mem) i

/-- Equivalence between `ZVec d M'` and coordinate tuples `Fin d → ZRing d M'`. -/
noncomputable def zvecEquiv {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    ZVec d M' ≃ (Fin d → ZRing d M') where
  toFun := zvecCoord hM
  invFun := zvecMk hM
  left_inv v := ZVec.ext <| by
    have h := realize_base_mem hM
      (σ := ∀' ∀' (isZVecF (bv0 (n := 1)) ⟹ isZVecF bv1 ⟹
        listConj (List.ofFn fun i : Fin d ↦ (coordT i bv0 =' coordT i bv1)) ⟹ (bv0 =' bv1)))
      (zvecAxioms_subset π hD (by rw [zvecAxioms_def]; simp))
    have hv := (Sentence.realize_alls _).mp h ![(zvecMk hM (zvecCoord hM v)).val, v.val]
    simp only [BoundedFormula.realize_imp, realize_listConj, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_isZVecF, BoundedFormula.realize_bdEqual,
      realize_coordT, realize_bv0, realize_bv1] at hv
    exact hv (zvecMk hM (zvecCoord hM v)).mem v.mem fun i ↦
      congrArg ZRing.val (zvecCoord_zvecMk hM (zvecCoord hM v) i)
  right_inv f := funext (zvecCoord_zvecMk hM f)

private noncomputable def zvecAdd {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (u v : ZVec d M') : ZVec d M' :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  zvecMk hM fun i ↦ zvecCoord hM u i + zvecCoord hM v i

private noncomputable def zvecZero {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    ZVec d M' :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  zvecMk hM fun _ ↦ 0

private noncomputable def zvecNeg {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (u : ZVec d M') : ZVec d M' :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  zvecMk hM fun i ↦ -zvecCoord hM u i

/-- Abelian group structure on `ZVec d M'` matching coordinatewise `ZRing d M'` addition. -/
@[instance_reducible]
noncomputable def zvecAddCommGroup {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    AddCommGroup (ZVec d M') :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : Add (ZVec d M') := ⟨zvecAdd hM⟩
  let _ : Zero (ZVec d M') := ⟨zvecZero hM⟩
  let _ : Neg (ZVec d M') := ⟨zvecNeg hM⟩
  { AddGroup.ofLeftAxioms
      (fun a b c ↦ (zvecEquiv hM).injective <| funext fun i ↦ by
        change zvecCoord hM (zvecAdd hM (zvecAdd hM a b) c) i =
          zvecCoord hM (zvecAdd hM a (zvecAdd hM b c)) i
        simp [zvecAdd, zvecCoord_zvecMk, add_assoc])
      (fun a ↦ (zvecEquiv hM).injective <| funext fun i ↦ by
        change zvecCoord hM (zvecAdd hM (zvecZero hM) a) i = zvecCoord hM a i
        simp [zvecAdd, zvecZero, zvecCoord_zvecMk])
      (fun a ↦ (zvecEquiv hM).injective <| funext fun i ↦ by
        change zvecCoord hM (zvecAdd hM (zvecNeg hM a) a) i = zvecCoord hM (zvecZero hM) i
        simp [zvecAdd, zvecNeg, zvecZero, zvecCoord_zvecMk]) with
    add_comm := fun a b ↦ (zvecEquiv hM).injective <| funext fun i ↦ by
      change zvecCoord hM (zvecAdd hM a b) i = zvecCoord hM (zvecAdd hM b a) i
      simp [zvecAdd, zvecCoord_zvecMk, add_comm] }

theorem zvecEquiv_add {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (u v : ZVec d M') (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecEquiv hM (u + v) i = zvecEquiv hM u i + zvecEquiv hM v i :=
  zvecCoord_zvecMk hM _ i

theorem zvecEquiv_zero {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecEquiv hM 0 i = 0 :=
  zvecCoord_zvecMk hM _ i

theorem zvecEquiv_neg {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (u : ZVec d M') (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecEquiv hM (-u) i = -zvecEquiv hM u i :=
  zvecCoord_zvecMk hM _ i

/-- Additive equivalence `ZVec d M' ≃+ (Fin d → ZRing d M')`. -/
noncomputable def zvecAddEquiv {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    @AddEquiv (ZVec d M') (Fin d → ZRing d M') (zvecAddCommGroup hM).toAdd
      (@Pi.instAdd (Fin d) (fun _ ↦ ZRing d M') (fun _ ↦ (zringCommRing hM).toAdd)) :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  { zvecEquiv hM with
    map_add' := fun u v ↦ funext (zvecEquiv_add hM u v) }

/-- Internal scalar multiplication by `c : ZRing d M'` on `ZVec d M'`. -/
noncomputable def zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (c : ZRing d M') (v : ZVec d M') : ZVec d M' :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  zvecMk hM fun i ↦ c * zvecCoord hM v i

theorem zvecEquiv_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (c : ZRing d M') (v : ZVec d M') (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    zvecEquiv hM (zvecSmul hM c v) i = c * zvecEquiv hM v i :=
  zvecCoord_zvecMk hM _ i

theorem zvecSmul_add {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (c : ZRing d M') (u v : ZVec d M') :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecSmul hM c (u + v) = zvecSmul hM c u + zvecSmul hM c v := by
  dsimp only
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  apply (zvecEquiv hM).injective
  ext i
  simp only [zvecEquiv_zvecSmul hM, zvecEquiv_add hM, mul_add]

theorem add_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') (v : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecSmul hM (a + b) v = zvecSmul hM a v + zvecSmul hM b v := by
  intro _ _
  apply (zvecEquiv hM).injective
  ext i
  simp only [zvecEquiv_zvecSmul hM, zvecEquiv_add hM, add_mul]

theorem mul_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (a b : ZRing d M') (v : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    zvecSmul hM (a * b) v = zvecSmul hM a (zvecSmul hM b v) := by
  intro _
  apply (zvecEquiv hM).injective
  ext i
  simp only [zvecEquiv_zvecSmul hM, mul_assoc]

theorem one_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (v : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    zvecSmul hM 1 v = v := by
  intro _
  apply (zvecEquiv hM).injective
  ext i
  simp only [zvecEquiv_zvecSmul hM, one_mul]

theorem zero_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (v : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecSmul hM 0 v = 0 := by
  intro _ _
  apply (zvecEquiv hM).injective
  ext i
  simp only [zvecEquiv_zvecSmul hM, zvecEquiv_zero hM, zero_mul]

theorem zsmul_eq_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (k : ℤ) (v : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    k • v = zvecSmul hM (k : ZRing d M') v := by
  intro _ _
  apply (zvecEquiv hM).injective
  ext i
  have hmap := map_zsmul (zvecAddEquiv hM) k v
  have hi : zvecEquiv hM (k • v) i = k • zvecEquiv hM v i := congrFun hmap i
  rw [hi, zvecEquiv_zvecSmul hM, zsmul_eq_mul]

/-- Canonical embedding `Fin d → ℤ →+ ZVec d M'` as an additive group homomorphism. -/
noncomputable def castVec {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    @AddMonoidHom (Fin d → ℤ) (ZVec d M') _ (zvecAddCommGroup hM).toAddZero :=
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  { toFun := fun v ↦ (zvecEquiv hM).symm fun i ↦ (v i : ZRing d M')
    map_zero' := (zvecEquiv hM).injective <| by
      ext i
      simp only [Equiv.apply_symm_apply, Pi.zero_apply, Int.cast_zero, zvecEquiv_zero hM]
    map_add' := fun u v ↦ (zvecEquiv hM).injective <| by
      ext i
      simp only [Equiv.apply_symm_apply, Pi.add_apply, Int.cast_add, zvecEquiv_add hM] }

theorem zvecEquiv_castVec {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (v : Fin d → ℤ) (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    zvecEquiv hM (castVec hM v) i = (v i : ZRing d M') := by
  dsimp only
  let _ : CommRing (ZRing d M') := zringCommRing hM
  exact zvecCoord_zvecMk hM _ i

theorem castVec_injective {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD) :
    Injective (castVec hM) := by
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  intro u v huv
  ext i
  have hi := congrArg (fun x ↦ zvecEquiv hM x i) huv
  simp only [zvecEquiv_castVec hM] at hi
  exact Int.cast_injective hi

theorem realize_vecTerm {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (u : Fin d → ℤ) :
    (vecTerm (d := d) u).realize w = (castVec hM u).val := by
  let _ : CommRing (ZRing d M') := zringCommRing hM
  change Structure.funMap (L := TilingLang d) .mkVec (fun i ↦ (intTerm (u i)).realize w) =
    Structure.funMap (L := TilingLang d) .mkVec (fun i ↦ ((u i : ZRing d M')).val)
  congr 1; ext i; exact realize_intTerm hM w (u i)

theorem realize_vecAddT {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (t₁ t₂ : (TilingLang d).Term α) (u v : ZVec d M')
    (h₁ : t₁.realize w = u.val) (h₂ : t₂.realize w = v.val) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    (vecAddT t₁ t₂).realize w = (u + v).val := by
  dsimp only
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  change Structure.funMap (L := TilingLang d) .mkVec
      (fun i ↦ (addIntT (coordT i t₁) (coordT i t₂)).realize w) = (zvecAdd hM u v).val
  congr 1; ext i
  have ha := realize_addIntT_val hM w (coordT i t₁) (coordT i t₂)
    (zvecCoord hM u i) (zvecCoord hM v i)
    (by rw [realize_coordT, h₁]; rfl) (by rw [realize_coordT, h₂]; rfl)
  dsimp only at ha
  rw [ha]

theorem realize_vecSmulT {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') (tc tv : (TilingLang d).Term α) (c : ZRing d M') (v : ZVec d M')
    (hc : tc.realize w = c.val) (hv : tv.realize w = v.val) :
    (vecSmulT tc tv).realize w = (zvecSmul hM c v).val := by
  let _ : CommRing (ZRing d M') := zringCommRing hM
  change Structure.funMap (L := TilingLang d) .mkVec
      (fun i ↦ (mulIntT tc (coordT i tv)).realize w) = (zvecSmul hM c v).val
  congr 1; ext i
  have hm := realize_mulIntT_val hM w tc (coordT i tv) c (zvecCoord hM v i) hc
    (by rw [realize_coordT, hv]; rfl)
  dsimp only at hm
  rw [hm]

theorem realize_vecSumT {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {α : Type*} (w : α → M') :
    ∀ {r : ℕ} (ts : Fin r → (TilingLang d).Term α) (vs : Fin r → ZVec d M'),
      (∀ l, (ts l).realize w = (vs l).val) →
      let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
      (vecSumT ts).realize w = (∑ l, vs l).val
  | 0, _, _, _ => by
    dsimp only
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    rw [vecSumT_zero, realize_vecTerm hM w 0, (castVec hM).map_zero, Fin.sum_univ_zero]
  | r + 1, ts, vs, hts => by
    dsimp only
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    have ih := realize_vecSumT hM w (fun l : Fin r ↦ ts l.castSucc)
      (fun l : Fin r ↦ vs l.castSucc) (fun l ↦ hts l.castSucc)
    rw [vecSumT_succ, Fin.sum_univ_castSucc]
    exact realize_vecAddT hM w _ _ _ _ ih (hts (Fin.last r))

theorem realize_isZVecF_iff {d : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    {α : Type*} {n : ℕ} (v : α → M') (xs : Fin n → M') (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (isZVecF t).Realize v xs ↔ ∃ u : ZVec d M', t.realize (Sum.elim v xs) = u.val := by
  rw [realize_isZVecF]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.mem⟩

end VectorsAndGroups

end Papers.arxiv_2211_07140
