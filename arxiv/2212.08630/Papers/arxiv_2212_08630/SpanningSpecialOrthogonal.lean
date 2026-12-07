module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import PaperLib.RepresentationTheory.InvariantTheory.SpecialOrthogonal
public import Papers.arxiv_2212_08630.BrauerArgument
public import Papers.arxiv_2212_08630.SpanningOrthogonal
public import TauCeti.LinearAlgebra.Matrix.Determinant.TupleSign
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Special Orthogonal Group Invariants and Brauer–Grood Spanning Sets

This module formalizes the $SO(n)$ results of Edward Pearce-Crump, *"Brauer's Group Equivariant
Neural Networks"* (`arXiv:2212.08630v2`): the First Fundamental Theorem for $SO(n)$ and
self-duality of $\mathbb{R}^n$ (Appendix B.3, Theorem B.3), determinantal-pairing invariants
spanning $(\mathbb{R}^n)^{\otimes (l+k)}$ (Appendix C.3, Theorem C.3), and the Brauer–Grood
diagram matrices $H_\alpha$, spanning surjection
$\Psi_{k,n}^l : D_k^l(n) \to \mathrm{Hom}_{SO(n)}((\mathbb{R}^n)^{\otimes k},
(\mathbb{R}^n)^{\otimes l})$, automatic promotion to $O(n)$, diagram-to-matrix injectivity for
$n \ge 2$, and the $n = 1$ collapse counterexample (Section 6, Theorem 6.8). All declarations are
proved under standard Lean axioms.

## Formalization notes

* In Section 6, Theorem 6.8, spanning holds for all $n \ge 1$, while
  injectivity on diagrams requires $n \ge 2$: at $n = 1, k = 2, l = 1$, all $3$ diagrams in
  `BrauerGroodDiagram 2 1 1` map to $(1)$ (`card_image_groodDiagramMatrix_one_two_one`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Appendix B.3: First Fundamental Theorem for $SO(n)$ and Self-Duality -/

private def toSOMixedGramIdx {k l : ℕ} (p : Fin (l + k) × Fin (l + k)) :
    (Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k) :=
  match finSumFinEquiv.symm p.1, finSumFinEquiv.symm p.2 with
  | Sum.inl i, Sum.inl j => Sum.inl (i, j)
  | Sum.inl i, Sum.inr j => Sum.inr (Sum.inl (i, j))
  | Sum.inr j, Sum.inl i => Sum.inr (Sum.inl (i, j))
  | Sum.inr i, Sum.inr j => Sum.inr (Sum.inr (i, j))

private def fromSOMixedGramIdx {k l : ℕ} :
    (Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k) → Fin (l + k) × Fin (l + k)
  | Sum.inl (i, j) => (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl j))
  | Sum.inr (Sum.inl (i, j)) => (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr j))
  | Sum.inr (Sum.inr (i, j)) => (finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr j))

/-- Column concatenation matrix `[u_1 ⋯ u_l | v_1 ⋯ v_k] : Matrix (Fin n) (Fin (l + k)) ℝ`. -/
def mixedColumnMatrix {n k l : ℕ} (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ) :
    Matrix (Fin n) (Fin (l + k)) ℝ :=
  Matrix.of fun a m ↦ Sum.elim u v (finSumFinEquiv.symm m) a

theorem mixedColumnMatrix_def {n k l : ℕ} (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ) :
    mixedColumnMatrix u v = Matrix.of fun a m ↦ Sum.elim u v (finSumFinEquiv.symm m) a := by rfl

@[simp] theorem mixedColumnMatrix_apply {n k l : ℕ} (u : Fin l → Fin n → ℝ)
    (v : Fin k → Fin n → ℝ) (a : Fin n) (m : Fin (l + k)) :
    mixedColumnMatrix u v a m = Sum.elim u v (finSumFinEquiv.symm m) a := by rfl

/-- **First Fundamental Theorem for $SO(n)$ on mixed vector tuples**. -/
theorem exists_mvPolynomial_specialOrthogonalMixed_iff (n k l : ℕ)
    (F : (Fin l → Fin n → ℝ) → (Fin k → Fin n → ℝ) → ℝ) :
    (∃ Q : MvPolynomial
        (((Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k)) ⊕ (Fin n → Fin (l + k))) ℝ,
      ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ), F u v = MvPolynomial.eval (Sum.elim
        (Sum.elim (fun p : Fin l × Fin l ↦ u p.1 ⬝ᵥ u p.2)
          (Sum.elim (fun p : Fin l × Fin k ↦ u p.1 ⬝ᵥ v p.2)
            (fun p : Fin k × Fin k ↦ v p.1 ⬝ᵥ v p.2)))
        (fun f : Fin n → Fin (l + k) ↦ ((mixedColumnMatrix u v).submatrix id f).det)) Q) ↔
    (∃ P : MvPolynomial (Fin n × (Fin l ⊕ Fin k)) ℝ,
      ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ), F u v = MvPolynomial.eval
        (fun p : Fin n × (Fin l ⊕ Fin k) ↦ Sum.elim u v p.2 p.1) P) ∧
    (∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
        (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ),
      F (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u i)
        (fun j ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v j) = F u v) := by
  let Fmat : Matrix (Fin n) (Fin (l + k)) ℝ → ℝ := fun X ↦
    F (fun i a ↦ X a (finSumFinEquiv (Sum.inl i))) (fun j a ↦ X a (finSumFinEquiv (Sum.inr j)))
  have hFmat_col : ∀ u v, Fmat (mixedColumnMatrix u v) = F u v := fun u v ↦ by
    dsimp [Fmat]; congr 1 <;> ext s a <;> simp
  have hcolX : ∀ X : Matrix (Fin n) (Fin (l + k)) ℝ,
      mixedColumnMatrix (fun i a ↦ X a (finSumFinEquiv (Sum.inl i)))
        (fun j a ↦ X a (finSumFinEquiv (Sum.inr j))) = X := fun X ↦ by
    ext a m; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective m; cases s <;> simp
  have hgram : ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ) (p : Fin (l + k) × Fin (l + k)),
      ((mixedColumnMatrix u v)ᵀ * mixedColumnMatrix u v) p.1 p.2 =
        (Sum.elim (fun q : Fin l × Fin l ↦ u q.1 ⬝ᵥ u q.2)
          (Sum.elim (fun q : Fin l × Fin k ↦ u q.1 ⬝ᵥ v q.2)
            (fun q : Fin k × Fin k ↦ v q.1 ⬝ᵥ v q.2))) (toSOMixedGramIdx p) :=
      fun u v ⟨m₁, m₂⟩ ↦ by
    rw [show ((mixedColumnMatrix u v)ᵀ * mixedColumnMatrix u v) m₁ m₂ =
      (Sum.elim u v (finSumFinEquiv.symm m₁)) ⬝ᵥ (Sum.elim u v (finSumFinEquiv.symm m₂))
      by simp [mixedColumnMatrix, Matrix.mul_apply, dotProduct]]
    dsimp [toSOMixedGramIdx]; cases finSumFinEquiv.symm m₁ <;> cases finSumFinEquiv.symm m₂ <;>
      first | rfl | exact dotProduct_comm _ _
  have hfft := Matrix.exists_mvPolynomial_gram_minor_iff n (l + k) Fmat; constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨⟨P', hP'⟩, hinv'⟩ := hfft.mp
      ⟨MvPolynomial.rename (Sum.map fromSOMixedGramIdx id) Q, fun X ↦ by
        change F _ _ = _; rw [MvPolynomial.eval_rename, hQ]
        refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun x ↦ ?_)
        rcases x with x | f
        · rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
            simp [fromSOMixedGramIdx, Matrix.mul_apply, dotProduct]
        · simp only [Function.comp_apply, Sum.map_inr, id_eq, Sum.elim_inr]; rw [hcolX X]⟩
    refine ⟨⟨MvPolynomial.rename (fun p : Fin n × Fin (l + k) ↦ (p.1, finSumFinEquiv.symm p.2))
        P', fun u v ↦ ?_⟩, fun g u v ↦ ?_⟩
    · rw [← hFmat_col u v, hP' (mixedColumnMatrix u v), MvPolynomial.eval_rename]; rfl
    · have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * mixedColumnMatrix u v =
          mixedColumnMatrix (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u i)
            (fun j ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v j) := by
        ext a m; simp only [Matrix.mul_apply, mixedColumnMatrix_apply]
        cases finSumFinEquiv.symm m <;> simp [Matrix.mulVec, dotProduct]
      rw [← hFmat_col, ← hmul, hinv' g (mixedColumnMatrix u v), hFmat_col]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hm : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (X : Matrix (Fin n) (Fin (l + k)) ℝ)
        (s : Fin l ⊕ Fin k), (fun a ↦ ((g : Matrix (Fin n) (Fin n) ℝ) * X) a (finSumFinEquiv s)) =
          (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun a ↦ X a (finSumFinEquiv s)) := fun g X s ↦ by
      ext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    obtain ⟨Q', hQ'⟩ := hfft.mpr ⟨⟨MvPolynomial.rename (fun p : Fin n × (Fin l ⊕ Fin k) ↦
          (p.1, finSumFinEquiv p.2)) P, fun X ↦ by
        rw [MvPolynomial.eval_rename]; dsimp [Fmat]; rw [hP]
        exact congrArg (fun f ↦ MvPolynomial.eval f P)
          (funext fun ⟨a, s⟩ ↦ by cases s <;> simp)⟩,
      fun g X ↦ by
        change F _ _ = _
        rw [funext fun i ↦ hm g X (Sum.inl i), funext fun j ↦ hm g X (Sum.inr j)]
        exact hinv g _ _⟩
    refine ⟨MvPolynomial.rename (Sum.map toSOMixedGramIdx id) Q', fun u v ↦ ?_⟩
    rw [← hFmat_col u v, hQ' (mixedColumnMatrix u v), MvPolynomial.eval_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval f Q')
      (funext fun x ↦ by rcases x with p | f <;> [exact hgram u v p; rfl])

theorem dual_stdSpecialOrthogonalRep_eq (n : ℕ) : (stdSpecialOrthogonalRep n).dual =
    (TauCeti.stdOrthogonalDualRep ℝ n).comp (specialOrthogonalToOrthogonal n) := by
  ext g : 1; apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    stdSpecialOrthogonalRep_apply, Matrix.mulVecLin_apply, MonoidHom.comp_apply,
    TauCeti.stdOrthogonalDualRep_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    Matrix.mulVecLin_apply, ← map_inv, coe_specialOrthogonalToOrthogonal]

theorem contragredientRep_specialOrthogonalGroupToGL (n : ℕ) :
    contragredientRep (specialOrthogonalGroupToGL n) = (stdSpecialOrthogonalRep n).dual := by
  rw [contragredientRep_def, cogredientRep_specialOrthogonalGroupToGL]

/-- `$SO(n)$-equivariant` self-duality `stdSpecialOrthogonalRep n ≃ .dual`. -/
noncomputable def stdSpecialOrthogonalRepEquivDual (n : ℕ) :
    (stdSpecialOrthogonalRep n).Equiv (stdSpecialOrthogonalRep n).dual :=
  Representation.Equiv.mk (TauCeti.stdOrthogonalRepEquivDual ℝ n).toLinearEquiv fun g ↦ by
    rw [dual_stdSpecialOrthogonalRep_eq]
    apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
    simpa [stdSpecialOrthogonalRep_apply_apply, TauCeti.stdOrthogonalRep_apply_apply] using
      LinearMap.congr_fun₂ ((TauCeti.stdOrthogonalRepEquivDual ℝ n).isIntertwining'
        (specialOrthogonalToOrthogonal n g)) v w

@[simp] theorem stdSpecialOrthogonalRepEquivDual_apply (n : ℕ) (v w : Fin n → ℝ) :
    stdSpecialOrthogonalRepEquivDual n v w = v ⬝ᵥ w :=
  TauCeti.stdOrthogonalRepEquivDual_apply ℝ n v w

/-- `$SO(n)$-equivariant` self-duality with `contragredientRep (specialOrthogonalGroupToGL n)`. -/
noncomputable def stdSpecialOrthogonalRepEquivContragredient (n : ℕ) :
    (stdSpecialOrthogonalRep n).Equiv (contragredientRep (specialOrthogonalGroupToGL n)) :=
  Representation.Equiv.mk (TauCeti.stdOrthogonalRepToDual ℝ n) fun g ↦ by
    rw [contragredientRep_specialOrthogonalGroupToGL, dual_stdSpecialOrthogonalRep_eq]
    apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
    simpa [stdSpecialOrthogonalRep_apply_apply, TauCeti.stdOrthogonalRep_apply_apply] using
      LinearMap.congr_fun₂ (TauCeti.stdOrthogonalRepToDual_equivariant ℝ n
        (specialOrthogonalToOrthogonal n g)) v w

@[simp] theorem stdSpecialOrthogonalRepEquivContragredient_apply (n : ℕ) (v w : Fin n → ℝ) :
    stdSpecialOrthogonalRepEquivContragredient n v w = v ⬝ᵥ w :=
  TauCeti.stdOrthogonalRepToDual_apply ℝ n v w

/-! ### Appendix C.3: Spanning Set of Invariants for $SO(n)$ -/

/-- Canonical left-endpoint set `{ u | finSumFinEquiv u.1 < finSumFinEquiv (α.matching.val u).1 }`
of the paired blocks of `α`. -/
def groodUpperVertices {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    Finset { v : Fin l ⊕ Fin k // v ∉ α.freeVertices } :=
  Finset.univ.filter fun u ↦ finSumFinEquiv u.1 < finSumFinEquiv (α.matching.val u).1

theorem groodUpperVertices_def {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    groodUpperVertices α = Finset.univ.filter
      fun u ↦ finSumFinEquiv u.1 < finSumFinEquiv (α.matching.val u).1 := by rfl

@[simp] theorem mem_groodUpperVertices {k l n : ℕ} (α : BrauerGroodDiagram k l n)
    {u : { v : Fin l ⊕ Fin k // v ∉ α.freeVertices }} : u ∈ groodUpperVertices α ↔
      finSumFinEquiv u.1 < finSumFinEquiv (α.matching.val u).1 := by simp [groodUpperVertices]

private theorem apply_mem_groodUpperVertices_of_not_mem {k l n : ℕ} (α : BrauerGroodDiagram k l n)
    {u : { v : Fin l ⊕ Fin k // v ∉ α.freeVertices }} (hu : u ∉ groodUpperVertices α) :
    α.matching.val u ∈ groodUpperVertices α := by
  rw [mem_groodUpperVertices] at hu ⊢; rw [α.matching.apply_apply]
  exact lt_of_le_of_ne (le_of_not_gt hu) fun h ↦
    α.matching.apply_ne u (Subtype.ext (finSumFinEquiv.injective h))

theorem two_mul_card_groodUpperVertices {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    2 * (groodUpperVertices α).card = l + k - n := by
  have hdisj : Disjoint (groodUpperVertices α)
      ((groodUpperVertices α).map ⟨α.matching.val, α.matching.val.injective⟩) := by
    rw [Finset.disjoint_left]; rintro x hx hxl
    rcases Finset.mem_map.mp hxl with ⟨u, hu, rfl⟩
    change α.matching.val u ∈ groodUpperVertices α at hx
    rw [mem_groodUpperVertices] at hu hx; rw [α.matching.apply_apply] at hx; exact lt_asymm hu hx
  have hunion : groodUpperVertices α ∪
      (groodUpperVertices α).map ⟨α.matching.val, α.matching.val.injective⟩ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ groodUpperVertices α
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_map.mpr
        ⟨α.matching.val x, apply_mem_groodUpperVertices_of_not_mem α hx,
          α.matching.apply_apply x⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe, α.card_freeVertices] at hcard; omega

private noncomputable def groodUpperEquiv {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    Fin ((l + k - n) / 2) ≃ groodUpperVertices α :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; have := two_mul_card_groodUpperVertices α; omega)).symm

private noncomputable def freeIndexEquiv {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    Fin n ≃ α.freeVertices :=
  Equiv.ofBijective (fun r ↦ ⟨finSumFinEquiv.symm (α.freeOrderEmb r), α.symm_freeOrderEmb_mem r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hr ↦ α.freeOrderEmb.injective
      (finSumFinEquiv.symm.injective (congrArg Subtype.val hr)), by
        rw [Fintype.card_fin, Fintype.card_coe, α.card_freeVertices]⟩)

private def splitTwoEquiv (p : ℕ) : Fin p × Fin 2 ≃ Fin (2 * p) where
  toFun x := ⟨2 * x.1.1 + x.2.1, by omega⟩
  invFun t := (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv x := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv t := Fin.ext (by dsimp; omega)

private noncomputable def groodUpperProdTwoEquiv {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    groodUpperVertices α × Fin 2 ≃ { v : Fin l ⊕ Fin k // v ∉ α.freeVertices } :=
  Equiv.ofBijective (fun x ↦ if x.2 = 0 then x.1.1 else α.matching.val x.1.1)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun v ↦ by
      by_cases hv : v ∈ groodUpperVertices α
      · exact ⟨(⟨v, hv⟩, 0), rfl⟩
      · refine ⟨(⟨α.matching.val v, apply_mem_groodUpperVertices_of_not_mem α hv⟩, 1), ?_⟩
        simp [α.matching.apply_apply],
      by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_subtype_compl,
           Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
           α.card_freeVertices]; have := two_mul_card_groodUpperVertices α; omega⟩)

private noncomputable def groodVertEquiv {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    Fin (n + 2 * ((l + k - n) / 2)) ≃ Fin (l + k) :=
  ((finSumFinEquiv.symm.trans (Equiv.sumCongr (freeIndexEquiv α)
      (((splitTwoEquiv _).symm.trans ((groodUpperEquiv α).prodCongr (Equiv.refl (Fin 2)))).trans
        (groodUpperProdTwoEquiv α)))).trans
    (Equiv.sumCompl (· ∈ α.freeVertices))).trans finSumFinEquiv

private theorem groodDiagram_toFun_eq_detPairing {n k l : ℕ} (α : BrauerGroodDiagram k l n)
    (z : Fin (l + k) → Fin n → ℝ) :
    (Matrix.of fun a (r : Fin n) ↦ z (α.freeOrderEmb r) a).det *
        ∏ u ∈ groodUpperVertices α,
          z (finSumFinEquiv u.1) ⬝ᵥ z (finSumFinEquiv (α.matching.val u).1) =
      Matrix.detPairingMultilinear n ((l + k - n) / 2) 1 (z ∘ groodVertEquiv α) := by
  have h1 := two_mul_card_groodUpperVertices α
  have h2 : n ≤ l + k := by
    simpa [α.card_freeVertices, Fintype.card_sum, Fintype.card_fin] using
      α.freeVertices.card_le_univ
  have hlt : n + 2 * ((l + k - n) / 2) = l + k := by omega
  have hcol : ∀ r : Fin n, groodVertEquiv α ⟨r.1, by omega⟩ = α.freeOrderEmb r := fun r ↦ by
    rw [show (⟨r.1, by omega⟩ : Fin (n + 2 * ((l + k - n) / 2))) = finSumFinEquiv (Sum.inl r)
      from Fin.ext (by simp)]; simp [groodVertEquiv, freeIndexEquiv]
  have hpair : ∀ (r : Fin ((l + k - n) / 2)) (b : Fin 2)
      (hb : n + (2 * r.1 + b.1) < n + 2 * ((l + k - n) / 2)),
      groodVertEquiv α ⟨n + (2 * r.1 + b.1), hb⟩ =
        finSumFinEquiv (groodUpperProdTwoEquiv α (groodUpperEquiv α r, b)).1 := fun r b hb ↦ by
    have hr := r.isLt; have hb2 := b.isLt
    rw [show (⟨n + (2 * r.1 + b.1), hb⟩ : Fin (n + 2 * ((l + k - n) / 2))) =
        finSumFinEquiv (Sum.inr ⟨2 * r.1 + b.1, by omega⟩) from Fin.ext (by simp),
      groodVertEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
      finSumFinEquiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply,
      Equiv.trans_apply, show (splitTwoEquiv ((l + k - n) / 2)).symm ⟨2 * r.1 + b.1, by omega⟩ =
        (r, b) from Prod.ext (Fin.ext (by dsimp [splitTwoEquiv]; omega))
        (Fin.ext (by dsimp [splitTwoEquiv]; omega)),
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.sumCompl_apply_inr]
  rw [Matrix.detPairingMultilinear_apply]; congr 1
  · congr 1; ext a r; simp [hcol]
  · rw [← Finset.prod_coe_sort (groodUpperVertices α),
      ← Fintype.prod_equiv (groodUpperEquiv α) _ _ (fun _ ↦ rfl)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; have hr := r.isLt
    have h1 := hpair r 0 (by omega); have h2 := hpair r 1 (by omega)
    simp only [groodUpperProdTwoEquiv, Equiv.ofBijective_apply, ↓reduceIte, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, add_zero, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h1 h2
    change _ = z (groodVertEquiv α ⟨n + 2 * r.1, by omega⟩) ⬝ᵥ
      z (groodVertEquiv α ⟨n + 2 * r.1 + 1, by omega⟩)
    rw [h1, show (⟨n + 2 * r.1 + 1, by omega⟩ : Fin (n + 2 * ((l + k - n) / 2))) =
      ⟨n + (2 * r.1 + 1), by omega⟩ from Fin.ext (by dsimp; omega), h2]

private theorem comp_update_groodVertEquiv {n k l : ℕ} [DecidableEq (Fin (l + k))]
    (α : BrauerGroodDiagram k l n) (z : Fin (l + k) → Fin n → ℝ) (i : Fin (l + k))
    (w : Fin n → ℝ) : Function.update z i w ∘ groodVertEquiv α =
      Function.update (z ∘ groodVertEquiv α) ((groodVertEquiv α).symm i) w := by
  funext j; by_cases hj : groodVertEquiv α j = i
  · simp [(groodVertEquiv α).eq_symm_apply.mpr hj]
  · simp [hj, mt (groodVertEquiv α).eq_symm_apply.mp hj]

/-- Determinantal-pairing `(l + k)`-multilinear functional for `α : BrauerGroodDiagram k l n`. -/
noncomputable def groodDiagramMultilinear (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ where
  toFun z := (Matrix.of fun a (r : Fin n) ↦ z (α.freeOrderEmb r) a).det *
    ∏ u ∈ groodUpperVertices α, z (finSumFinEquiv u.1) ⬝ᵥ z (finSumFinEquiv (α.matching.val u).1)
  map_update_add' := fun {_} z i x y ↦ by
    simp only [groodDiagram_toFun_eq_detPairing, comp_update_groodVertEquiv,
      MultilinearMap.map_update_add]
  map_update_smul' := fun {_} z i c x ↦ by
    simp only [groodDiagram_toFun_eq_detPairing, comp_update_groodVertEquiv,
      MultilinearMap.map_update_smul]

theorem groodDiagramMultilinear_def (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (z : Fin (l + k) → Fin n → ℝ) : groodDiagramMultilinear n k l α z =
      (Matrix.of fun a (r : Fin n) ↦ z (α.freeOrderEmb r) a).det * ∏ u ∈ groodUpperVertices α,
        z (finSumFinEquiv u.1) ⬝ᵥ z (finSumFinEquiv (α.matching.val u).1) := by rfl

@[simp] theorem groodDiagramMultilinear_apply (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (z : Fin (l + k) → Fin n → ℝ) : groodDiagramMultilinear n k l α z =
      (Matrix.of fun a (r : Fin n) ↦ z (α.freeOrderEmb r) a).det * ∏ u ∈ groodUpperVertices α,
        z (finSumFinEquiv u.1) ⬝ᵥ z (finSumFinEquiv (α.matching.val u).1) := by rfl

theorem groodDiagramMultilinear_orthogonalGroup (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : Fin (l + k) → Fin n → ℝ) :
    groodDiagramMultilinear n k l α (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ z i) =
      (g : Matrix (Fin n) (Fin n) ℝ).det * groodDiagramMultilinear n k l α z := by
  rw [groodDiagramMultilinear_apply,
    groodDiagram_toFun_eq_detPairing α (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ z i),
    groodDiagramMultilinear_apply, groodDiagram_toFun_eq_detPairing α z]
  exact Matrix.detPairingMultilinear_orthogonalGroup n ((l + k - n) / 2) 1 g
    (z ∘ groodVertEquiv α)

theorem groodDiagramMultilinear_mem_invariants (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    groodDiagramMultilinear n k l α ∈ specialOrthogonalMultilinearInvariants n (l + k) := by
  rw [mem_specialOrthogonalMultilinearInvariants_iff]; intro g z
  obtain ⟨hg_orth, hg_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.2
  rw [groodDiagramMultilinear_orthogonalGroup n k l α ⟨g, hg_orth⟩ z, hg_det, one_mul]

/-- Determinantal-pairing linear functional `(⨂[ℝ]^(l + k) (Fin n → ℝ)) →ₗ[ℝ] ℝ`. -/
noncomputable def groodDiagramLinearInvariant (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    (⨂[ℝ]^(l + k) (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift (groodDiagramMultilinear n k l α)

theorem groodDiagramLinearInvariant_def (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    groodDiagramLinearInvariant n k l α =
      PiTensorProduct.lift (groodDiagramMultilinear n k l α) := by rfl

@[simp] theorem groodDiagramLinearInvariant_tprod (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (z : Fin (l + k) → Fin n → ℝ) :
    groodDiagramLinearInvariant n k l α (PiTensorProduct.tprod ℝ z) =
      groodDiagramMultilinear n k l α z := by
  rw [groodDiagramLinearInvariant_def, PiTensorProduct.lift.tprod]

theorem isInvariantMap_groodDiagramLinearInvariant (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    IsInvariantMap (specialOrthogonalTensorRep n (l + k))
      (groodDiagramLinearInvariant n k l α) := by
  have hL := (specialOrthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)
    ⟨groodDiagramMultilinear n k l α, groodDiagramMultilinear_mem_invariants n k l α⟩).2
  rwa [coe_specialOrthogonalMultilinearInvariantsEquivLinearInvariants_apply,
    ← groodDiagramLinearInvariant_def, mem_homLinearSubmodule_iff, ← isInvariantMap_def] at hL

theorem groodDiagramLinearInvariant_mem_homLinearSubmodule (n k l : ℕ)
    (α : BrauerGroodDiagram k l n) : groodDiagramLinearInvariant n k l α ∈
      homLinearSubmodule (specialOrthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) ℝ) := by
  rw [mem_homLinearSubmodule_iff, ← isInvariantMap_def]
  exact isInvariantMap_groodDiagramLinearInvariant n k l α

theorem isInvariantMap_specialOrthogonal_orthogonalDiagramLinearInvariant (n k l : ℕ)
    (β : BrauerDiagramKL k l) : IsInvariantMap (specialOrthogonalTensorRep n (l + k))
      (orthogonalDiagramLinearInvariant n k l β) := by
  rw [isInvariantMap_iff]; intro g x
  rw [specialOrthogonalTensorRep_eq_comp, MonoidHom.comp_apply]
  exact (isInvariantMap_iff.mp (isInvariantMap_orthogonalDiagramLinearInvariant n k l β))
    (specialOrthogonalToOrthogonal n g) x

theorem orthogonalDiagramLinearInvariant_mem_specialOrthogonal (n k l : ℕ)
    (β : BrauerDiagramKL k l) : orthogonalDiagramLinearInvariant n k l β ∈
      homLinearSubmodule (specialOrthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) ℝ) := by
  rw [mem_homLinearSubmodule_iff, ← isInvariantMap_def]
  exact isInvariantMap_specialOrthogonal_orthogonalDiagramLinearInvariant n k l β

private def stdGroodPairFun (p : ℕ) (t : Fin (2 * p)) : Fin (2 * p) :=
  if _ : t.1 % 2 = 0 then ⟨t.1 + 1, by have := t.isLt; omega⟩
  else ⟨t.1 - 1, by have := t.isLt; omega⟩

private theorem stdGroodPairFun_val {p : ℕ} (t : Fin (2 * p)) :
    (stdGroodPairFun p t).1 = if t.1 % 2 = 0 then t.1 + 1 else t.1 - 1 := by
  dsimp only [stdGroodPairFun]; split_ifs <;> rfl

private theorem stdGroodPairFun_involutive (p : ℕ) :
    Function.Involutive (stdGroodPairFun p) := fun t ↦ Fin.ext <| by
  have := t.isLt; rw [stdGroodPairFun_val, stdGroodPairFun_val]; split_ifs <;> omega

private def stdGroodPairMatching (p : ℕ) : TauCeti.PerfectMatching (Fin (2 * p)) :=
  TauCeti.PerfectMatching.ofInvolutive (stdGroodPairFun_involutive p) fun t heq ↦ by
    have hv := congrArg Fin.val heq; rw [stdGroodPairFun_val] at hv; split_ifs at hv <;> omega

private theorem stdGroodPairMatching_even {p : ℕ} (r : Fin p) :
    (stdGroodPairMatching p).val ⟨2 * r.1, by have := r.isLt; omega⟩ =
      ⟨2 * r.1 + 1, by have := r.isLt; omega⟩ := by
  rw [stdGroodPairMatching, TauCeti.PerfectMatching.ofInvolutive_apply]
  exact Fin.ext (by rw [stdGroodPairFun_val]; simp [show (2 * r.1) % 2 = 0 by omega])

private theorem exists_groodDiagram_of_detPairing (n k l p : ℕ) (h : n + 2 * p = l + k)
    (σ : Equiv.Perm (Fin (n + 2 * p))) :
    ∃ (α : BrauerGroodDiagram k l n) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (Matrix.detPairingMultilinear n p σ).domDomCongr (finCongr h) =
        s • groodDiagramMultilinear n k l α := by
  let ψ : Fin (n + 2 * p) ≃ Fin l ⊕ Fin k := σ.trans ((finCongr h).trans finSumFinEquiv.symm)
  let freeFn : Fin n → Fin l ⊕ Fin k := fun b ↦ ψ ⟨b.1, by omega⟩
  have hfree_inj : Function.Injective freeFn := fun _ _ hb ↦
    Fin.ext (by simpa using congrArg Fin.val (ψ.injective hb))
  let F : Finset (Fin l ⊕ Fin k) := Finset.univ.image freeFn
  have hF_card : F.card = n := by
    rw [Finset.card_image_of_injective _ hfree_inj, Finset.card_univ, Fintype.card_fin]
  let eComp : Fin (2 * p) ≃ { v : Fin l ⊕ Fin k // v ∉ F } :=
    Equiv.ofBijective (fun t ↦ ⟨ψ ⟨n + t.1, by omega⟩, fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨b, -, hb⟩
        have hv := congrArg Fin.val (ψ.injective hb); simp only at hv; omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ ht ↦ Fin.ext (by
            have hv := congrArg Fin.val (ψ.injective (congrArg Subtype.val ht))
            simp only at hv; omega),
        by rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin,
             Fintype.card_fin, Fintype.card_coe, hF_card]; omega⟩)
  let α : BrauerGroodDiagram k l n :=
    ⟨F, hF_card, TauCeti.PerfectMatching.congr eComp (stdGroodPairMatching p)⟩
  let freeEquiv : Fin n ≃ α.freeVertices :=
    Equiv.ofBijective (fun b ↦ ⟨freeFn b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hb ↦
        hfree_inj (congrArg Subtype.val hb),
        by rw [Fintype.card_fin, Fintype.card_coe, α.card_freeVertices]⟩)
  let τ : Equiv.Perm (Fin n) := freeEquiv.trans (freeIndexEquiv α).symm
  have hτ_eq : ∀ b : Fin n, α.freeOrderEmb (τ b) = finCongr h (σ ⟨b.1, by omega⟩) := fun b ↦
    finSumFinEquiv.symm.injective <| congrArg Subtype.val <|
      ((freeIndexEquiv α).apply_symm_apply (freeEquiv b)).trans rfl
  have hpair_eq : ∀ r : Fin p,
      α.matching.val (eComp ⟨2 * r.1, by omega⟩) = eComp ⟨2 * r.1 + 1, by omega⟩ := fun r ↦ by
    change (TauCeti.PerfectMatching.congr eComp (stdGroodPairMatching p)).val _ = _
    rw [TauCeti.PerfectMatching.congr_val_apply_apply, stdGroodPairMatching_even]
  let topOf : Fin p → groodUpperVertices α := fun r ↦
    let u := eComp ⟨2 * r.1, by omega⟩
    if huv : u ∈ groodUpperVertices α then ⟨u, huv⟩
    else ⟨α.matching.val u, apply_mem_groodUpperVertices_of_not_mem α huv⟩
  let eTop : Fin p ≃ groodUpperVertices α :=
    Equiv.ofBijective topOf ((Fintype.bijective_iff_injective_and_card topOf).mpr
      ⟨fun r₁ r₂ hr ↦ by
        have hval := congrArg Subtype.val hr; dsimp only [topOf] at hval
        split_ifs at hval <;> simp only [hpair_eq] at hval <;> exact Fin.ext (by
          have hv := congrArg Fin.val (eComp.injective hval); simp only at hv; omega),
        by rw [Fintype.card_fin, Fintype.card_coe]
           have := two_mul_card_groodUpperVertices α; omega⟩)
  refine ⟨α, (Equiv.Perm.sign τ : ℝ), by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> [left; right] <;> simp [h1],
    MultilinearMap.ext fun z ↦ ?_⟩
  simp only [MultilinearMap.domDomCongr_apply, Matrix.detPairingMultilinear_apply, smul_apply,
    smul_eq_mul, groodDiagramMultilinear_apply]
  have hdet_eq : (Matrix.of fun a b : Fin n ↦ z (finCongr h (σ ⟨b.1, by omega⟩)) a).det =
      (Equiv.Perm.sign τ : ℝ) * (Matrix.of fun a r : Fin n ↦ z (α.freeOrderEmb r) a).det := by
    rw [show (Matrix.of fun a b : Fin n ↦ z (finCongr h (σ ⟨b.1, by omega⟩)) a) =
        (Matrix.of fun a r : Fin n ↦ z (α.freeOrderEmb r) a).submatrix id τ from
        by ext a b; simp [hτ_eq b], Matrix.det_permute']
  have hprod_eq : (∏ r : Fin p, z (finCongr h (σ ⟨n + 2 * r.1, by omega⟩)) ⬝ᵥ
        z (finCongr h (σ ⟨n + 2 * r.1 + 1, by omega⟩))) = ∏ u ∈ groodUpperVertices α,
        z (finSumFinEquiv u.1) ⬝ᵥ z (finSumFinEquiv (α.matching.val u).1) := by
    rw [← Finset.prod_coe_sort (groodUpperVertices α),
      ← Fintype.prod_equiv eTop _ _ (fun _ ↦ rfl)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [show finCongr h (σ ⟨n + 2 * r.1, by omega⟩) =
        finSumFinEquiv (eComp ⟨2 * r.1, by omega⟩).1 by simp [eComp, ψ],
      show finCongr h (σ ⟨n + 2 * r.1 + 1, by omega⟩) =
        finSumFinEquiv (eComp ⟨2 * r.1 + 1, by omega⟩).1 by simp [eComp, ψ, add_assoc]]
    by_cases huv : eComp ⟨2 * r.1, by omega⟩ ∈ groodUpperVertices α
    · have ht : (eTop r).1 = eComp ⟨2 * r.1, by omega⟩ := Subtype.ext <| by
        change (topOf r).1.1 = _; dsimp only [topOf]; split_ifs; rfl
      rw [ht, hpair_eq r]
    · have ht : (eTop r).1 = eComp ⟨2 * r.1 + 1, by omega⟩ := Subtype.ext <| by
        change (topOf r).1.1 = _; dsimp only [topOf]; split_ifs
        exact congrArg Subtype.val (hpair_eq r)
      have hvu : α.matching.val (eComp ⟨2 * r.1 + 1, by omega⟩) =
          eComp ⟨2 * r.1, by omega⟩ := by rw [← hpair_eq r, α.matching.apply_apply]
      rw [ht, hvu, dotProduct_comm]
  rw [hdet_eq, hprod_eq, mul_assoc]

/-- **Spanning set of multilinear `$SO(n)$-invariants`**. -/
theorem span_specialOrthogonalMultilinear_eq (n k l : ℕ) :
    specialOrthogonalMultilinearInvariants n (l + k) =
      Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l) ∪
        Set.range (groodDiagramMultilinear n k l)) := by
  apply le_antisymm
  · intro T hT; rw [mem_specialOrthogonalMultilinearInvariants_iff] at hT
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun c _ _ ↦ Submodule.smul_mem _ c)
      ((Matrix.multilinearMap_mem_span_evenPairingSet_union_detPairingSet_iff n (l + k) T).mpr hT)
    rintro S (hS | hS)
    · rw [Matrix.evenPairingSet_def] at hS; rcases hS with ⟨p, hp, σ, rfl⟩
      rw [← orthogonalDiagramMultilinear_brauerDiagramOfPairingPerm hp σ]
      exact Submodule.subset_span (Or.inl ⟨brauerDiagramOfPairingPerm hp σ, rfl⟩)
    · rw [Matrix.detPairingSet_def] at hS; rcases hS with ⟨p, hp, σ, rfl⟩
      obtain ⟨α, s, -, hs⟩ := exists_groodDiagram_of_detPairing n k l p hp σ
      rw [hs]; exact Submodule.smul_mem _ s (Submodule.subset_span (Or.inr ⟨α, rfl⟩))
  · rw [Submodule.span_le]; rintro _ (⟨β, rfl⟩ | ⟨α, rfl⟩)
    · change orthogonalDiagramMultilinear n k l β ∈
        specialOrthogonalMultilinearInvariants n (l + k)
      rw [mem_specialOrthogonalMultilinearInvariants_iff]; intro g z
      obtain ⟨hg_orth, -⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.2
      exact (mem_orthogonalMultilinearInvariants_iff.mp
        (orthogonalDiagramMultilinear_mem_invariants n k l β)) ⟨g, hg_orth⟩ z
    · exact groodDiagramMultilinear_mem_invariants n k l α

/-- **Spanning set of `$SO(n)$-invariants` on `(ℝ^n)^{⊗ (l + k)}` (Theorem C.3)**. -/
theorem span_specialOrthogonalDiagramLinearInvariant_eq (n k l : ℕ) :
    homLinearSubmodule (specialOrthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) ℝ) =
      Submodule.span ℝ (Set.range (orthogonalDiagramLinearInvariant n k l) ∪
        Set.range (groodDiagramLinearInvariant n k l)) := by
  apply le_antisymm
  · intro L hL
    let T := (specialOrthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)).symm ⟨L, hL⟩
    have hT : T.1 ∈ Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l) ∪
        Set.range (groodDiagramMultilinear n k l)) := by
      rw [← span_specialOrthogonalMultilinear_eq]; exact T.2
    rw [show L = PiTensorProduct.lift T.1 by
      rw [← coe_specialOrthogonalMultilinearInvariantsEquivLinearInvariants_apply]
      exact (congrArg Subtype.val
        ((specialOrthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)).apply_symm_apply
          ⟨L, hL⟩)).symm]
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hT
    rintro _ (⟨β, rfl⟩ | ⟨α, rfl⟩)
    · rw [← orthogonalDiagramLinearInvariant_def]; exact Submodule.subset_span (Or.inl ⟨β, rfl⟩)
    · rw [← groodDiagramLinearInvariant_def]; exact Submodule.subset_span (Or.inr ⟨α, rfl⟩)
  · rw [Submodule.span_le]; rintro _ (⟨β, rfl⟩ | ⟨α, rfl⟩)
    · exact orthogonalDiagramLinearInvariant_mem_specialOrthogonal n k l β
    · exact groodDiagramLinearInvariant_mem_homLinearSubmodule n k l α

/-! ### Section 6, Theorem 6.8: Permutation-Sign Factor, $H_\alpha$, and $\Psi_{k,n}^l$ -/

/-- Permutation-sign factor `χ` on `z : Fin n → Fin n`. -/
noncomputable def groodSignFactor {n : ℕ} (z : Fin n → Fin n) : ℝ :=
  (Equiv.refl (Fin n)).tupleSign ℝ z

theorem groodSignFactor_def {n : ℕ} (z : Fin n → Fin n) :
    groodSignFactor z = (Equiv.refl (Fin n)).tupleSign ℝ z := by rfl

theorem groodSignFactor_eq_zero_of_not_injective {n : ℕ} {z : Fin n → Fin n}
    (hz : ¬ Function.Injective z) : groodSignFactor z = 0 :=
  (Equiv.refl (Fin n)).tupleSign_eq_zero_of_not_surjective ℝ
    fun hs ↦ hz (Finite.injective_iff_surjective.mpr hs)

@[simp] theorem groodSignFactor_id (n : ℕ) : groodSignFactor (id : Fin n → Fin n) = 1 :=
  (Equiv.refl (Fin n)).tupleSign_symm ℝ

@[simp] theorem groodSignFactor_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    groodSignFactor σ = Equiv.Perm.sign σ := by
  have h := (Equiv.refl (Fin n)).tupleSign_comp_perm ℝ id σ
  rw [show (id ∘ σ : Fin n → Fin n) = σ from rfl, ← groodSignFactor_def,
    ← groodSignFactor_def, groodSignFactor_id, mul_one] at h; exact h

theorem groodSignFactor_comp_perm {n : ℕ} (z : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    groodSignFactor (z ∘ σ) = Equiv.Perm.sign σ * groodSignFactor z :=
  (Equiv.refl (Fin n)).tupleSign_comp_perm ℝ z σ

theorem groodSignFactor_eq_det {n : ℕ} (z : Fin n → Fin n) : groodSignFactor z =
    (Matrix.of fun a b : Fin n ↦ (Pi.single (z b) (1 : ℝ) : Fin n → ℝ) a).det := by
  by_cases hz : Function.Injective z
  · let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz, rfl⟩)
    rw [show z = σ from rfl, groodSignFactor_perm,
      show (Matrix.of fun a b : Fin n ↦ (Pi.single (σ b) (1 : ℝ) : Fin n → ℝ) a) =
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id σ from
        by ext a b; simp [Matrix.one_apply, Pi.single_apply], Matrix.det_permute', Matrix.det_one]
    simp
  · rw [groodSignFactor_eq_zero_of_not_injective hz]
    obtain ⟨b₁, b₂, heq, hne⟩ := Function.not_injective_iff.mp hz
    exact (Matrix.det_zero_of_column_eq hne fun a ↦ by simp [heq]).symm

theorem groodSignFactor_fin_two (a b : Fin 2) :
    groodSignFactor ![a, b] = if a = b then 0 else if a = 0 then 1 else -1 := by
  rw [groodSignFactor_eq_det, Matrix.det_fin_two]; fin_cases a <;> fin_cases b <;> simp

/-- Concatenation `(t_1, …, t_s, b_1, …, b_{n-s})` of top and bottom free vertices of `α`. -/
def groodConcatFreeVertex {k l n : ℕ} (α : BrauerGroodDiagram k l n) (r : Fin n) :
    Fin l ⊕ Fin k :=
  match finSumFinEquiv.symm ((finCongr α.card_topFreeFinset_add_card_botFreeFinset).symm r) with
  | Sum.inl a => Sum.inl (α.topFreeFinset.orderEmbOfFin rfl a)
  | Sum.inr b => Sum.inr (α.botFreeFinset.orderEmbOfFin rfl b)

/-- Concatenated free index tuple `(t_1, …, t_s, b_1, …, b_{n-s}) : Fin n → Fin n`. -/
def groodFreeTuple {n k l : ℕ} (α : BrauerGroodDiagram k l n)
    (I : Fin l → Fin n) (J : Fin k → Fin n) (r : Fin n) : Fin n :=
  Sum.elim I J (groodConcatFreeVertex α r)

theorem groodFreeTuple_def {n k l : ℕ} (α : BrauerGroodDiagram k l n)
    (I : Fin l → Fin n) (J : Fin k → Fin n) (r : Fin n) :
    groodFreeTuple α I J r = Sum.elim I J (groodConcatFreeVertex α r) := by rfl

theorem finSumFinEquiv_groodConcatFreeVertex {k l n : ℕ} (α : BrauerGroodDiagram k l n)
    (r : Fin n) : finSumFinEquiv (groodConcatFreeVertex α r) = α.freeOrderEmb r := by
  let f : Fin n → Fin (l + k) := fun t ↦ finSumFinEquiv (groodConcatFreeVertex α t)
  have hf_mem : ∀ t : Fin n, f t ∈ α.freeVertices.map finSumFinEquiv.toEmbedding := fun t ↦ by
    refine Finset.mem_map.mpr ⟨groodConcatFreeVertex α t, ?_, rfl⟩
    dsimp only [groodConcatFreeVertex]
    cases finSumFinEquiv.symm ((finCongr α.card_topFreeFinset_add_card_botFreeFinset).symm t) with
    | inl a => exact (α.mem_topFreeFinset).mp (Finset.orderEmbOfFin_mem α.topFreeFinset rfl a)
    | inr b => exact (α.mem_botFreeFinset).mp (Finset.orderEmbOfFin_mem α.botFreeFinset rfl b)
  have hf_mono : StrictMono f := fun t₁ t₂ ht ↦ by
    dsimp only [f]
    obtain ⟨s₁, hs₁⟩ := finSumFinEquiv.surjective
      ((finCongr α.card_topFreeFinset_add_card_botFreeFinset).symm t₁)
    obtain ⟨s₂, hs₂⟩ := finSumFinEquiv.surjective
      ((finCongr α.card_topFreeFinset_add_card_botFreeFinset).symm t₂)
    have hp : finSumFinEquiv s₁ < finSumFinEquiv s₂ := by rw [hs₁, hs₂]; simpa using ht
    dsimp only [groodConcatFreeVertex]
    rw [← hs₁, ← hs₂, finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
    · have ha : a₁ < a₂ := Fin.lt_def.mpr
        (by simp only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] at hp; omega)
      exact Fin.lt_def.mpr <| by simpa using (α.topFreeFinset.orderEmbOfFin rfl).strictMono ha
    · have := (α.topFreeFinset.orderEmbOfFin rfl a₁).isLt
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd,
        Fin.val_natAdd]; omega
    · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_natAdd, Fin.val_castAdd] at hp; omega
    · have hb : b₁ < b₂ := Fin.lt_def.mpr
        (by simp only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] at hp; omega)
      have he := Fin.lt_def.mp ((α.botFreeFinset.orderEmbOfFin rfl).strictMono hb)
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd,
        Fin.val_natAdd]; exact Nat.add_lt_add_left he l
  exact congr_fun (show f = α.freeOrderEmb by
    rw [α.freeOrderEmb_def]
    exact Finset.orderEmbOfFin_unique (by simp [α.card_freeVertices]) hf_mem hf_mono) r

theorem groodConcatFreeVertex_eq {k l n : ℕ} (α : BrauerGroodDiagram k l n) (r : Fin n) :
    groodConcatFreeVertex α r = finSumFinEquiv.symm (α.freeOrderEmb r) := by
  rw [← finSumFinEquiv_groodConcatFreeVertex α r, finSumFinEquiv.symm_apply_apply]

theorem groodFreeTuple_eq {n k l : ℕ} (α : BrauerGroodDiagram k l n)
    (I : Fin l → Fin n) (J : Fin k → Fin n) : groodFreeTuple α I J =
      fun r : Fin n ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r)) :=
  funext fun r ↦ by rw [groodFreeTuple_def, groodConcatFreeVertex_eq]

/-- Brauer–Grood diagram matrix `H_α : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ`
(Section 6, Theorem 6.8, Eq. (32)). -/
noncomputable def groodDiagramMatrix (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ := Matrix.of fun I J ↦
  groodSignFactor (fun r : Fin n ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r))) *
    (if ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
        Sum.elim I J ((α.matching.val ⟨v, hv⟩).1) = Sum.elim I J v then 1 else 0)

theorem groodDiagramMatrix_def (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    groodDiagramMatrix n k l α = Matrix.of fun I J ↦
      groodSignFactor (fun r : Fin n ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r))) *
        (if ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
            Sum.elim I J ((α.matching.val ⟨v, hv⟩).1) = Sum.elim I J v then 1 else 0) := by rfl

@[simp] theorem groodDiagramMatrix_apply (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (I : Fin l → Fin n) (J : Fin k → Fin n) : groodDiagramMatrix n k l α I J =
      groodSignFactor (fun r : Fin n ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r))) *
        (if ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
            Sum.elim I J ((α.matching.val ⟨v, hv⟩).1) = Sum.elim I J v then 1 else 0) := by rfl

/-- Matrix-unit expansion of `groodDiagramMatrix n k l α` (Eq. (32)) for any
paired-block enumeration `(r p, u p)`. -/
theorem groodDiagramMatrix_eq_sum_matrixUnit_of_blocks (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (r u : Fin ((l + k - n) / 2) → { v : Fin l ⊕ Fin k // v ∉ α.freeVertices })
    (hpair : ∀ p : Fin ((l + k - n) / 2), α.matching.val (r p) = u p)
    (hcover : ∀ v : { v : Fin l ⊕ Fin k // v ∉ α.freeVertices },
      ∃ p : Fin ((l + k - n) / 2), v = r p ∨ v = u p) :
    groodDiagramMatrix n k l α = ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
      (groodSignFactor (groodFreeTuple α I J) * ∏ p : Fin ((l + k - n) / 2),
        if Sum.elim I J (r p).1 = Sum.elim I J (u p).1 then (1 : ℝ) else 0) •
        matrixUnit I J := by
  ext I₀ J₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_and, groodDiagramMatrix_apply, Fintype.prod_boole]
  rw [Finset.sum_eq_single I₀ _ (fun h ↦ absurd (Finset.mem_univ I₀) h),
    Finset.sum_eq_single J₀ _ (fun h ↦ absurd (Finset.mem_univ J₀) h)]
  · simp only [↓reduceIte, groodFreeTuple_eq]
    have hiff : (∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
          Sum.elim I₀ J₀ (α.matching.val ⟨v, hv⟩).1 = Sum.elim I₀ J₀ v) ↔
        (∀ p : Fin ((l + k - n) / 2), Sum.elim I₀ J₀ (r p).1 = Sum.elim I₀ J₀ (u p).1) := by
      refine ⟨fun h p ↦ by rw [← hpair p]; exact (h (r p).1 (r p).2).symm, fun h v hv ↦ ?_⟩
      obtain ⟨p, hp | hp⟩ := hcover ⟨v, hv⟩
      · have hm : (α.matching.val ⟨v, hv⟩).1 = (u p).1 := congrArg Subtype.val (hp ▸ hpair p)
        have hv' : v = (r p).1 := congrArg Subtype.val hp; rw [hm, hv', h p]
      · have hu : α.matching.val (u p) = r p := by rw [← hpair p, α.matching.apply_apply]
        have hm : (α.matching.val ⟨v, hv⟩).1 = (r p).1 := congrArg Subtype.val (hp ▸ hu)
        have hv' : v = (u p).1 := congrArg Subtype.val hp; rw [hm, hv', h p]
    split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
  · intro J _ hJ; simp [hJ]
  · intro I _ hI; exact Finset.sum_eq_zero fun J _ ↦ by simp [hI]

theorem groodDiagramMatrix_eq_sum_matrixUnit_of_equiv (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (e : Fin ((l + k - n) / 2) × Fin 2 ≃ { v : Fin l ⊕ Fin k // v ∉ α.freeVertices })
    (hpair : ∀ p : Fin ((l + k - n) / 2), α.matching.val (e (p, 0)) = e (p, 1)) :
    groodDiagramMatrix n k l α = ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
      (groodSignFactor (groodFreeTuple α I J) * ∏ p : Fin ((l + k - n) / 2),
        if Sum.elim I J (e (p, 0)).1 = Sum.elim I J (e (p, 1)).1 then (1 : ℝ) else 0) •
        matrixUnit I J :=
  groodDiagramMatrix_eq_sum_matrixUnit_of_blocks n k l α (fun p ↦ e (p, 0)) (fun p ↦ e (p, 1))
    hpair fun v ↦ by
      rcases hpb : e.symm v with ⟨p, b⟩
      have hv : v = e (p, b) := by rw [← hpb, e.apply_symm_apply]
      fin_cases b <;> [exact ⟨p, Or.inl hv⟩; exact ⟨p, Or.inr hv⟩]

theorem exists_blockEquiv_brauerGroodDiagram {k l n : ℕ} (α : BrauerGroodDiagram k l n) :
    ∃ e : Fin ((l + k - n) / 2) × Fin 2 ≃ { v : Fin l ⊕ Fin k // v ∉ α.freeVertices },
      ∀ p : Fin ((l + k - n) / 2), α.matching.val (e (p, 0)) = e (p, 1) :=
  ⟨((groodUpperEquiv α).prodCongr (Equiv.refl (Fin 2))).trans (groodUpperProdTwoEquiv α),
    fun p ↦ by simp [groodUpperProdTwoEquiv]⟩

/-- Canonical matrix-unit expansion of `groodDiagramMatrix n k l α` (Eq. (32)). -/
theorem groodDiagramMatrix_eq_sum_matrixUnit (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    groodDiagramMatrix n k l α = ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
      (groodSignFactor (groodFreeTuple α I J) * ∏ u ∈ groodUpperVertices α,
        if Sum.elim I J u.1 = Sum.elim I J (α.matching.val u).1 then (1 : ℝ) else 0) •
        matrixUnit I J := by
  let eTop := groodUpperEquiv α
  rw [groodDiagramMatrix_eq_sum_matrixUnit_of_equiv n k l α
    ((eTop.prodCongr (Equiv.refl (Fin 2))).trans (groodUpperProdTwoEquiv α))
    fun p ↦ by simp [groodUpperProdTwoEquiv]]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  congr 2; rw [← Finset.prod_coe_sort (groodUpperVertices α)]
  exact Fintype.prod_equiv eTop (fun p ↦ if Sum.elim I J (eTop p).1.1 =
      Sum.elim I J (α.matching.val (eTop p).1).1 then 1 else 0)
    (fun u : groodUpperVertices α ↦
      if Sum.elim I J u.1.1 = Sum.elim I J (α.matching.val u.1).1 then (1 : ℝ) else 0)
    fun p ↦ by simp

theorem matrixToMixedMultilinear_groodDiagramMatrix (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    (matrixToMixedMultilinear (Fin n) k l (groodDiagramMatrix n k l α)).domDomCongr
        finSumFinEquiv = groodDiagramMultilinear n k l α := by
  have hsymm : groodDiagramMatrix n k l α = (matrixToMixedMultilinear (Fin n) k l).symm
      ((groodDiagramMultilinear n k l α).domDomCongr finSumFinEquiv.symm) := by
    ext I J
    rw [matrixToMixedMultilinear_symm_apply, MultilinearMap.domDomCongr_apply,
      groodDiagramMultilinear_apply, groodDiagramMatrix_apply]
    have hsingle : ∀ v : Fin l ⊕ Fin k,
        Sum.elim (fun t ↦ Pi.single (I t) (1 : ℝ)) (fun r ↦ Pi.single (J r) (1 : ℝ)) v =
          Pi.single (M := fun _ ↦ ℝ) (Sum.elim I J v) (1 : ℝ) := fun v ↦ by cases v <;> rfl
    have hdet : (Matrix.of fun a (r : Fin n) ↦
          Sum.elim (fun t ↦ Pi.single (I t) (1 : ℝ)) (fun r ↦ Pi.single (J r) (1 : ℝ))
            (finSumFinEquiv.symm (α.freeOrderEmb r)) a).det = groodSignFactor
          (fun r : Fin n ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r))) := by
      rw [groodSignFactor_eq_det]; congr 1; ext a r; simp only [Matrix.of_apply]; rw [hsingle]
    have hprod : (∏ u ∈ groodUpperVertices α,
          Sum.elim (fun t ↦ Pi.single (I t) (1 : ℝ)) (fun r ↦ Pi.single (J r) (1 : ℝ))
            (finSumFinEquiv.symm (finSumFinEquiv u.1)) ⬝ᵥ
          Sum.elim (fun t ↦ Pi.single (I t) (1 : ℝ)) (fun r ↦ Pi.single (J r) (1 : ℝ))
            (finSumFinEquiv.symm (finSumFinEquiv (α.matching.val u).1))) =
        ∏ u ∈ groodUpperVertices α,
          if Sum.elim I J u.1 = Sum.elim I J (α.matching.val u).1 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun u _ ↦ by
        rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply, hsingle, hsingle]
        simp [Pi.single_apply, eq_comm]
    rw [hdet, hprod, Finset.prod_boole]
    have hiff : (∀ u ∈ groodUpperVertices α,
          Sum.elim I J u.1 = Sum.elim I J (α.matching.val u).1) ↔
        (∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
          Sum.elim I J (α.matching.val ⟨v, hv⟩).1 = Sum.elim I J v) := by
      refine ⟨fun h v hv ↦ ?_, fun h u _ ↦ (h u.1 u.2).symm⟩
      by_cases hu : (⟨v, hv⟩ : { x // x ∉ α.freeVertices }) ∈ groodUpperVertices α
      · exact (h ⟨v, hv⟩ hu).symm
      · have h1 := h (α.matching.val ⟨v, hv⟩) (apply_mem_groodUpperVertices_of_not_mem α hu)
        rwa [α.matching.apply_apply] at h1
    congr 1
    split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
  rw [hsymm, LinearEquiv.apply_symm_apply]
  exact (MultilinearMap.domDomCongrEquiv finSumFinEquiv).right_inv
    (groodDiagramMultilinear n k l α)

/-- Orthogonal-group skew-equivariance: `H_α * g^{⊗ k} = (det g) • (g^{⊗ l} * H_α)`. -/
theorem groodDiagramMatrix_mul_kroneckerPower (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    groodDiagramMatrix n k l α * (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin k) =
      (g : Matrix (Fin n) (Fin n) ℝ).det •
        ((g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) * groodDiagramMatrix n k l α) := by
  apply (matrixToMixedMultilinear (Fin n) k l).injective; ext z
  let q : Fin l → Fin n → ℝ := fun t ↦ z (Sum.inl t)
  let x : Fin k → Fin n → ℝ := fun r ↦ z (Sum.inr r)
  rw [show z = Sum.elim q x by ext (t | r) <;> rfl, matrixToMixedMultilinear_mul_kroneckerPower]
  have hgt : (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp g.2
  let q' : Fin l → Fin n → ℝ := fun t ↦ (g : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ q t
  let w : Fin (l + k) → Fin n → ℝ := fun i ↦ Sum.elim q' x (finSumFinEquiv.symm i)
  rw [show Sum.elim q (fun r ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x r) =
      fun s ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ w (finSumFinEquiv s) from
      by ext (t | r) a <;> simp [q', w, Matrix.mulVec_mulVec, hgt]]
  change ((matrixToMixedMultilinear (Fin n) k l (groodDiagramMatrix n k l α)).domDomCongr
      finSumFinEquiv) (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ w i) = _
  rw [matrixToMixedMultilinear_groodDiagramMatrix, groodDiagramMultilinear_orthogonalGroup,
    ← matrixToMixedMultilinear_groodDiagramMatrix, MultilinearMap.domDomCongr_apply,
    show (fun s ↦ w (finSumFinEquiv s)) = Sum.elim q' x by ext s a; simp [w],
    ← matrixToMixedMultilinear_kroneckerPower_mul, map_smul, smul_apply, smul_eq_mul]

theorem isEquivariantMap_groodDiagramMatrix_orthogonal (n k l : ℕ) (α : BrauerGroodDiagram k l n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (x : ⨂[ℝ]^k (Fin n → ℝ)) :
    (toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α)
        (orthogonalTensorRep n k g x) = (g : Matrix (Fin n) (Fin n) ℝ).det •
      orthogonalTensorRep n l g
        ((toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α) x) := by
  let φ := (toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α)
  have hlin : φ ∘ₗ (orthogonalTensorRep n k g : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] _) =
      (g : Matrix (Fin n) (Fin n) ℝ).det •
        ((orthogonalTensorRep n l g : (⨂[ℝ]^l (Fin n → ℝ)) →ₗ[ℝ] _) ∘ₗ φ) := by
    apply (toTensorMatrix (Fin n) k l).injective
    rw [toTensorMatrix_def (Fin n) k l, LinearMap.toMatrix_comp (tensorStdBasis (Fin n) k)
        (tensorStdBasis (Fin n) k) (tensorStdBasis (Fin n) l), map_smul,
      LinearMap.toMatrix_comp (tensorStdBasis (Fin n) k) (tensorStdBasis (Fin n) l)
        (tensorStdBasis (Fin n) l), ← toTensorMatrix_def (Fin n) k l,
      ← toTensorMatrix_def (Fin n) k k, ← toTensorMatrix_def (Fin n) l l,
      LinearEquiv.apply_symm_apply, orthogonalTensorRep_eq_cogredientRep_tensorPower,
      orthogonalTensorRep_eq_cogredientRep_tensorPower, toTensorMatrix_cogredientRep_tensorPower,
      toTensorMatrix_cogredientRep_tensorPower, TauCeti.orthogonalGroupToGL_coe,
      groodDiagramMatrix_mul_kroneckerPower]
  exact LinearMap.congr_fun hlin x

theorem isEquivariantMap_groodDiagramMatrix (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    IsEquivariantMap (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)
      ((toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α)) := by
  rw [isEquivariantMap_specialOrthogonal_iff_multilinear_invariant, LinearEquiv.apply_symm_apply,
    matrixToMixedMultilinear_groodDiagramMatrix]
  exact groodDiagramMultilinear_mem_invariants n k l α

/-- `$SO(n)$-equivariant` intertwining map associated with `β : BrauerDiagramKL k l`. -/
noncomputable def specialOrthogonalBrauerHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (orthogonalDiagramHom n k l β).toLinearMap
    fun g x ↦ by
      rw [specialOrthogonalTensorRep_eq_comp, specialOrthogonalTensorRep_eq_comp]
      exact Representation.IntertwiningMap.isIntertwining (orthogonalTensorRep n k)
        (orthogonalTensorRep n l) (orthogonalDiagramHom n k l β)
        (specialOrthogonalToOrthogonal n g) x

@[simp]
theorem toLinearMap_specialOrthogonalBrauerHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (specialOrthogonalBrauerHom n k l β).toLinearMap =
      (orthogonalDiagramHom n k l β).toLinearMap := by
  apply LinearMap.ext; intro x; simp only [specialOrthogonalBrauerHom,
    Representation.IntertwiningMap.toLinearMap_apply, LinearMap.toIntertwiningMap]

theorem toTensorMatrix_specialOrthogonalBrauerHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    toTensorMatrix (Fin n) k l (specialOrthogonalBrauerHom n k l β).toLinearMap =
      orthogonalDiagramMatrix n k l β := by
  rw [toLinearMap_specialOrthogonalBrauerHom, toTensorMatrix_orthogonalDiagramHom]

theorem coe_specialOrthogonalIntertwiningEquiv_brauerHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l
        (specialOrthogonalBrauerHom n k l β) :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
      orthogonalDiagramMultilinear n k l β := by
  rw [coe_specialOrthogonalIntertwiningEquivMultilinearInvariants_apply,
    toTensorMatrix_specialOrthogonalBrauerHom, matrixToMixedMultilinear_orthogonalDiagramMatrix]

/-- `$SO(n)$-equivariant` intertwining map represented by `groodDiagramMatrix n k l α`
(Section 6, Theorem 6.8, Eq. (36)). -/
noncomputable def groodDiagramHom (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α))
    (isEquivariantMap_iff.mp (isEquivariantMap_groodDiagramMatrix n k l α))

@[simp]
theorem toLinearMap_groodDiagramHom (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    (groodDiagramHom n k l α).toLinearMap =
      (toTensorMatrix (Fin n) k l).symm (groodDiagramMatrix n k l α) := by
  apply LinearMap.ext; intro x; simp only [groodDiagramHom,
    Representation.IntertwiningMap.toLinearMap_apply, LinearMap.toIntertwiningMap]

theorem toTensorMatrix_groodDiagramHom (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    toTensorMatrix (Fin n) k l (groodDiagramHom n k l α).toLinearMap =
      groodDiagramMatrix n k l α := by
  rw [toLinearMap_groodDiagramHom, LinearEquiv.apply_symm_apply]

theorem coe_specialOrthogonalIntertwiningEquiv_groodDiagramHom (n k l : ℕ)
    (α : BrauerGroodDiagram k l n) :
    (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l (groodDiagramHom n k l α) :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
      groodDiagramMultilinear n k l α := by
  rw [coe_specialOrthogonalIntertwiningEquivMultilinearInvariants_apply,
    toTensorMatrix_groodDiagramHom, matrixToMixedMultilinear_groodDiagramMatrix]

/-- Linear spanning map `Ψ_{k,n}^l : D_k^l(n) →ₗ[ℝ] Hom_{SO(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`
(Section 6, Theorem 6.8, Eq. (31)). -/
noncomputable def specialOrthogonalSpanningMap (n k l : ℕ) :
    BrauerGroodSpace k l n →ₗ[ℝ] Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) where
  toFun x := ∑ d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n,
    x d • Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d
  map_add' x y := by
    change ∑ d, (x d + y d) •
        Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change ∑ d, (c * x d) •
        Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d = _
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem specialOrthogonalSpanningMap_def (n k l : ℕ) (x : BrauerGroodSpace k l n) :
    specialOrthogonalSpanningMap n k l x = ∑ d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n,
      x d • Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d := by rfl

@[simp]
theorem specialOrthogonalSpanningMap_apply (n k l : ℕ) (x : BrauerGroodSpace k l n) :
    specialOrthogonalSpanningMap n k l x = ∑ d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n,
      x d • Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d := by rfl

theorem specialOrthogonalSpanningMap_basis_inl (n k l : ℕ) (β : BrauerDiagramKL k l) :
    specialOrthogonalSpanningMap n k l (brauerGroodDiagramBasis k l n (Sum.inl β)) =
      specialOrthogonalBrauerHom n k l β := by simp [specialOrthogonalSpanningMap_apply, ite_smul]

theorem specialOrthogonalSpanningMap_basis_inr (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    specialOrthogonalSpanningMap n k l (brauerGroodDiagramBasis k l n (Sum.inr α)) =
      groodDiagramHom n k l α := by simp [specialOrthogonalSpanningMap_apply, ite_smul]

theorem specialOrthogonalSpanningMap_eq_constr (n k l : ℕ) :
    specialOrthogonalSpanningMap n k l = (brauerGroodDiagramBasis k l n).constr ℝ
      (Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l)) :=
  (brauerGroodDiagramBasis k l n).ext fun d ↦ by
    rcases d with β | α
    · rw [specialOrthogonalSpanningMap_basis_inl, Module.Basis.constr_basis]; rfl
    · rw [specialOrthogonalSpanningMap_basis_inr, Module.Basis.constr_basis]; rfl

theorem toTensorMatrix_specialOrthogonalSpanningMap (n k l : ℕ) (x : BrauerGroodSpace k l n) :
    toTensorMatrix (Fin n) k l (specialOrthogonalSpanningMap n k l x).toLinearMap =
      ∑ d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n,
        x d • Sum.elim (orthogonalDiagramMatrix n k l) (groodDiagramMatrix n k l) d := by
  rw [specialOrthogonalSpanningMap_apply, Representation.IntertwiningMap.toLinearMap_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Representation.IntertwiningMap.toLinearMap_smul, map_smul]
  rcases d with β | α
  · rw [Sum.elim_inl, Sum.elim_inl, toTensorMatrix_specialOrthogonalBrauerHom]
  · rw [Sum.elim_inr, Sum.elim_inr, toTensorMatrix_groodDiagramHom]

/-- **Main surjectivity theorem for $SO(n)$ (Section 6, Theorem 6.8, Eq. (31))**. -/
theorem specialOrthogonalSpanningMap_surjective (n k l : ℕ) :
    Function.Surjective (specialOrthogonalSpanningMap n k l) := fun f ↦ by
  have hT_mem : (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l f).1 ∈
      Submodule.span ℝ (Set.range (Sum.elim (orthogonalDiagramMultilinear n k l)
        (groodDiagramMultilinear n k l))) := by
    rw [Set.Sum.elim_range, ← span_specialOrthogonalMultilinear_eq]
    exact (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l f).2
  rw [Submodule.mem_span_range_iff_exists_fun] at hT_mem
  obtain ⟨c, hc⟩ := hT_mem
  refine ⟨(brauerGroodSpaceEquivFun k l n).symm c,
    (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l).injective (Subtype.ext ?_)⟩
  rw [specialOrthogonalSpanningMap_apply, map_sum, Submodule.coe_sum]
  trans ∑ d, c d • Sum.elim (orthogonalDiagramMultilinear n k l) (groodDiagramMultilinear n k l) d
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, Submodule.coe_smul_of_tower, brauerGroodSpaceEquivFun_symm_apply]
    rcases d with β | α
    · rw [Sum.elim_inl, Sum.elim_inl, coe_specialOrthogonalIntertwiningEquiv_brauerHom]
    · rw [Sum.elim_inr, Sum.elim_inr, coe_specialOrthogonalIntertwiningEquiv_groodDiagramHom]
  · exact hc

theorem span_specialOrthogonalDiagramHom_eq_top (n k l : ℕ) :
    Submodule.span ℝ
        (Set.range (specialOrthogonalBrauerHom n k l) ∪ Set.range (groodDiagramHom n k l)) =
      ⊤ := by
  rw [eq_top_iff]; intro f _
  obtain ⟨c, rfl⟩ := specialOrthogonalSpanningMap_surjective n k l f
  rw [specialOrthogonalSpanningMap_apply]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <| by
    rcases d with β | α <;> [exact Or.inl ⟨β, rfl⟩; exact Or.inr ⟨α, rfl⟩]

/-- **Diagram-matrix spanning set for $SO(n)$ (Section 6, Theorem 6.8, Eq. (37))**:
`{E_β} ∪ {H_α}` spans the matrix image of `Hom_{SO(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`. -/
theorem span_specialOrthogonalDiagramMatrix_eq (n k l : ℕ) :
    Submodule.span ℝ
        (Set.range (orthogonalDiagramMatrix n k l) ∪ Set.range (groodDiagramMatrix n k l)) =
      Submodule.map
        ((toTensorMatrix (Fin n) k l).toLinearMap.comp
          ((Submodule.subtype (homLinearSubmodule (specialOrthogonalTensorRep n k)
              (specialOrthogonalTensorRep n l))).comp
            (intertwiningMapLinearEquivHomSubmodule (specialOrthogonalTensorRep n k)
              (specialOrthogonalTensorRep n l)).toLinearMap)) ⊤ := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ (⟨β, rfl⟩ | ⟨α, rfl⟩)
    · refine ⟨specialOrthogonalBrauerHom n k l β, trivial, ?_⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype,
        Function.comp_apply, coe_intertwiningMapLinearEquivHomSubmodule_apply,
        toTensorMatrix_specialOrthogonalBrauerHom]
    · refine ⟨groodDiagramHom n k l α, trivial, ?_⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype,
        Function.comp_apply, coe_intertwiningMapLinearEquivHomSubmodule_apply,
        toTensorMatrix_groodDiagramHom]
  · rintro _ ⟨f, _, rfl⟩
    obtain ⟨c, rfl⟩ := specialOrthogonalSpanningMap_surjective n k l f
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype,
      Function.comp_apply, coe_intertwiningMapLinearEquivHomSubmodule_apply,
      toTensorMatrix_specialOrthogonalSpanningMap]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <| by
      rcases d with β | α <;> [exact Or.inl ⟨β, rfl⟩; exact Or.inr ⟨α, rfl⟩]

theorem toTensorMatrix_mem_span_specialOrthogonalDiagramMatrix_iff {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    toTensorMatrix (Fin n) k l φ ∈ Submodule.span ℝ
        (Set.range (orthogonalDiagramMatrix n k l) ∪ Set.range (groodDiagramMatrix n k l)) ↔
      IsEquivariantMap (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) φ := by
  rw [span_specialOrthogonalDiagramMatrix_eq]
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Submodule.coe_subtype, Function.comp_apply,
    coe_intertwiningMapLinearEquivHomSubmodule_apply]
  exact ⟨fun ⟨f, hf⟩ ↦ (toTensorMatrix (Fin n) k l).injective hf ▸
      isEquivariantMap_coe_intertwiningMap f,
    fun hφ ↦ ⟨φ.intertwiningMap_of_isIntertwiningMap _ _ (isEquivariantMap_iff.mp hφ),
      by congr 1⟩⟩

theorem finrank_intertwiningMap_specialOrthogonal_le (n k l : ℕ) :
    Module.finrank ℝ (Representation.IntertwiningMap
        (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) ≤
      Fintype.card (BrauerDiagramKL k l) + Fintype.card (BrauerGroodDiagram k l n) := by
  rw [← finrank_brauerGroodSpace k l n]
  exact LinearMap.finrank_le_finrank_of_surjective (specialOrthogonalSpanningMap_surjective n k l)

private theorem isEmpty_brauerGroodDiagram_of_odd_or {n k l : ℕ}
    (hodd : Odd (l + k)) (h : l + k < n ∨ Even n) : IsEmpty (BrauerGroodDiagram k l n) :=
  h.elim isEmpty_brauerGroodDiagram_of_lt fun heven ↦
    isEmpty_brauerGroodDiagram_of_parity fun hpar ↦
      (Nat.not_even_iff_odd.mpr hodd) (hpar.mp heven)

theorem range_specialOrthogonalDiagramMatrix_eq_empty {n k l : ℕ}
    (hodd : Odd (l + k)) (h : l + k < n ∨ Even n) :
    Set.range (orthogonalDiagramMatrix n k l) ∪ Set.range (groodDiagramMatrix n k l) = ∅ := by
  have := isEmpty_brauerDiagramKL_of_odd hodd
  have := isEmpty_brauerGroodDiagram_of_odd_or hodd h; simp [Set.range_eq_empty]

theorem intertwiningMap_specialOrthogonal_subsingleton {n k l : ℕ}
    (hodd : Odd (l + k)) (h : l + k < n ∨ Even n) :
    Subsingleton (Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) := by
  have h1 := isEmpty_brauerDiagramKL_of_odd hodd
  have h2 := isEmpty_brauerGroodDiagram_of_odd_or hodd h; refine ⟨fun f g ↦ ?_⟩
  obtain ⟨c, rfl⟩ := specialOrthogonalSpanningMap_surjective n k l f
  obtain ⟨d, rfl⟩ := specialOrthogonalSpanningMap_surjective n k l g
  rw [show c = d from funext fun x ↦ x.elim (IsEmpty.elim h1) (IsEmpty.elim h2)]

theorem finrank_intertwiningMap_specialOrthogonal_eq_zero {n k l : ℕ}
    (hodd : Odd (l + k)) (h : l + k < n ∨ Even n) :
    Module.finrank ℝ (Representation.IntertwiningMap
        (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) = 0 := by
  have := intertwiningMap_specialOrthogonal_subsingleton hodd h
  exact Module.finrank_zero_of_subsingleton

/-! ### Automatic Promotion, Injectivity for $n \ge 2$, and $n = 1$ Collapse -/

theorem homLinearSubmodule_orthogonal_le_specialOrthogonal (n k l : ℕ) :
    homLinearSubmodule (orthogonalTensorRep n k) (orthogonalTensorRep n l) ≤
      homLinearSubmodule (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) := by
  intro φ hφ; rw [mem_homLinearSubmodule_iff, isEquivariantMap_iff] at hφ ⊢
  intro g x; simp_rw [specialOrthogonalTensorRep_eq_comp, MonoidHom.comp_apply]
  exact hφ (specialOrthogonalToOrthogonal n g) x

/-- **Automatic promotion (Section 6, Theorem 6.8)**: when `l + k < n` or
`¬ (Even n ↔ Even (l + k))`, `$SO(n)$-intertwiners` agree with `$O(n)$-intertwiners`. -/
theorem homLinearSubmodule_specialOrthogonal_eq_orthogonal {n k l : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) :
    homLinearSubmodule (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) =
      homLinearSubmodule (orthogonalTensorRep n k) (orthogonalTensorRep n l) := by
  refine le_antisymm ?_ (homLinearSubmodule_orthogonal_le_specialOrthogonal n k l)
  intro φ hφ; rw [mem_homLinearSubmodule_iff] at hφ ⊢
  rw [isEquivariantMap_orthogonal_iff_multilinear_invariant,
    mem_orthogonalMultilinearInvariants_iff]
  have hT_so := (isEquivariantMap_specialOrthogonal_iff_multilinear_invariant φ).mp hφ
  rw [mem_specialOrthogonalMultilinearInvariants_iff] at hT_so
  exact Matrix.multilinearMap_orthogonalGroup_invariant_of_specialOrthogonalGroup_invariant
    h _ hT_so

/-- Canonical linear isomorphism between `$SO(n)$-intertwiners` and `$O(n)$-intertwiners`
under automatic promotion (`l + k < n` or `¬ (Even n ↔ Even (l + k))`). -/
noncomputable def specialOrthogonalIntertwiningEquivOrthogonal {n k l : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) :
    Representation.IntertwiningMap (specialOrthogonalTensorRep n k)
        (specialOrthogonalTensorRep n l) ≃ₗ[ℝ]
      Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) :=
  (intertwiningMapLinearEquivHomSubmodule _ _).trans <|
    (LinearEquiv.ofEq _ _ (homLinearSubmodule_specialOrthogonal_eq_orthogonal h)).trans
      (intertwiningMapLinearEquivHomSubmodule _ _).symm

@[simp]
theorem toLinearMap_specialOrthogonalIntertwiningEquivOrthogonal {n k l : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k)))
    (f : Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) :
    (specialOrthogonalIntertwiningEquivOrthogonal h f).toLinearMap = f.toLinearMap := by
  rw [← coe_intertwiningMapLinearEquivHomSubmodule_apply]
  dsimp only [specialOrthogonalIntertwiningEquivOrthogonal]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact coe_intertwiningMapLinearEquivHomSubmodule_apply f

theorem toLinearMap_specialOrthogonalSpanningMap_comp_brauerToBrauerGrood (n k l : ℕ)
    (x : BrauerSpace k l n) :
    (specialOrthogonalSpanningMap n k l (brauerToBrauerGrood k l n x)).toLinearMap =
      (orthogonalSpanningMap n k l x).toLinearMap := by
  rw [specialOrthogonalSpanningMap_apply, Representation.IntertwiningMap.toLinearMap_sum,
    Fintype.sum_sum_type, orthogonalSpanningMap_apply,
    Representation.IntertwiningMap.toLinearMap_sum]
  have hzero : (∑ α : BrauerGroodDiagram k l n,
      (brauerToBrauerGrood k l n x (Sum.inr α) • Sum.elim (specialOrthogonalBrauerHom n k l)
        (groodDiagramHom n k l) (Sum.inr α)).toLinearMap) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      rw [Sum.elim_inr, Representation.IntertwiningMap.toLinearMap_smul,
        brauerToBrauerGrood_apply_inr, zero_smul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Sum.elim_inl, Representation.IntertwiningMap.toLinearMap_smul,
    Representation.IntertwiningMap.toLinearMap_smul, brauerToBrauerGrood_apply_inl,
    toLinearMap_specialOrthogonalBrauerHom]

theorem specialOrthogonalSpanningMap_comp_brauerSpaceEquiv {n k l : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) (x : BrauerSpace k l n) :
    specialOrthogonalIntertwiningEquivOrthogonal h
        (specialOrthogonalSpanningMap n k l (brauerSpaceEquivBrauerGroodSpace h x)) =
      orthogonalSpanningMap n k l x := by
  apply Representation.IntertwiningMap.ext
  rw [toLinearMap_specialOrthogonalIntertwiningEquivOrthogonal,
    brauerSpaceEquivBrauerGroodSpace_apply,
    toLinearMap_specialOrthogonalSpanningMap_comp_brauerToBrauerGrood]

theorem specialOrthogonalSpanningMap_bijective {n k l : ℕ}
    (hprom : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) (hle : l + k ≤ 2 * n) :
    Function.Bijective (specialOrthogonalSpanningMap n k l) := by
  refine ⟨fun x y hxy ↦ ?_, specialOrthogonalSpanningMap_surjective n k l⟩
  obtain ⟨x', rfl⟩ := (brauerSpaceEquivBrauerGroodSpace hprom).bijective.2 x
  obtain ⟨y', rfl⟩ := (brauerSpaceEquivBrauerGroodSpace hprom).bijective.2 y
  have h1 := congrArg (specialOrthogonalIntertwiningEquivOrthogonal hprom) hxy
  rw [specialOrthogonalSpanningMap_comp_brauerSpaceEquiv,
    specialOrthogonalSpanningMap_comp_brauerSpaceEquiv] at h1
  exact congrArg _ ((orthogonalSpanningMap_bijective hle).1 h1)

theorem finrank_intertwiningMap_specialOrthogonal_of_even_promotion {n k l : ℕ}
    (hprom : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) (hle : l + k ≤ 2 * n)
    (heven : Even (l + k)) :
    Module.finrank ℝ (Representation.IntertwiningMap
        (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) =
      (l + k - 1).doubleFactorial := by
  rw [(specialOrthogonalIntertwiningEquivOrthogonal hprom).finrank_eq]
  exact finrank_intertwiningMap_orthogonal_of_even hle heven

private theorem exists_freeOrderEmb_eq_of_mem {k l n : ℕ} (α : BrauerGroodDiagram k l n)
    {i : Fin (l + k)} (hi : finSumFinEquiv.symm i ∈ α.freeVertices) :
    ∃ r₀ : Fin n, α.freeOrderEmb r₀ = i := by
  have hi_map : i ∈ ((α.freeVertices.map finSumFinEquiv.toEmbedding : Finset _) : Set _) :=
    Finset.mem_map.mpr ⟨finSumFinEquiv.symm i, hi, finSumFinEquiv.apply_symm_apply i⟩
  rwa [← Finset.range_orderEmbOfFin (α.freeVertices.map finSumFinEquiv.toEmbedding)
    (k := n) (by simp [α.card_freeVertices]), ← α.freeOrderEmb_def] at hi_map

private theorem groodDiagramMatrix_of_free_perm {n k l : ℕ} (α : BrauerGroodDiagram k l n)
    (τ : Equiv.Perm (Fin n)) (z : Fin l ⊕ Fin k → Fin n)
    (hfree : ∀ (v : Fin l ⊕ Fin k) (hv : v ∈ α.freeVertices),
      z v = τ ((freeIndexEquiv α).symm ⟨v, hv⟩))
    (hcomp : ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α.freeVertices),
      z (α.matching.val ⟨v, hv⟩).1 = z v) :
    groodDiagramMatrix n k l α (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) =
      Equiv.Perm.sign τ := by
  rw [groodDiagramMatrix_apply,
    show Sum.elim (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = z by ext (t | r) <;> rfl,
    show (fun r : Fin n ↦ z (finSumFinEquiv.symm (α.freeOrderEmb r))) = τ from funext fun r ↦ by
      rw [hfree _ (α.symm_freeOrderEmb_mem r)]
      exact congrArg τ ((freeIndexEquiv α).symm_apply_apply r),
    groodSignFactor_perm, ite_eq_left_iff.mpr fun hbad ↦ absurd hcomp hbad, mul_one]

theorem groodDiagramMatrix_ne_zero {n k l : ℕ} (hn : 1 ≤ n) (α : BrauerGroodDiagram k l n) :
    groodDiagramMatrix n k l α ≠ 0 := fun h0 ↦ by
  let z : Fin l ⊕ Fin k → Fin n := fun v ↦
    if hv : v ∈ α.freeVertices then (freeIndexEquiv α).symm ⟨v, hv⟩ else ⟨0, hn⟩
  have h1 := groodDiagramMatrix_of_free_perm α 1 z (fun _ hv ↦ by simp [z, hv])
    (fun v hv ↦ by simp [z, hv, (α.matching.val ⟨v, hv⟩).2])
  have hval := congr_fun₂ h0 (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r))
  rw [h1, Matrix.zero_apply] at hval; norm_num at hval

private def flipZeroSignOrth (n : ℕ) (_hn : 1 ≤ n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a.1 = 0 <;> simp [ha]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]⟩

private theorem det_flipZeroSignOrth (n : ℕ) (hn : 1 ≤ n) :
    (flipZeroSignOrth n hn : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  rw [flipZeroSignOrth, Matrix.det_diagonal,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  have hprod : (∏ x ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      if x.1 = 0 then (-1 : ℝ) else 1) = 1 := Finset.prod_eq_one fun x hx ↦ by
    have hne : x.1 ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hx (Fin.ext h0); simp [hne]
  simp [hprod]

theorem orthogonalDiagramMatrix_ne_groodDiagramMatrix {n k l : ℕ} (hn : 1 ≤ n)
    (β : BrauerDiagramKL k l) (α : BrauerGroodDiagram k l n) :
    orthogonalDiagramMatrix n k l β ≠ groodDiagramMatrix n k l α := fun heq ↦ by
  let g := flipZeroSignOrth n hn
  have h1 := orthogonalDiagramMatrix_mul_kroneckerPower n k l β g
  rw [heq, groodDiagramMatrix_mul_kroneckerPower, det_flipZeroSignOrth, neg_one_smul] at h1
  have h2x : (2 : ℝ) • ((g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) *
      groodDiagramMatrix n k l α) = 0 := by
    rw [two_smul]
    calc _ = _ + -((g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) *
          groodDiagramMatrix n k l α) := by conv_lhs => rhs; rw [← h1]
      _ = 0 := add_neg_cancel _
  have hzero := (smul_eq_zero.mp h2x).resolve_left (by norm_num)
  have hinv : ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    change ((g⁻¹ * g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    rw [inv_mul_cancel]; rfl
  exact groodDiagramMatrix_ne_zero hn α <| by
    rw [← Matrix.one_mul (groodDiagramMatrix n k l α), ← Matrix.kroneckerPower_one, ← hinv,
      Matrix.kroneckerPower_mul, Matrix.mul_assoc, hzero, Matrix.mul_zero]

private theorem groodDiagramMatrix_eq_zero_of_free_eq {n k l : ℕ}
    (α : BrauerGroodDiagram k l n) (z : Fin l ⊕ Fin k → Fin n)
    {v₁ v₂ : Fin l ⊕ Fin k} (hv₁ : v₁ ∈ α.freeVertices) (hv₂ : v₂ ∈ α.freeVertices)
    (hne : v₁ ≠ v₂) (heq : z v₁ = z v₂) :
    groodDiagramMatrix n k l α (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = 0 := by
  rw [groodDiagramMatrix_apply,
    show Sum.elim (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = z by ext (t | r) <;> rfl]
  obtain ⟨r₁, hr₁⟩ := exists_freeOrderEmb_eq_of_mem α (i := finSumFinEquiv v₁)
    (by simpa [finSumFinEquiv.symm_apply_apply] using hv₁)
  obtain ⟨r₂, hr₂⟩ := exists_freeOrderEmb_eq_of_mem α (i := finSumFinEquiv v₂)
    (by simpa [finSumFinEquiv.symm_apply_apply] using hv₂)
  have hr_ne : r₁ ≠ r₂ := fun h ↦ hne <| finSumFinEquiv.injective (by rw [← hr₁, h, hr₂])
  rw [groodSignFactor_eq_zero_of_not_injective fun hinj ↦ hr_ne (hinj (by simp [hr₁, hr₂, heq])),
    zero_mul]

private theorem groodDiagramMatrix_ne_of_same_free {n k l : ℕ} (hn : 2 ≤ n)
    {α₁ α₂ : BrauerGroodDiagram k l n} (hfree : α₁.freeVertices = α₂.freeVertices)
    (hne : α₁ ≠ α₂) :
    groodDiagramMatrix n k l α₁ ≠ groodDiagramMatrix n k l α₂ := fun hmat ↦ by
  have hn1 : 1 ≤ n := by omega
  let zeroN : Fin n := ⟨0, hn1⟩; let oneN : Fin n := ⟨1, hn⟩
  have h01 : zeroN ≠ oneN := fun h ↦ by have hv := congrArg Fin.val h; change 0 = 1 at hv; omega
  obtain ⟨v₀, hv₀, hmatch⟩ : ∃ (v₀ : Fin l ⊕ Fin k) (hv₀ : v₀ ∉ α₁.freeVertices),
      (α₁.matching.val ⟨v₀, hv₀⟩).1 ≠ (α₂.matching.val ⟨v₀, hfree ▸ hv₀⟩).1 := by
    by_contra hall; push Not at hall; exact hne (BrauerGroodDiagram.ext hfree hall)
  set w₁ := (α₁.matching.val ⟨v₀, hv₀⟩).1; set w₂ := (α₂.matching.val ⟨v₀, hfree ▸ hv₀⟩).1
  have hw₂_ne : w₂ ≠ v₀ := fun h ↦ α₂.matching.apply_ne ⟨v₀, hfree ▸ hv₀⟩ (Subtype.ext h)
  let z : Fin l ⊕ Fin k → Fin n := fun v ↦
    if hv : v ∈ α₁.freeVertices then (freeIndexEquiv α₁).symm ⟨v, hv⟩
    else if v = v₀ ∨ v = w₁ then zeroN else oneN
  have hm_iff : ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ α₁.freeVertices),
      ((α₁.matching.val ⟨v, hv⟩).1 = v₀ ∨ (α₁.matching.val ⟨v, hv⟩).1 = w₁) ↔
        (v = v₀ ∨ v = w₁) := fun v hv ↦ by
    have h1 : (α₁.matching.val ⟨v, hv⟩).1 = v₀ ↔ v = w₁ :=
      ⟨fun h ↦ by
          have h' := congrArg (fun x ↦ (α₁.matching.val x).1)
            (Subtype.ext h : α₁.matching.val ⟨v, hv⟩ = ⟨v₀, hv₀⟩)
          rwa [α₁.matching.apply_apply] at h',
        by rintro rfl; exact congrArg Subtype.val (α₁.matching.apply_apply ⟨v₀, hv₀⟩)⟩
    have h2 : (α₁.matching.val ⟨v, hv⟩).1 = w₁ ↔ v = v₀ :=
      ⟨fun h ↦ congrArg Subtype.val (α₁.matching.val.injective (Subtype.ext h)),
       fun h ↦ by subst h; rfl⟩
    rw [h1, h2, or_comm]
  have h1 : groodDiagramMatrix n k l α₁ (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = 1 := by
    have hs := groodDiagramMatrix_of_free_perm α₁ 1 z (fun _ hv ↦ by simp [z, hv])
      fun v hv ↦ by simp only [z, hv, (α₁.matching.val ⟨v, hv⟩).2, ↓reduceDIte, hm_iff]
    simpa using hs
  have h2 : groodDiagramMatrix n k l α₂ (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = 0 := by
    rw [groodDiagramMatrix_apply,
      show Sum.elim (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r)) = z by ext (t | r) <;> rfl,
      ite_eq_right_iff.mpr fun hgood ↦ ?_, mul_zero]
    have hbad := hgood v₀ (hfree ▸ hv₀)
    have hnot : w₂ ∉ α₁.freeVertices := hfree ▸ (α₂.matching.val ⟨v₀, hfree ▸ hv₀⟩).2
    have hw₂_z : z w₂ = oneN := by
      simp only [z, hnot, ↓reduceDIte, ite_eq_right_iff]
      rintro (h' | h') <;> [exact absurd h' hw₂_ne; exact absurd h'.symm hmatch]
    rw [show (α₂.matching.val ⟨v₀, hfree ▸ hv₀⟩).1 = w₂ from rfl, hw₂_z,
      show z v₀ = zeroN by simp [z, hv₀]] at hbad
    exact absurd hbad h01.symm
  have hcon := congr_fun₂ hmat (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r))
  rw [h1, h2] at hcon; norm_num at hcon

/-- **Diagram-to-matrix injectivity for `2 ≤ n` (Section 6, Theorem 6.8)**. -/
theorem sumElim_orthogonal_groodDiagramMatrix_injective {n k l : ℕ} (hn : 2 ≤ n) :
    Function.Injective (Sum.elim (orthogonalDiagramMatrix n k l) (groodDiagramMatrix n k l)) := by
  have hn1 : 1 ≤ n := by omega
  let zeroN : Fin n := ⟨0, hn1⟩
  rintro (β₁ | α₁) (β₂ | α₂) hmat
  · exact congrArg Sum.inl (orthogonalDiagramMatrix_injective (Or.inl hn) hmat)
  · exact absurd hmat (orthogonalDiagramMatrix_ne_groodDiagramMatrix hn1 β₁ α₂)
  · exact absurd hmat.symm (orthogonalDiagramMatrix_ne_groodDiagramMatrix hn1 β₂ α₁)
  · simp only [Sum.elim_inr] at hmat; by_contra hne
    have hne' : α₁ ≠ α₂ := fun h ↦ hne (congrArg Sum.inr h)
    by_cases hfree : α₁.freeVertices = α₂.freeVertices
    · exact groodDiagramMatrix_ne_of_same_free hn hfree hne' hmat
    · have hne_sdiff : (α₂.freeVertices \ α₁.freeVertices).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hfree (Finset.eq_of_subset_of_card_le hempty
          (by rw [α₁.card_freeVertices, α₂.card_freeVertices])).symm
      obtain ⟨v₀, hv₀⟩ := hne_sdiff; rw [Finset.mem_sdiff] at hv₀
      obtain ⟨w₀, hw₀⟩ : (α₂.freeVertices.erase v₀).Nonempty := Finset.card_pos.mp <| by
        rw [Finset.card_erase_of_mem hv₀.1, α₂.card_freeVertices]; omega
      rw [Finset.mem_erase] at hw₀
      let τ : Equiv.Perm (Fin n) := if hw : w₀ ∈ α₁.freeVertices then
        Equiv.swap ((freeIndexEquiv α₁).symm ⟨w₀, hw⟩) zeroN else 1
      let z : Fin l ⊕ Fin k → Fin n := fun v ↦
        if hv : v ∈ α₁.freeVertices then τ ((freeIndexEquiv α₁).symm ⟨v, hv⟩) else zeroN
      have h1 := groodDiagramMatrix_of_free_perm α₁ τ z (fun _ hv ↦ by simp [z, hv])
        (fun v hv ↦ by simp [z, hv, (α₁.matching.val ⟨v, hv⟩).2])
      have hzw : z w₀ = zeroN := by by_cases hw : w₀ ∈ α₁.freeVertices <;> simp [z, τ, hw]
      have h2 := groodDiagramMatrix_eq_zero_of_free_eq α₂ z hw₀.2 hv₀.1 hw₀.1
        (by simp [z, hzw, hv₀.2])
      have hcon := congr_fun₂ hmat (fun t ↦ z (Sum.inl t)) (fun r ↦ z (Sum.inr r))
      rw [h1, h2] at hcon
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;>
        rw [hs] at hcon <;> norm_num at hcon

theorem groodDiagramMatrix_injective {n k l : ℕ} (hn : 2 ≤ n) :
    Function.Injective (groodDiagramMatrix n k l) := fun _ _ h ↦
  Sum.inr.inj ((sumElim_orthogonal_groodDiagramMatrix_injective hn) (by simpa using h))

theorem groodDiagramHom_injective {n k l : ℕ} (hn : 2 ≤ n) :
    Function.Injective (groodDiagramHom n k l) := fun _ _ h ↦
  groodDiagramMatrix_injective hn
    (by rw [← toTensorMatrix_groodDiagramHom, ← toTensorMatrix_groodDiagramHom, h])

theorem sumElim_specialOrthogonalBrauerHom_groodDiagramHom_injective {n k l : ℕ} (hn : 2 ≤ n) :
    Function.Injective (Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l)) := by
  intro d₁ d₂ h; apply sumElim_orthogonal_groodDiagramMatrix_injective hn
  have hmat := congrArg (fun f : Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) ↦
    toTensorMatrix (Fin n) k l f.toLinearMap) h
  rcases d₁ with β₁ | α₁ <;> rcases d₂ with β₂ | α₂ <;>
    simpa [toTensorMatrix_specialOrthogonalBrauerHom, toTensorMatrix_groodDiagramHom] using hmat

theorem card_range_groodDiagramMatrix {n k l : ℕ} (hn : 2 ≤ n) (hle : n ≤ l + k)
    (hpar : Even n ↔ Even (l + k)) : (Set.range (groodDiagramMatrix n k l)).ncard =
      (l + k).choose n * (l + k - n - 1).doubleFactorial := by
  rw [Set.ncard_range_of_injective (groodDiagramMatrix_injective hn), Nat.card_eq_fintype_card,
    card_brauerGroodDiagram hle hpar]

theorem card_range_specialOrthogonalDiagramMatrix {n k l : ℕ} (hn : 2 ≤ n) :
    (Set.range (orthogonalDiagramMatrix n k l) ∪ Set.range (groodDiagramMatrix n k l)).ncard =
      Fintype.card (BrauerDiagramKL k l) + Fintype.card (BrauerGroodDiagram k l n) := by
  rw [← Set.Sum.elim_range,
    Set.ncard_range_of_injective (sumElim_orthogonal_groodDiagramMatrix_injective hn),
    Nat.card_eq_fintype_card, Fintype.card_sum]

private theorem groodDiagramMatrix_one_two_one_eq (α : BrauerGroodDiagram 2 1 1) :
    groodDiagramMatrix 1 2 1 α =
      Matrix.of (fun (_ : Fin 1 → Fin 1) (_ : Fin 2 → Fin 1) ↦ (1 : ℝ)) := by
  ext I J; rw [groodDiagramMatrix_apply, Matrix.of_apply,
    show (fun r : Fin 1 ↦ Sum.elim I J (finSumFinEquiv.symm (α.freeOrderEmb r))) = id
      from funext fun _ ↦ Subsingleton.elim _ _, groodSignFactor_id,
    ite_eq_left_iff.mpr fun hbad ↦ absurd (fun _ _ ↦ Subsingleton.elim _ _) hbad, one_mul]

/-- Sharpness counterexample at `n = 1, k = 2, l = 1` (`README.md#formalization-notes`). -/
theorem card_image_groodDiagramMatrix_one_two_one :
    Fintype.card (BrauerGroodDiagram 2 1 1) = 3 ∧
      (Finset.univ.image (groodDiagramMatrix 1 2 1)).card = 1 := by
  have hcard3 : Fintype.card (BrauerGroodDiagram 2 1 1) = 3 := by
    rw [card_brauerGroodDiagram (by omega) (by decide)]; decide
  have himg : Finset.univ.image (groodDiagramMatrix 1 2 1) =
      {Matrix.of (fun (_ : Fin 1 → Fin 1) (_ : Fin 2 → Fin 1) ↦ (1 : ℝ))} := by
    ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨by rintro ⟨α, rfl⟩; exact groodDiagramMatrix_one_two_one_eq α, by
      rintro rfl; have : Nonempty (BrauerGroodDiagram 2 1 1) := Fintype.card_pos_iff.mp (by omega)
      exact ⟨Classical.arbitrary _, groodDiagramMatrix_one_two_one_eq _⟩⟩
  exact ⟨hcard3, by rw [himg, Finset.card_singleton]⟩

theorem card_range_groodDiagramMatrix_one_two_one :
    (Set.range (groodDiagramMatrix 1 2 1)).ncard = 1 := by
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  exact card_image_groodDiagramMatrix_one_two_one.2

end Papers.arxiv_2212_08630
