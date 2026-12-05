module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v1), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2212_08630.BrauerArgument
public import PaperLib.RepresentationTheory.InvariantTheory.OrthogonalTrace.FirstFundamental
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Orthogonal Group Invariants and Brauer Diagram Spanning Sets

This module formalizes the orthogonal-group results of Edward Pearce-Crump, *"Brauer's Group
Equivariant Neural Networks"* (`arXiv:2212.08630v1`): the First Fundamental Theorem for $O(n)$ on
mixed vector tuples (Appendix B.1, Theorem B.1), the complete inner-product pairing spanning set for
$O(n)$-invariant linear functionals on $(\mathbb{R}^n)^{\otimes (l+k)}$ (Appendix C.1, Theorem C.1),
and the Brauer diagram spanning set, surjection $\Phi_{k,n}^l$, and Lehrer–Zhang basis isomorphism
when $l + k \le 2n$ for $\mathrm{Hom}_{O(n)}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes
l})$
(Section 6, Theorem 6.6). All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_08630.exists_mvPolynomial_orthogonalMixedDot_iff`,
  `Papers.arxiv_2212_08630.stdOrthogonalRepEquivDual`,
  `Papers.arxiv_2212_08630.stdOrthogonalRepEquivContragredient`:
  First Fundamental Theorem for $O(n)$ on $(u_1, \dots, u_l, v_1, \dots, v_k)$ and
  $O(n)$-equivariant self-duality of $\mathbb{R}^n$.
* `Papers.arxiv_2212_08630.orthogonalDiagramMultilinear`,
  `Papers.arxiv_2212_08630.orthogonalDiagramLinearInvariant`,
  `Papers.arxiv_2212_08630.brauerDiagramOfPairingPerm`,
  `Papers.arxiv_2212_08630.span_orthogonalDiagramLinearInvariant_eq`,
  `Papers.arxiv_2212_08630.orthogonalLinearInvariants_subsingleton_of_odd`:
  complete inner-product pairing invariants indexed by $(k,l)$-Brauer diagrams, their spanning
  property on $(\mathbb{R}^n)^{\otimes (l+k)}$, and odd-degree vanishing.
* `Papers.arxiv_2212_08630.orthogonalDiagramMatrix`,
  `Papers.arxiv_2212_08630.orthogonalDiagramHom`,
  `Papers.arxiv_2212_08630.orthogonalSpanningMap`,
  `Papers.arxiv_2212_08630.orthogonalSpanningMap_surjective`,
  `Papers.arxiv_2212_08630.span_orthogonalDiagramMatrix_eq`:
  diagram matrices $E_\beta$, their matrix-unit expansion, equivariance, and surjectivity of
  $\Phi_{k,n}^l : B_k^l(n) \to \mathrm{Hom}_{O(n)}((\mathbb{R}^n)^{\otimes k},
  (\mathbb{R}^n)^{\otimes l})$.
* `Papers.arxiv_2212_08630.orthogonalDiagramMatrix_injective`,
  `Papers.arxiv_2212_08630.card_range_orthogonalDiagramMatrix_of_even`,
  `Papers.arxiv_2212_08630.card_range_orthogonalDiagramMatrix_one_two_two`:
  injectivity of $\beta \mapsto E_\beta$ for $n \ge 2$ (or $l + k \le 2$) and the $n = 1,
  k = l = 2$ cardinality collapse.
* `Papers.arxiv_2212_08630.orthogonalSpanningMap_bijective`,
  `Papers.arxiv_2212_08630.orthogonalBasisEquiv`,
  `Papers.arxiv_2212_08630.orthogonalDiagramBasisHom`,
  `Papers.arxiv_2212_08630.finrank_intertwiningMap_orthogonal_of_even`:
  Lehrer–Zhang linear isomorphism and basis when $l + k \le 2n$.

## Source correspondence

* Appendix B.1 (Theorem B.1, self-duality of $\mathbb{R}^n$) of
  `arXiv:2212.08630v1`: `exists_mvPolynomial_orthogonalMixedDot_iff`,
  `contragredientRep_orthogonalGroupToGL`, `stdOrthogonalRepEquivDual`,
  `stdOrthogonalRepEquivContragredient`.
* Appendix C.1 (Theorem C.1) of `arXiv:2212.08630v1`:
  `orthogonalDiagramMultilinear`, `orthogonalDiagramLinearInvariant`,
  `isInvariantMap_orthogonalDiagramLinearInvariant`, `brauerDiagramOfPairingPerm`,
  `span_orthogonalDiagramLinearInvariant_eq`, `orthogonalLinearInvariants_subsingleton_of_odd`.
* Section 6, Theorem 6.6 (Eqs. (22)–(25)) of `arXiv:2212.08630v1`:
  `orthogonalDiagramMatrix`, `orthogonalDiagramMatrix_eq_sum_matrixUnit_of_blocks`,
  `orthogonalDiagramHom`, `orthogonalSpanningMap`, `orthogonalSpanningMap_surjective`,
  `span_orthogonalDiagramMatrix_eq`, `intertwiningMap_orthogonal_subsingleton_of_odd`,
  `range_orthogonalDiagramMatrix_eq_empty_of_odd`, `orthogonalDiagramMatrix_injective`,
  `card_range_orthogonalDiagramMatrix_of_even`, `orthogonalSpanningMap_bijective`,
  `orthogonalBasisEquiv`, `orthogonalDiagramBasisHom`,
  `finrank_intertwiningMap_orthogonal_of_even`.

## Formalization notes

* In Section 6, Theorem 6.6 (Eq. (25)), the spanning property of
  $\{E_\beta \mid d_\beta\}$ and surjectivity of $\Phi_{k,n}^l$ hold for all $n \ge 1$, while the
  injectivity of $d_\beta \mapsto E_\beta$ and exact set cardinality $(l + k - 1)!!$ require
  $n \ge 2$ (when $l + k \ge 4$): at $n = 1, k = 2, l = 2$, all $3$ diagrams in
  `BrauerDiagramKL 2 2` map to the single $1 \times 1$ matrix $(1)$
  (`card_range_orthogonalDiagramMatrix_one_two_two`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Appendix B.1: First Fundamental Theorem for $O(n)$ and Self-Duality -/

private def toMixedGramIdx {k l : ℕ} (p : Fin (l + k) × Fin (l + k)) :
    (Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k) :=
  match finSumFinEquiv.symm p.1, finSumFinEquiv.symm p.2 with
  | Sum.inl i, Sum.inl j => Sum.inl (i, j)
  | Sum.inl i, Sum.inr j => Sum.inr (Sum.inl (i, j))
  | Sum.inr j, Sum.inl i => Sum.inr (Sum.inl (i, j))
  | Sum.inr i, Sum.inr j => Sum.inr (Sum.inr (i, j))

private def fromMixedGramIdx {k l : ℕ} :
    (Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k) → Fin (l + k) × Fin (l + k)
  | Sum.inl (i, j) => (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inl j))
  | Sum.inr (Sum.inl (i, j)) => (finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr j))
  | Sum.inr (Sum.inr (i, j)) => (finSumFinEquiv (Sum.inr i), finSumFinEquiv (Sum.inr j))

private def mixedColMatrix {n k l : ℕ} (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ) :
    Matrix (Fin n) (Fin (l + k)) ℝ :=
  Matrix.of fun a m ↦ Sum.elim u v (finSumFinEquiv.symm m) a

/-- **First Fundamental Theorem for $O(n)$ on mixed vector tuples**: a real-valued function `F` of
`l` vectors `u_1, …, u_l` and `k` vectors `v_1, …, v_k` in `Fin n → ℝ` is a polynomial in the
Euclidean inner products `u i ⬝ᵥ u j`, `u i ⬝ᵥ v j`, and `v i ⬝ᵥ v j` if and only if `F` is a
polynomial function in the vector coordinates that is invariant under the diagonal action of
`Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem exists_mvPolynomial_orthogonalMixedDot_iff (n k l : ℕ)
    (F : (Fin l → Fin n → ℝ) → (Fin k → Fin n → ℝ) → ℝ) :
    (∃ Q : MvPolynomial ((Fin l × Fin l) ⊕ (Fin l × Fin k) ⊕ (Fin k × Fin k)) ℝ,
      ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ),
        F u v = MvPolynomial.eval
          (Sum.elim (fun p : Fin l × Fin l ↦ u p.1 ⬝ᵥ u p.2)
            (Sum.elim (fun p : Fin l × Fin k ↦ u p.1 ⬝ᵥ v p.2)
              (fun p : Fin k × Fin k ↦ v p.1 ⬝ᵥ v p.2))) Q) ↔
    (∃ P : MvPolynomial (Fin n × (Fin l ⊕ Fin k)) ℝ,
      ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ),
        F u v = MvPolynomial.eval
          (fun p : Fin n × (Fin l ⊕ Fin k) ↦ Sum.elim u v p.2 p.1) P) ∧
    (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ)
        (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ),
      F (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u i)
        (fun j ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v j) = F u v) := by
  let Fmat : Matrix (Fin n) (Fin (l + k)) ℝ → ℝ := fun X ↦
    F (fun i a ↦ X a (finSumFinEquiv (Sum.inl i)))
      (fun j a ↦ X a (finSumFinEquiv (Sum.inr j)))
  have hFmat_col : ∀ u v, Fmat (mixedColMatrix u v) = F u v := fun u v ↦ by
    dsimp [Fmat, mixedColMatrix]
    congr 1 <;> ext s a <;> simp
  have hgram_entry : ∀ (u : Fin l → Fin n → ℝ) (v : Fin k → Fin n → ℝ)
      (p : Fin (l + k) × Fin (l + k)),
      ((mixedColMatrix u v)ᵀ * mixedColMatrix u v) p.1 p.2 =
        (Sum.elim (fun q : Fin l × Fin l ↦ u q.1 ⬝ᵥ u q.2)
          (Sum.elim (fun q : Fin l × Fin k ↦ u q.1 ⬝ᵥ v q.2)
            (fun q : Fin k × Fin k ↦ v q.1 ⬝ᵥ v q.2))) (toMixedGramIdx p) := by
    intro u v ⟨m₁, m₂⟩
    have hmul : ((mixedColMatrix u v)ᵀ * mixedColMatrix u v) m₁ m₂ =
        (Sum.elim u v (finSumFinEquiv.symm m₁)) ⬝ᵥ
          (Sum.elim u v (finSumFinEquiv.symm m₂)) := by
      simp [mixedColMatrix, Matrix.mul_apply, dotProduct]
    rw [hmul]
    dsimp [toMixedGramIdx]
    cases h₁ : finSumFinEquiv.symm m₁ with
    | inl i =>
      cases h₂ : finSumFinEquiv.symm m₂ with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases h₂ : finSumFinEquiv.symm m₂ with
      | inl j => exact dotProduct_comm (v i) (u j)
      | inr j => rfl
  have hfft := Matrix.exists_mvPolynomial_gram_iff n (l + k) Fmat
  constructor
  · rintro ⟨Q, hQ⟩
    have hgram : ∃ Q' : MvPolynomial (Fin (l + k) × Fin (l + k)) ℝ,
        ∀ X : Matrix (Fin n) (Fin (l + k)) ℝ,
          Fmat X = MvPolynomial.eval (fun p ↦ (Xᵀ * X) p.1 p.2) Q' := by
      refine ⟨MvPolynomial.rename fromMixedGramIdx Q, fun X ↦ ?_⟩
      dsimp [Fmat]
      rw [MvPolynomial.eval_rename, hQ]
      congr 1
      ext (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) <;>
        simp [fromMixedGramIdx, Matrix.mul_apply, dotProduct]
    obtain ⟨⟨P', hP'⟩, hinv'⟩ := hfft.mp hgram
    refine ⟨⟨MvPolynomial.rename (fun p : Fin n × Fin (l + k) ↦
        (p.1, finSumFinEquiv.symm p.2)) P', fun u v ↦ ?_⟩, fun g u v ↦ ?_⟩
    · rw [← hFmat_col u v, hP' (mixedColMatrix u v), MvPolynomial.eval_rename]
      rfl
    · have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * mixedColMatrix u v =
          mixedColMatrix (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u i)
            (fun j ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v j) := by
        ext a m
        simp only [Matrix.mul_apply, mixedColMatrix, Matrix.of_apply]
        cases finSumFinEquiv.symm m <;> simp [Matrix.mulVec, dotProduct]
      rw [← hFmat_col, ← hmul, hinv' g (mixedColMatrix u v), hFmat_col]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hpoly' : ∃ P' : MvPolynomial (Fin n × Fin (l + k)) ℝ,
        ∀ X : Matrix (Fin n) (Fin (l + k)) ℝ,
          Fmat X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P' := by
      refine ⟨MvPolynomial.rename (fun p : Fin n × (Fin l ⊕ Fin k) ↦
          (p.1, finSumFinEquiv p.2)) P, fun X ↦ ?_⟩
      rw [MvPolynomial.eval_rename]
      dsimp [Fmat]
      rw [hP]
      refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun ⟨a, s⟩ ↦ ?_)
      cases s <;> simp
    have hinv' : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ)
        (X : Matrix (Fin n) (Fin (l + k)) ℝ),
        Fmat ((g : Matrix (Fin n) (Fin n) ℝ) * X) = Fmat X := fun g X ↦ by
      have hl : (fun i a ↦ ((g : Matrix (Fin n) (Fin n) ℝ) * X) a
            (finSumFinEquiv (Sum.inl i))) =
          fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            (fun a ↦ X a (finSumFinEquiv (Sum.inl i))) := by
        ext i a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hr : (fun j a ↦ ((g : Matrix (Fin n) (Fin n) ℝ) * X) a
            (finSumFinEquiv (Sum.inr j))) =
          fun j ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            (fun a ↦ X a (finSumFinEquiv (Sum.inr j))) := by
        ext j a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      change F (fun i a ↦ ((g : Matrix (Fin n) (Fin n) ℝ) * X) a (finSumFinEquiv (Sum.inl i)))
          (fun j a ↦ ((g : Matrix (Fin n) (Fin n) ℝ) * X) a (finSumFinEquiv (Sum.inr j))) =
        F (fun i a ↦ X a (finSumFinEquiv (Sum.inl i)))
          (fun j a ↦ X a (finSumFinEquiv (Sum.inr j)))
      rw [hl, hr]
      exact hinv g _ _
    obtain ⟨Q', hQ'⟩ := hfft.mpr ⟨hpoly', hinv'⟩
    refine ⟨MvPolynomial.rename toMixedGramIdx Q', fun u v ↦ ?_⟩
    rw [← hFmat_col u v, hQ' (mixedColMatrix u v), MvPolynomial.eval_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval f Q') (funext fun p ↦ hgram_entry u v p)

/-- Identification of `contragredientRep (TauCeti.orthogonalGroupToGL ℝ n)` with
`TauCeti.stdOrthogonalDualRep ℝ n`. -/
theorem contragredientRep_orthogonalGroupToGL (n : ℕ) :
    contragredientRep (TauCeti.orthogonalGroupToGL ℝ n) = TauCeti.stdOrthogonalDualRep ℝ n := by
  ext g : 1
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [contragredientRep_apply_apply, TauCeti.stdOrthogonalDualRep_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    TauCeti.orthogonalGroupToGL_coe]

/-- `$O(n)$-equivariant` isomorphism between the standard representation `Fin n → ℝ` and its dual
representation `TauCeti.stdOrthogonalDualRep ℝ n` induced by the Euclidean inner product. -/
noncomputable def stdOrthogonalRepEquivDual (n : ℕ) :
    (TauCeti.stdOrthogonalRep ℝ n).Equiv (TauCeti.stdOrthogonalDualRep ℝ n) :=
  TauCeti.stdOrthogonalRepEquivDual ℝ n

theorem stdOrthogonalRepEquivDual_def (n : ℕ) :
    stdOrthogonalRepEquivDual n = TauCeti.stdOrthogonalRepEquivDual ℝ n := by rfl

@[simp]
theorem stdOrthogonalRepEquivDual_apply (n : ℕ) (v w : Fin n → ℝ) :
    stdOrthogonalRepEquivDual n v w = v ⬝ᵥ w :=
  TauCeti.stdOrthogonalRepEquivDual_apply ℝ n v w

/-- `$O(n)$-equivariant` self-duality isomorphism between `TauCeti.stdOrthogonalRep ℝ n` and
`contragredientRep (TauCeti.orthogonalGroupToGL ℝ n)` via the Euclidean inner product. -/
noncomputable def stdOrthogonalRepEquivContragredient (n : ℕ) :
    (TauCeti.stdOrthogonalRep ℝ n).Equiv
      (contragredientRep (TauCeti.orthogonalGroupToGL ℝ n)) :=
  Representation.Equiv.mk (TauCeti.stdOrthogonalRepToDual ℝ n) fun g ↦ by
    rw [contragredientRep_orthogonalGroupToGL]
    exact TauCeti.stdOrthogonalRepToDual_equivariant ℝ n g

@[simp]
theorem stdOrthogonalRepEquivContragredient_apply (n : ℕ) (v w : Fin n → ℝ) :
    stdOrthogonalRepEquivContragredient n v w = v ⬝ᵥ w :=
  TauCeti.stdOrthogonalRepToDual_apply ℝ n v w

/-! ### Appendix C.1: Spanning Set of Invariants for $O(n)$ -/

private def diagramFinPerm {k l : ℕ} (β : BrauerDiagramKL k l) : Equiv.Perm (Fin (l + k)) :=
  finSumFinEquiv.permCongr β.val

private theorem diagramFinPerm_apply {k l : ℕ} (β : BrauerDiagramKL k l) (m : Fin (l + k)) :
    diagramFinPerm β m = finSumFinEquiv (β.val (finSumFinEquiv.symm m)) :=
  rfl

private theorem diagramFinPerm_involutive {k l : ℕ} (β : BrauerDiagramKL k l) :
    Function.Involutive (diagramFinPerm β) := fun m ↦ by
  simp [diagramFinPerm_apply, β.apply_apply]

private theorem diagramFinPerm_ne {k l : ℕ} (β : BrauerDiagramKL k l) (m : Fin (l + k)) :
    diagramFinPerm β m ≠ m := by
  intro h
  have hv := finSumFinEquiv.injective
    (h.trans (finSumFinEquiv.apply_symm_apply m).symm)
  exact β.apply_ne (finSumFinEquiv.symm m) hv

private theorem prod_diagramFinPerm_update {n k l : ℕ} [DecidableEq (Fin (l + k))]
    (β : BrauerDiagramKL k l) (z : Fin (l + k) → Fin n → ℝ) (i : Fin (l + k)) (w : Fin n → ℝ) :
    (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i w m ⬝ᵥ Function.update z i w (diagramFinPerm β m)) =
      (if i < diagramFinPerm β i then w ⬝ᵥ z (diagramFinPerm β i)
        else z (diagramFinPerm β i) ⬝ᵥ w) *
      ∏ m ∈ (Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)).erase
          (min i (diagramFinPerm β i)),
        (z m ⬝ᵥ z (diagramFinPerm β m)) := by
  let S := Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)
  let m₀ : Fin (l + k) := min i (diagramFinPerm β i)
  have hne : diagramFinPerm β i ≠ i := diagramFinPerm_ne β i
  have hm₀ : m₀ ∈ S := by
    simp only [S, m₀, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · rw [min_eq_left hlt.le]; exact hlt
    · rw [min_eq_right hgt.le, diagramFinPerm_involutive β i]; exact hgt
  rw [← Finset.mul_prod_erase S _ hm₀]
  congr 1
  · by_cases hlt : i < diagramFinPerm β i
    · have hm₀_eq : m₀ = i := min_eq_left hlt.le
      simp [hlt, hm₀_eq, Function.update_of_ne hne]
    · have hgt : diagramFinPerm β i < i :=
        lt_of_le_of_ne (not_lt.mp hlt) hne
      have hm₀_eq : m₀ = diagramFinPerm β i := min_eq_right hgt.le
      simp [hlt, hm₀_eq, diagramFinPerm_involutive β i, Function.update_of_ne hne]
  · refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ m₀ := Finset.ne_of_mem_erase hm
    have hm_lt : m < diagramFinPerm β m := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
    have hmi : m ≠ i := fun h ↦ by
      subst h
      exact hm_ne (min_eq_left hm_lt.le).symm
    have hπmi : diagramFinPerm β m ≠ i := fun h ↦ by
      have hi : diagramFinPerm β i = m := by
        rw [← h, diagramFinPerm_involutive β m]
      have hm₀_eq : m₀ = m := by
        change min i (diagramFinPerm β i) = m
        rw [hi, min_eq_right (h ▸ hm_lt).le]
      exact hm_ne hm₀_eq.symm
    simp [Function.update_of_ne hmi, Function.update_of_ne hπmi]

/-- Complete inner-product pairing `(l + k)`-multilinear functional on `Fin n → ℝ` associated with
a `$(k,l)$-Brauer diagram` `β`, mapping `z` to `∏_{edges {a, b} of β} (z_a ⬝ᵥ z_b)`. -/
def orthogonalDiagramMultilinear (n k l : ℕ) (β : BrauerDiagramKL k l) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ where
  toFun z :=
    ∏ m ∈ Finset.univ.filter
        (fun m : Fin (l + k) ↦ m < finSumFinEquiv (β.val (finSumFinEquiv.symm m))),
      z m ⬝ᵥ z (finSumFinEquiv (β.val (finSumFinEquiv.symm m)))
  map_update_add' := fun {_} z i x y ↦ by
    change (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i (x + y) m ⬝ᵥ Function.update z i (x + y) (diagramFinPerm β m)) =
      (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i x m ⬝ᵥ Function.update z i x (diagramFinPerm β m)) +
      (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i y m ⬝ᵥ Function.update z i y (diagramFinPerm β m))
    rw [prod_diagramFinPerm_update β z i (x + y), prod_diagramFinPerm_update β z i x,
      prod_diagramFinPerm_update β z i y]
    split_ifs <;> simp only [add_dotProduct, dotProduct_add] <;> ring
  map_update_smul' := fun {_} z i c x ↦ by
    change (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i (c • x) m ⬝ᵥ Function.update z i (c • x) (diagramFinPerm β m)) =
      c • (∏ m ∈ Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m),
        Function.update z i x m ⬝ᵥ Function.update z i x (diagramFinPerm β m))
    rw [prod_diagramFinPerm_update β z i (c • x), prod_diagramFinPerm_update β z i x]
    split_ifs <;> simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] <;> ring

theorem orthogonalDiagramMultilinear_def (n k l : ℕ) (β : BrauerDiagramKL k l)
    (z : Fin (l + k) → Fin n → ℝ) :
    orthogonalDiagramMultilinear n k l β z =
      ∏ m ∈ Finset.univ.filter
          (fun m : Fin (l + k) ↦ m < finSumFinEquiv (β.val (finSumFinEquiv.symm m))),
        z m ⬝ᵥ z (finSumFinEquiv (β.val (finSumFinEquiv.symm m))) := by rfl

@[simp]
theorem orthogonalDiagramMultilinear_apply (n k l : ℕ) (β : BrauerDiagramKL k l)
    (z : Fin (l + k) → Fin n → ℝ) :
    orthogonalDiagramMultilinear n k l β z =
      ∏ m ∈ Finset.univ.filter
          (fun m : Fin (l + k) ↦ m < finSumFinEquiv (β.val (finSumFinEquiv.symm m))),
        z m ⬝ᵥ z (finSumFinEquiv (β.val (finSumFinEquiv.symm m))) := by rfl

/-- Every diagram multilinear pairing `orthogonalDiagramMultilinear n k l β` is
`$O(n)$-invariant`. -/
theorem orthogonalDiagramMultilinear_mem_invariants (n k l : ℕ) (β : BrauerDiagramKL k l) :
    orthogonalDiagramMultilinear n k l β ∈ orthogonalMultilinearInvariants n (l + k) := by
  rw [mem_orthogonalMultilinearInvariants_iff]
  intro g z
  simp only [orthogonalDiagramMultilinear_apply]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  exact (mem_orthogonalGroup_iff_dotProduct.mp g.2) _ _

/-- Complete inner-product pairing linear functional `(⨂[ℝ]^(l + k) (Fin n → ℝ)) →ₗ[ℝ] ℝ`
associated with `β : BrauerDiagramKL k l`. -/
noncomputable def orthogonalDiagramLinearInvariant (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (⨂[ℝ]^(l + k) (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift (orthogonalDiagramMultilinear n k l β)

theorem orthogonalDiagramLinearInvariant_def (n k l : ℕ) (β : BrauerDiagramKL k l) :
    orthogonalDiagramLinearInvariant n k l β =
      PiTensorProduct.lift (orthogonalDiagramMultilinear n k l β) := by rfl

@[simp]
theorem orthogonalDiagramLinearInvariant_tprod (n k l : ℕ) (β : BrauerDiagramKL k l)
    (z : Fin (l + k) → Fin n → ℝ) :
    orthogonalDiagramLinearInvariant n k l β (PiTensorProduct.tprod ℝ z) =
      orthogonalDiagramMultilinear n k l β z := by
  rw [orthogonalDiagramLinearInvariant_def, PiTensorProduct.lift.tprod]

/-- Every `orthogonalDiagramLinearInvariant n k l β` is `$O(n)$-invariant` on
`(ℝ^n)^{⊗ (l + k)}`. -/
theorem isInvariantMap_orthogonalDiagramLinearInvariant (n k l : ℕ) (β : BrauerDiagramKL k l) :
    IsInvariantMap (orthogonalTensorRep n (l + k))
      (orthogonalDiagramLinearInvariant n k l β) := by
  have hL := (orthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)
    ⟨orthogonalDiagramMultilinear n k l β, orthogonalDiagramMultilinear_mem_invariants n k l β⟩).2
  rw [coe_orthogonalMultilinearInvariantsEquivLinearInvariants_apply,
    ← orthogonalDiagramLinearInvariant_def, mem_homLinearSubmodule_iff,
    ← isInvariantMap_def] at hL
  exact hL

theorem orthogonalDiagramLinearInvariant_mem_homLinearSubmodule (n k l : ℕ)
    (β : BrauerDiagramKL k l) :
    orthogonalDiagramLinearInvariant n k l β ∈
      homLinearSubmodule (orthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) := by
  rw [mem_homLinearSubmodule_iff, ← isInvariantMap_def]
  exact isInvariantMap_orthogonalDiagramLinearInvariant n k l β

private def adjSwapFun (p : ℕ) (t : Fin (2 * p)) : Fin (2 * p) :=
  if h : t.1 % 2 = 0 then ⟨t.1 + 1, by
      have ht : t.1 < 2 * p := t.isLt
      have hne : t.1 + 1 ≠ 2 * p := fun heq ↦ by omega
      omega⟩
  else ⟨t.1 - 1, by
      have ht : t.1 < 2 * p := t.isLt
      omega⟩

private theorem adjSwapFun_involutive (p : ℕ) : Function.Involutive (adjSwapFun p) := fun t ↦ by
  have ht : t.1 < 2 * p := t.isLt
  dsimp [adjSwapFun]
  by_cases h : t.1 % 2 = 0
  · have h1 : (t.1 + 1) % 2 ≠ 0 := by omega
    simp only [h, ↓reduceDIte, h1]
    exact Fin.ext (by simp)
  · have h1 : (t.1 - 1) % 2 = 0 := by omega
    simp only [h, ↓reduceDIte, h1]
    exact Fin.ext (by dsimp; omega)

private theorem adjSwapFun_ne (p : ℕ) (t : Fin (2 * p)) : adjSwapFun p t ≠ t := by
  have ht : t.1 < 2 * p := t.isLt
  dsimp [adjSwapFun]
  split_ifs with h
  · intro heq; have hv := congrArg Fin.val heq; simp at hv
  · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

private def adjSwapMatching (p : ℕ) : TauCeti.PerfectMatching (Fin (2 * p)) :=
  TauCeti.PerfectMatching.ofInvolutive (adjSwapFun_involutive p) (adjSwapFun_ne p)

/-- The `$(k,l)$-Brauer diagram` associated with a permutation `σ : Equiv.Perm (Fin (2 * p))` when
`2 * p = l + k`, pairing the vertices corresponding to `σ(2r)` and `σ(2r + 1)` for each
`r : Fin p`. -/
def brauerDiagramOfPairingPerm {k l p : ℕ} (hlk : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) : BrauerDiagramKL k l :=
  TauCeti.PerfectMatching.congr ((finCongr hlk).trans finSumFinEquiv.symm)
    (TauCeti.PerfectMatching.congr σ (adjSwapMatching p))

/-- Under `brauerDiagramOfPairingPerm hlk σ`, `orthogonalDiagramMultilinear` coincides with
`Matrix.pairingMultilinear n p σ` transported along `finCongr hlk`. -/
theorem orthogonalDiagramMultilinear_brauerDiagramOfPairingPerm {n k l p : ℕ}
    (hlk : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))) :
    orthogonalDiagramMultilinear n k l (brauerDiagramOfPairingPerm hlk σ) =
      (Matrix.pairingMultilinear n p σ).domDomCongr (finCongr hlk) := by
  ext z
  rw [orthogonalDiagramMultilinear_apply, MultilinearMap.domDomCongr_apply,
    Matrix.pairingMultilinear_apply]
  let ψ : Fin (l + k) ≃ Fin (2 * p) := (finCongr hlk.symm).trans σ.symm
  let a : Fin p → Fin (l + k) := fun r ↦ ψ.symm ⟨2 * r.1, by omega⟩
  let b : Fin p → Fin (l + k) := fun r ↦ ψ.symm ⟨2 * r.1 + 1, by omega⟩
  have hπ : ∀ m : Fin (l + k),
      finSumFinEquiv ((brauerDiagramOfPairingPerm hlk σ).val (finSumFinEquiv.symm m)) =
        ψ.symm (adjSwapFun p (ψ m)) := fun m ↦ by
    simp [brauerDiagramOfPairingPerm, adjSwapMatching, ψ]
  have hπ_a : ∀ r : Fin p, ψ.symm (adjSwapFun p (ψ (a r))) = b r := fun r ↦ by
    simp only [a, b, Equiv.apply_symm_apply, adjSwapFun]
    split_ifs with hmod
    · rfl
    · exfalso; exact hmod (by simp)
  have hπ_b : ∀ r : Fin p, ψ.symm (adjSwapFun p (ψ (b r))) = a r := fun r ↦ by
    simp only [a, b, Equiv.apply_symm_apply, adjSwapFun]
    split_ifs with hmod
    · exfalso; omega
    · exact congrArg ψ.symm (Fin.ext (by simp))
  have hab_ne : ∀ r : Fin p, a r ≠ b r := fun r h ↦ by
    have ht := ψ.symm.injective h
    have hv := congrArg Fin.val ht; simp at hv
  symm
  refine Finset.prod_nbij' (fun r : Fin p ↦ min (a r) (b r))
    (fun m : Fin (l + k) ↦ ⟨(ψ m).1 / 2, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ]
    rcases lt_or_gt_of_ne (hab_ne r) with hlt | hgt
    · rw [min_eq_left hlt.le, hπ_a]; exact hlt
    · rw [min_eq_right hgt.le, hπ_b]; exact hgt
  · intro _ _; exact Finset.mem_univ _
  · intro r _
    rcases le_total (a r) (b r) with hle | hle
    · rw [min_eq_left hle]; simp only [a, Equiv.apply_symm_apply]
      exact Fin.ext (by simp)
    · rw [min_eq_right hle]; simp only [b, Equiv.apply_symm_apply]
      exact Fin.ext (by simp; omega)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ] at hm
    let r : Fin p := ⟨(ψ m).1 / 2, by omega⟩
    by_cases hmod : (ψ m).1 % 2 = 0
    · have hm_eq : m = a r := by
        apply ψ.injective; simp only [a, Equiv.apply_symm_apply]
        exact Fin.ext (by simp [r]; omega)
      rw [hm_eq, hπ_a r] at hm
      change min (a r) (b r) = m
      rw [min_eq_left hm.le, hm_eq]
    · have hm_eq : m = b r := by
        apply ψ.injective; simp only [b, Equiv.apply_symm_apply]
        exact Fin.ext (by simp [r]; omega)
      rw [hm_eq, hπ_b r] at hm
      change min (a r) (b r) = m
      rw [min_eq_right hm.le, hm_eq]
  · intro r _
    rw [hπ]
    change z (a r) ⬝ᵥ z (b r) =
      z (min (a r) (b r)) ⬝ᵥ z (ψ.symm (adjSwapFun p (ψ (min (a r) (b r)))))
    rcases lt_or_gt_of_ne (hab_ne r) with hlt | hgt
    · rw [min_eq_left hlt.le, hπ_a]
    · rw [min_eq_right hgt.le, hπ_b, dotProduct_comm]

private theorem two_mul_card_diagramUpper {k l : ℕ} (β : BrauerDiagramKL k l) :
    2 * (Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)).card = l + k := by
  let S₁ := Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)
  let S₂ := Finset.univ.filter (fun m : Fin (l + k) ↦ diagramFinPerm β m < m)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    exact lt_asymm (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext m
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (diagramFinPerm_ne β m).symm
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun m _ ↦ diagramFinPerm β m) ?_ ?_ ?_
    · intro m hm
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rwa [diagramFinPerm_involutive β m]
    · intro m₁ _ m₂ _ h; exact (diagramFinPerm β).injective h
    · intro m hm
      refine ⟨diagramFinPerm β m, ?_, diagramFinPerm_involutive β m⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rwa [diagramFinPerm_involutive β m]
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at htot
  have h1 : S₁.card = (Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)).card :=
    rfl
  rw [← hcard_eq, ← h1] at htot
  omega

/-- Every `$(k,l)$-Brauer diagram` arises from a permutation `σ : Equiv.Perm (Fin (2 * p))` via
`brauerDiagramOfPairingPerm hlk`. -/
theorem brauerDiagramOfPairingPerm_surjective {k l p : ℕ} (hlk : 2 * p = l + k) :
    Function.Surjective (brauerDiagramOfPairingPerm hlk) := by
  intro β
  let S := Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)
  have h2 := two_mul_card_diagramUpper β
  have hScard : S.card = p := by
    have h1 : S.card = (Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β m)).card :=
      rfl
    omega
  let e : Fin p ↪o Fin (l + k) := S.orderEmbOfFin hScard
  let g : Fin (2 * p) → Fin (l + k) := fun t ↦
    if t.1 % 2 = 0 then e ⟨t.1 / 2, by omega⟩ else diagramFinPerm β (e ⟨t.1 / 2, by omega⟩)
  have hg_surj : Function.Surjective g := fun m ↦ by
    rcases lt_or_gt_of_ne (diagramFinPerm_ne β m).symm with hlt | hgt
    · have hm : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
      obtain ⟨r, hr⟩ := (Finset.range_orderEmbOfFin S hScard).ge hm
      refine ⟨⟨2 * r.1, by omega⟩, ?_⟩
      have h0 : (2 * r.1) % 2 = 0 := by omega
      simp only [g, h0, ↓reduceIte]
      rw [show (⟨2 * r.1 / 2, by omega⟩ : Fin p) = r from Fin.ext (by simp)]; exact hr
    · have hm : diagramFinPerm β m ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [diagramFinPerm_involutive β m]⟩
      obtain ⟨r, hr⟩ := (Finset.range_orderEmbOfFin S hScard).ge hm
      refine ⟨⟨2 * r.1 + 1, by omega⟩, ?_⟩
      have h1 : ¬ (2 * r.1 + 1) % 2 = 0 := by omega
      simp only [g, h1, ↓reduceIte]
      rw [show (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin p) = r from Fin.ext (by simp; omega), hr,
        diagramFinPerm_involutive β m]
  let eg : Fin (2 * p) ≃ Fin (l + k) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by simp [hlk]⟩)
  let σ : Equiv.Perm (Fin (2 * p)) := eg.trans (finCongr hlk.symm)
  refine ⟨σ, ?_⟩
  apply Subtype.ext; ext v
  apply finSumFinEquiv.injective
  set t := eg.symm (finSumFinEquiv v)
  have heg_apply : ∀ s : Fin (2 * p), finCongr hlk (σ s) = eg s := fun s ↦ by simp [σ]
  simp only [brauerDiagramOfPairingPerm, TauCeti.PerfectMatching.congr_val_apply,
    adjSwapMatching, TauCeti.PerfectMatching.ofInvolutive_apply]
  change finSumFinEquiv (finSumFinEquiv.symm
    (finCongr hlk (σ (adjSwapFun p (σ.symm ((finCongr hlk).symm (finSumFinEquiv v))))))) =
    finSumFinEquiv (β.val v)
  have hinner : σ.symm ((finCongr hlk).symm (finSumFinEquiv v)) = t := by simp [σ, t]
  rw [finSumFinEquiv.apply_symm_apply, hinner, heg_apply]
  have hdiag : finSumFinEquiv (β.val v) = diagramFinPerm β (finSumFinEquiv v) := by
    simp [diagramFinPerm_apply]
  have hv_eq : finSumFinEquiv v = eg t := (eg.apply_symm_apply _).symm
  rw [hdiag, hv_eq]
  change g (adjSwapFun p t) = diagramFinPerm β (g t)
  dsimp [g, adjSwapFun]
  by_cases hmod : t.1 % 2 = 0
  · have h1 : (t.1 + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceDIte, ↓reduceIte, h1]
    congr 2; exact Fin.ext (by simp; omega)
  · have h0 : (t.1 - 1) % 2 = 0 := by omega
    simp only [hmod, ↓reduceDIte, ↓reduceIte, h0]
    rw [diagramFinPerm_involutive β]
    congr 1; exact Fin.ext (by simp; omega)

/-- **Spanning set of multilinear `$O(n)$-invariants`**: the submodule of `$O(n)$-invariant`
`(l + k)`-multilinear forms on `Fin n → ℝ` equals the `ℝ`-linear span of
`orthogonalDiagramMultilinear n k l β` over `β : BrauerDiagramKL k l`. -/
theorem span_orthogonalDiagramMultilinear_eq (n k l : ℕ) :
    orthogonalMultilinearInvariants n (l + k) =
      Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l)) := by
  apply le_antisymm
  · intro T hT
    rw [mem_orthogonalMultilinearInvariants_iff] at hT
    rcases Nat.even_or_odd (l + k) with ⟨p, hp⟩ | hodd
    · have hlk : 2 * p = l + k := by omega
      let T' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * p) ↦ Fin n → ℝ) ℝ :=
        T.domDomCongr (finCongr hlk.symm)
      have hT'_inv : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ)
          (v : Fin (2 * p) → Fin n → ℝ),
          T' (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v i) = T' v := fun g v ↦
        hT g (fun m ↦ v (finCongr hlk.symm m))
      have hT'_mem := (Matrix.multilinearMap_mem_span_pairingMultilinear_iff n p T').mpr hT'_inv
      have hT_eq : T = T'.domDomCongr (finCongr hlk) := by
        ext z
        dsimp [T']
        congr 1
      rw [hT_eq]
      refine Submodule.span_induction
        (p := fun S _ ↦ S.domDomCongr (finCongr hlk) ∈
          Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l)))
        ?_ ?_ ?_ ?_ hT'_mem
      · rintro _ ⟨σ, rfl⟩
        rw [← orthogonalDiagramMultilinear_brauerDiagramOfPairingPerm hlk σ]
        exact Submodule.subset_span ⟨brauerDiagramOfPairingPerm hlk σ, rfl⟩
      · rw [show (0 : MultilinearMap (RingHom.id ℝ)
              (fun _ : Fin (2 * p) ↦ Fin n → ℝ) ℝ).domDomCongr (finCongr hlk) = 0 by ext; rfl]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [show (x + y).domDomCongr (finCongr hlk) =
            x.domDomCongr (finCongr hlk) + y.domDomCongr (finCongr hlk) by ext; rfl]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [show (c • x).domDomCongr (finCongr hlk) = c • x.domDomCongr (finCongr hlk) by ext; rfl]
        exact Submodule.smul_mem _ c hx
    · have hzero := Matrix.multilinearMap_eq_zero_of_odd_of_orthogonalGroup_invariant hodd T hT
      rw [hzero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    exact orthogonalDiagramMultilinear_mem_invariants n k l β

/-- **Spanning set of `$O(n)$-invariants` on `(ℝ^n)^{⊗ (l + k)}`**: the submodule of
`$O(n)$-invariant` linear maps `(⨂[ℝ]^(l + k) (Fin n → ℝ)) →ₗ[ℝ] ℝ` equals the `ℝ`-linear span of
`orthogonalDiagramLinearInvariant n k l β` over `β : BrauerDiagramKL k l`. -/
theorem span_orthogonalDiagramLinearInvariant_eq (n k l : ℕ) :
    homLinearSubmodule (orthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) =
      Submodule.span ℝ (Set.range (orthogonalDiagramLinearInvariant n k l)) := by
  apply le_antisymm
  · intro L hL
    let T := (orthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)).symm ⟨L, hL⟩
    have hT : T.1 ∈ Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l)) := by
      rw [← span_orthogonalDiagramMultilinear_eq]; exact T.2
    have hL_eq : L = PiTensorProduct.lift T.1 := by
      rw [← coe_orthogonalMultilinearInvariantsEquivLinearInvariants_apply]
      exact (congrArg Subtype.val
        ((orthogonalMultilinearInvariantsEquivLinearInvariants n (l + k)).apply_symm_apply
          ⟨L, hL⟩)).symm
    rw [hL_eq]
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hT
    rintro _ ⟨β, rfl⟩
    exact Submodule.subset_span ⟨β, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    exact orthogonalDiagramLinearInvariant_mem_homLinearSubmodule n k l β

/-- When `l + k` is odd, the submodule of `$O(n)$-invariant` linear functionals on
`(ℝ^n)^{⊗ (l + k)}` is `⊥`. -/
theorem orthogonalLinearInvariants_eq_bot_of_odd {k l : ℕ} (n : ℕ) (h : Odd (l + k)) :
    homLinearSubmodule (orthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) = ⊥ := by
  have := isEmpty_brauerDiagramKL_of_odd h
  rw [span_orthogonalDiagramLinearInvariant_eq, Set.range_eq_empty, Submodule.span_empty]

/-- When `l + k` is odd, the space of `$O(n)$-invariant` linear functionals on
`(ℝ^n)^{⊗ (l + k)}` is `Subsingleton`. -/
theorem orthogonalLinearInvariants_subsingleton_of_odd {k l : ℕ} (n : ℕ) (h : Odd (l + k)) :
    Subsingleton
      (homLinearSubmodule (orthogonalTensorRep n (l + k))
        (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ)) := by
  rw [orthogonalLinearInvariants_eq_bot_of_odd n h]
  infer_instance

/-! ### Section 6, Theorem 6.6: Diagram Matrices $E_\beta$, Surjection $\Phi_{k,n}^l$, Basis -/

/-- Diagram matrix `E_β : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ` associated with a
`$(k,l)$-Brauer diagram` `β`: entry `(I, J)` is `1` when `Sum.elim I J` is constant on every edge
of `β`, and `0` otherwise. -/
def orthogonalDiagramMatrix (n k l : ℕ) (β : BrauerDiagramKL k l) :
    Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ :=
  Matrix.of fun I J ↦
    if ∀ v : Fin l ⊕ Fin k, Sum.elim I J (β.val v) = Sum.elim I J v then 1 else 0

theorem orthogonalDiagramMatrix_def (n k l : ℕ) (β : BrauerDiagramKL k l) :
    orthogonalDiagramMatrix n k l β =
      Matrix.of fun I J ↦
        if ∀ v : Fin l ⊕ Fin k, Sum.elim I J (β.val v) = Sum.elim I J v then 1 else 0 := by rfl

@[simp]
theorem orthogonalDiagramMatrix_apply (n k l : ℕ) (β : BrauerDiagramKL k l)
    (I : Fin l → Fin n) (J : Fin k → Fin n) :
    orthogonalDiagramMatrix n k l β I J =
      if ∀ v : Fin l ⊕ Fin k, Sum.elim I J (β.val v) = Sum.elim I J v then 1 else 0 := by rfl

/-- At `k = l = 0`, the unique `$(0,0)$-Brauer diagram` has `1 × 1` matrix `(1)`. -/
theorem orthogonalDiagramMatrix_zero_zero (n : ℕ) (β : BrauerDiagramKL 0 0) :
    orthogonalDiagramMatrix n 0 0 β = matrixUnit default default := by
  ext I J
  rw [Subsingleton.elim I default, Subsingleton.elim J default]
  simp only [orthogonalDiagramMatrix_apply, matrixUnit_apply, and_self, ↓reduceIte]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (fun v ↦ v.elim Fin.elim0 Fin.elim0) h

/-- Matrix-unit expansion of `orthogonalDiagramMatrix n k l β` for any decomposition of the
vertices `Fin l ⊕ Fin k` into `(l + k) / 2` pairs `(r p, u p)` matching the blocks of `β`. -/
theorem orthogonalDiagramMatrix_eq_sum_matrixUnit_of_blocks (n k l : ℕ)
    (β : BrauerDiagramKL k l) (r u : Fin ((l + k) / 2) → Fin l ⊕ Fin k)
    (hpair : ∀ p : Fin ((l + k) / 2), β.val (r p) = u p)
    (hcover : ∀ v : Fin l ⊕ Fin k, ∃ p : Fin ((l + k) / 2), v = r p ∨ v = u p) :
    orthogonalDiagramMatrix n k l β =
      ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
        (∏ p : Fin ((l + k) / 2),
          if Sum.elim I J (r p) = Sum.elim I J (u p) then (1 : ℝ) else 0) •
          matrixUnit I J := by
  ext I₀ J₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_and, orthogonalDiagramMatrix_apply, Fintype.prod_boole]
  rw [Finset.sum_eq_single I₀ _ (fun h ↦ absurd (Finset.mem_univ I₀) h)]
  · rw [Finset.sum_eq_single J₀ _ (fun h ↦ absurd (Finset.mem_univ J₀) h)]
    · simp only [↓reduceIte]
      have hiff : (∀ v : Fin l ⊕ Fin k, Sum.elim I₀ J₀ (β.val v) = Sum.elim I₀ J₀ v) ↔
          (∀ p : Fin ((l + k) / 2), Sum.elim I₀ J₀ (r p) = Sum.elim I₀ J₀ (u p)) := by
        refine ⟨fun h p ↦ by rw [← hpair p, h (r p)], fun h v ↦ ?_⟩
        obtain ⟨p, rfl | rfl⟩ := hcover v
        · rw [hpair p, h p]
        · have hu : β.val (u p) = r p := by rw [← hpair p, β.apply_apply]
          rw [hu, h p]
      split_ifs
      · rfl
      · rename_i h1 h2; exact absurd (hiff.mp h1) h2
      · rename_i h1 h2; exact absurd (hiff.mpr h2) h1
      · rfl
    · intro J _ hJ; simp [hJ]
  · intro I _ hI; exact Finset.sum_eq_zero fun J _ ↦ by simp [hI]

/-- Matrix-unit expansion of `orthogonalDiagramMatrix n k l β` for any bijection
`e : Fin ((l + k) / 2) × Fin 2 ≃ Fin l ⊕ Fin k` enumerating the blocks `(e (p, 0), e (p, 1))` of
`β`. -/
theorem orthogonalDiagramMatrix_eq_sum_matrixUnit_of_equiv (n k l : ℕ)
    (β : BrauerDiagramKL k l) (e : Fin ((l + k) / 2) × Fin 2 ≃ Fin l ⊕ Fin k)
    (hpair : ∀ p : Fin ((l + k) / 2), β.val (e (p, 0)) = e (p, 1)) :
    orthogonalDiagramMatrix n k l β =
      ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
        (∏ p : Fin ((l + k) / 2),
          if Sum.elim I J (e (p, 0)) = Sum.elim I J (e (p, 1)) then (1 : ℝ) else 0) •
          matrixUnit I J := by
  refine orthogonalDiagramMatrix_eq_sum_matrixUnit_of_blocks n k l β
    (fun p ↦ e (p, 0)) (fun p ↦ e (p, 1)) hpair fun v ↦ ?_
  rcases hpb : e.symm v with ⟨p, b⟩
  have hv : v = e (p, b) := by rw [← hpb, e.apply_symm_apply]
  refine ⟨p, ?_⟩
  fin_cases b
  · exact Or.inl hv
  · exact Or.inr hv

/-- Every `β : BrauerDiagramKL k l` admits a block-enumerating bijection
`Fin ((l + k) / 2) × Fin 2 ≃ Fin l ⊕ Fin k`, witnessing non-vacuity of
`orthogonalDiagramMatrix_eq_sum_matrixUnit_of_equiv`. -/
theorem exists_blockEquiv_brauerDiagramKL {k l : ℕ} (β : BrauerDiagramKL k l) :
    ∃ e : Fin ((l + k) / 2) × Fin 2 ≃ Fin l ⊕ Fin k,
      ∀ p : Fin ((l + k) / 2), β.val (e (p, 0)) = e (p, 1) := by
  have h2 := two_mul_card_diagramUpper β
  have hlk : 2 * ((l + k) / 2) = l + k := by omega
  obtain ⟨σ, rfl⟩ := brauerDiagramOfPairingPerm_surjective hlk β
  let split : Fin ((l + k) / 2) × Fin 2 ≃ Fin (2 * ((l + k) / 2)) :=
    { toFun := fun ⟨p, b⟩ ↦ ⟨2 * p.1 + b.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, by omega⟩)
      left_inv := fun ⟨p, b⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      right_inv := fun t ↦ Fin.ext (by simp; omega) }
  refine ⟨split.trans (σ.trans ((finCongr hlk).trans finSumFinEquiv.symm)), fun p ↦ ?_⟩
  simp only [Equiv.trans_apply, brauerDiagramOfPairingPerm,
    TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    finCongr_symm, finCongr_apply, Equiv.apply_symm_apply, adjSwapMatching,
    TauCeti.PerfectMatching.ofInvolutive_apply]
  congr 3
  dsimp [split, adjSwapFun]
  split_ifs with hmod
  · exact Fin.ext (by simp)
  · exfalso; exact hmod (by simp)

/-- Under `matrixToMixedMultilinear` and `finSumFinEquiv`, the diagram matrix
`orthogonalDiagramMatrix n k l β` corresponds to `orthogonalDiagramMultilinear n k l β`. -/
theorem matrixToMixedMultilinear_orthogonalDiagramMatrix (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (matrixToMixedMultilinear (Fin n) k l (orthogonalDiagramMatrix n k l β)).domDomCongr
        finSumFinEquiv =
      orthogonalDiagramMultilinear n k l β := by
  have hsymm : orthogonalDiagramMatrix n k l β =
      (matrixToMixedMultilinear (Fin n) k l).symm
        ((orthogonalDiagramMultilinear n k l β).domDomCongr finSumFinEquiv.symm) := by
    ext I J
    rw [matrixToMixedMultilinear_symm_apply, MultilinearMap.domDomCongr_apply,
      orthogonalDiagramMultilinear_apply, orthogonalDiagramMatrix_apply]
    have hsingle : ∀ m : Fin (l + k),
        Sum.elim (fun t ↦ Pi.single (I t) (1 : ℝ)) (fun r ↦ Pi.single (J r) (1 : ℝ))
            (finSumFinEquiv.symm m) =
          Pi.single (M := fun _ ↦ ℝ) (Sum.elim I J (finSumFinEquiv.symm m)) (1 : ℝ) :=
      fun m ↦ by cases finSumFinEquiv.symm m <;> rfl
    have hdot : ∀ a b : Fin n,
        (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single b (1 : ℝ) =
          if a = b then 1 else 0 := fun a b ↦ by
      simp [Pi.single_apply, eq_comm]
    simp_rw [hsingle, finSumFinEquiv.symm_apply_apply, hdot, Finset.prod_boole]
    have hiff : (∀ v : Fin l ⊕ Fin k, Sum.elim I J (β.val v) = Sum.elim I J v) ↔
        ∀ m ∈ Finset.univ.filter
            (fun m : Fin (l + k) ↦ m < finSumFinEquiv (β.val (finSumFinEquiv.symm m))),
          Sum.elim I J (finSumFinEquiv.symm m) =
            Sum.elim I J (β.val (finSumFinEquiv.symm m)) := by
      refine ⟨fun h m _ ↦ (h _).symm, fun h v ↦ ?_⟩
      let m := finSumFinEquiv v
      rcases lt_or_gt_of_ne (diagramFinPerm_ne β m).symm with hlt | hgt
      · have hm := h m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)
        simpa [m] using hm.symm
      · have hgt' : diagramFinPerm β m < diagramFinPerm β (diagramFinPerm β m) := by
          rwa [diagramFinPerm_involutive β m]
        have hm := h (diagramFinPerm β m)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩)
        simpa [diagramFinPerm_apply, m, β.apply_apply] using hm
    split_ifs
    · rfl
    · rename_i h1 h2; exact absurd (fun m hm ↦ hiff.mp h1 m hm) h2
    · rename_i h1 h2; exact absurd (hiff.mpr fun m hm ↦ h2 m hm) h1
    · rfl
  rw [hsymm, LinearEquiv.apply_symm_apply]
  exact (MultilinearMap.domDomCongrEquiv finSumFinEquiv).right_inv
    (orthogonalDiagramMultilinear n k l β)

/-- The linear map `(toTensorMatrix (Fin n) k l).symm (orthogonalDiagramMatrix n k l β)` is
`$O(n)$-equivariant`. -/
theorem isEquivariantMap_orthogonalDiagramMatrix (n k l : ℕ) (β : BrauerDiagramKL k l) :
    IsEquivariantMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)
      ((toTensorMatrix (Fin n) k l).symm (orthogonalDiagramMatrix n k l β)) := by
  rw [isEquivariantMap_orthogonal_iff_multilinear_invariant, LinearEquiv.apply_symm_apply,
    matrixToMixedMultilinear_orthogonalDiagramMatrix]
  exact orthogonalDiagramMultilinear_mem_invariants n k l β

/-- Kronecker-power intertwining relation `E_β * g^{⊗ k} = g^{⊗ l} * E_β` for every
`g : Matrix.orthogonalGroup (Fin n) ℝ` and `β : BrauerDiagramKL k l`. -/
theorem orthogonalDiagramMatrix_mul_kroneckerPower (n k l : ℕ) (β : BrauerDiagramKL k l)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDiagramMatrix n k l β * (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin k) =
      (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) *
        orthogonalDiagramMatrix n k l β := by
  have heq := (isEquivariantMap_orthogonal_iff_matrix_comm _).mp
    (isEquivariantMap_orthogonalDiagramMatrix n k l β) g
  rw [LinearEquiv.apply_symm_apply] at heq
  exact heq

/-- `$O(n)$-equivariant` intertwining map `(ℝ^n)^{⊗ k} → (ℝ^n)^{⊗ l}` represented in the standard
basis by `orthogonalDiagramMatrix n k l β`. -/
noncomputable def orthogonalDiagramHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap
    (orthogonalTensorRep n k) (orthogonalTensorRep n l)
    ((toTensorMatrix (Fin n) k l).symm (orthogonalDiagramMatrix n k l β))
    (isEquivariantMap_iff.mp (isEquivariantMap_orthogonalDiagramMatrix n k l β))

@[simp]
theorem toLinearMap_orthogonalDiagramHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (orthogonalDiagramHom n k l β).toLinearMap =
      (toTensorMatrix (Fin n) k l).symm (orthogonalDiagramMatrix n k l β) := by
  ext x; exact LinearMap.toIntertwiningMap _ _ _ _ _

theorem toTensorMatrix_orthogonalDiagramHom (n k l : ℕ) (β : BrauerDiagramKL k l) :
    toTensorMatrix (Fin n) k l (orthogonalDiagramHom n k l β).toLinearMap =
      orthogonalDiagramMatrix n k l β := by
  rw [toLinearMap_orthogonalDiagramHom, LinearEquiv.apply_symm_apply]

theorem coe_orthogonalIntertwiningEquivMultilinearInvariants_orthogonalDiagramHom
    (n k l : ℕ) (β : BrauerDiagramKL k l) :
    (orthogonalIntertwiningEquivMultilinearInvariants n k l (orthogonalDiagramHom n k l β) :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
      orthogonalDiagramMultilinear n k l β := by
  rw [coe_orthogonalIntertwiningEquivMultilinearInvariants_apply,
    toTensorMatrix_orthogonalDiagramHom, matrixToMixedMultilinear_orthogonalDiagramMatrix]

/-- Linear spanning map `Φ_{k,n}^l : B_k^l(n) →ₗ[ℝ] Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`
sending each basis diagram `d_β` to `orthogonalDiagramHom n k l β`. -/
noncomputable def orthogonalSpanningMap (n k l : ℕ) :
    BrauerSpace k l n →ₗ[ℝ]
      Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) where
  toFun x := ∑ β : BrauerDiagramKL k l, x β • orthogonalDiagramHom n k l β
  map_add' x y := by
    change ∑ β : BrauerDiagramKL k l, (x β + y β) • orthogonalDiagramHom n k l β = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change ∑ β : BrauerDiagramKL k l, (c * x β) • orthogonalDiagramHom n k l β = _
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem orthogonalSpanningMap_def (n k l : ℕ) (x : BrauerSpace k l n) :
    orthogonalSpanningMap n k l x =
      ∑ β : BrauerDiagramKL k l, x β • orthogonalDiagramHom n k l β := by rfl

@[simp]
theorem orthogonalSpanningMap_apply (n k l : ℕ) (x : BrauerSpace k l n) :
    orthogonalSpanningMap n k l x =
      ∑ β : BrauerDiagramKL k l, x β • orthogonalDiagramHom n k l β := by rfl

theorem orthogonalSpanningMap_basis (n k l : ℕ) (β : BrauerDiagramKL k l) :
    orthogonalSpanningMap n k l (brauerDiagramBasis k l n β) =
      orthogonalDiagramHom n k l β := by
  simp [orthogonalSpanningMap_apply, ite_smul]

theorem orthogonalSpanningMap_eq_constr (n k l : ℕ) :
    orthogonalSpanningMap n k l =
      (brauerDiagramBasis k l n).constr ℝ (orthogonalDiagramHom n k l) := by
  refine (brauerDiagramBasis k l n).ext fun β ↦ ?_
  rw [orthogonalSpanningMap_basis, Module.Basis.constr_basis]

theorem toTensorMatrix_orthogonalSpanningMap (n k l : ℕ) (x : BrauerSpace k l n) :
    toTensorMatrix (Fin n) k l (orthogonalSpanningMap n k l x).toLinearMap =
      ∑ β : BrauerDiagramKL k l, x β • orthogonalDiagramMatrix n k l β := by
  rw [orthogonalSpanningMap_apply]
  have hlin : ∀ s : Finset (BrauerDiagramKL k l),
      toTensorMatrix (Fin n) k l
          (∑ β ∈ s, x β • orthogonalDiagramHom n k l β).toLinearMap =
        ∑ β ∈ s, x β • orthogonalDiagramMatrix n k l β := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd :
          (x a • orthogonalDiagramHom n k l a +
              ∑ β ∈ s, x β • orthogonalDiagramHom n k l β).toLinearMap =
            x a • (orthogonalDiagramHom n k l a).toLinearMap +
              (∑ β ∈ s, x β • orthogonalDiagramHom n k l β).toLinearMap := by rfl
      rw [hadd, map_add, map_smul, ih, toTensorMatrix_orthogonalDiagramHom]
  exact hlin Finset.univ

/-- **Main surjectivity theorem for $O(n)$**: for all `n k l : ℕ`, the linear map
`orthogonalSpanningMap n k l : B_k^l(n) →ₗ[ℝ] Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` is
surjective. -/
theorem orthogonalSpanningMap_surjective (n k l : ℕ) :
    Function.Surjective (orthogonalSpanningMap n k l) := by
  intro f
  let T := orthogonalIntertwiningEquivMultilinearInvariants n k l f
  have hT_mem : T.1 ∈ Submodule.span ℝ (Set.range (orthogonalDiagramMultilinear n k l)) := by
    rw [← span_orthogonalDiagramMultilinear_eq]; exact T.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hT_mem
  obtain ⟨c, hc⟩ := hT_mem
  let xc : BrauerSpace k l n := (brauerSpaceEquivFun k l n).symm c
  refine ⟨xc, ?_⟩
  apply (orthogonalIntertwiningEquivMultilinearInvariants n k l).injective
  apply Subtype.ext
  rw [orthogonalSpanningMap_apply, map_sum]
  have hcoe_sum :
      ∀ s : Finset (BrauerDiagramKL k l),
        ((∑ β ∈ s, (orthogonalIntertwiningEquivMultilinearInvariants n k l)
            (xc β • orthogonalDiagramHom n k l β) :
            orthogonalMultilinearInvariants n (l + k)) :
            MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
          ∑ β ∈ s, c β • orthogonalDiagramMultilinear n k l β := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hxca : xc a = c a := brauerSpaceEquivFun_symm_apply k l n c a
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, ih,
        map_smul, Submodule.coe_smul_of_tower,
        coe_orthogonalIntertwiningEquivMultilinearInvariants_orthogonalDiagramHom, hxca]
  rw [hcoe_sum Finset.univ, hc]

/-- `orthogonalDiagramHom n k l` spans the entire intertwining space
`Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`. -/
theorem span_orthogonalDiagramHom_eq_top (n k l : ℕ) :
    Submodule.span ℝ (Set.range (orthogonalDiagramHom n k l)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨c, rfl⟩ := orthogonalSpanningMap_surjective n k l f
  rw [orthogonalSpanningMap_apply]
  exact Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- **Diagram-matrix spanning set for $O(n)$**: the image of `Hom_{O(n)}((ℝ^n)^{⊗ k},
(ℝ^n)^{⊗ l})` under `toTensorMatrix (Fin n) k l` equals the `ℝ`-linear span of
`{ E_β | β : BrauerDiagramKL k l }`. -/
theorem span_orthogonalDiagramMatrix_eq (n k l : ℕ) :
    Submodule.span ℝ (Set.range (orthogonalDiagramMatrix n k l)) =
      Submodule.map
        ((toTensorMatrix (Fin n) k l).toLinearMap.comp
          (Submodule.subtype
            (homLinearSubmodule (orthogonalTensorRep n k) (orthogonalTensorRep n l)) |>.comp
            (intertwiningMapLinearEquivHomSubmodule
              (orthogonalTensorRep n k) (orthogonalTensorRep n l)).toLinearMap))
        (⊤ : Submodule ℝ
          (Representation.IntertwiningMap
            (orthogonalTensorRep n k) (orthogonalTensorRep n l))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    refine ⟨orthogonalDiagramHom n k l β, trivial, ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype,
      Function.comp_apply, coe_intertwiningMapLinearEquivHomSubmodule_apply,
      toTensorMatrix_orthogonalDiagramHom]
  · rintro _ ⟨f, _, rfl⟩
    obtain ⟨c, rfl⟩ := orthogonalSpanningMap_surjective n k l f
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype,
      Function.comp_apply, coe_intertwiningMapLinearEquivHomSubmodule_apply,
      toTensorMatrix_orthogonalSpanningMap]
    exact Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- An `$O(n)$-equivariant` linear map `φ : (ℝ^n)^{⊗ k} →ₗ[ℝ] (ℝ^n)^{⊗ l}` has its matrix
`toTensorMatrix (Fin n) k l φ` in
`Submodule.span ℝ (Set.range (orthogonalDiagramMatrix n k l))`. -/
theorem toTensorMatrix_mem_span_orthogonalDiagramMatrix_iff {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    toTensorMatrix (Fin n) k l φ ∈
        Submodule.span ℝ (Set.range (orthogonalDiagramMatrix n k l)) ↔
      IsEquivariantMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) φ := by
  rw [span_orthogonalDiagramMatrix_eq]
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Submodule.coe_subtype, Function.comp_apply,
    coe_intertwiningMapLinearEquivHomSubmodule_apply]
  constructor
  · rintro ⟨f, hf⟩
    rw [← (toTensorMatrix (Fin n) k l).injective hf]
    exact isEquivariantMap_coe_intertwiningMap f
  · intro hφ
    refine ⟨φ.intertwiningMap_of_isIntertwiningMap _ _ (isEquivariantMap_iff.mp hφ), ?_⟩
    congr 1

/-- When `l + k` is odd, no diagram matrices exist
(`Set.range (orthogonalDiagramMatrix n k l) = ∅`). -/
theorem range_orthogonalDiagramMatrix_eq_empty_of_odd {k l : ℕ} (n : ℕ) (h : Odd (l + k)) :
    Set.range (orthogonalDiagramMatrix n k l) = ∅ := by
  have := isEmpty_brauerDiagramKL_of_odd h
  exact Set.range_eq_empty _

/-- When `l + k` is odd, `Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` is `Subsingleton`. -/
theorem intertwiningMap_orthogonal_subsingleton_of_odd {k l : ℕ} (n : ℕ) (h : Odd (l + k)) :
    Subsingleton
      (Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)) := by
  have := isEmpty_brauerDiagramKL_of_odd h
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨c, rfl⟩ := orthogonalSpanningMap_surjective n k l f
  obtain ⟨d, rfl⟩ := orthogonalSpanningMap_surjective n k l g
  have hcd : c = d := funext fun β ↦ IsEmpty.elim ‹_› β
  rw [hcd]

/-- **Injectivity of `β ↦ E_β`**: whenever `2 ≤ n` (or vacuously when `l + k ≤ 2`), distinct
`$(k,l)$-Brauer diagrams` yield distinct diagram matrices `orthogonalDiagramMatrix n k l β`. -/
theorem orthogonalDiagramMatrix_injective {n k l : ℕ} (h : 2 ≤ n ∨ l + k ≤ 2) :
    Function.Injective (orthogonalDiagramMatrix n k l) := by
  intro β₁ β₂ hmat
  by_contra hne
  have hex : ∃ v₀ : Fin l ⊕ Fin k, β₁.val v₀ ≠ β₂.val v₀ := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (Equiv.ext hall))
  obtain ⟨v₀, hv₀⟩ := hex
  set w₁ := β₁.val v₀
  set w₂ := β₂.val v₀
  have hw₁_ne : w₁ ≠ v₀ := β₁.apply_ne v₀
  have hw₂_ne : w₂ ≠ v₀ := β₂.apply_ne v₀
  rcases h with hn | hsmall
  · let zeroN : Fin n := ⟨0, by omega⟩
    let oneN : Fin n := ⟨1, by omega⟩
    have h01 : zeroN ≠ oneN := by
      intro h0
      have hv0 := congrArg Fin.val h0
      change 0 = 1 at hv0
      omega
    let z : Fin l ⊕ Fin k → Fin n := fun v ↦ if v = v₀ ∨ v = w₁ then zeroN else oneN
    let I : Fin l → Fin n := fun t ↦ z (Sum.inl t)
    let J : Fin k → Fin n := fun r ↦ z (Sum.inr r)
    have hIJ : Sum.elim I J = z := by ext (t | r) <;> rfl
    have h1 : orthogonalDiagramMatrix n k l β₁ I J = 1 := by
      rw [orthogonalDiagramMatrix_apply, ite_eq_left_iff]
      intro hbad
      exfalso
      apply hbad
      intro v
      rw [hIJ]
      dsimp [z]
      by_cases hv : v = v₀ ∨ v = w₁
      · rcases hv with rfl | rfl
        · have : β₁.val v = w₁ := rfl
          simp [this]
        · have : β₁.val w₁ = v₀ := β₁.apply_apply v₀
          simp [this]
      · have hne₀ : v ≠ v₀ := fun h' ↦ hv (Or.inl h')
        have hne₁ : v ≠ w₁ := fun h' ↦ hv (Or.inr h')
        have hβne₀ : β₁.val v ≠ v₀ := fun h' ↦
          hne₁ (show v = w₁ from by rw [show w₁ = β₁.val v₀ from rfl, ← h', β₁.apply_apply])
        have hβne₁ : β₁.val v ≠ w₁ := fun h' ↦
          hne₀ (β₁.val.injective (h'.trans (rfl : w₁ = β₁.val v₀)))
        simp [hne₀, hne₁, hβne₀, hβne₁]
    have h2 : orthogonalDiagramMatrix n k l β₂ I J = 0 := by
      rw [orthogonalDiagramMatrix_apply, ite_eq_right_iff]
      intro hgood
      have hbad := hgood v₀
      rw [hIJ] at hbad
      have hv₀_z : z v₀ = zeroN := by simp [z]
      have hw₂_z : z (β₂.val v₀) = oneN := by
        dsimp [z]
        rw [ite_eq_right_iff]
        rintro (h' | h')
        · exact absurd h' hw₂_ne
        · exact absurd h'.symm hv₀
      rw [hv₀_z, hw₂_z] at hbad
      exact absurd hbad h01.symm
    have hcon := congrFun (congrFun hmat I) J
    rw [h1, h2] at hcon
    norm_num at hcon
  · have hcard : ({v₀, w₁, w₂} : Finset (Fin l ⊕ Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv₀]
      simp [hw₁_ne.symm, hw₂_ne.symm]
    have hle : ({v₀, w₁, w₂} : Finset (Fin l ⊕ Fin k)).card ≤ l + k := by
      simpa [Fintype.card_sum, Fintype.card_fin] using
        ({v₀, w₁, w₂} : Finset (Fin l ⊕ Fin k)).card_le_univ
    omega

/-- Exact size of the diagram-matrix spanning set `{E_β | β : BrauerDiagramKL k l}` when
`Even (l + k)` and `2 ≤ n ∨ l + k ≤ 2`. -/
theorem card_range_orthogonalDiagramMatrix_of_even {n k l : ℕ} (heven : Even (l + k))
    (h : 2 ≤ n ∨ l + k ≤ 2) :
    (Set.range (orthogonalDiagramMatrix n k l)).ncard = (l + k - 1).doubleFactorial := by
  rw [Set.ncard_range_of_injective (orthogonalDiagramMatrix_injective h),
    Nat.card_eq_fintype_card, card_brauerDiagramKL_of_even heven]

theorem card_image_orthogonalDiagramMatrix_of_even {n k l : ℕ} (heven : Even (l + k))
    (h : 2 ≤ n ∨ l + k ≤ 2) :
    (Finset.univ.image (orthogonalDiagramMatrix n k l)).card = (l + k - 1).doubleFactorial := by
  rw [Finset.card_image_of_injective _ (orthogonalDiagramMatrix_injective h), Finset.card_univ,
    card_brauerDiagramKL_of_even heven]

/-- Sharpness counterexample at `n = 1, k = 2, l = 2`: all `3` diagrams in `BrauerDiagramKL 2 2`
map to the identical `1 × 1` matrix `(1)`, so the image set has size `1 ≠ 3 = (2 + 2 - 1)!!`. -/
theorem card_range_orthogonalDiagramMatrix_one_two_two :
    Fintype.card (BrauerDiagramKL 2 2) = 3 ∧
      (Finset.univ.image (orthogonalDiagramMatrix 1 2 2)).card = 1 ∧
      (Set.range (orthogonalDiagramMatrix 1 2 2)).ncard = 1 := by
  have hcard3 : Fintype.card (BrauerDiagramKL 2 2) = 3 := by
    rw [card_brauerDiagramKL_of_even ⟨2, rfl⟩]; rfl
  have hconst : ∀ β : BrauerDiagramKL 2 2,
      orthogonalDiagramMatrix 1 2 2 β =
        Matrix.of (fun (_ : Fin 2 → Fin 1) (_ : Fin 2 → Fin 1) ↦ (1 : ℝ)) := fun β ↦ by
    ext I J
    rw [orthogonalDiagramMatrix_apply, Matrix.of_apply, ite_eq_left_iff]
    intro hbad
    exact absurd (fun v ↦ Subsingleton.elim _ _) hbad
  have himg : Finset.univ.image (orthogonalDiagramMatrix 1 2 2) =
      {Matrix.of (fun (_ : Fin 2 → Fin 1) (_ : Fin 2 → Fin 1) ↦ (1 : ℝ))} := by
    ext M
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨β, rfl⟩; exact hconst β
    · rintro rfl
      have hne : Nonempty (BrauerDiagramKL 2 2) := Fintype.card_pos_iff.mp (by omega)
      exact ⟨Classical.arbitrary _, hconst _⟩
  have hncard : (Set.range (orthogonalDiagramMatrix 1 2 2)).ncard = 1 := by
    have hr : Set.range (orthogonalDiagramMatrix 1 2 2) =
        {Matrix.of (fun (_ : Fin 2 → Fin 1) (_ : Fin 2 → Fin 1) ↦ (1 : ℝ))} := by
      ext M; simpa [Finset.mem_image, Finset.mem_singleton] using congrArg (M ∈ ·) himg
    rw [hr, Set.ncard_singleton]
  exact ⟨hcard3, by rw [himg, Finset.card_singleton], hncard⟩

private def diagramOrbitRep {k l : ℕ} (β : BrauerDiagramKL k l) (m : Fin (l + k)) :
    Fin (l + k) :=
  min m (diagramFinPerm β m)

private theorem diagramOrbitRep_mem {k l : ℕ} (β : BrauerDiagramKL k l) (m : Fin (l + k)) :
    diagramOrbitRep β m ∈
      Finset.univ.filter (fun i : Fin (l + k) ↦ i < diagramFinPerm β i) := by
  simp only [diagramOrbitRep, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne (diagramFinPerm_ne β m).symm with hlt | hgt
  · rw [min_eq_left hlt.le]; exact hlt
  · rw [min_eq_right hgt.le, diagramFinPerm_involutive β m]; exact hgt

private theorem diagramOrbitRep_perm {k l : ℕ} (β : BrauerDiagramKL k l) (m : Fin (l + k)) :
    diagramOrbitRep β (diagramFinPerm β m) = diagramOrbitRep β m := by
  dsimp [diagramOrbitRep]
  rw [diagramFinPerm_involutive β m, min_comm]

private theorem eq_or_perm_of_diagramOrbitRep_eq {k l : ℕ} (β : BrauerDiagramKL k l)
    {m₁ m₂ : Fin (l + k)} (h : diagramOrbitRep β m₁ = diagramOrbitRep β m₂) :
    m₁ = m₂ ∨ m₁ = diagramFinPerm β m₂ := by
  set a := diagramOrbitRep β m₁
  have hmem : ∀ m : Fin (l + k), diagramOrbitRep β m = a →
      m = a ∨ m = diagramFinPerm β a := fun m hm ↦ by
    dsimp [diagramOrbitRep] at hm
    rcases le_total m (diagramFinPerm β m) with hle | hle
    · rw [min_eq_left hle] at hm; exact Or.inl hm
    · rw [min_eq_right hle] at hm
      exact Or.inr (by rw [← hm, diagramFinPerm_involutive β m])
  rcases hmem m₁ rfl with h1 | h1 <;> rcases hmem m₂ h.symm with h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (by rw [h1, h2, diagramFinPerm_involutive β a])
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (by rw [h1, h2])

/-- **Lehrer–Zhang linear independence**: when `l + k ≤ 2 * n`, the diagram homomorphisms
`orthogonalDiagramHom n k l β` (`β : BrauerDiagramKL k l`) are linearly independent over `ℝ`. -/
theorem linearIndependent_orthogonalDiagramHom {n k l : ℕ} (hle : l + k ≤ 2 * n) :
    LinearIndependent ℝ (orthogonalDiagramHom n k l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β₀
  let S₀ := Finset.univ.filter (fun m : Fin (l + k) ↦ m < diagramFinPerm β₀ m)
  have h2 := two_mul_card_diagramUpper β₀
  have hScard : S₀.card = (l + k) / 2 := by
    change 2 * S₀.card = l + k at h2
    omega
  have hp_le : (l + k) / 2 ≤ n := by omega
  let e : Fin ((l + k) / 2) ≃ S₀ := (S₀.orderIsoOfFin hScard).toEquiv
  let col : Fin (l + k) → Fin n := fun m ↦
    Fin.castLE hp_le (e.symm ⟨diagramOrbitRep β₀ m, diagramOrbitRep_mem β₀ m⟩)
  let I₀ : Fin l → Fin n := fun t ↦ col (finSumFinEquiv (Sum.inl t))
  let J₀ : Fin k → Fin n := fun r ↦ col (finSumFinEquiv (Sum.inr r))
  have hIJ : Sum.elim I₀ J₀ = col ∘ finSumFinEquiv := by ext (t | r) <;> rfl
  have hdiag : ∀ β : BrauerDiagramKL k l,
      orthogonalDiagramMatrix n k l β I₀ J₀ = if β = β₀ then 1 else 0 := fun β ↦ by
    by_cases hβ : β = β₀
    · subst hβ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), orthogonalDiagramMatrix_apply,
        ite_eq_left_iff]
      intro hbad
      exfalso
      apply hbad
      intro v
      rw [hIJ]
      change col (finSumFinEquiv (β.val v)) = col (finSumFinEquiv v)
      have hperm : finSumFinEquiv (β.val v) = diagramFinPerm β (finSumFinEquiv v) := by
        simp [diagramFinPerm_apply]
      rw [hperm]
      simp [col, diagramOrbitRep_perm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ), orthogonalDiagramMatrix_apply,
        ite_eq_right_iff]
      intro hgood
      exfalso
      apply hβ
      apply Subtype.ext
      ext v
      have hv := hgood v
      rw [hIJ] at hv
      have horb : diagramOrbitRep β₀ (diagramFinPerm β (finSumFinEquiv v)) =
          diagramOrbitRep β₀ (finSumFinEquiv v) := by
        have hcol := Fin.castLE_injective hp_le hv
        have he := congrArg Subtype.val (e.symm.injective hcol)
        simpa [diagramFinPerm_apply] using he
      rcases eq_or_perm_of_diagramOrbitRep_eq β₀ horb with hfix | hperm
      · exact absurd hfix (diagramFinPerm_ne β (finSumFinEquiv v))
      · apply finSumFinEquiv.injective
        simpa [diagramFinPerm_apply] using hperm
  let xc : BrauerSpace k l n := (brauerSpaceEquivFun k l n).symm c
  have hsum_hom : orthogonalSpanningMap n k l xc = 0 := by
    rw [orthogonalSpanningMap_apply]
    simpa [xc] using hc
  have hsum_mat : ∑ β : BrauerDiagramKL k l, c β • orthogonalDiagramMatrix n k l β = 0 := by
    have hmat := congrArg
      (fun f : Representation.IntertwiningMap
          (orthogonalTensorRep n k) (orthogonalTensorRep n l) ↦
        toTensorMatrix (Fin n) k l f.toLinearMap) hsum_hom
    rw [toTensorMatrix_orthogonalSpanningMap] at hmat
    simpa [xc] using hmat
  have hentry := congrFun (congrFun hsum_mat I₀) J₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
  simp_rw [hdiag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at hentry
  simpa using hentry

/-- **Lehrer–Zhang isomorphism theorem**: when `l + k ≤ 2 * n`, the spanning map
`orthogonalSpanningMap n k l : B_k^l(n) →ₗ[ℝ] Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` is
bijective. -/
theorem orthogonalSpanningMap_bijective {n k l : ℕ} (hle : l + k ≤ 2 * n) :
    Function.Bijective (orthogonalSpanningMap n k l) := by
  refine ⟨?_, orthogonalSpanningMap_surjective n k l⟩
  rw [orthogonalSpanningMap_eq_constr]
  exact (brauerDiagramBasis k l n).injective_constr_of_linearIndependent
    (linearIndependent_orthogonalDiagramHom hle)

/-- Canonical `ℝ`-linear isomorphism `B_k^l(n) ≃ₗ[ℝ] Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`
for `l + k ≤ 2 * n` (Lehrer–Zhang). -/
noncomputable def orthogonalBasisEquiv {n k l : ℕ} (hle : l + k ≤ 2 * n) :
    BrauerSpace k l n ≃ₗ[ℝ]
      Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) :=
  LinearEquiv.ofBijective (orthogonalSpanningMap n k l) (orthogonalSpanningMap_bijective hle)

@[simp]
theorem orthogonalBasisEquiv_apply {n k l : ℕ} (hle : l + k ≤ 2 * n) (x : BrauerSpace k l n) :
    orthogonalBasisEquiv hle x = orthogonalSpanningMap n k l x := by rfl

/-- The `$(k,l)$-Brauer diagram` basis `{ Φ_{k,n}^l(d_β) }` of
`Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` when `l + k ≤ 2 * n`. -/
noncomputable def orthogonalDiagramBasisHom {n k l : ℕ} (hle : l + k ≤ 2 * n) :
    Module.Basis (BrauerDiagramKL k l) ℝ
      (Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)) :=
  (brauerDiagramBasis k l n).map (orthogonalBasisEquiv hle)

@[simp]
theorem orthogonalDiagramBasisHom_apply {n k l : ℕ} (hle : l + k ≤ 2 * n)
    (β : BrauerDiagramKL k l) :
    orthogonalDiagramBasisHom hle β = orthogonalDiagramHom n k l β := by
  simp [orthogonalDiagramBasisHom]

/-- Dimension upper bound
`dim Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l}) ≤ card(BrauerDiagramKL k l)` for all `n, k, l : ℕ`.
-/
theorem finrank_intertwiningMap_orthogonal_le (n k l : ℕ) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)) ≤
      Fintype.card (BrauerDiagramKL k l) := by
  rw [← finrank_brauerSpace k l n]
  exact LinearMap.finrank_le_finrank_of_surjective (orthogonalSpanningMap_surjective n k l)

/-- Exact dimension `(l + k - 1)!!` of `Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` when
`l + k ≤ 2 * n` and `Even (l + k)`. -/
theorem finrank_intertwiningMap_orthogonal_of_even {n k l : ℕ} (hle : l + k ≤ 2 * n)
    (heven : Even (l + k)) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)) =
      (l + k - 1).doubleFactorial := by
  rw [Module.finrank_eq_card_basis (orthogonalDiagramBasisHom hle),
    card_brauerDiagramKL_of_even heven]

/-- Dimension `0` of `Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` when `Odd (l + k)`. -/
theorem finrank_intertwiningMap_orthogonal_of_odd {n k l : ℕ} (hodd : Odd (l + k)) :
    Module.finrank ℝ
        (Representation.IntertwiningMap
          (orthogonalTensorRep n k) (orthogonalTensorRep n l)) = 0 := by
  have := intertwiningMap_orthogonal_subsingleton_of_odd n hodd
  exact Module.finrank_zero_of_subsingleton

end Papers.arxiv_2212_08630
