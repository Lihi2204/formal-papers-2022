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

public import Papers.arxiv_2212_08630.SpanningOrthogonal
public import Papers.arxiv_2212_08630.SpanningSymplectic
public import Papers.arxiv_2212_08630.SpanningSpecialOrthogonal
public import Papers.arxiv_2212_08630.LocalSymmetries
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Concrete Examples for $O(n)$, $Sp(2m)$, $SO(n)$, and Local Symmetries

This module formalizes all concrete examples and diagram/matrix tables of Appendix D of Edward
Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"* (`arXiv:2212.08630v2`), together with
explicit diagram enumerations, exact matrix forms, kernel/linear-dependence checks outside the
Lehrer–Zhang regime, and a full basis verification for the $SO(3) \times SO(3)$ local-symmetry
example.

## Main declarations

* `Papers.arxiv_2212_08630.lambdaSum`: weight-parameter sum notation
  `\lambda_A := \sum_{i \in A} \lambda_i` (Appendix D).
* `Papers.arxiv_2212_08630.brauer22`, `Papers.arxiv_2212_08630.finThreeEquivBrauer22`,
  `Papers.arxiv_2212_08630.endO2Tensor2Matrix`,
  `Papers.arxiv_2212_08630.existsUnique_coeffs_end_o2_tensor2`:
  complete basis and $4 \times 4$ matrix form of $\mathrm{End}_{O(2)}((\mathbb{R}^2)^{\otimes 2})$
  (Appendix D.1.1).
* `Papers.arxiv_2212_08630.brauer33`, `Papers.arxiv_2212_08630.finFifteenEquivBrauer33`,
  `Papers.arxiv_2212_08630.endO3R3Tensor3Matrix`,
  `Papers.arxiv_2212_08630.existsUnique_coeffs_end_o3_tensor3`: complete $15$-element basis inside
  the $729$-dimensional space $\mathrm{End}((\mathbb{R}^3)^{\otimes 3})$ and full $27 \times 27$
  parameterized matrix form (Appendix D.1.2).
* `Papers.arxiv_2212_08630.brauer31`, `Papers.arxiv_2212_08630.finThreeEquivBrauer31`,
  `Papers.arxiv_2212_08630.homSp2Tensor3To1Matrix`,
  `Papers.arxiv_2212_08630.symplecticDiagramMatrix_brauer31_linDep`,
  `Papers.arxiv_2212_08630.finrank_hom_sp2_tensor3_to_1`:
  $2 \times 8$ spanning matrices for
  $\mathrm{Hom}_{Sp(2)}((\mathbb{R}^2)^{\otimes 3}, \mathbb{R}^2)$ (Appendix D.2.1), explicit
  linear relation $F_1 - F_2 + F_3 = 0$, and exact dimension $2 < 3$.
* `Papers.arxiv_2212_08630.homLinearSubmodule_so3_tensor3_eq_o3`,
  `Papers.arxiv_2212_08630.existsUnique_coeffs_end_so3_tensor3`: promotion equality
  $\mathrm{End}_{SO(3)}((\mathbb{R}^3)^{\otimes 3}) =
  \mathrm{End}_{O(3)}((\mathbb{R}^3)^{\otimes 3})$ (Appendix D.3.1).
* `Papers.arxiv_2212_08630.grood31_2`, `Papers.arxiv_2212_08630.finSixEquivBrauerGrood31_2`,
  `Papers.arxiv_2212_08630.groodDiagramMatrix_grood31_2_eq_eval`,
  `Papers.arxiv_2212_08630.finrank_hom_so2_tensor3_to_1`:
  the $6$ Brauer–Grood diagrams of $D_3^1(2)$, their $2 \times 8$ matrices spanning
  $\mathrm{Hom}_{SO(2)}((\mathbb{R}^2)^{\otimes 3}, \mathbb{R}^2)$ (Appendix D.3.2), and exact
  dimension $6 < 9$.
* `Papers.arxiv_2212_08630.localSymmetryExTags`, `Papers.arxiv_2212_08630.grood12_3`,
  `Papers.arxiv_2212_08630.localSymmetryEx_externalEquiv`,
  `Papers.arxiv_2212_08630.localSymmetryEx_bijective`,
  `Papers.arxiv_2212_08630.finrank_localSymmetryEx_hom`:
  full basis and isomorphism analysis for
  $\mathrm{Hom}_{SO(3) \times SO(3)}((\mathbb{R}^3)^{\otimes 3} \boxtimes \mathbb{R}^3,
  (\mathbb{R}^3)^{\otimes 3} \boxtimes (\mathbb{R}^3)^{\otimes 2})$ (Appendix D.4).

## Source correspondence

* Appendix D of `arXiv:2212.08630v2`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Weight-Parameter Sum Notation and Helpers -/

/-- Index-set sum of weight parameters `\lambda_A := \sum_{i \in A} \lambda_i` (Appendix D). -/
def lambdaSum {m : ℕ} (lam : Fin m → ℝ) (A : List (Fin m)) : ℝ :=
  (A.map lam).sum

@[simp]
theorem lambdaSum_nil {m : ℕ} (lam : Fin m → ℝ) : lambdaSum lam [] = 0 := by rfl

@[simp]
theorem lambdaSum_cons {m : ℕ} (lam : Fin m → ℝ) (a : Fin m) (A : List (Fin m)) :
    lambdaSum lam (a :: A) = lam a + lambdaSum lam A := by rfl

private theorem sum_ite_eq_lambdaSum {m : ℕ} (p : Fin m → Bool) (lam : Fin m → ℝ) :
    (∑ s : Fin m, if p s then lam s else 0) = lambdaSum lam ((List.finRange m).filter p) := by
  have haux : ∀ L : List (Fin m),
      (L.map fun s ↦ if p s then lam s else 0).sum = ((L.filter p).map lam).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hpa : p a <;> simp [ih]
  symm
  rw [lambdaSum, ← haux (List.finRange m), ← Fin.sum_univ_def]

/-! ### D.1.1: A Basis of `End_{O(2)}((ℝ^2)^{⊗ 2})` -/

private def brauer22Fun : Fin 3 → (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2)
  | ⟨0, _⟩, Sum.inl 0 => Sum.inl 1
  | ⟨0, _⟩, Sum.inl 1 => Sum.inl 0
  | ⟨0, _⟩, Sum.inr 0 => Sum.inr 1
  | ⟨0, _⟩, Sum.inr 1 => Sum.inr 0
  | ⟨1, _⟩, Sum.inl i => Sum.inr i
  | ⟨1, _⟩, Sum.inr j => Sum.inl j
  | ⟨2, _⟩, Sum.inl 0 => Sum.inr 1
  | ⟨2, _⟩, Sum.inl 1 => Sum.inr 0
  | ⟨2, _⟩, Sum.inr 0 => Sum.inl 1
  | ⟨2, _⟩, Sum.inr 1 => Sum.inl 0

private theorem brauer22Fun_involutive (s : Fin 3) : Function.Involutive (brauer22Fun s) := by
  intro x; revert s x; decide

private theorem brauer22Fun_ne (s : Fin 3) (x : Fin 2 ⊕ Fin 2) : brauer22Fun s x ≠ x := by
  revert s x; decide

/-- The three $(2,2)$-Brauer diagrams `{1,2|3,4}`, `{1,3|2,4}`, `{1,4|2,3}` from Appendix D.1.1. -/
def brauer22 (s : Fin 3) : BrauerDiagramKL 2 2 :=
  TauCeti.PerfectMatching.ofInvolutive (brauer22Fun_involutive s) (brauer22Fun_ne s)

/-- Equivalence `Fin 3 ≃ BrauerDiagramKL 2 2` enumerating the basis of `B_2^2(2)`. -/
noncomputable def finThreeEquivBrauer22 : Fin 3 ≃ BrauerDiagramKL 2 2 :=
  Equiv.ofBijective brauer22 <| (Fintype.bijective_iff_injective_and_card brauer22).mpr
    ⟨fun s₁ s₂ h ↦ by
      have h0 := congrArg (fun β : BrauerDiagramKL 2 2 ↦ β.val (Sum.inl 0)) h
      simp only [brauer22, TauCeti.PerfectMatching.ofInvolutive_apply] at h0
      clear h; revert s₁ s₂ h0; decide,
     by rw [Fintype.card_fin, card_brauerDiagramKL_of_even (k := 2) (l := 2) ⟨2, rfl⟩]; decide⟩

private def enc2 (I : Fin 2 → Fin 2) : Fin 4 :=
  ⟨2 * (I 0).1 + (I 1).1, by omega⟩

private theorem enc2_inj : Function.Injective enc2 := fun I₁ I₂ h ↦ by
  have hv : 2 * (I₁ 0).1 + (I₁ 1).1 = 2 * (I₂ 0).1 + (I₂ 1).1 := congrArg Fin.val h
  have h0 : I₁ 0 = I₂ 0 := Fin.ext (by omega)
  have h1 : I₁ 1 = I₂ 1 := Fin.ext (by omega)
  ext r; fin_cases r <;> simp [h0, h1]

/-- Explicit `4 × 4` matrices from Appendix D.1.1. -/
def brauer22Mat (s : Fin 3) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
  let M : Fin 3 → Fin 4 → Fin 4 → ℝ :=
    ![![![1, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 1]],
      ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]]
  Matrix.of fun I J ↦ M s (enc2 I) (enc2 J)

private theorem pi_fin_two_eq {α : Type*} (f : Fin 2 → α) :
    ∃ a b : α, f = ![a, b] :=
  ⟨f 0, f 1, funext fun r ↦ by fin_cases r <;> rfl⟩

private theorem orthogonalDiagramMatrix_brauer22_eq (s : Fin 3) (I J : Fin 2 → Fin 2) :
    orthogonalDiagramMatrix 2 2 2 (brauer22 s) I J = brauer22Mat s I J := by
  rw [orthogonalDiagramMatrix_apply, brauer22Mat, Matrix.of_apply]
  have heq : ∀ x : Fin 2 ⊕ Fin 2, (brauer22 s).val x = brauer22Fun s x := fun x ↦
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ x
  simp_rw [heq]
  obtain ⟨i₀, i₁, rfl⟩ := pi_fin_two_eq I
  obtain ⟨j₀, j₁, rfl⟩ := pi_fin_two_eq J
  fin_cases s <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;>
    simp [enc2, brauer22Fun, Fin.forall_fin_two, Sum.forall]

theorem toTensorMatrix_orthogonalDiagramHom_brauer22 (s : Fin 3) :
    toTensorMatrix (Fin 2) 2 2 (orthogonalDiagramHom 2 2 2 (brauer22 s)).toLinearMap =
      brauer22Mat s := by
  rw [toTensorMatrix_orthogonalDiagramHom]
  exact Matrix.ext (orthogonalDiagramMatrix_brauer22_eq s)

/-- Parameterized `4 × 4` matrix form of any element of `End_{O(2)}((ℝ^2)^{⊗ 2})` from Appendix
D.1.1. -/
def endO2Tensor2Matrix (lam : Fin 3 → ℝ) : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
  let M : Fin 4 → Fin 4 → ℝ :=
    ![![lam 0 + lam 1 + lam 2, 0, 0, lam 0],
      ![0, lam 1, lam 2, 0],
      ![0, lam 2, lam 1, 0],
      ![lam 0, 0, 0, lam 0 + lam 1 + lam 2]]
  Matrix.of fun I J ↦ M (enc2 I) (enc2 J)

theorem sum_brauer22Mat_eq_endO2Tensor2Matrix (lam : Fin 3 → ℝ) :
    (∑ s : Fin 3, lam s • brauer22Mat s) = endO2Tensor2Matrix lam := by
  ext I J
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, brauer22Mat,
    endO2Tensor2Matrix, Matrix.of_apply]
  obtain ⟨i₀, i₁, rfl⟩ := pi_fin_two_eq I
  obtain ⟨j₀, j₁, rfl⟩ := pi_fin_two_eq J
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;>
    simp [enc2]

theorem orthogonalSpanningMap_two_two_two_bijective :
    Function.Bijective (orthogonalSpanningMap 2 2 2) :=
  orthogonalSpanningMap_bijective (by omega)

theorem finrank_end_o2_tensor2 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (orthogonalTensorRep 2 2) (orthogonalTensorRep 2 2)) = 3 := by
  simpa using finrank_intertwiningMap_orthogonal_of_even (n := 2) (k := 2) (l := 2)
    (by omega) ⟨2, rfl⟩

/-- Every $O(2)$-equivariant endomorphism of `(ℝ^2)^{⊗ 2}` has a unique `λ : Fin 3 → ℝ` matching
Appendix D.1.1. -/
theorem existsUnique_coeffs_end_o2_tensor2
    (F : Representation.IntertwiningMap (orthogonalTensorRep 2 2) (orthogonalTensorRep 2 2)) :
    ∃! lam : Fin 3 → ℝ, toTensorMatrix (Fin 2) 2 2 F.toLinearMap = endO2Tensor2Matrix lam := by
  obtain ⟨x, hx⟩ := orthogonalSpanningMap_two_two_two_bijective.2 F
  refine ⟨fun s ↦ x (brauer22 s), ?_, ?_⟩
  · rw [← hx, toTensorMatrix_orthogonalSpanningMap,
      ← finThreeEquivBrauer22.sum_comp
        (fun β ↦ x β • orthogonalDiagramMatrix 2 2 2 β)]
    have hsum : (∑ s : Fin 3, x (finThreeEquivBrauer22 s) •
          orthogonalDiagramMatrix 2 2 2 (finThreeEquivBrauer22 s)) =
        ∑ s : Fin 3, x (brauer22 s) • brauer22Mat s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [show finThreeEquivBrauer22 s = brauer22 s from rfl]
        exact congrArg (x (brauer22 s) • ·) (Matrix.ext (orthogonalDiagramMatrix_brauer22_eq s))
    rw [hsum]
    exact sum_brauer22Mat_eq_endO2Tensor2Matrix _
  · intro lam hlam
    ext s
    have hdiff := (toTensorMatrix_orthogonalSpanningMap 2 2 2 x).symm.trans
      ((congrArg (fun f : Representation.IntertwiningMap _ _ ↦
        toTensorMatrix (Fin 2) 2 2 f.toLinearMap) hx).trans hlam)
    rw [← sum_brauer22Mat_eq_endO2Tensor2Matrix lam] at hdiff
    have h0 : orthogonalSpanningMap 2 2 2
        ((brauerSpaceEquivFun 2 2 2).symm
          (fun β ↦ x β - lam (finThreeEquivBrauer22.symm β))) = 0 := by
      apply Representation.IntertwiningMap.ext
      apply (toTensorMatrix (Fin 2) 2 2).injective
      rw [(by rfl : (0 : Representation.IntertwiningMap
            (orthogonalTensorRep 2 2) (orthogonalTensorRep 2 2)).toLinearMap = 0),
        map_zero, toTensorMatrix_orthogonalSpanningMap]
      ext I J
      simp only [brauerSpaceEquivFun_symm_apply, sub_smul, Finset.sum_sub_distrib,
        Matrix.sub_apply, Matrix.zero_apply]
      have hx1 : (∑ β : BrauerDiagramKL 2 2,
          x β • orthogonalDiagramMatrix 2 2 2 β) I J =
          (∑ s : Fin 3, lam s • brauer22Mat s) I J := by
        simpa [Matrix.sum_apply] using congr_fun₂ hdiff I J
      have hx2 : (∑ β : BrauerDiagramKL 2 2,
          lam (finThreeEquivBrauer22.symm β) • orthogonalDiagramMatrix 2 2 2 β) I J =
          (∑ s : Fin 3, lam s • brauer22Mat s) I J := by
        rw [← finThreeEquivBrauer22.sum_comp
          (fun β ↦ lam (finThreeEquivBrauer22.symm β) • orthogonalDiagramMatrix 2 2 2 β)]
        have hsum : (∑ s : Fin 3, lam (finThreeEquivBrauer22.symm (finThreeEquivBrauer22 s)) •
              orthogonalDiagramMatrix 2 2 2 (finThreeEquivBrauer22 s)) =
            ∑ s : Fin 3, lam s • brauer22Mat s :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Equiv.symm_apply_apply, show finThreeEquivBrauer22 s = brauer22 s from rfl]
            exact congrArg (lam s • ·) (Matrix.ext (orthogonalDiagramMatrix_brauer22_eq s))
        rw [hsum]
      rw [hx1, hx2, sub_self]
    have hlin := congr_fun
      (orthogonalSpanningMap_two_two_two_bijective.1 (h0.trans (map_zero _).symm)) (brauer22 s)
    simp only [brauerSpaceEquivFun_symm_apply] at hlin
    change x (brauer22 s) - lam (finThreeEquivBrauer22.symm (finThreeEquivBrauer22 s)) = 0 at hlin
    rw [finThreeEquivBrauer22.symm_apply_apply] at hlin
    exact (sub_eq_zero.mp hlin).symm

theorem exists_intertwiningMap_o2_tensor2_of_coeffs (lam : Fin 3 → ℝ) :
    ∃ F : Representation.IntertwiningMap (orthogonalTensorRep 2 2) (orthogonalTensorRep 2 2),
      toTensorMatrix (Fin 2) 2 2 F.toLinearMap = endO2Tensor2Matrix lam := by
  refine ⟨∑ s : Fin 3, lam s • orthogonalDiagramHom 2 2 2 (brauer22 s), ?_⟩
  rw [Representation.IntertwiningMap.toLinearMap_sum, map_sum]
  simp_rw [Representation.IntertwiningMap.toLinearMap_smul, map_smul,
    toTensorMatrix_orthogonalDiagramHom_brauer22]
  exact sum_brauer22Mat_eq_endO2Tensor2Matrix lam

/-! ### D.1.2: A Basis of `End_{O(3)}((ℝ^3)^{⊗ 3})` -/

private def brauer33FinFun : Fin 15 → Fin 6 → Fin 6
  | ⟨0, _⟩ => ![3, 4, 5, 0, 1, 2]
  | ⟨1, _⟩ => ![4, 3, 5, 1, 0, 2]
  | ⟨2, _⟩ => ![4, 5, 3, 2, 0, 1]
  | ⟨3, _⟩ => ![3, 5, 4, 0, 2, 1]
  | ⟨4, _⟩ => ![5, 4, 3, 2, 1, 0]
  | ⟨5, _⟩ => ![5, 3, 4, 1, 2, 0]
  | ⟨6, _⟩ => ![1, 0, 5, 4, 3, 2]
  | ⟨7, _⟩ => ![3, 2, 1, 0, 5, 4]
  | ⟨8, _⟩ => ![2, 4, 0, 5, 1, 3]
  | ⟨9, _⟩ => ![5, 2, 1, 4, 3, 0]
  | ⟨10, _⟩ => ![1, 0, 3, 2, 5, 4]
  | ⟨11, _⟩ => ![2, 3, 0, 1, 5, 4]
  | ⟨12, _⟩ => ![2, 5, 0, 4, 3, 1]
  | ⟨13, _⟩ => ![4, 2, 1, 5, 0, 3]
  | ⟨14, _⟩ => ![1, 0, 4, 5, 2, 3]

private def brauer33Fun (s : Fin 15) (x : Fin 3 ⊕ Fin 3) : Fin 3 ⊕ Fin 3 :=
  finSumFinEquiv.symm (brauer33FinFun s (finSumFinEquiv x))

private theorem brauer33FinFun_involutive (s : Fin 15) (x : Fin 6) :
    brauer33FinFun s (brauer33FinFun s x) = x := by
  revert s x; decide

private theorem brauer33FinFun_ne (s : Fin 15) (x : Fin 6) :
    brauer33FinFun s x ≠ x := by
  revert s x; decide

private theorem brauer33Fun_involutive (s : Fin 15) : Function.Involutive (brauer33Fun s) := by
  intro x; simp [brauer33Fun, brauer33FinFun_involutive]

private theorem brauer33Fun_ne (s : Fin 15) (x : Fin 3 ⊕ Fin 3) : brauer33Fun s x ≠ x := by
  intro h; apply brauer33FinFun_ne s (finSumFinEquiv x)
  exact finSumFinEquiv.symm.injective (h.trans (finSumFinEquiv.symm_apply_apply x).symm)

/-- The fifteen $(3,3)$-Brauer diagrams from Appendix D.1.2, ordered to match
$\lambda_1, \dots, \lambda_{15}$. -/
def brauer33 (s : Fin 15) : BrauerDiagramKL 3 3 :=
  TauCeti.PerfectMatching.ofInvolutive (brauer33Fun_involutive s) (brauer33Fun_ne s)

/-- Equivalence `Fin 15 ≃ BrauerDiagramKL 3 3` enumerating the basis of `B_3^3(3)`. -/
noncomputable def finFifteenEquivBrauer33 : Fin 15 ≃ BrauerDiagramKL 3 3 :=
  Equiv.ofBijective brauer33 <| (Fintype.bijective_iff_injective_and_card brauer33).mpr
    ⟨fun s₁ s₂ h ↦ by
      have h0 : brauer33Fun s₁ = brauer33Fun s₂ := funext fun x ↦ by
        have hx := congrArg (fun β : BrauerDiagramKL 3 3 ↦ β.val x) h
        simpa only [brauer33, TauCeti.PerfectMatching.ofInvolutive_apply] using hx
      have hfin : brauer33FinFun s₁ = brauer33FinFun s₂ := funext fun k ↦ by
        have hx := congrFun h0 (finSumFinEquiv.symm k)
        simpa [brauer33Fun] using congrArg finSumFinEquiv hx
      clear h h0; revert s₁ s₂ hfin; decide,
     by rw [Fintype.card_fin, card_brauerDiagramKL_of_even (k := 3) (l := 3) ⟨3, rfl⟩]; decide⟩

private def enc3 (I : Fin 3 → Fin 3) : Fin 27 :=
  ⟨9 * (I 0).1 + 3 * (I 1).1 + (I 2).1, by omega⟩

/-- Exact index lists appearing in Appendix D.1.2, ordered 0-based as `0..14` for
`\lambda_1..\lambda_{15}` and rows/cols `0..26` for lexicographic triples `(1,1,1), …, (3,3,3)`. -/
def endO3R3Table (i j : Fin 27) : List (Fin 15) :=
  match i.1, j.1 with
  | 0, 0 | 13, 13 | 26, 26 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  | 0, 4 | 0, 8 | 13, 9 | 13, 17 | 26, 18 | 26, 22 => [7, 10, 11]
  | 0, 10 | 0, 20 | 13, 3 | 13, 23 | 26, 6 | 26, 16 => [8, 13, 14]
  | 0, 12 | 0, 24 | 13, 1 | 13, 25 | 26, 2 | 26, 14 => [6, 9, 12]
  | 1, 1 | 2, 2 | 12, 12 | 14, 14 | 24, 24 | 25, 25 => [0, 1, 6]
  | 1, 3 | 2, 6 | 12, 10 | 14, 16 | 24, 20 | 25, 23 => [3, 5, 14]
  | 1, 9 | 2, 18 | 12, 4 | 14, 22 | 24, 8 | 25, 17 => [2, 4, 10]
  | 1, 13 | 2, 26 | 12, 0 | 14, 26 | 24, 0 | 25, 13 => [6, 10, 14]
  | 1, 17 | 2, 22 | 12, 8 | 14, 18 | 24, 4 | 25, 9 => [10]
  | 1, 23 | 2, 16 | 12, 20 | 14, 6 | 24, 10 | 25, 3 => [14]
  | 1, 25 | 2, 14 | 12, 24 | 14, 2 | 24, 12 | 25, 1 => [6]
  | 3, 1 | 6, 2 | 10, 12 | 16, 14 | 20, 24 | 23, 25 => [2, 3, 12]
  | 3, 3 | 6, 6 | 10, 10 | 16, 16 | 20, 20 | 23, 23 => [0, 4, 8]
  | 3, 9 | 6, 18 | 10, 4 | 16, 22 | 20, 8 | 23, 17 => [1, 5, 11]
  | 3, 13 | 6, 26 | 10, 0 | 16, 26 | 20, 0 | 23, 13 => [8, 11, 12]
  | 3, 17 | 6, 22 | 10, 8 | 16, 18 | 20, 4 | 23, 9 => [11]
  | 3, 23 | 6, 16 | 10, 20 | 16, 6 | 20, 10 | 23, 3 => [8]
  | 3, 25 | 6, 14 | 10, 24 | 16, 2 | 20, 12 | 23, 1 => [12]
  | 4, 0 | 8, 0 | 9, 13 | 17, 13 | 18, 26 | 22, 26 => [7, 9, 13]
  | 4, 4 | 8, 8 | 9, 9 | 17, 17 | 18, 18 | 22, 22 => [0, 3, 7]
  | 4, 8 | 8, 4 | 9, 17 | 17, 9 | 18, 22 | 22, 18 => [7]
  | 4, 10 | 8, 20 | 9, 3 | 17, 23 | 18, 6 | 22, 16 => [1, 2, 13]
  | 4, 12 | 8, 24 | 9, 1 | 17, 25 | 18, 2 | 22, 14 => [4, 5, 9]
  | 4, 20 | 8, 10 | 9, 23 | 17, 3 | 18, 16 | 22, 6 => [13]
  | 4, 24 | 8, 12 | 9, 25 | 17, 1 | 18, 14 | 22, 2 => [9]
  | 5, 5 | 7, 7 | 11, 11 | 15, 15 | 19, 19 | 21, 21 => [0]
  | 5, 7 | 7, 5 | 11, 15 | 15, 11 | 19, 21 | 21, 19 => [3]
  | 5, 11 | 7, 19 | 11, 5 | 15, 21 | 19, 7 | 21, 15 => [1]
  | 5, 15 | 7, 21 | 11, 7 | 15, 19 | 19, 5 | 21, 11 => [5]
  | 5, 19 | 7, 11 | 11, 21 | 15, 5 | 19, 15 | 21, 7 => [2]
  | 5, 21 | 7, 15 | 11, 19 | 15, 7 | 19, 11 | 21, 5 => [4]
  | _, _ => []

/-- Parameterized `27 × 27` matrix form of Appendix D.1.2. -/
def endO3R3Tensor3Matrix (lam : Fin 15 → ℝ) :
    Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℝ :=
  Matrix.of fun I J ↦ lambdaSum lam (endO3R3Table (enc3 I) (enc3 J))

private def brauer33HitNat (s i j : ℕ) : Bool :=
  let i0 := i / 9; let i1 := (i / 3) % 3; let i2 := i % 3
  let j0 := j / 9; let j1 := (j / 3) % 3; let j2 := j % 3
  match s with
  | 0 => i0 == j0 && i1 == j1 && i2 == j2
  | 1 => i0 == j1 && i1 == j0 && i2 == j2
  | 2 => i0 == j1 && i1 == j2 && i2 == j0
  | 3 => i0 == j0 && i1 == j2 && i2 == j1
  | 4 => i0 == j2 && i1 == j1 && i2 == j0
  | 5 => i0 == j2 && i1 == j0 && i2 == j1
  | 6 => i0 == i1 && i2 == j2 && j0 == j1
  | 7 => i0 == j0 && i1 == i2 && j1 == j2
  | 8 => i0 == i2 && i1 == j1 && j0 == j2
  | 9 => i0 == j2 && i1 == i2 && j0 == j1
  | 10 => i0 == i1 && i2 == j0 && j1 == j2
  | 11 => i0 == i2 && i1 == j0 && j1 == j2
  | 12 => i0 == i2 && i1 == j2 && j0 == j1
  | 13 => i0 == j1 && i1 == i2 && j0 == j2
  | _ => i0 == i1 && i2 == j1 && j0 == j2

private def checkBrauer33All : Bool :=
  (List.finRange 27).all fun i ↦ (List.finRange 27).all fun j ↦
    ((List.finRange 15).filter (fun s ↦ brauer33HitNat s.1 i.1 j.1)) == endO3R3Table i j

private theorem checkBrauer33All_eq_true : checkBrauer33All = true := by decide

private theorem brauer33HitNat_table_eq (i j : Fin 27) :
    (List.finRange 15).filter (fun s ↦ brauer33HitNat s.1 i.1 j.1) = endO3R3Table i j := by
  have h1 := List.all_eq_true.mp checkBrauer33All_eq_true i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact beq_iff_eq.mp h2

private theorem orthogonalDiagramMatrix_brauer33_eq_ite (s : Fin 15) (I J : Fin 3 → Fin 3) :
    orthogonalDiagramMatrix 3 3 3 (brauer33 s) I J =
      if brauer33HitNat s.1 (enc3 I).1 (enc3 J).1 then 1 else 0 := by
  have hcoord : (enc3 I).1 / 9 = (I 0).1 ∧ ((enc3 I).1 / 3) % 3 = (I 1).1 ∧
      (enc3 I).1 % 3 = (I 2).1 ∧ (enc3 J).1 / 9 = (J 0).1 ∧
      ((enc3 J).1 / 3) % 3 = (J 1).1 ∧ (enc3 J).1 % 3 = (J 2).1 := by
    dsimp [enc3]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [orthogonalDiagramMatrix_apply]
  have hval : ∀ x : Fin 3 ⊕ Fin 3, (brauer33 s).val x = brauer33Fun s x := fun x ↦
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ x
  have hfin : (∀ v : Fin 3 ⊕ Fin 3,
      Sum.elim I J ((brauer33 s).val v) = Sum.elim I J v) ↔
      brauer33HitNat s.1 (enc3 I).1 (enc3 J).1 = true := by
    simp_rw [hval, brauer33Fun]
    rw [Sum.forall]
    simp only [Fin.forall_fin_succ, Fin.isValue]
    fin_cases s <;>
      simp [brauer33HitNat, brauer33FinFun, finSumFinEquiv, hcoord.1, hcoord.2.1, hcoord.2.2.1,
        hcoord.2.2.2.1, hcoord.2.2.2.2.1, hcoord.2.2.2.2.2, Fin.ext_iff] <;>
      tauto
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hfin.mp h1) h2
  · exact absurd (hfin.mpr h3) h1
  · rfl

theorem sum_brauer33Mat_eq_endO3R3Tensor3Matrix (lam : Fin 15 → ℝ) :
    (∑ s : Fin 15, lam s • orthogonalDiagramMatrix 3 3 3 (brauer33 s)) =
      endO3R3Tensor3Matrix lam := by
  ext I J
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, endO3R3Tensor3Matrix,
    Matrix.of_apply, orthogonalDiagramMatrix_brauer33_eq_ite, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq_lambdaSum (fun s : Fin 15 ↦ brauer33HitNat s.1 (enc3 I).1 (enc3 J).1) lam,
    brauer33HitNat_table_eq]

theorem orthogonalSpanningMap_three_three_three_bijective :
    Function.Bijective (orthogonalSpanningMap 3 3 3) :=
  orthogonalSpanningMap_bijective (by omega)

theorem finrank_end_o3_tensor3 :
    Module.finrank ℝ (Representation.IntertwiningMap
      (orthogonalTensorRep 3 3) (orthogonalTensorRep 3 3)) = 15 := by
  simpa using finrank_intertwiningMap_orthogonal_of_even (n := 3) (k := 3) (l := 3)
    (by omega) ⟨3, rfl⟩

theorem finrank_end_ambient_three_tensor3 :
    Module.finrank ℝ ((⨂[ℝ]^3 (Fin 3 → ℝ)) →ₗ[ℝ] (⨂[ℝ]^3 (Fin 3 → ℝ))) = 729 := by
  rw [(toTensorMatrix (Fin 3) 3 3).finrank_eq,
    Module.finrank_eq_card_basis (matrixUnitBasis (Fin 3 → Fin 3) (Fin 3 → Fin 3)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; norm_num

/-- Every $O(3)$-equivariant endomorphism of `(ℝ^3)^{⊗ 3}` has a unique `λ : Fin 15 → ℝ` matching
Appendix D.1.2. -/
theorem existsUnique_coeffs_end_o3_tensor3
    (F : Representation.IntertwiningMap (orthogonalTensorRep 3 3) (orthogonalTensorRep 3 3)) :
    ∃! lam : Fin 15 → ℝ,
      toTensorMatrix (Fin 3) 3 3 F.toLinearMap = endO3R3Tensor3Matrix lam := by
  obtain ⟨x, hx⟩ := orthogonalSpanningMap_three_three_three_bijective.2 F
  refine ⟨fun s ↦ x (brauer33 s), ?_, ?_⟩
  · rw [← hx, toTensorMatrix_orthogonalSpanningMap,
      ← finFifteenEquivBrauer33.sum_comp
        (fun β ↦ x β • orthogonalDiagramMatrix 3 3 3 β)]
    have hsum : (∑ s : Fin 15, x (finFifteenEquivBrauer33 s) •
          orthogonalDiagramMatrix 3 3 3 (finFifteenEquivBrauer33 s)) =
        ∑ s : Fin 15, x (brauer33 s) • orthogonalDiagramMatrix 3 3 3 (brauer33 s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [show finFifteenEquivBrauer33 s = brauer33 s from rfl]
    rw [hsum]
    exact sum_brauer33Mat_eq_endO3R3Tensor3Matrix _
  · intro lam hlam
    ext s
    have hdiff := (toTensorMatrix_orthogonalSpanningMap 3 3 3 x).symm.trans
      ((congrArg (fun f : Representation.IntertwiningMap _ _ ↦
        toTensorMatrix (Fin 3) 3 3 f.toLinearMap) hx).trans hlam)
    rw [← sum_brauer33Mat_eq_endO3R3Tensor3Matrix lam] at hdiff
    have h0 : orthogonalSpanningMap 3 3 3
        ((brauerSpaceEquivFun 3 3 3).symm
          (fun β ↦ x β - lam (finFifteenEquivBrauer33.symm β))) = 0 := by
      apply Representation.IntertwiningMap.ext
      apply (toTensorMatrix (Fin 3) 3 3).injective
      rw [(by rfl : (0 : Representation.IntertwiningMap
            (orthogonalTensorRep 3 3) (orthogonalTensorRep 3 3)).toLinearMap = 0),
        map_zero, toTensorMatrix_orthogonalSpanningMap]
      ext I J
      simp only [brauerSpaceEquivFun_symm_apply, sub_smul, Finset.sum_sub_distrib,
        Matrix.sub_apply, Matrix.zero_apply]
      have hx1 : (∑ β : BrauerDiagramKL 3 3,
          x β • orthogonalDiagramMatrix 3 3 3 β) I J =
          (∑ s : Fin 15, lam s • orthogonalDiagramMatrix 3 3 3 (brauer33 s)) I J := by
        simpa [Matrix.sum_apply] using congr_fun₂ hdiff I J
      have hx2 : (∑ β : BrauerDiagramKL 3 3,
          lam (finFifteenEquivBrauer33.symm β) • orthogonalDiagramMatrix 3 3 3 β) I J =
          (∑ s : Fin 15, lam s • orthogonalDiagramMatrix 3 3 3 (brauer33 s)) I J := by
        rw [← finFifteenEquivBrauer33.sum_comp
          (fun β ↦ lam (finFifteenEquivBrauer33.symm β) • orthogonalDiagramMatrix 3 3 3 β)]
        have hsum : (∑ s : Fin 15, lam (finFifteenEquivBrauer33.symm (finFifteenEquivBrauer33 s)) •
              orthogonalDiagramMatrix 3 3 3 (finFifteenEquivBrauer33 s)) =
            ∑ s : Fin 15, lam s • orthogonalDiagramMatrix 3 3 3 (brauer33 s) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Equiv.symm_apply_apply, show finFifteenEquivBrauer33 s = brauer33 s from rfl]
        rw [hsum]
      rw [hx1, hx2, sub_self]
    have hlin := congr_fun
      (orthogonalSpanningMap_three_three_three_bijective.1 (h0.trans (map_zero _).symm))
      (brauer33 s)
    simp only [brauerSpaceEquivFun_symm_apply] at hlin
    change x (brauer33 s) - lam (finFifteenEquivBrauer33.symm (finFifteenEquivBrauer33 s)) = 0
      at hlin
    rw [finFifteenEquivBrauer33.symm_apply_apply] at hlin
    exact (sub_eq_zero.mp hlin).symm

theorem exists_intertwiningMap_o3_tensor3_of_coeffs (lam : Fin 15 → ℝ) :
    ∃ F : Representation.IntertwiningMap (orthogonalTensorRep 3 3) (orthogonalTensorRep 3 3),
      toTensorMatrix (Fin 3) 3 3 F.toLinearMap = endO3R3Tensor3Matrix lam := by
  refine ⟨∑ s : Fin 15, lam s • orthogonalDiagramHom 3 3 3 (brauer33 s), ?_⟩
  rw [Representation.IntertwiningMap.toLinearMap_sum, map_sum]
  simp_rw [Representation.IntertwiningMap.toLinearMap_smul, map_smul,
    toTensorMatrix_orthogonalDiagramHom]
  exact sum_brauer33Mat_eq_endO3R3Tensor3Matrix lam

/-! ### D.2.1: A Spanning Set for `Hom_{Sp(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` -/

private def brauer31Fun : Fin 3 → (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3)
  | ⟨0, _⟩, Sum.inl 0 => Sum.inr 0
  | ⟨0, _⟩, Sum.inr 0 => Sum.inl 0
  | ⟨0, _⟩, Sum.inr 1 => Sum.inr 2
  | ⟨0, _⟩, Sum.inr 2 => Sum.inr 1
  | ⟨1, _⟩, Sum.inl 0 => Sum.inr 1
  | ⟨1, _⟩, Sum.inr 0 => Sum.inr 2
  | ⟨1, _⟩, Sum.inr 1 => Sum.inl 0
  | ⟨1, _⟩, Sum.inr 2 => Sum.inr 0
  | ⟨2, _⟩, Sum.inl 0 => Sum.inr 2
  | ⟨2, _⟩, Sum.inr 0 => Sum.inr 1
  | ⟨2, _⟩, Sum.inr 1 => Sum.inr 0
  | ⟨2, _⟩, Sum.inr 2 => Sum.inl 0

private theorem brauer31Fun_involutive (s : Fin 3) : Function.Involutive (brauer31Fun s) := by
  intro x; revert s x; decide

private theorem brauer31Fun_ne (s : Fin 3) (x : Fin 1 ⊕ Fin 3) : brauer31Fun s x ≠ x := by
  revert s x; decide

/-- The three $(3,1)$-Brauer diagrams from Appendix D.2.1. -/
def brauer31 (s : Fin 3) : BrauerDiagramKL 3 1 :=
  TauCeti.PerfectMatching.ofInvolutive (brauer31Fun_involutive s) (brauer31Fun_ne s)

/-- Equivalence `Fin 3 ≃ BrauerDiagramKL 3 1` enumerating the basis of `B_3^1(2)`. -/
noncomputable def finThreeEquivBrauer31 : Fin 3 ≃ BrauerDiagramKL 3 1 :=
  Equiv.ofBijective brauer31 <| (Fintype.bijective_iff_injective_and_card brauer31).mpr
    ⟨fun s₁ s₂ h ↦ by
      have h0 := congrArg (fun β : BrauerDiagramKL 3 1 ↦ β.val (Sum.inl 0)) h
      simp only [brauer31, TauCeti.PerfectMatching.ofInvolutive_apply] at h0
      clear h; revert s₁ s₂ h0; decide,
     by rw [Fintype.card_fin, card_brauerDiagramKL_of_even (k := 3) (l := 1) ⟨2, rfl⟩]; decide⟩

private def encSymp1 (a : Fin 1 ⊕ Fin 1) : Fin 2 :=
  match a with | Sum.inl 0 => 0 | Sum.inr 0 => 1

private def encSymp3 (J : Fin 3 → Fin 1 ⊕ Fin 1) : Fin 8 :=
  ⟨4 * (encSymp1 (J 0)).1 + 2 * (encSymp1 (J 1)).1 + (encSymp1 (J 2)).1, by omega⟩

private theorem pi_fin_one_eq {α : Type*} (f : Fin 1 → α) : ∃ a : α, f = ![a] :=
  ⟨f 0, funext fun r ↦ by fin_cases r; rfl⟩

private theorem pi_fin_three_eq {α : Type*} (f : Fin 3 → α) :
    ∃ a b c : α, f = ![a, b, c] :=
  ⟨f 0, f 1, f 2, funext fun r ↦ by fin_cases r <;> rfl⟩

private theorem sum_fin_one_eq (x : Fin 1 ⊕ Fin 1) :
    x = Sum.inl 0 ∨ x = Sum.inr 0 := by
  rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
  · left; exact congrArg Sum.inl (Fin.ext (by omega))
  · right; exact congrArg Sum.inr (Fin.ext (by omega))

/-- Explicit `2 × 8` spanning matrices for `Hom_{Sp(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` from Appendix D.2.1. -/
def brauer31SymplecticMat (s : Fin 3) :
    Matrix (Fin 1 → Fin 1 ⊕ Fin 1) (Fin 3 → Fin 1 ⊕ Fin 1) ℝ :=
  let M : Fin 3 → Fin 2 → Fin 8 → ℝ :=
    ![![![0, 1, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -1, 0]],
      ![![0, 1, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, -1, 0]],
      ![![0, 0, 1, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, -1, 0, 0]]]
  Matrix.of fun I J ↦ M s (encSymp1 (I 0)) (encSymp3 J)

private theorem brauer31_val (s : Fin 3) (x : Fin 1 ⊕ Fin 3) :
    (brauer31 s).val x = brauer31Fun s x :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ x

private theorem brauerUpperVertices_brauer31_zero :
    brauerUpperVertices (brauer31 0) = {Sum.inl 0, Sum.inr 1} := by
  ext x; rw [mem_brauerUpperVertices]
  simp only [brauer31_val, Finset.mem_insert, Finset.mem_singleton]
  rcases x with i | j
  · fin_cases i; simp [brauer31Fun, finSumFinEquiv]
  · fin_cases j <;> simp [brauer31Fun, finSumFinEquiv]

private theorem brauerUpperVertices_brauer31_one :
    brauerUpperVertices (brauer31 1) = {Sum.inl 0, Sum.inr 0} := by
  ext x; rw [mem_brauerUpperVertices]
  simp only [brauer31_val, Finset.mem_insert, Finset.mem_singleton]
  rcases x with i | j
  · fin_cases i; simp [brauer31Fun, finSumFinEquiv]
  · fin_cases j <;> simp [brauer31Fun, finSumFinEquiv]

private theorem brauerUpperVertices_brauer31_two :
    brauerUpperVertices (brauer31 2) = {Sum.inl 0, Sum.inr 0} := by
  ext x; rw [mem_brauerUpperVertices]
  simp only [brauer31_val, Finset.mem_insert, Finset.mem_singleton]
  rcases x with i | j
  · fin_cases i; simp [brauer31Fun, finSumFinEquiv]
  · fin_cases j <;> simp [brauer31Fun, finSumFinEquiv]

private theorem symplecticDiagramMatrix_brauer31_eq (s : Fin 3)
    (I : Fin 1 → Fin 1 ⊕ Fin 1) (J : Fin 3 → Fin 1 ⊕ Fin 1) :
    symplecticDiagramMatrix 1 3 1 (brauer31 s) I J = brauer31SymplecticMat s I J := by
  rw [symplecticDiagramMatrix_apply, brauer31SymplecticMat, Matrix.of_apply]
  obtain ⟨i0, rfl⟩ := pi_fin_one_eq I
  obtain ⟨j0, j1, j2, rfl⟩ := pi_fin_three_eq J
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> decide
  rcases hs with rfl | rfl | rfl
  · rw [brauerUpperVertices_brauer31_zero, Finset.prod_pair (by decide),
      brauer31_val, brauer31_val]
    rcases sum_fin_one_eq i0 with rfl | rfl <;>
      rcases sum_fin_one_eq j0 with rfl | rfl <;>
      rcases sum_fin_one_eq j1 with rfl | rfl <;>
      rcases sum_fin_one_eq j2 with rfl | rfl <;>
      simp [brauer31Fun, encSymp1, encSymp3]
  · rw [brauerUpperVertices_brauer31_one, Finset.prod_pair (by decide),
      brauer31_val, brauer31_val]
    rcases sum_fin_one_eq i0 with rfl | rfl <;>
      rcases sum_fin_one_eq j0 with rfl | rfl <;>
      rcases sum_fin_one_eq j1 with rfl | rfl <;>
      rcases sum_fin_one_eq j2 with rfl | rfl <;>
      simp [brauer31Fun, encSymp1, encSymp3]
  · rw [brauerUpperVertices_brauer31_two, Finset.prod_pair (by decide),
      brauer31_val, brauer31_val]
    rcases sum_fin_one_eq i0 with rfl | rfl <;>
      rcases sum_fin_one_eq j0 with rfl | rfl <;>
      rcases sum_fin_one_eq j1 with rfl | rfl <;>
      rcases sum_fin_one_eq j2 with rfl | rfl <;>
      simp [brauer31Fun, encSymp1, encSymp3]

theorem toTensorMatrix_symplecticDiagramHom_brauer31 (s : Fin 3) :
    toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1 (symplecticDiagramHom 1 3 1 (brauer31 s)).toLinearMap =
      brauer31SymplecticMat s := by
  rw [toTensorMatrix_symplecticDiagramHom]
  exact Matrix.ext (symplecticDiagramMatrix_brauer31_eq s)

/-- Parameterized `2 × 8` matrix form for `Hom_{Sp(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` in Appendix D.2.1. -/
def homSp2Tensor3To1Matrix (lam : Fin 3 → ℝ) :
    Matrix (Fin 1 → Fin 1 ⊕ Fin 1) (Fin 3 → Fin 1 ⊕ Fin 1) ℝ :=
  let M : Fin 2 → Fin 8 → ℝ :=
    ![![0, lam 0 + lam 1, -lam 0 + lam 2, 0, -lam 1 - lam 2, 0, 0, 0],
      ![0, 0, 0, lam 1 + lam 2, 0, lam 0 - lam 2, -lam 0 - lam 1, 0]]
  Matrix.of fun I J ↦ M (encSymp1 (I 0)) (encSymp3 J)

theorem sum_brauer31SymplecticMat_eq_homSp2 (lam : Fin 3 → ℝ) :
    (∑ s : Fin 3, lam s • brauer31SymplecticMat s) = homSp2Tensor3To1Matrix lam := by
  ext I J
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    brauer31SymplecticMat, homSp2Tensor3To1Matrix, Matrix.of_apply]
  obtain ⟨i0, rfl⟩ := pi_fin_one_eq I
  obtain ⟨j0, j1, j2, rfl⟩ := pi_fin_three_eq J
  rcases sum_fin_one_eq i0 with rfl | rfl <;>
    rcases sum_fin_one_eq j0 with rfl | rfl <;>
    rcases sum_fin_one_eq j1 with rfl | rfl <;>
    rcases sum_fin_one_eq j2 with rfl | rfl <;>
    simp [encSymp1, encSymp3, sub_eq_add_neg]

/-- Linear dependence `F_1 - F_2 + F_3 = 0` outside the Lehrer–Zhang regime (`l + k = 4 > 2 = 2m`).
-/
theorem symplecticDiagramMatrix_brauer31_linDep :
    symplecticDiagramMatrix 1 3 1 (brauer31 0) - symplecticDiagramMatrix 1 3 1 (brauer31 1) +
      symplecticDiagramMatrix 1 3 1 (brauer31 2) = 0 := by
  ext I J
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
    symplecticDiagramMatrix_brauer31_eq, brauer31SymplecticMat, Matrix.of_apply]
  generalize encSymp1 (I 0) = a
  generalize encSymp3 J = b
  fin_cases a <;> fin_cases b <;> norm_num

theorem not_injective_symplecticSpanningMap_one_three_one :
    ¬ Function.Injective (symplecticSpanningMap 1 3 1) := by
  intro hinj
  let x : BrauerSpace 3 1 2 := brauerDiagramBasis 3 1 2 (brauer31 0) -
    brauerDiagramBasis 3 1 2 (brauer31 1) + brauerDiagramBasis 3 1 2 (brauer31 2)
  have hx0 : symplecticSpanningMap 1 3 1 x = 0 := by
    apply Representation.IntertwiningMap.ext
    apply (toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1).injective
    have hzeroMap : (0 : Representation.IntertwiningMap
        (symplecticTensorRep 1 3) (symplecticTensorRep 1 1)).toLinearMap = 0 := rfl
    have haddMap : ∀ a b : Representation.IntertwiningMap
        (symplecticTensorRep 1 3) (symplecticTensorRep 1 1),
        (a + b).toLinearMap = a.toLinearMap + b.toLinearMap := fun _ _ ↦ rfl
    have hsubMap : ∀ a b : Representation.IntertwiningMap
        (symplecticTensorRep 1 3) (symplecticTensorRep 1 1),
        (a - b).toLinearMap = a.toLinearMap - b.toLinearMap := fun _ _ ↦ rfl
    rw [hzeroMap, map_zero, map_add, map_sub,
      symplecticSpanningMap_basis, symplecticSpanningMap_basis, symplecticSpanningMap_basis,
      haddMap, hsubMap, map_add, map_sub,
      toTensorMatrix_symplecticDiagramHom, toTensorMatrix_symplecticDiagramHom,
      toTensorMatrix_symplecticDiagramHom]
    exact symplecticDiagramMatrix_brauer31_linDep
  have hzero : x = 0 := hinj (hx0.trans (map_zero _).symm)
  have hval := congr_fun hzero (brauer31 0)
  have h01 : brauer31 0 ≠ brauer31 1 := fun h ↦ by
    have := finThreeEquivBrauer31.injective h; exact absurd this (by decide)
  have h02 : brauer31 0 ≠ brauer31 2 := fun h ↦ by
    have := finThreeEquivBrauer31.injective h; exact absurd this (by decide)
  have hval' : (brauerDiagramBasis 3 1 2 (brauer31 0) (brauer31 0) -
      brauerDiagramBasis 3 1 2 (brauer31 1) (brauer31 0) +
      brauerDiagramBasis 3 1 2 (brauer31 2) (brauer31 0) : ℝ) = 0 := hval
  simp [brauerDiagramBasis_apply, h01, h02] at hval'

theorem symplecticSpanningMap_one_three_one_surjective :
    Function.Surjective (symplecticSpanningMap 1 3 1) :=
  symplecticSpanningMap_surjective 1 3 1

theorem exists_coeffs_hom_sp2_tensor3_to_1
    (F : Representation.IntertwiningMap (symplecticTensorRep 1 3) (symplecticTensorRep 1 1)) :
    ∃ lam : Fin 3 → ℝ,
      toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1 F.toLinearMap = homSp2Tensor3To1Matrix lam := by
  obtain ⟨x, rfl⟩ := symplecticSpanningMap_one_three_one_surjective F
  refine ⟨fun s ↦ x (brauer31 s), ?_⟩
  rw [symplecticSpanningMap_apply, Representation.IntertwiningMap.toLinearMap_sum, map_sum]
  simp_rw [Representation.IntertwiningMap.toLinearMap_smul, map_smul,
    toTensorMatrix_symplecticDiagramHom]
  rw [← finThreeEquivBrauer31.sum_comp (fun β ↦ x β • symplecticDiagramMatrix 1 3 1 β)]
  have hsum : (∑ s : Fin 3, x (finThreeEquivBrauer31 s) •
        symplecticDiagramMatrix 1 3 1 (finThreeEquivBrauer31 s)) =
      ∑ s : Fin 3, x (brauer31 s) • brauer31SymplecticMat s :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [show finThreeEquivBrauer31 s = brauer31 s from rfl]
      exact congrArg (x (brauer31 s) • ·) (Matrix.ext (symplecticDiagramMatrix_brauer31_eq s))
  rw [hsum]
  exact sum_brauer31SymplecticMat_eq_homSp2 _

theorem finrank_hom_sp2_tensor3_to_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (symplecticTensorRep 1 3) (symplecticTensorRep 1 1)) = 2 := by
  let L : Representation.IntertwiningMap (symplecticTensorRep 1 3) (symplecticTensorRep 1 1) →ₗ[ℝ]
      Matrix (Fin 1 → Fin 1 ⊕ Fin 1) (Fin 3 → Fin 1 ⊕ Fin 1) ℝ :=
    (toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1).toLinearMap ∘ₗ
      (Submodule.subtype _ ∘ₗ (intertwiningMapLinearEquivHomSubmodule _ _).toLinearMap)
  have hL_apply : ∀ f, L f = toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1 f.toLinearMap := fun f ↦ by
    dsimp [L]; rw [coe_intertwiningMapLinearEquivHomSubmodule_apply]
  have hLinj : Function.Injective L := fun f g h ↦ by
    apply (intertwiningMapLinearEquivHomSubmodule _ _).injective
    apply Subtype.ext
    exact (toTensorMatrix (Fin 1 ⊕ Fin 1) 3 1).injective h
  let u₀ := brauer31SymplecticMat 0
  let u₁ := brauer31SymplecticMat 1
  let u : Fin 2 → Matrix (Fin 1 → Fin 1 ⊕ Fin 1) (Fin 3 → Fin 1 ⊕ Fin 1) ℝ := ![u₀, u₁]
  have hL0 : L (symplecticDiagramHom 1 3 1 (brauer31 0)) = u₀ := by
    rw [hL_apply, toTensorMatrix_symplecticDiagramHom_brauer31]
  have hL1 : L (symplecticDiagramHom 1 3 1 (brauer31 1)) = u₁ := by
    rw [hL_apply, toTensorMatrix_symplecticDiagramHom_brauer31]
  have hL2 : L (symplecticDiagramHom 1 3 1 (brauer31 2)) = u₁ - u₀ := by
    rw [hL_apply, toTensorMatrix_symplecticDiagramHom]
    ext a b
    have hab := congr_fun₂ symplecticDiagramMatrix_brauer31_linDep a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      symplecticDiagramMatrix_brauer31_eq] at hab ⊢
    dsimp [u₀, u₁]; linarith
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have e0 := congr_fun₂ hc (fun _ ↦ Sum.inl 0) ![Sum.inl 0, Sum.inr 0, Sum.inl 0]
    have e1 := congr_fun₂ hc (fun _ ↦ Sum.inl 0) ![Sum.inr 0, Sum.inl 0, Sum.inl 0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, u, u₀, u₁, brauer31SymplecticMat,
      Matrix.of_apply, encSymp1, encSymp3] at e0 e1
    norm_num at e0 e1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hspan : LinearMap.range L = Submodule.span ℝ (Set.range u) := by
    apply le_antisymm
    · rintro _ ⟨F, rfl⟩
      obtain ⟨lam, hlam⟩ := exists_coeffs_hom_sp2_tensor3_to_1 F
      rw [hL_apply, hlam, ← sum_brauer31SymplecticMat_eq_homSp2]
      have hcomb : (∑ s : Fin 3, lam s • brauer31SymplecticMat s) =
          (lam 0 - lam 2) • u 0 + (lam 1 + lam 2) • u 1 := by
        have hu2 : brauer31SymplecticMat 2 = u₁ - u₀ := by
          rw [← hL2, hL_apply, toTensorMatrix_symplecticDiagramHom_brauer31]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, u]
        change lam 0 • u₀ + lam 1 • u₁ + lam 2 • brauer31SymplecticMat 2 = _
        rw [hu2]; ext a b; simp; ring
      rw [hcomb]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨symplecticDiagramHom 1 3 1 (brauer31 0), hL0⟩
      · exact ⟨symplecticDiagramHom 1 3 1 (brauer31 1), hL1⟩
  rw [← L.finrank_range_of_inj hLinj, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### D.3.1: A Spanning Set for `End_{SO(3)}((ℝ^3)^{⊗ 3})` -/

theorem homLinearSubmodule_so3_tensor3_eq_o3 :
    homLinearSubmodule (specialOrthogonalTensorRep 3 3) (specialOrthogonalTensorRep 3 3) =
      homLinearSubmodule (orthogonalTensorRep 3 3) (orthogonalTensorRep 3 3) :=
  homLinearSubmodule_specialOrthogonal_eq_orthogonal (Or.inr (by decide))

theorem specialOrthogonalSpanningMap_three_three_three_bijective :
    Function.Bijective (specialOrthogonalSpanningMap 3 3 3) :=
  specialOrthogonalSpanningMap_bijective (Or.inr (by decide)) (by omega)

theorem finrank_end_so3_tensor3 :
    Module.finrank ℝ (Representation.IntertwiningMap
      (specialOrthogonalTensorRep 3 3) (specialOrthogonalTensorRep 3 3)) = 15 := by
  simpa using finrank_intertwiningMap_specialOrthogonal_of_even_promotion (n := 3) (k := 3) (l := 3)
    (Or.inr (by decide)) (by omega) ⟨3, rfl⟩

/-- Every $SO(3)$-equivariant endomorphism of `(ℝ^3)^{⊗ 3}` has the exact same unique matrix form
as `End_{O(3)}((ℝ^3)^{⊗ 3})` (Appendix D.3.1). -/
theorem existsUnique_coeffs_end_so3_tensor3
    (F : Representation.IntertwiningMap
      (specialOrthogonalTensorRep 3 3) (specialOrthogonalTensorRep 3 3)) :
    ∃! lam : Fin 15 → ℝ,
      toTensorMatrix (Fin 3) 3 3 F.toLinearMap = endO3R3Tensor3Matrix lam := by
  let e := specialOrthogonalIntertwiningEquivOrthogonal (n := 3) (k := 3) (l := 3)
    (Or.inr (by decide))
  have he : (e F).toLinearMap = F.toLinearMap :=
    toLinearMap_specialOrthogonalIntertwiningEquivOrthogonal (Or.inr (by decide)) F
  simpa [he] using existsUnique_coeffs_end_o3_tensor3 (e F)

/-! ### D.3.2: A Spanning Set for `Hom_{SO(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` -/

private def grood31FreeSet : Fin 6 → Finset (Fin 1 ⊕ Fin 3)
  | ⟨0, _⟩ => {Sum.inr 1, Sum.inr 2}
  | ⟨1, _⟩ => {Sum.inr 0, Sum.inr 2}
  | ⟨2, _⟩ => {Sum.inr 0, Sum.inr 1}
  | ⟨3, _⟩ => {Sum.inl 0, Sum.inr 2}
  | ⟨4, _⟩ => {Sum.inl 0, Sum.inr 1}
  | ⟨5, _⟩ => {Sum.inl 0, Sum.inr 0}

private def grood31Edge : Fin 6 → (Fin 1 ⊕ Fin 3) × (Fin 1 ⊕ Fin 3)
  | ⟨0, _⟩ => (Sum.inl 0, Sum.inr 0)
  | ⟨1, _⟩ => (Sum.inl 0, Sum.inr 1)
  | ⟨2, _⟩ => (Sum.inl 0, Sum.inr 2)
  | ⟨3, _⟩ => (Sum.inr 0, Sum.inr 1)
  | ⟨4, _⟩ => (Sum.inr 0, Sum.inr 2)
  | ⟨5, _⟩ => (Sum.inr 1, Sum.inr 2)

private def grood31ComplFun (s : Fin 6)
    (v : { x : Fin 1 ⊕ Fin 3 // x ∉ grood31FreeSet s }) :
    { x : Fin 1 ⊕ Fin 3 // x ∉ grood31FreeSet s } :=
  if h : v.1 = (grood31Edge s).1 then
    ⟨(grood31Edge s).2, by revert s; decide⟩
  else
    ⟨(grood31Edge s).1, by revert s; decide⟩

private theorem grood31ComplFun_involutive (s : Fin 6) :
    Function.Involutive (grood31ComplFun s) := by
  intro ⟨v, hv⟩; revert s v hv; decide

private theorem grood31ComplFun_ne (s : Fin 6)
    (v : { x : Fin 1 ⊕ Fin 3 // x ∉ grood31FreeSet s }) :
    grood31ComplFun s v ≠ v := by
  rcases v with ⟨v, hv⟩; revert s v hv; decide

/-- The six $(1+3)\backslash 2$-diagrams in `D_3^1(2)` from Appendix D.3.2. -/
def grood31_2 (s : Fin 6) : BrauerGroodDiagram 3 1 2 where
  freeVertices := grood31FreeSet s
  card_freeVertices := by revert s; decide
  matching :=
    TauCeti.PerfectMatching.ofInvolutive (grood31ComplFun_involutive s) (grood31ComplFun_ne s)

/-- Equivalence `Fin 6 ≃ BrauerGroodDiagram 3 1 2` enumerating the six Brauer–Grood diagrams of
`D_3^1(2)`. -/
noncomputable def finSixEquivBrauerGrood31_2 : Fin 6 ≃ BrauerGroodDiagram 3 1 2 :=
  Equiv.ofBijective grood31_2 <| (Fintype.bijective_iff_injective_and_card grood31_2).mpr
    ⟨fun s₁ s₂ h ↦ by
      have hf : grood31FreeSet s₁ = grood31FreeSet s₂ :=
        congrArg BrauerGroodDiagram.freeVertices h
      clear h; revert s₁ s₂ hf; decide,
     by
       rw [Fintype.card_fin, card_brauerGroodDiagram (k := 3) (l := 1) (n := 2) (by omega)
         (by decide)]
       decide⟩

theorem finrank_brauerGroodSpace_three_one_two :
    Module.finrank ℝ (BrauerGroodSpace 3 1 2) = 9 := by
  rw [finrank_brauerGroodSpace, card_brauerDiagramKL_of_even (k := 3) (l := 1) ⟨2, rfl⟩,
    card_brauerGroodDiagram (k := 3) (l := 1) (n := 2) (by omega) (by decide)]
  decide

private def enc2_3 (J : Fin 3 → Fin 2) : Fin 8 :=
  ⟨4 * (J 0).1 + 2 * (J 1).1 + (J 2).1, by omega⟩

/-- Explicit `2 × 8` matrices for the six Brauer–Grood diagrams in `D_3^1(2)` from Appendix
D.3.2. -/
def grood31_2Mat (s : Fin 6) : Matrix (Fin 1 → Fin 2) (Fin 3 → Fin 2) ℝ :=
  let M : Fin 6 → Fin 2 → Fin 8 → ℝ :=
    ![![![0, 1, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -1, 0]],
      ![![0, 1, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, -1, 0]],
      ![![0, 0, 1, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, -1, 0, 0]],
      ![![0, 1, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, -1, 0]],
      ![![0, 0, 1, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, -1, 0, 0]],
      ![![0, 0, 0, 0, 1, 0, 0, 1], ![-1, 0, 0, -1, 0, 0, 0, 0]]]
  Matrix.of fun I J ↦ M s (I 0) (enc2_3 J)

private def grood31FreeEmbFun : Fin 6 → Fin 2 → Fin 4
  | ⟨0, _⟩ => ![2, 3]
  | ⟨1, _⟩ => ![1, 3]
  | ⟨2, _⟩ => ![1, 2]
  | ⟨3, _⟩ => ![0, 3]
  | ⟨4, _⟩ => ![0, 2]
  | ⟨5, _⟩ => ![0, 1]

private theorem grood31_freeOrderEmb_eq (s : Fin 6) (r : Fin 2) :
    (grood31_2 s).freeOrderEmb r = grood31FreeEmbFun s r := by
  have h : grood31FreeEmbFun s = ⇑(grood31_2 s).freeOrderEmb := by
    rw [BrauerGroodDiagram.freeOrderEmb_def]
    refine Finset.orderEmbOfFin_unique (by simp [(grood31_2 s).card_freeVertices]) ?_ ?_
    · intro t
      rw [Finset.mem_map]
      refine ⟨finSumFinEquiv.symm (grood31FreeEmbFun s t), ?_,
        finSumFinEquiv.apply_symm_apply _⟩
      change finSumFinEquiv.symm (grood31FreeEmbFun s t) ∈ grood31FreeSet s
      revert s t; decide
    · intro a b hab; revert s a b hab; decide
  exact (congrFun h r).symm

private theorem grood31_matching_val (s : Fin 6)
    (v : { x : Fin 1 ⊕ Fin 3 // x ∉ (grood31_2 s).freeVertices }) :
    ((grood31_2 s).matching.val v).1 = (grood31ComplFun s v).1 := by
  have hv := TauCeti.PerfectMatching.ofInvolutive_apply
    (grood31ComplFun_involutive s) (grood31ComplFun_ne s) v
  exact congrArg Subtype.val hv

private theorem grood31Edge_mem_left (s : Fin 6) :
    (grood31Edge s).1 ∉ grood31FreeSet s := by revert s; decide

private theorem grood31Edge_ne (s : Fin 6) :
    (grood31Edge s).1 ≠ (grood31Edge s).2 := by revert s; decide

private theorem mem_not_grood31FreeSet_iff (s : Fin 6) (v : Fin 1 ⊕ Fin 3) :
    v ∉ grood31FreeSet s ↔ v = (grood31Edge s).1 ∨ v = (grood31Edge s).2 := by
  revert s v; decide

private theorem grood31_pair_iff (s : Fin 6) (I : Fin 1 → Fin 2) (J : Fin 3 → Fin 2) :
    (∀ (v : Fin 1 ⊕ Fin 3) (hv : v ∉ (grood31_2 s).freeVertices),
      Sum.elim I J ((grood31_2 s).matching.val ⟨v, hv⟩).1 = Sum.elim I J v) ↔
    Sum.elim I J (grood31Edge s).1 = Sum.elim I J (grood31Edge s).2 := by
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · have h1 := h (grood31Edge s).1 (grood31Edge_mem_left s)
    rw [grood31_matching_val] at h1
    dsimp only [grood31ComplFun] at h1
    split_ifs at h1
    · exact h1.symm
    · contradiction
  · rw [grood31_matching_val]
    dsimp only [grood31ComplFun]
    split_ifs with heq
    · dsimp only; rw [heq, h]
    · dsimp only; rw [((mem_not_grood31FreeSet_iff s v).mp hv).resolve_left heq, h]

private theorem groodDiagramMatrix_grood31_2_eq (s : Fin 6)
    (I : Fin 1 → Fin 2) (J : Fin 3 → Fin 2) :
    groodDiagramMatrix 2 3 1 (grood31_2 s) I J = grood31_2Mat s I J := by
  rw [groodDiagramMatrix_apply, grood31_2Mat, Matrix.of_apply]
  have htuple : (fun r : Fin 2 ↦
        Sum.elim I J (finSumFinEquiv.symm ((grood31_2 s).freeOrderEmb r))) =
      ![Sum.elim I J (finSumFinEquiv.symm (grood31FreeEmbFun s 0)),
        Sum.elim I J (finSumFinEquiv.symm (grood31FreeEmbFun s 1))] := by
    ext r; fin_cases r <;> simp [grood31_freeOrderEmb_eq]
  rw [htuple, groodSignFactor_fin_two]
  simp_rw [grood31_pair_iff]
  have hs0 : (finSumFinEquiv (m := 1) (n := 3)).symm 0 = Sum.inl 0 := by decide
  have hs1 : (finSumFinEquiv (m := 1) (n := 3)).symm 1 = Sum.inr 0 := by decide
  have hs2 : (finSumFinEquiv (m := 1) (n := 3)).symm 2 = Sum.inr 1 := by decide
  have hs3 : (finSumFinEquiv (m := 1) (n := 3)).symm 3 = Sum.inr 2 := by decide
  obtain ⟨i0, rfl⟩ := pi_fin_one_eq I
  obtain ⟨j0, j1, j2, rfl⟩ := pi_fin_three_eq J
  fin_cases s <;>
    simp only [grood31FreeEmbFun, grood31Edge, Matrix.cons_val_zero, Matrix.cons_val_one,
      hs0, hs1, hs2, hs3, Sum.elim_inl, Sum.elim_inr] <;>
    fin_cases i0 <;> fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [enc2_3]

theorem groodDiagramMatrix_grood31_2_eq_eval (s : Fin 6) :
    groodDiagramMatrix 2 3 1 (grood31_2 s) = grood31_2Mat s :=
  Matrix.ext (groodDiagramMatrix_grood31_2_eq s)

theorem toTensorMatrix_groodDiagramHom_grood31_2 (s : Fin 6) :
    toTensorMatrix (Fin 2) 3 1 (groodDiagramHom 2 3 1 (grood31_2 s)).toLinearMap =
      grood31_2Mat s := by
  rw [toTensorMatrix_groodDiagramHom, groodDiagramMatrix_grood31_2_eq_eval]

/-- Explicit `2 × 8` spanning matrices of `B_3^1(2)` over `O(2)` (used for the Brauer part of
`Hom_{SO(2)}((ℝ^2)^{⊗ 3}, ℝ^2)`). -/
def brauer31OrthogonalMat (s : Fin 3) : Matrix (Fin 1 → Fin 2) (Fin 3 → Fin 2) ℝ :=
  let M : Fin 3 → Fin 2 → Fin 8 → ℝ :=
    ![![![1, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1]],
      ![![1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1]],
      ![![1, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 1]]]
  Matrix.of fun I J ↦ M s (I 0) (enc2_3 J)

private theorem orthogonalDiagramMatrix_brauer31_eq (s : Fin 3)
    (I : Fin 1 → Fin 2) (J : Fin 3 → Fin 2) :
    orthogonalDiagramMatrix 2 3 1 (brauer31 s) I J = brauer31OrthogonalMat s I J := by
  rw [orthogonalDiagramMatrix_apply, brauer31OrthogonalMat, Matrix.of_apply]
  simp_rw [brauer31_val]
  obtain ⟨i0, rfl⟩ := pi_fin_one_eq I
  obtain ⟨j0, j1, j2, rfl⟩ := pi_fin_three_eq J
  fin_cases s <;> fin_cases i0 <;> fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [enc2_3, brauer31Fun, Sum.forall, Fin.forall_fin_succ]

theorem specialOrthogonalSpanningMap_two_three_one_surjective :
    Function.Surjective (specialOrthogonalSpanningMap 2 3 1) :=
  specialOrthogonalSpanningMap_surjective 2 3 1

/-- Every element of `Hom_{SO(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` is a real linear combination of the three
`(3,1)`-Brauer matrices and the six `(1+3)\2`-diagram matrices of Appendix D.3.2. -/
theorem exists_coeffs_hom_so2_tensor3_to_1
    (F : Representation.IntertwiningMap
      (specialOrthogonalTensorRep 2 3) (specialOrthogonalTensorRep 2 1)) :
    ∃ (μ : Fin 3 → ℝ) (ν : Fin 6 → ℝ),
      toTensorMatrix (Fin 2) 3 1 F.toLinearMap =
        (∑ s : Fin 3, μ s • brauer31OrthogonalMat s) +
          ∑ s : Fin 6, ν s • grood31_2Mat s := by
  obtain ⟨x, rfl⟩ := specialOrthogonalSpanningMap_two_three_one_surjective F
  refine ⟨fun s ↦ x (Sum.inl (brauer31 s)), fun s ↦ x (Sum.inr (grood31_2 s)), ?_⟩
  rw [toTensorMatrix_specialOrthogonalSpanningMap, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [← finThreeEquivBrauer31.sum_comp
      (fun β ↦ x (Sum.inl β) • orthogonalDiagramMatrix 2 3 1 β)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show finThreeEquivBrauer31 s = brauer31 s from rfl]
    exact congrArg (x (Sum.inl (brauer31 s)) • ·)
      (Matrix.ext (orthogonalDiagramMatrix_brauer31_eq s))
  · rw [← finSixEquivBrauerGrood31_2.sum_comp
      (fun α ↦ x (Sum.inr α) • groodDiagramMatrix 2 3 1 α)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show finSixEquivBrauerGrood31_2 s = grood31_2 s from rfl]
    exact congrArg (x (Sum.inr (grood31_2 s)) • ·) (groodDiagramMatrix_grood31_2_eq_eval s)

/-- Linear dependencies among the six Brauer–Grood matrices of Appendix D.3.2,
leaving `6`-dimensional `Hom_{SO(2)}((ℝ^2)^{⊗ 3}, ℝ^2)` inside `9`-dimensional `D_3^1(2)`. -/
theorem groodDiagramMatrix_grood31_2_linDeps :
    (groodDiagramMatrix 2 3 1 (grood31_2 0) =
        groodDiagramMatrix 2 3 1 (grood31_2 3) - groodDiagramMatrix 2 3 1 (grood31_2 4)) ∧
      (groodDiagramMatrix 2 3 1 (grood31_2 1) =
        groodDiagramMatrix 2 3 1 (grood31_2 3) - groodDiagramMatrix 2 3 1 (grood31_2 5)) ∧
      (groodDiagramMatrix 2 3 1 (grood31_2 2) =
        groodDiagramMatrix 2 3 1 (grood31_2 4) - groodDiagramMatrix 2 3 1 (grood31_2 5)) := by
  simp_rw [groodDiagramMatrix_grood31_2_eq_eval]
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext I J
      simp only [Matrix.sub_apply, grood31_2Mat, Matrix.of_apply]
      generalize I 0 = a; generalize enc2_3 J = b
      fin_cases a <;> fin_cases b <;> norm_num

theorem finrank_hom_so2_tensor3_to_1 :
    Module.finrank ℝ (Representation.IntertwiningMap
      (specialOrthogonalTensorRep 2 3) (specialOrthogonalTensorRep 2 1)) = 6 := by
  let L : Representation.IntertwiningMap
      (specialOrthogonalTensorRep 2 3) (specialOrthogonalTensorRep 2 1) →ₗ[ℝ]
      Matrix (Fin 1 → Fin 2) (Fin 3 → Fin 2) ℝ :=
    (toTensorMatrix (Fin 2) 3 1).toLinearMap ∘ₗ
      (Submodule.subtype _ ∘ₗ (intertwiningMapLinearEquivHomSubmodule _ _).toLinearMap)
  have hL_apply : ∀ f, L f = toTensorMatrix (Fin 2) 3 1 f.toLinearMap := fun f ↦ by
    dsimp [L]; rw [coe_intertwiningMapLinearEquivHomSubmodule_apply]
  have hLinj : Function.Injective L := fun f g h ↦
    (intertwiningMapLinearEquivHomSubmodule _ _).injective <|
      Subtype.ext ((toTensorMatrix (Fin 2) 3 1).injective h)
  let u : Fin 6 → Matrix (Fin 1 → Fin 2) (Fin 3 → Fin 2) ℝ :=
    ![brauer31OrthogonalMat 0, brauer31OrthogonalMat 1, brauer31OrthogonalMat 2,
      grood31_2Mat 3, grood31_2Mat 4, grood31_2Mat 5]
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hk : ∀ (i0 : Fin 2) (j0 j1 j2 : Fin 2),
        (∑ s : Fin 6, c s • u s) (fun _ ↦ i0) ![j0, j1, j2] = 0 := fun i0 j0 j1 j2 ↦
      congr_fun₂ hc (fun _ ↦ i0) ![j0, j1, j2]
    have h0 := hk 0 0 1 1
    have h1 := hk 0 1 0 1
    have h2 := hk 0 1 1 0
    have h3 := hk 1 0 1 1
    have h4 := hk 0 0 0 1
    have h5 := hk 0 0 1 0
    have h6 := hk 0 1 0 0
    simp only [Fin.sum_univ_six, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, u,
      brauer31OrthogonalMat, grood31_2Mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, enc2_3] at h0 h1 h2 h3 h4 h5 h6
    norm_num at h0 h1 h2 h3 h4 h5 h6
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    have hc4 : c 4 = 0 := by linarith
    have hc5 : c 5 = 0 := by linarith
    fin_cases i <;> assumption
  have hspan : LinearMap.range L = Submodule.span ℝ (Set.range u) := by
    apply le_antisymm
    · rintro _ ⟨F, rfl⟩
      obtain ⟨μ, ν, hF⟩ := exists_coeffs_hom_so2_tensor3_to_1 F
      rw [hL_apply, hF]
      have hg0 : grood31_2Mat 0 = u 3 - u 4 := by
        simpa [groodDiagramMatrix_grood31_2_eq_eval, u] using
          groodDiagramMatrix_grood31_2_linDeps.1
      have hg1 : grood31_2Mat 1 = u 3 - u 5 := by
        simpa [groodDiagramMatrix_grood31_2_eq_eval, u] using
          groodDiagramMatrix_grood31_2_linDeps.2.1
      have hg2 : grood31_2Mat 2 = u 4 - u 5 := by
        simpa [groodDiagramMatrix_grood31_2_eq_eval, u] using
          groodDiagramMatrix_grood31_2_linDeps.2.2
      have heq : (∑ s : Fin 3, μ s • brauer31OrthogonalMat s) +
            ∑ s : Fin 6, ν s • grood31_2Mat s =
          μ 0 • u 0 + μ 1 • u 1 + μ 2 • u 2 + (ν 0 + ν 1 + ν 3) • u 3 +
            (-ν 0 + ν 2 + ν 4) • u 4 + (-ν 1 - ν 2 + ν 5) • u 5 := by
        simp only [Fin.sum_univ_three, Fin.sum_univ_six, u]
        rw [hg0, hg1, hg2]
        ext a b; simp [u]; ring
      rw [heq]
      repeat first
        | apply Submodule.add_mem
        | exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨specialOrthogonalBrauerHom 2 3 1 (brauer31 0), ?_⟩
        rw [hL_apply, toTensorMatrix_specialOrthogonalBrauerHom]
        exact Matrix.ext (orthogonalDiagramMatrix_brauer31_eq 0)
      · refine ⟨specialOrthogonalBrauerHom 2 3 1 (brauer31 1), ?_⟩
        rw [hL_apply, toTensorMatrix_specialOrthogonalBrauerHom]
        exact Matrix.ext (orthogonalDiagramMatrix_brauer31_eq 1)
      · refine ⟨specialOrthogonalBrauerHom 2 3 1 (brauer31 2), ?_⟩
        rw [hL_apply, toTensorMatrix_specialOrthogonalBrauerHom]
        exact Matrix.ext (orthogonalDiagramMatrix_brauer31_eq 2)
      · refine ⟨groodDiagramHom 2 3 1 (grood31_2 3), ?_⟩
        rw [hL_apply]; exact toTensorMatrix_groodDiagramHom_grood31_2 3
      · refine ⟨groodDiagramHom 2 3 1 (grood31_2 4), ?_⟩
        rw [hL_apply]; exact toTensorMatrix_groodDiagramHom_grood31_2 4
      · refine ⟨groodDiagramHom 2 3 1 (grood31_2 5), ?_⟩
        rw [hL_apply]; exact toTensorMatrix_groodDiagramHom_grood31_2 5
  rw [← L.finrank_range_of_inj hLinj, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### D.4: Local Symmetry Example `Hom_{SO(3) × SO(3)}` -/

/-- Factor group tags `![SO(3), SO(3)]` for Appendix D.4. -/
abbrev localSymmetryExTags : Fin 2 → ClassicalFactorTag
  | ⟨0, _⟩ => .specialOrthogonal 3
  | ⟨1, _⟩ => .specialOrthogonal 3

/-- Input tensor exponents `![3, 1]` for Appendix D.4. -/
abbrev localSymmetryExK : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1

/-- Output tensor exponents `![3, 2]` for Appendix D.4. -/
abbrev localSymmetryExL : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2

/-- The unique `(2+1)\3`-diagram `grood12_3 : BrauerGroodDiagram 1 2 3` (Appendix D.4),
where all three vertices are unmatched and no edges appear. -/
def grood12_3 : BrauerGroodDiagram 1 2 3 where
  freeVertices := Finset.univ
  card_freeVertices := by decide
  matching :=
    TauCeti.PerfectMatching.mk (1 : Equiv.Perm { v : Fin 2 ⊕ Fin 1 // v ∉ Finset.univ })
      (fun x ↦ False.elim (x.2 (Finset.mem_univ _)))
      (fun x ↦ False.elim (x.2 (Finset.mem_univ _)))

private theorem grood12_3_freeVertices : grood12_3.freeVertices = Finset.univ := rfl

private theorem card_brauerGroodDiagram_one_two_three :
    Fintype.card (BrauerGroodDiagram 1 2 3) = 1 := by
  rw [card_brauerGroodDiagram (by omega) (by decide)]; decide

instance instUniqueBrauerGroodDiagramOneTwoThree : Unique (BrauerGroodDiagram 1 2 3) where
  default := grood12_3
  uniq α := by
    have hu : α.freeVertices = Finset.univ := Finset.eq_univ_of_card α.freeVertices <| by
      rw [α.card_freeVertices, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hfree : α.freeVertices = grood12_3.freeVertices := hu.trans grood12_3_freeVertices.symm
    exact BrauerGroodDiagram.ext hfree fun v hv ↦
      False.elim (hv (by rw [hu]; exact Finset.mem_univ v))

private theorem grood12_3_freeOrderEmb_eq (r : Fin 3) :
    grood12_3.freeOrderEmb r = finCongr (by omega) r := by
  have h : finCongr (by omega : 3 = 2 + 1) = ⇑grood12_3.freeOrderEmb := by
    rw [BrauerGroodDiagram.freeOrderEmb_def]
    refine Finset.orderEmbOfFin_unique (by simp [grood12_3.card_freeVertices])
      (fun t ↦ Finset.mem_map.mpr ⟨finSumFinEquiv.symm (finCongr (by omega) t),
        Finset.mem_univ _, finSumFinEquiv.apply_symm_apply _⟩)
      fun a b hab ↦ hab
  exact (congrFun h r).symm

theorem groodDiagramMatrix_grood12_3_eq (I : Fin 2 → Fin 3) (J : Fin 1 → Fin 3) :
    groodDiagramMatrix 3 1 2 grood12_3 I J = groodSignFactor ![I 0, I 1, J 0] := by
  rw [groodDiagramMatrix_apply]
  have hs0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have hs1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
  have hs2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
  have htuple : (fun r : Fin 3 ↦
        Sum.elim I J (finSumFinEquiv.symm (grood12_3.freeOrderEmb r))) =
      ![I 0, I 1, J 0] := by
    ext r; fin_cases r <;> simp [grood12_3_freeOrderEmb_eq, finCongr, hs0, hs1, hs2]
  have hpair : ∀ (v : Fin 2 ⊕ Fin 1) (hv : v ∉ grood12_3.freeVertices),
      Sum.elim I J (grood12_3.matching.val ⟨v, hv⟩).1 = Sum.elim I J v := fun v hv ↦
    False.elim (hv (by rw [grood12_3_freeVertices]; exact Finset.mem_univ v))
  rw [htuple, ite_eq_left_iff.mpr fun hbad ↦ absurd hpair hbad, mul_one]

/-- Enumeration `Fin 15 ≃ factorDiagramIndex (.specialOrthogonal 3) 3 3` matching the left
block of Appendix D.4. -/
noncomputable def finFifteenEquivFactorD33_3 :
    Fin 15 ≃ factorDiagramIndex (.specialOrthogonal 3) 3 3 :=
  finFifteenEquivBrauer33.trans
    { toFun := Sum.inl
      invFun := Sum.elim id fun α ↦
        (isEmpty_brauerGroodDiagram_of_parity (k := 3) (l := 3) (n := 3) (by decide)).elim α
      left_inv := fun _ ↦ rfl
      right_inv := fun d ↦ by
        rcases d with β | α
        · rfl
        · exact (isEmpty_brauerGroodDiagram_of_parity (k := 3) (l := 3) (n := 3)
            (by decide)).elim α }

/-- Enumeration `Fin 1 ≃ factorDiagramIndex (.specialOrthogonal 3) 1 2` matching the right block
of Appendix D.4. -/
def finOneEquivFactorD12_3 : Fin 1 ≃ factorDiagramIndex (.specialOrthogonal 3) 1 2 where
  toFun _ := Sum.inr grood12_3
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv d := by
    rcases d with β | α
    · exact (isEmpty_brauerDiagramKL_of_odd (k := 1) (l := 2) (by decide)).elim β
    · exact congrArg Sum.inr (Subsingleton.elim grood12_3 α)

/-- Enumeration of the `15` basis diagrams of `D_3^3(3) ⊗ D_1^2(3)` in Appendix D.4. -/
noncomputable def finFifteenEquivLocalSymmetryExBasis :
    Fin 15 ≃ ∀ r : Fin 2,
      factorDiagramIndex (localSymmetryExTags r) (localSymmetryExK r) (localSymmetryExL r) where
  toFun s r := match r with
    | ⟨0, _⟩ => finFifteenEquivFactorD33_3 s
    | ⟨1, _⟩ => finOneEquivFactorD12_3 0
  invFun d := finFifteenEquivFactorD33_3.symm (d 0)
  left_inv s := finFifteenEquivFactorD33_3.symm_apply_apply s
  right_inv d := funext fun r ↦ by
    fin_cases r
    · exact finFifteenEquivFactorD33_3.apply_symm_apply _
    · exact finOneEquivFactorD12_3.symm.injective (Subsingleton.elim _ _)

@[simp]
theorem finFifteenEquivLocalSymmetryExBasis_zero (s : Fin 15) :
    finFifteenEquivLocalSymmetryExBasis s 0 = Sum.inl (brauer33 s) := by rfl

@[simp]
theorem finFifteenEquivLocalSymmetryExBasis_one (s : Fin 15) :
    finFifteenEquivLocalSymmetryExBasis s 1 = Sum.inr grood12_3 := by rfl

/-- Explicit external-tensor isomorphism
`Hom_{SO(3)×SO(3)}((ℝ^3)^{⊗ 3} ⊠ ℝ^3, (ℝ^3)^{⊗ 3} ⊠ (ℝ^3)^{⊗ 2}) ≃ₗ[ℝ]
End_{SO(3)}((ℝ^3)^{⊗ 3}) ⊗ Hom_{SO(3)}(ℝ^3, (ℝ^3)^{⊗ 2})` from Appendix D.4. -/
noncomputable def localSymmetryEx_externalEquiv :
    Representation.IntertwiningMap
        (externalTensorRep fun r ↦
          factorTensorRep (localSymmetryExTags r) (localSymmetryExK r))
        (externalTensorRep fun r ↦
          factorTensorRep (localSymmetryExTags r) (localSymmetryExL r)) ≃ₗ[ℝ]
      ⨂[ℝ] r : Fin 2, Representation.IntertwiningMap
        (factorTensorRep (localSymmetryExTags r) (localSymmetryExK r))
        (factorTensorRep (localSymmetryExTags r) (localSymmetryExL r)) :=
  have : ∀ r : Fin 2, Module.Finite ℝ
      (⨂[ℝ]^(localSymmetryExK r) (factorIndex (localSymmetryExTags r) → ℝ)) := fun r ↦
    Module.Finite.of_basis
      (tensorStdBasis (factorIndex (localSymmetryExTags r)) (localSymmetryExK r))
  (externalTensorIntertwiningEquiv
    (fun r ↦ factorTensorRep (localSymmetryExTags r) (localSymmetryExK r))
    (fun r ↦ factorTensorRep (localSymmetryExTags r) (localSymmetryExL r))).symm

/-- Matrix of the `s`-th pure basis diagram tensor `(brauer33 s, grood12_3)` from
Appendix D.4 equals the Kronecker product `E_{brauer33 s} ⊗ₖ H_{grood12_3}`. -/
theorem toLocalTensorMatrix_localSymmetryEx_tprod (s : Fin 15)
    (i₀ : Fin 3 → Fin 3) (i₁ : Fin 2 → Fin 3) (j₀ : Fin 3 → Fin 3) (j₁ : Fin 1 → Fin 3) :
    toLocalTensorMatrix localSymmetryExTags localSymmetryExK localSymmetryExL
        (localSymmetrySpanningMap localSymmetryExTags localSymmetryExK localSymmetryExL
          (PiTensorProduct.tprod ℝ fun r ↦
            factorDiagramBasis (localSymmetryExTags r) (localSymmetryExK r)
              (localSymmetryExL r) (finFifteenEquivLocalSymmetryExBasis s r))).toLinearMap
        (Fin.cases i₀ (Fin.cases i₁ finZeroElim))
        (Fin.cases j₀ (Fin.cases j₁ finZeroElim)) =
      Matrix.kroneckerMap (· * ·)
        (orthogonalDiagramMatrix 3 3 3 (brauer33 s))
        (groodDiagramMatrix 3 1 2 grood12_3) (i₀, i₁) (j₀, j₁) := by
  rw [toLocalTensorMatrix_localSymmetrySpanningMap_tprod, matrixPiKronecker_finTwo,
    finFifteenEquivLocalSymmetryExBasis_zero, finFifteenEquivLocalSymmetryExBasis_one,
    factorDiagramMatrix_specialOrthogonal_inl, factorDiagramMatrix_specialOrthogonal_inr]

private theorem factorSpanningMap_specialOrthogonal_one_two_three_bijective :
    Function.Bijective (factorSpanningMap (.specialOrthogonal 3) 1 2) := by
  refine ⟨?_, factorSpanningMap_surjective (.specialOrthogonal 3) 1 2⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  let b := factorDiagramBasis (.specialOrthogonal 3) 1 2
  have : IsEmpty (BrauerDiagramKL 1 2) :=
    isEmpty_brauerDiagramKL_of_odd (k := 1) (l := 2) (by decide)
  have hsub : z = b.repr z (Sum.inr grood12_3) • b (Sum.inr grood12_3) := by
    conv_lhs => rw [← b.sum_repr z]
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    exact Finset.sum_eq_single grood12_3
      (fun α _ hne ↦ absurd (Subsingleton.elim α grood12_3) hne)
      (fun hmem ↦ absurd (Finset.mem_univ grood12_3) hmem)
  rw [hsub, map_smul, factorSpanningMap_basis] at hz
  have hmat := congrArg (fun f : Representation.IntertwiningMap _ _ ↦
      toTensorMatrix (Fin 3) 1 2 f.toLinearMap) hz
  rw [Representation.IntertwiningMap.toLinearMap_smul,
    (by rfl : (0 : Representation.IntertwiningMap _ _).toLinearMap = 0), map_smul,
    map_zero, toTensorMatrix_factorDiagramHom (.specialOrthogonal 3) 1 2 (Sum.inr grood12_3),
    factorDiagramMatrix_specialOrthogonal_inr] at hmat
  have hcoeff := (smul_eq_zero.mp hmat).resolve_right (groodDiagramMatrix_ne_zero (by omega) _)
  rw [hsub, hcoeff, zero_smul]

/-- **Appendix D.4 bijectivity theorem**:
`Ψ_{3,3}^3 ⊗ Ψ_{1,3}^2 : D_3^3(3) ⊗ D_1^2(3) → Hom_{SO(3)×SO(3)}(...)` is a linear isomorphism,
even though factor `1` (`k = 1, l = 2, n = 3`) lies outside the `O(3)` automatic-promotion regime.
-/
theorem localSymmetryEx_bijective :
    Function.Bijective
      (localSymmetrySpanningMap localSymmetryExTags localSymmetryExK localSymmetryExL) := by
  refine localSymmetrySpanningMap_bijective_of_factors _ _ _ fun r ↦ ?_
  fin_cases r
  · exact factorSpanningMap_bijective_of_isBasisRange
      ((ClassicalFactorTag.isBasisRange_specialOrthogonal 3 3 3).mpr
        ⟨Or.inr (by decide), by decide⟩)
  · exact factorSpanningMap_specialOrthogonal_one_two_three_bijective

theorem finrank_localSymmetryEx_hom :
    Module.finrank ℝ (Representation.IntertwiningMap
      (externalTensorRep fun r ↦
        factorTensorRep (localSymmetryExTags r) (localSymmetryExK r))
      (externalTensorRep fun r ↦
        factorTensorRep (localSymmetryExTags r) (localSymmetryExL r))) = 15 := by
  have heq := LinearEquiv.ofBijective
    (localSymmetrySpanningMap localSymmetryExTags localSymmetryExK localSymmetryExL)
    localSymmetryEx_bijective
  rw [← heq.finrank_eq]
  let b := Basis.piTensorProduct fun r : Fin 2 ↦
    factorDiagramBasis (localSymmetryExTags r) (localSymmetryExK r) (localSymmetryExL r)
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi, Fin.prod_univ_two]
  have h0 : Fintype.card
      (factorDiagramIndex (localSymmetryExTags 0) (localSymmetryExK 0) (localSymmetryExL 0)) =
      15 := by
    rw [← Fintype.card_congr finFifteenEquivFactorD33_3, Fintype.card_fin]
  have h1 : Fintype.card
      (factorDiagramIndex (localSymmetryExTags 1) (localSymmetryExK 1) (localSymmetryExL 1)) =
      1 := by
    rw [← Fintype.card_congr finOneEquivFactorD12_3, Fintype.card_fin]
  rw [h0, h1, mul_one]

end Papers.arxiv_2212_08630
