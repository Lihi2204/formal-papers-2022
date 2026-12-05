module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.CotangentSuper
public import Papers.arxiv_2212_14495.IsomorphismClassification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Cotangent Superalgebra Homology (`wt = -5`), Remark 3.1, and Sparse Certificate Engine

Computes the weighted super Chevalley–Eilenberg homology groups (`kerDim` and `betti`) of the
16-dimensional cotangent Lie superalgebra `cotangentSuper` across the six adapted Engel-like
families at primary weight `-5` (`engel-like-w3.tex`, Section 3, Remark 3.1,
`DualEngel-wt5kk1..6.pdf`):

1. Normalization isomorphisms (`type3NormIso`, `type5ZeroIso`, `type6ZeroIso`) and a shared
   sparse polynomial-matrix boundary certificate engine (`triangular_of_checks`).
2. Exact `wt = -5` (`KerD` and `Bett`) over any field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`
   for all six families (`Type 1` through `Type 6`), proving the 3-class separation
   `{Type 1}`, `{Type 2, Type 3, Type 4}`, `{Type 5, Type 6}`
   (`cotangent_wtNeg5_three_classes`).
3. Complete Remark 3.1 degenerate branch analysis for `Type 1` (`m = 2, 3`) and `Type 4`
   (`m = 2`), with Case 1 refutations of the specialized Gröbner-basis claims in Remark 3.1.

Weight `-6` (`Table 2`) results and joint non-vacuity live in `CotangentHomologyWt6.lean`.
All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

/-! ### Normalization Isomorphisms for Types 3, 5, and 6 -/

section Normalizations
variable {K : Type*} [Field K]

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := fun i ↦ by fin_cases i <;> assumption

private def upperDiagTgt (a b c d e : K) (v : Fin 4 → K) : Fin 4 → K :=
  ![a * v 0 + b * v 1, c * v 1, d * v 2, e * v 3]

private noncomputable def upperDiagEquiv {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi)
    (hc₂ : c₂.IsJacobi) (a b p d e : K) (ha : a ≠ 0) (hp : p ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h01 : ∀ k, (a * p) * c₂.c12 k = upperDiagTgt a b p d e c₁.c12 k)
    (h02 : ∀ k, (a * d) * c₂.c13 k = upperDiagTgt a b p d e c₁.c13 k)
    (h03 : ∀ k, (a * e) * c₂.c14 k = upperDiagTgt a b p d e c₁.c14 k)
    (h12 : ∀ k, (b * d) * c₂.c13 k + (p * d) * c₂.c23 k = upperDiagTgt a b p d e c₁.c23 k)
    (h13 : ∀ k, (b * e) * c₂.c14 k + (p * e) * c₂.c24 k = upperDiagTgt a b p d e c₁.c24 k)
    (h23 : ∀ k, (d * e) * c₂.c34 k = upperDiagTgt a b p d e c₁.c34 k) :
    Lie4 c₂ hc₂ ≃ₗ⁅K⁆ Lie4 c₁ hc₁ := by
  let cols : Fin 4 → Fin 4 → K := ![![a, 0, 0, 0], ![b, p, 0, 0], ![0, 0, d, 0], ![0, 0, 0, e]]
  let M : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of ![![a, b, 0, 0], ![0, p, 0, 0], ![0, 0, d, 0], ![0, 0, 0, e]]
  have hd' : M.det = a * p * d * e := by
    rw [Matrix.det_fin_four]; simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]; ring
  have hdet : IsUnit M.det := hd' ▸ isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hp) hd) he)
  have hmv (v : Fin 4 → K) : M.mulVec v = upperDiagTgt a b p d e v := by
    ext i; fin_cases i <;> simp [M, upperDiagTgt, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hmv' (i : Fin 4) : M.mulVec (stdVec i) = cols i := by
    ext k; revert i; revert k; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [M, cols, Matrix.mulVec, dotProduct, stdVec_apply]
  have hbr : c₁.basisBracket 0 1 = c₁.c12 ∧ c₁.basisBracket 0 2 = c₁.c13 ∧
      c₁.basisBracket 0 3 = c₁.c14 ∧ c₁.basisBracket 1 2 = c₁.c23 ∧
      c₁.basisBracket 1 3 = c₁.c24 ∧ c₁.basisBracket 2 3 = c₁.c34 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine (Lie4.equivOfMatrix hc₁ hc₂ M hdet fun i j hij ↦ by
    ext k; rw [StructConst4.bracket_apply, hmv' i, hmv' j, hmv]; revert hij; revert j; revert i
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> intro hij <;>
      first
      | exact absurd hij (by decide)
      | { simp only [cols, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hbr.1, hbr.2.1, hbr.2.2.1,
            hbr.2.2.2.1, hbr.2.2.2.2.1, hbr.2.2.2.2.2]
          first
          | { rw [← h01 k]; ring } | { rw [← h02 k]; ring } | { rw [← h03 k]; ring }
          | { rw [← h12 k]; ring } | { rw [← h13 k]; ring } | { rw [← h23 k]; ring } }).symm

/-- Normalizes `Type3Lie c142 c143 c144 c244 hc144` (`c144 ≠ 0`) to
`Type3Lie (c142 / c144 ^ 3) (c143 / c144 ^ 2) 1 0 one_ne_zero`. -/
noncomputable def type3NormIso (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) :
    Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆
      Type3Lie (c142 / c144 ^ 3) (c143 / c144 ^ 2) 1 0 one_ne_zero := by
  refine upperDiagEquiv _ _ (1 / c144) (-c244 / c144) 1 (1 / c144) (1 / c144 ^ 2)
    (div_ne_zero one_ne_zero hc144) one_ne_zero (div_ne_zero one_ne_zero hc144)
    (div_ne_zero one_ne_zero (pow_ne_zero 2 hc144)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp only [upperDiagTgt, stdVec_apply, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, type3Struct_c12, type3Struct_c13,
      type3Struct_c14, type3Struct_c23, type3Struct_c24, type3Struct_c34] <;> field_simp <;> ring

private noncomputable def type5ZeroIso (c142 c143 c234 : K) :
    Type5Lie c142 c143 c234 ≃ₗ⁅K⁆ Type5Lie c142 c143 0 := by
  refine upperDiagEquiv _ _ (1 : K) (-c234) 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp only [upperDiagTgt, stdVec_apply, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, type5Struct_c12, type5Struct_c13,
      type5Struct_c14, type5Struct_c23, type5Struct_c24, type5Struct_c34] <;> ring

private noncomputable def type6ZeroIso (c143 c231 c234 c344 : K) :
    Type6Lie c143 c231 c234 c344 ≃ₗ⁅K⁆ Type6Lie c143 (c231 + c344 * c234) 0 c344 := by
  refine upperDiagEquiv _ _ (1 : K) (-c234) 1 1 1
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp only [upperDiagTgt, stdVec_apply, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, type6Struct_c12, type6Struct_c13,
      type6Struct_c14, type6Struct_c23, type6Struct_c24, type6Struct_c34] <;> ring

end Normalizations

/-! ### Fast Sparse Boundary Evaluator for `cotangentSuper` -/

section ComputableBoundary

/-- Swap positions `k` and `k'` in a tuple `v : Fin m → Fin 16`. -/
@[expose] def swapFn {m : ℕ} (k k' : Fin m) (v : Fin m → Fin 16) : Fin m → Fin 16 :=
  fun i ↦ if i = k then v k' else if i = k' then v k else v i
/-- One adjacent bubble-sort transposition on a signed tuple `(v, sgn)`. -/
@[expose] def sortStep {m : ℕ} (k : Fin m) (hk : k.1 + 1 < m) (p : (Fin m → Fin 16) × ℤ) :
    (Fin m → Fin 16) × ℤ := let k' : Fin m := ⟨k.1 + 1, hk⟩
  if p.1 k' < p.1 k then
    (swapFn k k' p.1, p.2 * chainSwapSign (cotangentDeg (p.1 k)) (cotangentDeg (p.1 k'))) else p
private abbrev sortWord1 (v : Fin 1 → Fin 16) : Option ((Fin 1 → Fin 16) × ℤ) := some (v, 1)
/-- Canonical signed sorter for length-2 cotangent super-words (`none` if repeated even). -/
@[expose] def sortWord2 (v : Fin 2 → Fin 16) : Option ((Fin 2 → Fin 16) × ℤ) :=
  if HasEvenRepeat cotangentDeg v then none else some (sortStep 0 (by decide) (v, 1))
private abbrev sortWord3 (v : Fin 3 → Fin 16) : Option ((Fin 3 → Fin 16) × ℤ) :=
  if HasEvenRepeat cotangentDeg v then none
  else some (sortStep 0 (by decide) (sortStep 1 (by decide) (sortStep 0 (by decide) (v, 1))))
/-- Coordinate evaluation of a sorted signed word `(v', sgn)` at target word `y`. -/
def evalSorted {K : Type*} [CommRing K] {m : ℕ} (res : Option ((Fin m → Fin 16) × ℤ))
    (y : Fin m → Fin 16) : K :=
  match res with | none => 0 | some (v', sgn) => if v' = y then (sgn : K) else 0
private lemma cotangentSuper_deg_eq {K : Type*} [Field K] (c : StructConst4 K)
    (hc : c.IsJacobi) : (cotangentSuper c hc).deg = cotangentDeg := funext (cotangentSuper_deg c hc)

section WordEvalProofs
variable {K : Type*} [Field K]

private lemma chainSwapSign_sq_int (a b : ℤ) : chainSwapSign a b * chainSwapSign a b = 1 := by
  rw [chainSwapSign_eq_neg_one_pow, ← pow_add, ← two_mul, pow_mul]; norm_num
private lemma swapFn_eq_comp {m : ℕ} {k k' : Fin m} (_ : k ≠ k') (v : Fin m → Fin 16) :
    swapFn k k' v = v ∘ Equiv.swap k k' := by
  ext i; dsimp [swapFn]; split_ifs with h1 h2 <;>
    first | (subst h1; simp) | (subst h2; simp) | rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
private lemma succ_ne' {m : ℕ} (k : Fin m) (hk : k.1 + 1 < m) : (⟨k.1 + 1, hk⟩ : Fin m) ≠ k :=
  fun e ↦ by have h := congrArg Fin.val e; dsimp at h; omega
private lemma sortStep_fst {m : ℕ} (k : Fin m) (hk : k.1 + 1 < m) (p : (Fin m → Fin 16) × ℤ) :
    (sortStep k hk p).1 k = min (p.1 k) (p.1 ⟨k.1 + 1, hk⟩) ∧ (sortStep k hk p).1 ⟨k.1 + 1, hk⟩ =
    max (p.1 k) (p.1 ⟨k.1 + 1, hk⟩) ∧ ∀ i, i ≠ k → i ≠ ⟨k.1 + 1, hk⟩ →
    (sortStep k hk p).1 i = p.1 i := by
  have hne := succ_ne' k hk; dsimp only [sortStep]; split_ifs with h
  · exact ⟨by simp [swapFn, min_eq_right (le_of_lt h)],
      by simp [swapFn, hne, max_eq_left (le_of_lt h)], fun i h1 h2 ↦ by simp [swapFn, h1, h2]⟩
  · have h' := not_lt.mp h; exact ⟨(min_eq_left h').symm, (max_eq_right h').symm, fun _ _ _ ↦ rfl⟩
private lemma wordEval_congr (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ} {u₁ u₂ :
    Fin m → Fin 16} (h : u₁ = u₂) (hu₁ : ∑ r, (cotangentSuper c hc).deg (u₁ r) = w) : ∃ hu₂ :
    ∑ r, (cotangentSuper c hc).deg (u₂ r) = w, wordEval (cotangentSuper c hc) u₁ hu₁ =
    wordEval (cotangentSuper c hc) u₂ hu₂ := by subst h; exact ⟨hu₁, rfl⟩
private lemma wordEval_valid_apply (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ}
    (v : Fin m → Fin 16) (hval : IsValidWord (cotangentSuper c hc).deg v) (hv : ∑ r,
    (cotangentSuper c hc).deg (v r) = w) (y : SuperWord (cotangentSuper c hc).deg m w) :
    wordEval (cotangentSuper c hc) v hv y = if v = y.1 then 1 else 0 := by
  let vs : SuperWord (cotangentSuper c hc).deg m w := ⟨v, hval, hv⟩
  change wordEval (cotangentSuper c hc) vs.1 vs.2.2 y = _; rw [wordEval_superWord, Pi.single_apply]
  by_cases h0 : v = y.1
  · simp [h0, show vs = y from Subtype.ext h0]
  · simp [h0, show y ≠ vs from fun h ↦ h0 (congrArg Subtype.val h).symm]
private lemma hasEvenRepeat_comp_swap {m : ℕ} {v : Fin m → Fin 16} (a b : Fin m) :
    HasEvenRepeat cotangentDeg (v ∘ Equiv.swap a b) ↔ HasEvenRepeat cotangentDeg v := by
  have hk : ∀ (u : Fin m → Fin 16) (τ : Equiv.Perm (Fin m)),
      HasEvenRepeat cotangentDeg u → HasEvenRepeat cotangentDeg (u ∘ τ) := by
    rintro u τ ⟨i, j, hij, heq, hpar⟩
    rcases lt_or_gt_of_ne (τ.symm.injective.ne hij.ne) with hlt | hlt
    · exact ⟨τ.symm i, τ.symm j, hlt, by simpa using heq, by simpa using hpar⟩
    · exact ⟨τ.symm j, τ.symm i, hlt, by simpa using heq.symm, by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]; rw [← heq]; exact hpar⟩
  exact ⟨fun h ↦ (show (v ∘ Equiv.swap a b) ∘ (Equiv.swap a b).symm = v by ext i; simp) ▸
    hk _ _ h, hk v (Equiv.swap a b)⟩
private lemma wordEval_sortStep (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ} (k : Fin m)
    (hk : k.1 + 1 < m) (p : (Fin m → Fin 16) × ℤ) (hv : ∑ r, (cotangentSuper c hc).deg (p.1 r) =
    w) (hno : ¬ HasEvenRepeat cotangentDeg p.1) : ∃ hv' : ∑ r, (cotangentSuper c hc).deg
    ((sortStep k hk p).1 r) = w, ¬ HasEvenRepeat cotangentDeg (sortStep k hk p).1 ∧ p.2 • wordEval
    (cotangentSuper c hc) p.1 hv = (sortStep k hk p).2 • wordEval (cotangentSuper c hc)
    (sortStep k hk p).1 hv' := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩; have hne := (succ_ne' k hk).symm; by_cases hlt : p.1 k' < p.1 k
  · have hsp : sortStep k hk p = (swapFn k k' p.1, p.2 * chainSwapSign (cotangentDeg (p.1 k))
        (cotangentDeg (p.1 k'))) := by simp only [sortStep, k', hlt, ↓reduceIte]
    have hmul := congrArg (chainSwapSign ((cotangentSuper c hc).deg (p.1 k))
      ((cotangentSuper c hc).deg (p.1 k')) • ·) (wordEval_comp_adjSwap _ p.1 k hk hv)
    rw [smul_smul, chainSwapSign_sq_int, one_smul, cotangentSuper_deg, cotangentSuper_deg] at hmul
    obtain ⟨hv1, hcon1⟩ := wordEval_congr c hc (swapFn_eq_comp hne p.1).symm
      ((Equiv.sum_comp (Equiv.swap k k') (fun t ↦ (cotangentSuper c hc).deg (p.1 t))).trans hv)
    obtain ⟨hv', hcon⟩ := wordEval_congr c hc (congrArg Prod.fst hsp.symm) hv1
    exact ⟨hv', (show swapFn k k' p.1 = (sortStep k hk p).1 from congrArg Prod.fst hsp.symm) ▸
      (swapFn_eq_comp hne p.1).symm ▸ (hasEvenRepeat_comp_swap k k').not.mpr hno,
      by rw [← hmul, hcon1, smul_smul, hcon, congrArg Prod.snd hsp]⟩
  · have hsp : sortStep k hk p = p := by simp only [sortStep, k', hlt, ↓reduceIte]
    obtain ⟨hv', hcon⟩ := wordEval_congr c hc (congrArg Prod.fst hsp.symm) hv
    exact ⟨hv', by rwa [congrArg Prod.fst hsp], by rw [hcon, congrArg Prod.snd hsp]⟩
private lemma wordEval_sorted_apply (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ}
    {v p : Fin m → Fin 16} {sgn : ℤ} (hmono : ∀ a b : Fin m, a < b → p a ≤ p b) (hno : ¬
    HasEvenRepeat cotangentDeg p) (hv : ∑ r, (cotangentSuper c hc).deg (v r) = w) (hp : ∑ r,
    (cotangentSuper c hc).deg (p r) = w) (heq : wordEval (cotangentSuper c hc) v hv = sgn •
    wordEval (cotangentSuper c hc) p hp) (y : SuperWord (cotangentSuper c hc).deg m w) :
    wordEval (cotangentSuper c hc) v hv y = evalSorted (some (p, sgn)) y.1 := by
  have hval : IsValidWord (cotangentSuper c hc).deg p := ⟨hmono, fun a b hab _ ↦ by
    rw [cotangentSuper_deg]; by_contra hne
    have hlt := shiftParity_lt_two (cotangentDeg (p a)); exact hno ⟨a, b, hab, ‹_›, by omega⟩⟩
  have hwe := congrFun heq y; simp only [Pi.smul_apply, zsmul_eq_mul] at hwe
  rw [hwe, wordEval_valid_apply c hc p hval hp y]; simp only [evalSorted]; split_ifs <;> simp
private lemma wordEval_cotangent_one (c : StructConst4 K) (hc : c.IsJacobi) {w : ℤ}
    (v : Fin 1 → Fin 16) (hv : ∑ r, (cotangentSuper c hc).deg (v r) = w) (y : SuperWord
    (cotangentSuper c hc).deg 1 w) : wordEval (cotangentSuper c hc) v hv y =
    evalSorted (sortWord1 v) y.1 := by
  rw [wordEval_valid_apply c hc v ⟨fun _ _ h ↦ absurd h (by omega), fun _ _ h _ ↦
    absurd h (by omega)⟩ hv y]; simp [evalSorted]
/-- Evaluates a length-2 tuple at a canonical super-word via `sortWord2`. -/
lemma wordEval_cotangent_two (c : StructConst4 K) (hc : c.IsJacobi) {w : ℤ} (v : Fin 2 → Fin 16)
    (hv : ∑ r, (cotangentSuper c hc).deg (v r) = w) (y : SuperWord (cotangentSuper c hc).deg 2 w) :
    wordEval (cotangentSuper c hc) v hv y = evalSorted (sortWord2 v) y.1 := by
  unfold sortWord2; by_cases hno : HasEvenRepeat cotangentDeg v
  · rw [wordEval_eq_zero_of_hasEvenRepeat _ hv (by rwa [cotangentSuper_deg_eq c hc])]
    simp [hno, evalSorted]
  · simp only [hno, ↓reduceIte]; set p1 := sortStep (0 : Fin 2) (by decide) (v, 1)
    obtain ⟨hv1, hno1, heq1⟩ := wordEval_sortStep c hc (0 : Fin 2) (by decide) (v, 1) hv hno
    have s1 := sortStep_fst (0 : Fin 2) (by decide) (v, 1)
    exact wordEval_sorted_apply c hc (p := p1.1) (sgn := p1.2) (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp <;>
        first | exact absurd hab (by decide) | exact s1.1.symm ▸ s1.2.1.symm ▸ min_le_max)
      hno1 hv hv1 (by rw [← one_smul ℤ (wordEval _ v hv), heq1]) y
private lemma wordEval_cotangent_three (c : StructConst4 K) (hc : c.IsJacobi) {w : ℤ}
    (v : Fin 3 → Fin 16) (hv : ∑ r, (cotangentSuper c hc).deg (v r) = w)
    (y : SuperWord (cotangentSuper c hc).deg 3 w) :
    wordEval (cotangentSuper c hc) v hv y = evalSorted (sortWord3 v) y.1 := by
  dsimp only [sortWord3]; by_cases hno : HasEvenRepeat cotangentDeg v
  · rw [wordEval_eq_zero_of_hasEvenRepeat _ hv (by rwa [cotangentSuper_deg_eq c hc])]
    simp [hno, evalSorted]
  · simp only [hno, ↓reduceIte]; set p1 := sortStep (0 : Fin 3) (by decide) (v, 1)
    set p2 := sortStep (1 : Fin 3) (by decide) p1; set p3 := sortStep (0 : Fin 3) (by decide) p2
    obtain ⟨hv1, hno1, heq1⟩ := wordEval_sortStep c hc (0 : Fin 3) (by decide) (v, 1) hv hno
    obtain ⟨hv2, hno2, heq2⟩ := wordEval_sortStep c hc (1 : Fin 3) (by decide) p1 hv1 hno1
    obtain ⟨hv3, hno3, heq3⟩ := wordEval_sortStep c hc (0 : Fin 3) (by decide) p2 hv2 hno2
    have s1 := sortStep_fst (0 : Fin 3) (by decide) (v, 1)
    have s2 := sortStep_fst (1 : Fin 3) (by decide) p1
    have s3 := sortStep_fst (0 : Fin 3) (by decide) p2
    have h01 : p3.1 0 ≤ p3.1 1 := s3.1.symm ▸ s3.2.1.symm ▸ min_le_max
    have h12 : p3.1 1 ≤ p3.1 2 := (s3.2.2 2 (by decide) (by decide)).symm ▸ s3.2.1.symm ▸
      max_le ((s2.2.2 0 (by decide) (by decide)).symm ▸ s2.2.1.symm ▸ le_trans (s1.1.symm ▸
        s1.2.1.symm ▸ min_le_max) (le_max_left _ _)) (s2.1.symm ▸ s2.2.1.symm ▸ min_le_max)
    exact wordEval_sorted_apply c hc (p := p3.1) (sgn := p3.2) (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp <;>
        first | exact absurd hab (by decide) | exact h01 | exact h12 | exact le_trans h01 h12)
      hno3 hv hv3 (by rw [← one_smul ℤ (wordEval _ v hv), heq1, heq2, heq3]) y
end WordEvalProofs

/-- Lower index of the `s`-th unordered pair in `Fin 4`. -/
@[expose] def pairLo : Fin 6 → Fin 4 | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2
/-- Upper index of the `s`-th unordered pair in `Fin 4`. -/
@[expose] def pairHi : Fin 6 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3
/-- Exterior bitmask of the `s`-th basis 2-form `dz_i ∧ dz_j`. -/
@[expose] def pairMask (s : Fin 6) : Fin 16 := ⟨(extSingleton (pairLo s)).1 |||
  (extSingleton (pairHi s)).1, Nat.or_lt_two_pow (n := 4) (extSingleton _).2 (extSingleton _).2⟩
/-- Coordinate `(s, p)` of `StructConst4 K` on unordered basis pairs. -/
def cCoord {K : Type*} [CommRing K] (c : StructConst4 K) (s : Fin 6) (p : Fin 4) : K :=
  c.basisBracket (pairLo s) (pairHi s) p
/-- Integer structure-constant coefficient for `[e_I, e_J]` at target `k` from `(s, p)`. -/
@[expose] def scCoeffZ (I J k : Fin 16) (s : Fin 6) (p : Fin 4) : ℤ :=
  let L := extWedgeUnion I J; let rem := extInteriorRem p L; let pm := pairMask s
  if extWedgeUnion pm rem = k then -((-1 : ℤ) ^ extCard I * extWedgeSign I J *
    extInteriorSign p L * extWedgeSign pm rem) else 0
/-- Computable contraction of tuple `u` at indices `a < b` with `k`. -/
@[expose] def contractTupleZ {m : ℕ} (u : Fin (m + 1) → Fin 16) (a b : Fin (m + 1))
    (k : Fin 16) : Fin m → Fin 16 := fun t ↦ if t.1 = 0 then k else if t.1 - 1 < a.1 then
  u ⟨t.1 - 1, by omega⟩ else if t.1 < b.1 then u ⟨t.1, by omega⟩ else u ⟨t.1 + 1, by omega⟩
/-- Computable Koszul prefix sign for moving `(a, b)` to the front of `u`. -/
@[expose] def koszulPrefixZ {m : ℕ} (u : Fin (m + 1) → Fin 16) (a b : Fin (m + 1)) : ℤ :=
  ((List.finRange (m + 1)).map fun t ↦ if t < a then
    chainSwapSign (cotangentDeg (u t)) (cotangentDeg (u a)) else 1).prod *
  ((List.finRange (m + 1)).map fun t ↦ if t < b ∧ t ≠ a then
    chainSwapSign (cotangentDeg (u t)) (cotangentDeg (u b)) else 1).prod
/-- Integer bracket parity sign `(-1)^{|d|}`. -/
@[expose] def bracketSignZ (d : ℤ) : ℤ := if d % 2 ≠ 0 then -1 else 1
/-- Exponent 4-tuple for a 4-variable integer polynomial. -/
abbrev Mon4 := ℕ × ℕ × ℕ × ℕ
/-- Sparse 4-variable integer polynomial represented as a list of `(monomial, coeff)` pairs. -/
abbrev Poly4 := List (Mon4 × ℤ)
/-- Constant polynomial `c`. -/
@[expose] def pC (c : ℤ) : Poly4 := if c = 0 then [] else [((0, 0, 0, 0), c)]
/-- Linear monomial `c * x₀`. -/
@[expose] def pX0 (c : ℤ) : Poly4 := if c = 0 then [] else [((1, 0, 0, 0), c)]
/-- Linear monomial `c * x₁`. -/
@[expose] def pX1 (c : ℤ) : Poly4 := if c = 0 then [] else [((0, 1, 0, 0), c)]
/-- Linear monomial `c * x₂`. -/
@[expose] def pX2 (c : ℤ) : Poly4 := if c = 0 then [] else [((0, 0, 1, 0), c)]
/-- Linear monomial `c * x₃`. -/
@[expose] def pX3 (c : ℤ) : Poly4 := if c = 0 then [] else [((0, 0, 0, 1), c)]
/-- Evaluate a monomial `(e₀, e₁, e₂, e₃)` at `(x₀, x₁, x₂, x₃)`. -/
def evalMon4 {K : Type*} [CommRing K] (x0 x1 x2 x3 : K) (m : Mon4) : K :=
  x0 ^ m.1 * x1 ^ m.2.1 * x2 ^ m.2.2.1 * x3 ^ m.2.2.2
/-- Evaluate a `Poly4` polynomial at `(x₀, x₁, x₂, x₃)`. -/
def evalPoly4 {K : Type*} [CommRing K] (x0 x1 x2 x3 : K) : Poly4 → K
  | [] => 0 | (m, c) :: tl => (c : K) * evalMon4 x0 x1 x2 x3 m + evalPoly4 x0 x1 x2 x3 tl
/-- Insert a monomial term into a normalized `Poly4` list. -/
@[expose] def insertMon4 (m : Mon4) (c : ℤ) : Poly4 → Poly4
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: tl => if m = m' then let c'' := c + c'; if c'' = 0 then tl else (m', c'') :: tl
    else (m', c') :: insertMon4 m c tl
/-- Sum of two `Poly4` polynomials. -/
@[expose] def addPoly4 : Poly4 → Poly4 → Poly4
  | [], q => q | (m, c) :: tl, q => insertMon4 m c (addPoly4 tl q)
/-- Integer scalar multiple of a `Poly4` polynomial. -/
@[expose] def scalePoly4 (s : ℤ) : Poly4 → Poly4
  | [] => [] | (m, c) :: tl => insertMon4 m (s * c) (scalePoly4 s tl)
/-- Product of two `Mon4` exponent tuples. -/
@[expose] def mulMon4 (m1 m2 : Mon4) : Mon4 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2)
/-- Product of a single monomial term with a `Poly4` polynomial. -/
@[expose] def mulMonPoly4 (m : Mon4) (c : ℤ) : Poly4 → Poly4
  | [] => [] | (m', c') :: tl => insertMon4 (mulMon4 m m') (c * c') (mulMonPoly4 m c tl)
/-- Product of two `Poly4` polynomials. -/
@[expose] def mulPoly4 : Poly4 → Poly4 → Poly4
  | [], _ => [] | (m, c) :: tl, q => addPoly4 (mulMonPoly4 m c q) (mulPoly4 tl q)
/-- Normalized equality check for two `Poly4` polynomials. -/
@[expose] def eqPoly4 (p q : Poly4) : Bool := (addPoly4 p (scalePoly4 (-1) q)).isEmpty
/-- Sparse vector indexed by length-`m` cotangent words with `Poly4` coefficients. -/
abbrev SparseVec (m : ℕ) := List ((Fin m → Fin 16) × Poly4)
private def evalSparse {K : Type*} [CommRing K] {m : ℕ} (x0 x1 x2 x3 : K) (xs : SparseVec m)
    (y : Fin m → Fin 16) : K :=
  (xs.map fun q ↦ if q.1 = y then evalPoly4 x0 x1 x2 x3 q.2 else 0).sum
/-- Insert a polynomial entry at word `v` into a normalized `SparseVec m`. -/
@[expose] def insertSparse {m : ℕ} (v : Fin m → Fin 16) (p : Poly4) : SparseVec m → SparseVec m
  | [] => if p.isEmpty then [] else [(v, p)]
  | (v', p') :: tl => if v = v' then let p'' := addPoly4 p p'; if p''.isEmpty then tl else
    (v', p'') :: tl else (v', p') :: insertSparse v p tl
/-- Combine like word entries in a `SparseVec m`. -/
@[expose] def normalizeSparse {m : ℕ} : SparseVec m → SparseVec m
  | [] => [] | (v, p) :: tl => insertSparse v p (normalizeSparse tl)
/-- Scale every entry of a `SparseVec m` by a `Poly4` polynomial. -/
@[expose] def scaleSparse {m : ℕ} (p : Poly4) (xs : SparseVec m) : SparseVec m :=
  if p.isEmpty then [] else xs.map fun q ↦ (q.1, mulPoly4 p q.2)
/-- Sum all `Poly4` entries at word `y` in a `SparseVec m`. -/
@[expose] def lookupSparse {m : ℕ} (xs : SparseVec m) (y : Fin m → Fin 16) : Poly4 := match xs with
  | [] => [] | (v, p) :: tl => if v = y then addPoly4 p (lookupSparse tl y) else lookupSparse tl y
/-- Sparse boundary column for a single domain tuple `u`. -/
@[expose] def bdSparseCol {m : ℕ} (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (spList : List (Fin 6 × Fin 4 × Poly4)) (u : Fin (m + 1) → Fin 16) : SparseVec m :=
  (List.finRange (m + 1)).flatMap fun a ↦ (List.finRange (m + 1)).flatMap fun b ↦
    if a < b then
      let L := extWedgeUnion (u a) (u b); let dSum := cotangentDeg (u a) + cotangentDeg (u b)
      let kp := koszulPrefixZ u a b * bracketSignZ (cotangentDeg (u a))
      spList.filterMap fun ⟨s, p, poly⟩ ↦ let k := extWedgeUnion (pairMask s) (extInteriorRem p L)
        if cotangentDeg k = dSum then let sc := scCoeffZ (u a) (u b) k s p; if sc = 0 then none
          else match sortW (contractTupleZ u a b k) with
          | none => none | some (v', sgn) => some (v', scalePoly4 (kp * sc * sgn) poly)
        else none
    else []
/-- Sparse boundary image of a linear combination of `domWords`. -/
@[expose] def bdSparseLinComb {m : ℕ} (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (spList : List (Fin 6 × Fin 4 × Poly4)) (domWords : List (Fin (m + 1) → Fin 16))
    (terms : List (ℕ × Poly4)) : SparseVec m := normalizeSparse
  (terms.flatMap fun p ↦ scaleSparse p.2 (bdSparseCol sortW spList (domWords.getD p.1 default)))
/-- Lookup coefficient sum for index `k` in a sparse term list. -/
@[expose] def lookupTerm (terms : List (ℕ × Poly4)) (k : ℕ) : Poly4 := match terms with
  | [] => [] | (i, p) :: tl => if i = k then addPoly4 p (lookupTerm tl k) else lookupTerm tl k
/-- Decidable upper-triangular pivot check on boundary images. -/
@[expose] def checkPivots {m : ℕ} (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (spList : List (Fin 6 × Fin 4 × Poly4)) (domWords : List (Fin (m + 1) → Fin 16))
    (codWords : List (Fin m → Fin 16)) (pivCols : List (List (ℕ × Poly4)))
    (pivRowIdx : List ℕ) (pivTargets : List Poly4) : Bool :=
  (pivCols.length == pivRowIdx.length) && (pivCols.length == pivTargets.length) &&
  (pivRowIdx.all (· < codWords.length)) && (pivCols.all (·.all (·.1 < domWords.length))) &&
  ((List.finRange pivCols.length).all fun j ↦
    let img := bdSparseLinComb sortW spList domWords (pivCols.getD j.1 [])
    eqPoly4 (lookupSparse img (codWords.getD (pivRowIdx.getD j.1 0) default))
      (pivTargets.getD j.1 []) && ((List.finRange j.1).all fun i ↦
      (lookupSparse img (codWords.getD (pivRowIdx.getD i.1 0) default)).isEmpty))
/-- Decidable upper-triangular kernel-basis check. -/
@[expose] def checkKernels {m : ℕ} (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (spList : List (Fin 6 × Fin 4 × Poly4)) (domWords : List (Fin (m + 1) → Fin 16))
    (kerCols : List (List (ℕ × Poly4))) (kerRowIdx : List ℕ) (kerTargets : List Poly4) : Bool :=
  (kerCols.length == kerRowIdx.length) && (kerCols.length == kerTargets.length) &&
  (kerRowIdx.all (· < domWords.length)) && (kerCols.all (·.all (·.1 < domWords.length))) &&
  ((List.finRange kerCols.length).all fun j ↦
    let col := kerCols.getD j.1 []
    (bdSparseLinComb sortW spList domWords col).isEmpty && eqPoly4 (lookupTerm col
      (kerRowIdx.getD j.1 0)) (kerTargets.getD j.1 []) && ((List.finRange j.1).all fun i ↦
      (lookupTerm col (kerRowIdx.getD i.1 0)).isEmpty))

end ComputableBoundary

section SparseBoundaryProofs
variable {K : Type*} [Field K]

private def SpExpand {R : Type*} [CommRing R] (c : StructConst4 R) (x0 x1 x2 x3 : R)
    (sp : List (Fin 6 × Fin 4 × Poly4)) : Prop :=
  ∀ f : Fin 6 → Fin 4 → R, ∑ s : Fin 6, ∑ p : Fin 4, f s p * cCoord c s p =
    (sp.map fun t ↦ f t.1 t.2.1 * evalPoly4 x0 x1 x2 x3 t.2.2).sum
private abbrev ValidWords {m : ℕ} (w : ℤ) (L : List (Fin m → Fin 16)) : Prop :=
  L.all (fun v ↦ decide (IsValidWord cotangentDeg v ∧ ∑ t, cotangentDeg (v t) = w)) = true
private lemma ceDerivOne_eq_sum (c : StructConst4 K) (p : Fin 4) :
    ceDerivOne c p = -∑ s : Fin 6, cCoord c s p • Pi.single (pairMask s) 1 := by
  have hp : ∀ s : Fin 6, extWedgeSign (extSingleton (pairLo s)) (extSingleton (pairHi s)) = 1 ∧
      extWedgeUnion (extSingleton (pairLo s)) (extSingleton (pairHi s)) = pairMask s :=
    fun s ↦ by fin_cases s <;> decide
  rw [ceDerivOne_def]; congr 1; simp only [Fin.sum_univ_four, Fin.sum_univ_six, extMul_single,
    Fin.lt_def]; norm_num; simp only [cCoord, pairLo, pairHi] at hp ⊢
  simp only [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2, (hp 2).1, (hp 2).2, (hp 3).1, (hp 3).2,
    (hp 4).1, (hp 4).2, (hp 5).1, (hp 5).2, Int.cast_one, one_smul]; abel
private lemma cotangentSc_eq_sum (c : StructConst4 K) (I J k : Fin 16) : cotangentSc c I J k =
    ∑ s : Fin 6, ∑ p : Fin 4, (scCoeffZ I J k s p : K) * cCoord c s p := by
  rw [cotangentSc_def, extMul_single, map_smul, ceDeriv_single]
  simp only [ceDerivOne_eq_sum, map_neg, map_sum, map_smul, LinearMap.neg_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, extMul_single, Pi.smul_apply, Pi.neg_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib,
    Pi.single_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hk : extWedgeUnion (pairMask s) (extInteriorRem p (extWedgeUnion I J)) = k
  · subst hk; simp only [scCoeffZ, ↓reduceIte]; push_cast; ring
  · simp only [scCoeffZ, hk, Ne.symm hk, ↓reduceIte, Int.cast_zero, zero_mul, mul_zero, neg_zero]
private lemma koszulPrefixZ_eq {m : ℕ} (c : StructConst4 K) (hc : c.IsJacobi)
    (u : Fin (m + 1) → Fin 16) (a b : Fin (m + 1)) : koszulPrefix (cotangentSuper c hc) u a b =
    koszulPrefixZ u a b := by
  simp only [koszulPrefix_def, koszulPrefixZ, Finset.prod_filter, cotangentSuper_deg,
    ← List.ofFn_eq_map, List.prod_ofFn]
private lemma evalMon4_mul (x0 x1 x2 x3 : K) (m1 m2 : Mon4) : evalMon4 x0 x1 x2 x3
    (mulMon4 m1 m2) = evalMon4 x0 x1 x2 x3 m1 * evalMon4 x0 x1 x2 x3 m2 := by
  simp only [evalMon4, mulMon4, pow_add]; ring
private lemma evalPoly4_insertMon4 (x0 x1 x2 x3 : K) (m : Mon4) (c : ℤ) : ∀ p : Poly4,
    evalPoly4 x0 x1 x2 x3 (insertMon4 m c p) =
      evalPoly4 x0 x1 x2 x3 p + (c : K) * evalMon4 x0 x1 x2 x3 m
  | [] => by by_cases hc : c = 0 <;> simp [insertMon4, hc, evalPoly4]
  | (m', c') :: t => by
    dsimp only [insertMon4]; by_cases heq : m = m'
    · subst heq; simp only [↓reduceIte]; by_cases hcz : c + c' = 0
      · have hcK : (c : K) + (c' : K) = 0 := by rw [← Int.cast_add, hcz, Int.cast_zero]
        simp only [hcz, ↓reduceIte, evalPoly4]; linear_combination -evalMon4 x0 x1 x2 x3 m * hcK
      · simp only [hcz, ↓reduceIte, evalPoly4, Int.cast_add]; ring
    · simp only [heq, ↓reduceIte, evalPoly4, evalPoly4_insertMon4 x0 x1 x2 x3 m c t]; ring
/-- Addition law for `evalPoly4`. -/
lemma evalPoly4_add (x0 x1 x2 x3 : K) : ∀ p q : Poly4, evalPoly4 x0 x1 x2 x3 (addPoly4 p q) =
    evalPoly4 x0 x1 x2 x3 p + evalPoly4 x0 x1 x2 x3 q
  | [], _ => by simp [addPoly4, evalPoly4]
  | (_, _) :: t, q => by
    simp only [addPoly4, evalPoly4_insertMon4, evalPoly4_add x0 x1 x2 x3 t q, evalPoly4]; ring
private lemma evalPoly4_scale (x0 x1 x2 x3 : K) (s : ℤ) : ∀ p : Poly4, evalPoly4 x0 x1 x2 x3
    (scalePoly4 s p) = (s : K) * evalPoly4 x0 x1 x2 x3 p
  | [] => by simp [scalePoly4, evalPoly4]
  | (_, _) :: t => by
    simp only [scalePoly4, evalPoly4_insertMon4, evalPoly4_scale x0 x1 x2 x3 s t, evalPoly4,
      Int.cast_mul]; ring
private lemma evalPoly4_mulMonPoly4 (x0 x1 x2 x3 : K) (m : Mon4) (c : ℤ) : ∀ p : Poly4,
    evalPoly4 x0 x1 x2 x3 (mulMonPoly4 m c p) =
      (c : K) * evalMon4 x0 x1 x2 x3 m * evalPoly4 x0 x1 x2 x3 p
  | [] => by simp [mulMonPoly4, evalPoly4]
  | (_, _) :: t => by
    simp only [mulMonPoly4, evalPoly4_insertMon4, evalPoly4_mulMonPoly4 x0 x1 x2 x3 m c t,
      evalPoly4, evalMon4_mul, Int.cast_mul]; ring
private lemma evalPoly4_mul (x0 x1 x2 x3 : K) : ∀ p q : Poly4, evalPoly4 x0 x1 x2 x3
    (mulPoly4 p q) = evalPoly4 x0 x1 x2 x3 p * evalPoly4 x0 x1 x2 x3 q
  | [], _ => by simp [mulPoly4, evalPoly4]
  | (_, _) :: t, q => by
    simp only [mulPoly4, evalPoly4_add, evalPoly4_mulMonPoly4, evalPoly4_mul x0 x1 x2 x3 t q,
      evalPoly4]; ring
/-- Evaluation of constant polynomial `pC c`. -/
lemma evalPoly4_pC (x0 x1 x2 x3 : K) (c : ℤ) : evalPoly4 x0 x1 x2 x3 (pC c) = (c : K) := by
  unfold pC; split_ifs with h <;> simp [h, evalPoly4, evalMon4]
/-- Evaluation of linear monomial `pX0 c`. -/
lemma evalPoly4_pX0 (x0 x1 x2 x3 : K) (c : ℤ) : evalPoly4 x0 x1 x2 x3 (pX0 c) = (c : K) * x0 := by
  unfold pX0; split_ifs with h <;> simp [h, evalPoly4, evalMon4]
/-- Evaluation of linear monomial `pX1 c`. -/
lemma evalPoly4_pX1 (x0 x1 x2 x3 : K) (c : ℤ) : evalPoly4 x0 x1 x2 x3 (pX1 c) = (c : K) * x1 := by
  unfold pX1; split_ifs with h <;> simp [h, evalPoly4, evalMon4]
private lemma evalPoly4_pX2 (x0 x1 x2 x3 : K) (c : ℤ) : evalPoly4 x0 x1 x2 x3 (pX2 c) = (c : K) *
    x2 := by unfold pX2; split_ifs with h <;> simp [h, evalPoly4, evalMon4]
private lemma evalPoly4_pX3 (x0 x1 x2 x3 : K) (c : ℤ) : evalPoly4 x0 x1 x2 x3 (pX3 c) = (c : K) *
    x3 := by unfold pX3; split_ifs with h <;> simp [h, evalPoly4, evalMon4]
private lemma evalPoly4_of_isEmpty (x0 x1 x2 x3 : K) {p : Poly4} (hp : p.isEmpty = true) :
    evalPoly4 x0 x1 x2 x3 p = 0 := by rw [List.isEmpty_iff.mp hp, evalPoly4]
private lemma evalPoly4_of_eqPoly4 (x0 x1 x2 x3 : K) {p q : Poly4} (hpq : eqPoly4 p q = true) :
    evalPoly4 x0 x1 x2 x3 p = evalPoly4 x0 x1 x2 x3 q := by
  have h := evalPoly4_of_isEmpty x0 x1 x2 x3 hpq; rw [evalPoly4_add, evalPoly4_scale] at h
  linear_combination h
private lemma evalSparse_flatMap {α : Type*} {m : ℕ} (x0 x1 x2 x3 : K) (l : List α)
    (f : α → SparseVec m) (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 (l.flatMap f) y =
      (l.map fun a ↦ evalSparse x0 x1 x2 x3 (f a) y).sum := by
  induction l with | nil => simp [evalSparse] | cons _ _ ih =>
    simp only [List.flatMap_cons, evalSparse, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢; rw [ih]
private lemma evalSparse_insertSparse {m : ℕ} (x0 x1 x2 x3 : K) (v : Fin m → Fin 16) (p : Poly4)
    (xs : SparseVec m) (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 (insertSparse v p xs) y =
      evalSparse x0 x1 x2 x3 xs y + (if v = y then evalPoly4 x0 x1 x2 x3 p else 0) := by
  induction xs with
  | nil =>
    by_cases hp : p.isEmpty = true <;>
      simp [insertSparse, hp, evalSparse, evalPoly4_of_isEmpty x0 x1 x2 x3]
  | cons hd _ ih =>
    rcases hd with ⟨v', p'⟩; dsimp only [insertSparse]; by_cases hv : v = v'
    · subst hv; simp only [↓reduceIte]; by_cases hp : (addPoly4 p p').isEmpty = true
      · have hpK : evalPoly4 x0 x1 x2 x3 p + evalPoly4 x0 x1 x2 x3 p' = 0 := by
          rw [← evalPoly4_add]; exact evalPoly4_of_isEmpty x0 x1 x2 x3 hp
        simp only [hp, ↓reduceIte, evalSparse, List.map_cons, List.sum_cons]
        by_cases hvy : v = y <;> simp [hvy]; linear_combination -hpK
      · rw [Bool.not_eq_true] at hp; simp only [hp, Bool.false_eq_true, ↓reduceIte, evalSparse,
          List.map_cons, List.sum_cons]; by_cases hvy : v = y <;> simp [hvy, evalPoly4_add]; ring
    · simp only [hv, ↓reduceIte, evalSparse, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private lemma evalSparse_normalizeSparse {m : ℕ} (x0 x1 x2 x3 : K) (xs : SparseVec m)
    (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 (normalizeSparse xs) y =
      evalSparse x0 x1 x2 x3 xs y := by
  induction xs with | nil => rfl | cons _ _ ih =>
    rw [normalizeSparse, evalSparse_insertSparse, ih]; simp [evalSparse, add_comm]
private lemma evalSparse_scaleSparse {m : ℕ} (x0 x1 x2 x3 : K) (p : Poly4) (xs : SparseVec m)
    (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 (scaleSparse p xs) y =
      evalPoly4 x0 x1 x2 x3 p * evalSparse x0 x1 x2 x3 xs y := by
  by_cases hp : p.isEmpty = true
  · simp [scaleSparse, hp, evalSparse, evalPoly4_of_isEmpty x0 x1 x2 x3 hp]
  · rw [Bool.not_eq_true] at hp; simp only [scaleSparse, hp, Bool.false_eq_true, ↓reduceIte]
    induction xs with | nil => simp [evalSparse] | cons _ _ ih =>
      simp only [evalSparse, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, mul_add]; congr 1
      split_ifs <;> simp [evalPoly4_mul]
private lemma evalSparse_eq_lookupSparse {m : ℕ} (x0 x1 x2 x3 : K) (xs : SparseVec m)
    (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 xs y =
      evalPoly4 x0 x1 x2 x3 (lookupSparse xs y) := by
  induction xs with | nil => simp [evalSparse, lookupSparse, evalPoly4] | cons _ _ ih =>
    simp only [evalSparse, List.map_cons, List.sum_cons, lookupSparse] at ih ⊢
    split_ifs <;> simp [evalPoly4_add, ih]
private lemma evalSparse_filterMap {α : Type*} {m : ℕ} (x0 x1 x2 x3 : K) (l : List α)
    (g : α → Option ((Fin m → Fin 16) × Poly4)) (y : Fin m → Fin 16) :
    evalSparse x0 x1 x2 x3 (l.filterMap g) y = (l.map fun a ↦ match g a with
      | none => 0 | some q => if q.1 = y then evalPoly4 x0 x1 x2 x3 q.2 else 0).sum := by
  induction l with | nil => simp [evalSparse] | cons h _ ih => cases hg : g h with
    | none => simp only [List.filterMap_cons, hg, List.map_cons, List.sum_cons, zero_add] at ih ⊢
              exact ih
    | some _ => simp only [List.filterMap_cons, hg, List.map_cons, List.sum_cons,
                  evalSparse] at ih ⊢; rw [ih]
private lemma evalSparse_of_isEmpty {m : ℕ} (x0 x1 x2 x3 : K) {xs : SparseVec m}
    (h : xs.isEmpty = true) (y : Fin m → Fin 16) : evalSparse x0 x1 x2 x3 xs y = 0 := by
  rw [List.isEmpty_iff.mp h, evalSparse]; rfl
private lemma contractTuple_eq_Z {m : ℕ} (u : Fin (m + 1) → Fin 16) {a b : Fin (m + 1)}
    (hab : a < b) (k : Fin 16) : contractTuple u hab k = contractTupleZ u a b k := by
  funext t; rw [contractTuple_apply]; dsimp [contractTupleZ]; split_ifs <;> rfl
private lemma boundary_single_eq_evalSparse (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ}
    {w : ℤ} (x0 x1 x2 x3 : K) (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (hwe : ∀ v hv (y : SuperWord (cotangentSuper c hc).deg m w), wordEval (cotangentSuper c hc)
      v hv y = evalSorted (sortW v) y.1) (spL : List (Fin 6 × Fin 4 × Poly4))
    (hsp : SpExpand c x0 x1 x2 x3 spL) (u : SuperWord (cotangentSuper c hc).deg (m + 1) w)
    (y : SuperWord (cotangentSuper c hc).deg m w) : boundary (cotangentSuper c hc) m w
      (Pi.single u 1) y = evalSparse x0 x1 x2 x3 (bdSparseCol sortW spL u.1) y.1 := by
  rw [boundary_apply_single, boundaryTuple_apply_dec]
  have hbs : ∀ d : ℤ, bracketSign (K := K) d = (bracketSignZ d : K) := fun d ↦ by
    rw [bracketSign_def, bracketSignZ]; split_ifs <;> simp
  have hdite : ∀ {n : ℕ} {P : Prop} [Decidable P] {f : P → Fin n → K},
      (if h : P then ∑ a : Fin n, f h a else 0) = ∑ a : Fin n, if h : P then f h a else 0 := by
    intros; split_ifs <;> simp
  simp_rw [cotangentSuper_deg, cotangentSuper_sc, koszulPrefixZ_eq c hc, hbs, cotangentSc_eq_sum]
  rw [bdSparseCol, evalSparse_flatMap]; simp_rw [evalSparse_flatMap, ← List.ofFn_eq_map,
    List.sum_ofFn]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, ↓reduceDIte, ↓reduceIte]; rw [evalSparse_filterMap]
    let kf s p := extWedgeUnion (pairMask s) (extInteriorRem p (extWedgeUnion (u.1 a) (u.1 b)))
    let f0 : Fin 6 → Fin 4 → K := fun s p ↦
      if cotangentDeg (kf s p) = cotangentDeg (u.1 a) + cotangentDeg (u.1 b) then
        (koszulPrefixZ u.1 a b : K) * (bracketSignZ (cotangentDeg (u.1 a)) : K) * (scCoeffZ (u.1 a)
          (u.1 b) (kf s p) s p : K) * evalSorted (sortW (contractTupleZ u.1 a b (kf s p))) y.1
      else 0
    trans (spL.map fun t ↦ f0 t.1 t.2.1 * evalPoly4 x0 x1 x2 x3 t.2.2).sum; swap
    · symm; congr 1; refine List.map_congr_left fun ⟨s, p, poly⟩ _ ↦ ?_
      change _ = f0 s p * evalPoly4 x0 x1 x2 x3 poly; dsimp only [f0]
      rw [show extWedgeUnion (pairMask s) (extInteriorRem p (extWedgeUnion (u.1 a) (u.1 b))) =
        kf s p from rfl]
      by_cases hdeg : cotangentDeg (kf s p) = cotangentDeg (u.1 a) + cotangentDeg (u.1 b)
      · simp only [hdeg, ↓reduceIte]; by_cases hsc : scCoeffZ (u.1 a) (u.1 b) (kf s p) s p = 0
        · simp [hsc]
        · simp only [hsc, ↓reduceIte]; cases hsw : sortW (contractTupleZ u.1 a b (kf s p)) with
          | none => simp [evalSorted]
          | some vs => rcases vs with ⟨v', sgn⟩; dsimp only [evalSorted]
                       by_cases hvy : v' = y.1 <;> simp [hvy, evalPoly4_scale, Int.cast_mul]
      · simp [hdeg]
    rw [← hsp f0]; simp_rw [Finset.mul_sum, Finset.sum_mul, hdite]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_eq_single (kf s p)]
    · dsimp only [f0]; by_cases hdeg : cotangentDeg (kf s p) =
          cotangentDeg (u.1 a) + cotangentDeg (u.1 b)
      · simp only [hdeg, ↓reduceDIte, ↓reduceIte]
        rw [hwe _ _ y, contractTuple_eq_Z u.1 hab (kf s p)]; ring
      · simp [hdeg]
    · intro k _ hk; split_ifs
      · simp [show scCoeffZ (u.1 a) (u.1 b) k s p = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hk)]
      · rfl
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · simp [hab, evalSparse]

private lemma list_sum_apply' {ι R : Type*} [AddCommMonoid R] (x : ι) :
    ∀ l : List (ι → R), l.sum x = (l.map fun f ↦ f x).sum
  | [] => rfl | f :: fs => by simp [List.sum_cons, list_sum_apply' x fs]
private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
private lemma list_valid_of_all {m : ℕ} {w : ℤ} (c : StructConst4 K) (hc : c.IsJacobi)
    (L : List (Fin m → Fin 16)) (hall : ValidWords w L) : ∀ v ∈ L,
    IsValidWord (cotangentSuper c hc).deg v ∧ ∑ r, (cotangentSuper c hc).deg (v r) = w := by
  rw [cotangentSuper_deg_eq c hc]
  exact fun v hv ↦ of_decide_eq_true (List.all_eq_true.mp hall v hv)
private noncomputable def vecOfTerms {c : StructConst4 K} {hc : c.IsJacobi} {m : ℕ} {w : ℤ}
    (x0 x1 x2 x3 : K) (domWords : List (Fin (m + 1) → Fin 16)) (hdom : ∀ v ∈ domWords,
    IsValidWord (cotangentSuper c hc).deg v ∧ ∑ r, (cotangentSuper c hc).deg (v r) = w)
    (terms : List (ℕ × Poly4)) : ChainSpace (cotangentSuper c hc) (m + 1) w :=
  (terms.map fun p ↦ if h : p.1 < domWords.length then evalPoly4 x0 x1 x2 x3 p.2 • Pi.single
    (⟨domWords[p.1], (hdom _ (List.getElem_mem h)).1, (hdom _ (List.getElem_mem h)).2⟩ :
      SuperWord (cotangentSuper c hc).deg (m + 1) w) 1 else 0).sum
private lemma boundary_vecOfTerms (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ}
    (x0 x1 x2 x3 : K) (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (hwe : ∀ v hv (y : SuperWord (cotangentSuper c hc).deg m w), wordEval (cotangentSuper c hc)
      v hv y = evalSorted (sortW v) y.1) (spL : List (Fin 6 × Fin 4 × Poly4)) (hsp : SpExpand c
      x0 x1 x2 x3 spL) (domWords : List (Fin (m + 1) → Fin 16)) (hdom : ∀ v ∈ domWords,
      IsValidWord (cotangentSuper c hc).deg v ∧ ∑ r, (cotangentSuper c hc).deg (v r) = w)
    (terms : List (ℕ × Poly4)) (hterms : terms.all (fun p ↦ p.1 < domWords.length) = true)
    (y : SuperWord (cotangentSuper c hc).deg m w) : boundary (cotangentSuper c hc) m w
      (vecOfTerms x0 x1 x2 x3 domWords hdom terms) y = evalPoly4 x0 x1 x2 x3
      (lookupSparse (bdSparseLinComb sortW spL domWords terms) y.1) := by
  rw [← evalSparse_eq_lookupSparse, bdSparseLinComb, evalSparse_normalizeSparse,
    evalSparse_flatMap]; unfold vecOfTerms; rw [map_list_sum, list_sum_apply', List.map_map,
    List.map_map]; congr 1; refine List.map_congr_left fun p hp ↦ ?_
  have hlt : p.1 < domWords.length := of_decide_eq_true (List.all_eq_true.mp hterms p hp)
  simp only [Function.comp_apply, hlt, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [boundary_single_eq_evalSparse c hc x0 x1 x2 x3 sortW hwe spL hsp, evalSparse_scaleSparse,
    getD_eq_getElem domWords default hlt]
private lemma vecOfTerms_apply (c : StructConst4 K) (hc : c.IsJacobi) {m : ℕ} {w : ℤ}
    (x0 x1 x2 x3 : K) (domWords : List (Fin (m + 1) → Fin 16)) (hdom : ∀ v ∈ domWords, IsValidWord
      (cotangentSuper c hc).deg v ∧ ∑ r, (cotangentSuper c hc).deg (v r) = w) (hnd :
      domWords.Nodup) (terms : List (ℕ × Poly4)) (hterms : terms.all (fun p ↦ p.1 <
      domWords.length) = true) {ri : ℕ} (hri : ri < domWords.length) : vecOfTerms x0 x1 x2 x3
      domWords hdom terms ⟨domWords[ri], (hdom _ (List.getElem_mem hri)).1, (hdom _
      (List.getElem_mem hri)).2⟩ = evalPoly4 x0 x1 x2 x3 (lookupTerm terms ri) := by
  unfold vecOfTerms; rw [list_sum_apply', List.map_map]; induction terms with
  | nil => simp [lookupTerm, evalPoly4]
  | cons hd tl ih =>
    have hhd := of_decide_eq_true (List.all_eq_true.mp hterms hd (List.mem_cons_self ..))
    rw [List.map_cons, List.sum_cons, ih (List.all_eq_true.mpr fun p hp ↦
      List.all_eq_true.mp hterms p (List.mem_cons_of_mem _ hp))]
    simp only [Function.comp_apply, lookupTerm, hhd, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]; by_cases heq : hd.1 = ri
    · subst heq; simp only [↓reduceIte, mul_one, evalPoly4_add]
    · have hne : (⟨domWords[ri], (hdom _ (List.getElem_mem hri)).1, (hdom _
          (List.getElem_mem hri)).2⟩ : SuperWord (cotangentSuper c hc).deg (m + 1) w) ≠
          ⟨domWords[hd.1], (hdom _ (List.getElem_mem hhd)).1, (hdom _
          (List.getElem_mem hhd)).2⟩ :=
        fun h ↦ heq (hnd.getElem_inj_iff.mp (congrArg Subtype.val h).symm)
      simp [heq, hne]

/-- Computes `kerDim (cotangentSuper c hc) (m + 1) w` from decidable triangular sparse
pivot and kernel checks. -/
lemma triangular_of_checks (c : StructConst4 K) (hc : c.IsJacobi) (m r k : ℕ) (w : ℤ)
    (x0 x1 x2 x3 : K) (sortW : (Fin m → Fin 16) → Option ((Fin m → Fin 16) × ℤ))
    (hwe : ∀ (v : Fin m → Fin 16) (hv : ∑ r, (cotangentSuper c hc).deg (v r) = w) (y :
      SuperWord (cotangentSuper c hc).deg m w), wordEval (cotangentSuper c hc) v hv y =
      evalSorted (sortW v) y.1) (spList : List (Fin 6 × Fin 4 × Poly4)) (hsp : ∀ f : Fin 6 →
      Fin 4 → K, ∑ s : Fin 6, ∑ p : Fin 4, f s p * cCoord c s p = (spList.map fun t ↦ f t.1
      t.2.1 * evalPoly4 x0 x1 x2 x3 t.2.2).sum) (domWords : List (Fin (m + 1) → Fin 16))
    (codWords : List (Fin m → Fin 16)) (hdomV : domWords.all (fun v ↦ decide (IsValidWord
      cotangentDeg v ∧ ∑ t, cotangentDeg (v t) = w)) = true) (hdomNd : domWords.Nodup) (hcodV :
      codWords.all (fun v ↦ decide (IsValidWord cotangentDeg v ∧ ∑ t, cotangentDeg (v t) = w)) =
      true) (hcard : spaceDim (cotangentSuper c hc) (m + 1) w = r + k) (pivCols : List (List
      (ℕ × Poly4))) (pivRowIdx : List ℕ) (pivTargets : List Poly4) (hr : pivCols.length = r)
    (hpiv : checkPivots sortW spList domWords codWords pivCols pivRowIdx pivTargets = true)
    (hpivNZ : ∀ p ∈ pivTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (kerCols : List (List (ℕ × Poly4)))
    (kerRowIdx : List ℕ) (kerTargets : List Poly4) (hk : kerCols.length = k) (hker : checkKernels
      sortW spList domWords kerCols kerRowIdx kerTargets = true) (hkerNZ : ∀ p ∈ kerTargets,
      evalPoly4 x0 x1 x2 x3 p ≠ 0) : kerDim (cotangentSuper c hc) (m + 1) w = k := by
  have hdom := list_valid_of_all c hc domWords hdomV
  have hcod := list_valid_of_all c hc codWords hcodV
  simp only [checkPivots, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hpiv; rcases hpiv with ⟨⟨⟨⟨_, _⟩, hpriA⟩, hpci⟩, hpA⟩
  simp only [checkKernels, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hker; rcases hker with ⟨⟨⟨⟨_, _⟩, hkriA⟩, hkci⟩, hkA⟩
  have hk_eq : Fintype.card (SuperWord (cotangentSuper c hc).deg (m + 1) w) - r = k := by
    rw [← spaceDim_eq_card, hcard]; omega
  have hpc {j} (hj : j < pivCols.length) := List.all_eq_true.mpr fun p hp ↦
    decide_eq_true (hpci _ (getD_eq_getElem pivCols [] hj ▸ List.getElem_mem _) p hp)
  have hkc {j} (hj : j < kerCols.length) := List.all_eq_true.mpr fun p hp ↦
    decide_eq_true (hkci _ (getD_eq_getElem kerCols [] hj ▸ List.getElem_mem _) p hp)
  have hpri {j} (hj : j < pivRowIdx.length) :=
    hpriA _ (getD_eq_getElem pivRowIdx 0 hj ▸ List.getElem_mem _)
  have hkri {j} (hj : j < kerRowIdx.length) :=
    hkriA _ (getD_eq_getElem kerRowIdx 0 hj ▸ List.getElem_mem _)
  let pV (j : Fin r) := vecOfTerms x0 x1 x2 x3 domWords hdom (pivCols.getD j.1 [])
  let pR (j : Fin r) : SuperWord (cotangentSuper c hc).deg m w := ⟨codWords[pivRowIdx.getD j.1 0]'
    (hpri (by omega)), (hcod _ (List.getElem_mem _)).1, (hcod _ (List.getElem_mem _)).2⟩
  let kV (j : Fin (Fintype.card (SuperWord (cotangentSuper c hc).deg (m + 1) w) - r)) :=
    vecOfTerms x0 x1 x2 x3 domWords hdom (kerCols.getD j.1 [])
  let kR (j : Fin (Fintype.card (SuperWord (cotangentSuper c hc).deg (m + 1) w) - r)) : SuperWord
      (cotangentSuper c hc).deg (m + 1) w := ⟨domWords[kerRowIdx.getD j.1 0]'(hkri (by omega)),
    (hdom _ (List.getElem_mem _)).1, (hdom _ (List.getElem_mem _)).2⟩
  have hpE (i j : Fin r) : boundary (cotangentSuper c hc) m w (pV j) (pR i) = evalPoly4 x0 x1 x2 x3
      (lookupSparse (bdSparseLinComb sortW spList domWords (pivCols.getD j.1 [])) (codWords.getD
        (pivRowIdx.getD i.1 0) default)) := by
    dsimp only [pV, pR]; rw [boundary_vecOfTerms c hc x0 x1 x2 x3 sortW hwe spList hsp domWords
      hdom _ (hpc (by omega)), getD_eq_getElem codWords default (hpri (by omega))]
  have hkE (i j : Fin (Fintype.card (SuperWord (cotangentSuper c hc).deg (m + 1) w) - r)) :
      kV j (kR i) = evalPoly4 x0 x1 x2 x3 (lookupTerm (kerCols.getD j.1 [])
        (kerRowIdx.getD i.1 0)) := vecOfTerms_apply c hc x0 x1 x2 x3 domWords hdom hdomNd _
    (hkc (j := j.1) (by omega)) (hkri (j := i.1) (by omega))
  have hcert := finrank_range_and_ker_of_triangular (boundary (cotangentSuper c hc) m w) r pV pR
    (fun j ↦ by rw [hpE j j, evalPoly4_of_eqPoly4 x0 x1 x2 x3 (hpA ⟨j.1, by omega⟩).1,
      getD_eq_getElem pivTargets [] (by omega)]; exact hpivNZ _ (List.getElem_mem _))
    (fun i j hij ↦ hpE i j ▸ evalPoly4_of_isEmpty x0 x1 x2 x3 ((hpA ⟨j.1, by omega⟩).2 ⟨i.1, hij⟩))
    kV (fun j ↦ by ext y; rw [boundary_vecOfTerms c hc x0 x1 x2 x3 sortW hwe spList hsp domWords
      hdom _ (hkc (by omega)), ← evalSparse_eq_lookupSparse, Pi.zero_apply]; exact
      evalSparse_of_isEmpty x0 x1 x2 x3 (hkA ⟨j.1, by omega⟩).1.1 _)
    kR (fun j ↦ by rw [hkE j j, evalPoly4_of_eqPoly4 x0 x1 x2 x3 (hkA ⟨j.1, by omega⟩).1.2,
      getD_eq_getElem kerTargets [] (by omega)]; exact hkerNZ _ (List.getElem_mem _))
    (fun i j hij ↦ hkE i j ▸ evalPoly4_of_isEmpty x0 x1 x2 x3 ((hkA ⟨j.1, by omega⟩).2 ⟨i.1, hij⟩))
  rw [kerDim_succ, hcert.2, hk_eq]

private lemma kerDim_m1_wtNeg5_zero (c : StructConst4 K) (hc : c.IsJacobi) (x0 x1 x2 x3 : K)
    (spL : List (Fin 6 × Fin 4 × Poly4)) (hsp : SpExpand c x0 x1 x2 x3 spL) (domWords : List
      (Fin 2 → Fin 16)) (hdomV : ValidWords (-5) domWords := by decide) (hdomNd :
      domWords.Nodup := by decide) (hlen : domWords.length = 28 := by rfl) (hall0 : domWords.all
      (fun v ↦ (normalizeSparse (bdSparseCol sortWord1 spL v)).isEmpty) = true := by decide) :
    kerDim (cotangentSuper c hc) 2 (-5) = 28 := by
  have hsp2 := (cotangentSuper_spaceDim_wtNeg5 c hc).2.2.1
  have hdom := list_valid_of_all c hc domWords hdomV
  let f : Fin domWords.length → SuperWord (cotangentSuper c hc).deg 2 (-5) := fun i ↦
    ⟨domWords[i.1], (hdom _ (List.getElem_mem i.2)).1, (hdom _ (List.getElem_mem i.2)).2⟩
  have hsurj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij ↦ Fin.ext (hdomNd.getElem_inj_iff.mp (congrArg Subtype.val hij)),
     by rw [Fintype.card_fin, hlen, ← spaceDim_eq_card, hsp2]⟩).2
  have hbd : boundary (cotangentSuper c hc) 1 (-5) = 0 := LinearMap.ext fun z ↦ by
    rw [show z = ∑ u, z u • Pi.single u 1 by ext v; simp [Pi.single_apply], map_sum,
      LinearMap.zero_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_; obtain ⟨i, rfl⟩ := hsurj u
    rw [map_smul, show boundary (cotangentSuper c hc) 1 (-5) (Pi.single (f i) 1) = 0 by
      ext y; rw [boundary_single_eq_evalSparse c hc x0 x1 x2 x3 sortWord1
        (wordEval_cotangent_one c hc) spL hsp, ← evalSparse_normalizeSparse x0 x1 x2 x3]
      exact evalSparse_of_isEmpty x0 x1 x2 x3
        (List.all_eq_true.mp hall0 _ (List.getElem_mem i.2)) _, smul_zero]
  rw [kerDim_succ, hbd, LinearMap.ker_zero, finrank_top, ← spaceDim_def, hsp2]

private lemma kerDim_m1_wtNeg5_one (c : StructConst4 K) (hc : c.IsJacobi) (x0 x1 x2 x3 : K)
    (spL : List (Fin 6 × Fin 4 × Poly4)) (hsp : SpExpand c x0 x1 x2 x3 spL) (u0 : Fin 2 → Fin 16)
    (y0 : Fin 1 → Fin 16) (target : Poly4) (hnz : evalPoly4 x0 x1 x2 x3 target ≠ 0) (hu0 :
      IsValidWord cotangentDeg u0 ∧ ∑ t, cotangentDeg (u0 t) = (-5 : ℤ) := by decide) (hy0 :
      IsValidWord cotangentDeg y0 ∧ ∑ t, cotangentDeg (y0 t) = (-5 : ℤ) := by decide) (heq :
      eqPoly4 (lookupSparse (bdSparseCol sortWord1 spL u0) y0) target = true := by decide) :
    kerDim (cotangentSuper c hc) 2 (-5) = 27 := by
  have hsd := cotangentSuper_spaceDim_wtNeg5 c hc
  let uW : SuperWord (cotangentSuper c hc).deg 2 (-5) := ⟨u0, cotangentSuper_deg_eq c hc ▸ hu0.1,
    by simp_rw [cotangentSuper_deg]; exact hu0.2⟩
  let yW : SuperWord (cotangentSuper c hc).deg 1 (-5) := ⟨y0, cotangentSuper_deg_eq c hc ▸ hy0.1,
    by simp_rw [cotangentSuper_deg]; exact hy0.2⟩
  have hne : boundary (cotangentSuper c hc) 1 (-5) (Pi.single uW 1) ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 yW; rw [boundary_single_eq_evalSparse c hc x0 x1 x2 x3 sortWord1
      (wordEval_cotangent_one c hc) spL hsp, evalSparse_eq_lookupSparse,
      evalPoly4_of_eqPoly4 x0 x1 x2 x3 heq, Pi.zero_apply] at h; exact hnz h
  have hpos : 0 < Module.finrank K (LinearMap.range (boundary (cotangentSuper c hc) 1 (-5))) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, ⟨Pi.single uW 1, rfl⟩⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩
  have hle : Module.finrank K (LinearMap.range (boundary (cotangentSuper c hc) 1 (-5))) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (by rw [← spaceDim_def, hsd.2.1])
  have hrn := LinearMap.finrank_range_add_finrank_ker (boundary (cotangentSuper c hc) 1 (-5))
  rw [← spaceDim_def, hsd.2.2.1] at hrn; rw [kerDim_succ]; omega

/-- Non-vanishing across a replicated constant list of `Poly4` polynomials. -/
lemma evalPoly4_mem_rep {x0 x1 x2 x3 : K} {n : ℕ} {q : Poly4}
    (hq : evalPoly4 x0 x1 x2 x3 q ≠ 0) : ∀ p ∈ List.replicate n q, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  fun _ hp ↦ (List.eq_of_mem_replicate hp).symm ▸ hq
/-- List-append lift of a universal predicate over list elements. -/
lemma forall_mem_append {α : Type*} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x :=
  fun x hx ↦ (List.mem_append.mp hx).elim (h1 x) (h2 x)
/-- Non-vanishing for every polynomial in `l` belonging to a verified nonzero list `allowed`. -/
lemma evalPoly4_mem_of_mem {x0 x1 x2 x3 : K} (allowed l : List Poly4) (hall : ∀ q ∈ allowed,
    evalPoly4 x0 x1 x2 x3 q ≠ 0) (hsub : l.all (fun p ↦ allowed.any (p == ·)) = true) :
    ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 := fun p hp ↦ by
  have hany := List.all_eq_true.mp hsub p hp
  simp only [List.any_eq_true, beq_iff_eq] at hany; rcases hany with ⟨q, hq, rfl⟩; exact hall p hq

end SparseBoundaryProofs

/-! ### Basis Word Tables and Structure-Constant Lists -/

section BasisData

private structure SparseCert where
  pivCols : List (List (ℕ × Poly4))
  pivRows : List ℕ
  pivTargets : List Poly4
  kerCols : List (List (ℕ × Poly4))
  kerRows : List ℕ
  kerTargets : List Poly4

private abbrev a4 := addPoly4
private abbrev m4 := mulPoly4
private abbrev rep := @List.replicate Poly4
private abbrev q12 := a4 (m4 (pX1 (-1)) (pX2 1)) (pX3 1)
private abbrev q12' := a4 (m4 (pX1 1) (pX2 1)) (pX3 (-1))
private abbrev words2_5 : List (Fin 2 → Fin 16) :=
  [![0,7], ![0,11], ![0,13], ![0,14], ![1,3], ![1,5], ![1,6], ![1,9], ![1,10], ![1,12],
   ![2,3], ![2,5], ![2,6], ![2,9], ![2,10], ![2,12], ![3,4], ![3,8], ![4,5], ![4,6],
   ![4,9], ![4,10], ![4,12], ![5,8], ![6,8], ![8,9], ![8,10], ![8,12]]
private abbrev words3_5 : List (Fin 3 → Fin 16) := [![0,0,3], ![0,0,5], ![0,0,6], ![0,0,9],
  ![0,0,10], ![0,0,12], ![0,1,2], ![0,1,4], ![0,1,8], ![0,2,4], ![0,2,8], ![0,4,8]]
private abbrev words4_5 : List (Fin 4 → Fin 16) := [![0,0,0,1], ![0,0,0,2], ![0,0,0,4], ![0,0,0,8]]
private abbrev spType1 : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1), (2, 2, pX0 1),
  (2, 3, pX1 1), (3, 2, q12), (3, 3, pX2 1), (4, 2, m4 (pX0 1) (pX2 1)), (4, 3, pX3 1)]
private abbrev spType1_c144z : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 2, pX0 1), (3, 2, pX3 1), (3, 3, pX2 1), (4, 2, m4 (pX0 1) (pX2 1)), (4, 3, pX3 1)]
private abbrev spType1_c143z : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 3, pX1 1), (3, 2, q12), (3, 3, pX2 1), (4, 3, pX3 1)]
private abbrev spType1_z13 : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 2, pX0 1), (3, 3, pX2 1), (4, 2, m4 (pX0 1) (pX2 1))]
private abbrev spType1_z0A : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 3, pX1 1), (3, 3, pX2 1), (4, 3, m4 (pX1 1) (pX2 1))]
/-- Sparse structure-constant table for normalized `type3Struct a b 1 0`. -/
@[expose] def spType3n : List (Fin 6 × Fin 4 × Poly4) :=
  [(0, 2, pC 1), (1, 3, pC 1), (2, 1, pX0 1), (2, 2, pX1 1), (2, 3, pC 1)]
/-- Sparse structure-constant table for normalized `type4Struct α 1 1`. -/
@[expose] def spType4n : List (Fin 6 × Fin 4 × Poly4) :=
  [(0, 2, pC 1), (1, 3, pC 1), (3, 0, pX0 1), (3, 2, pC 1), (3, 3, pC 1), (4, 3, pC 1)]
private abbrev spType4z : List (Fin 6 × Fin 4 × Poly4) :=
  [(0, 2, pC 1), (1, 3, pC 1), (3, 0, pX0 1), (3, 3, pX2 1)]
private abbrev spType5n : List (Fin 6 × Fin 4 × Poly4) :=
  [(0, 2, pC 1), (1, 3, pC 1), (2, 1, pX0 1), (2, 2, pX1 1)]
private abbrev spType6n : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 2, pX0 1), (3, 0, pX1 1), (3, 1, pX2 1), (4, 2, pX2 1), (5, 0, m4 (pX0 (-1)) (pX1 1)),
  (5, 1, m4 (pX0 (-1)) (pX2 1)), (5, 3, pX2 1)]
private abbrev spType6z : List (Fin 6 × Fin 4 × Poly4) := [(0, 2, pC 1), (1, 3, pC 1),
  (2, 2, pX0 1), (3, 0, pX1 1), (5, 0, m4 (pX0 (-1)) (pX1 1))]

private lemma sum_cCoord_eq {K : Type*} [CommRing K] (c : StructConst4 K) (f : Fin 6 → Fin 4 → K) :
    ∑ s : Fin 6, ∑ p : Fin 4, f s p * cCoord c s p = ∑ p : Fin 4, (f 0 p * c.c12 p +
      f 1 p * c.c13 p + f 2 p * c.c14 p + f 3 p * c.c23 p + f 4 p * c.c24 p +
      f 5 p * c.c34 p) := by
  have h : cCoord c 0 = c.c12 ∧ cCoord c 1 = c.c13 ∧ cCoord c 2 = c.c14 ∧ cCoord c 3 = c.c23 ∧
      cCoord c 4 = c.c24 ∧ cCoord c 5 = c.c34 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_six, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  simp only [← Finset.sum_add_distrib]

section SpOk
variable {K : Type*} [Field K]
private lemma spType1_ok (x0 x1 x2 x3 : K) : SpExpand (type1Struct x0 x1 x2 x3) x0 x1 x2 x3
    spType1 := fun _ ↦ by
  rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_add, evalPoly4_mul, evalPoly4_pC,
    evalPoly4_pX0, evalPoly4_pX1, evalPoly4_pX2, evalPoly4_pX3]; ring
private lemma spType1_c144z_ok (x0 x2 x3 : K) : SpExpand (type1Struct x0 0 x2 x3) x0 0 x2 x3
    spType1_c144z := fun _ ↦ by
  rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_mul, evalPoly4_pC, evalPoly4_pX0,
    evalPoly4_pX2, evalPoly4_pX3]; ring
private lemma spType1_c143z_ok (x1 x2 x3 : K) : SpExpand (type1Struct 0 x1 x2 x3) 0 x1 x2 x3
    spType1_c143z := fun _ ↦ by
  rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_add, evalPoly4_mul, evalPoly4_pC,
    evalPoly4_pX1, evalPoly4_pX2, evalPoly4_pX3]; ring
private lemma spType1_z13_ok (x0 x2 : K) : SpExpand (type1Struct x0 0 x2 0) x0 0 x2 0
    spType1_z13 := fun _ ↦ by
  rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_mul, evalPoly4_pC, evalPoly4_pX0,
    evalPoly4_pX2]; ring
private lemma spType1_z0A_ok (x1 x2 : K) : SpExpand (type1Struct 0 x1 x2 (x1 * x2)) 0 x1 x2 0
    spType1_z0A := fun _ ↦ by
  rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_mul, evalPoly4_pC, evalPoly4_pX1,
    evalPoly4_pX2]; ring
/-- Structure-constant expansion lemma for `spType3n`. -/
lemma spType3n_ok (a b : K) (f : Fin 6 → Fin 4 → K) : ∑ s, ∑ p, f s p * cCoord
    (type3Struct a b 1 0) s p = (spType3n.map fun t ↦ f t.1 t.2.1 * evalPoly4 a b 0 0 t.2.2).sum :=
  by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, spType3n, evalPoly4_pC, evalPoly4_pX0,
    evalPoly4_pX1]; ring
/-- Structure-constant expansion lemma for `spType4n`. -/
lemma spType4n_ok (α : K) (f : Fin 6 → Fin 4 → K) : ∑ s, ∑ p, f s p * cCoord
    (type4Struct α 1 1) s p = (spType4n.map fun t ↦ f t.1 t.2.1 * evalPoly4 α 0 0 0 t.2.2).sum :=
  by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, spType4n, evalPoly4_pC, evalPoly4_pX0]; ring
private lemma spType4z_ok (x0 x2 : K) : SpExpand (type4Struct x0 x2 0) x0 0 x2 0 spType4z :=
  fun _ ↦ by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_pC, evalPoly4_pX0,
    evalPoly4_pX2]; ring
private lemma spType5n_ok (x0 x1 : K) : SpExpand (type5Struct x0 x1 0) x0 x1 0 0 spType5n :=
  fun _ ↦ by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_pC, evalPoly4_pX0,
    evalPoly4_pX1]; ring
private lemma spType6n_ok (x0 x1 x2 : K) : SpExpand (type6Struct x0 x1 0 x2) x0 x1 x2 0 spType6n :=
  fun _ ↦ by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_mul, evalPoly4_pC,
    evalPoly4_pX0, evalPoly4_pX1, evalPoly4_pX2]; ring
private lemma spType6z_ok (x0 x1 : K) : SpExpand (type6Struct x0 x1 0 0) x0 x1 0 0 spType6z :=
  fun _ ↦ by rw [sum_cCoord_eq]; simp [Fin.sum_univ_four, evalPoly4_mul, evalPoly4_pC,
    evalPoly4_pX0, evalPoly4_pX1]; ring
end SpOk

private lemma wtNeg5_m2_check {K : Type*} [Field K] (c : StructConst4 K) (hc : c.IsJacobi)
    (k : ℕ) (x0 x1 x2 x3 : K) (spL : List (Fin 6 × Fin 4 × Poly4)) (hsp : SpExpand c x0 x1 x2 x3
    spL) (cert : SparseCert) (hpNZ : ∀ p ∈ cert.pivTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (hkNZ :
    ∀ p ∈ cert.kerTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (hcard : cert.pivCols.length + k = 12 :=
    by rfl) (hk : cert.kerCols.length = k := by rfl) (hp : checkPivots sortWord2 spL words3_5
    words2_5 cert.pivCols cert.pivRows cert.pivTargets = true := by decide) (hker : checkKernels
    sortWord2 spL words3_5 cert.kerCols cert.kerRows cert.kerTargets = true := by decide) :
    kerDim (cotangentSuper c hc) 3 (-5) = k := triangular_of_checks c hc 2 cert.pivCols.length k
  (-5) x0 x1 x2 x3 sortWord2 (wordEval_cotangent_two c hc · · ·) spL hsp words3_5 words2_5 (by
  decide) (by decide) (by decide) ((cotangentSuper_spaceDim_wtNeg5 c hc).2.2.2.1.trans hcard.symm)
  cert.pivCols cert.pivRows cert.pivTargets rfl hp hpNZ cert.kerCols cert.kerRows cert.kerTargets
  hk hker hkNZ
private lemma wtNeg5_m3_check {K : Type*} [Field K] (c : StructConst4 K) (hc : c.IsJacobi)
    (k : ℕ) (x0 x1 x2 x3 : K) (spL : List (Fin 6 × Fin 4 × Poly4)) (hsp : SpExpand c x0 x1 x2 x3
    spL) (cert : SparseCert) (hpNZ : ∀ p ∈ cert.pivTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (hkNZ :
    ∀ p ∈ cert.kerTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (hcard : cert.pivCols.length + k = 4 :=
    by rfl) (hk : cert.kerCols.length = k := by rfl) (hp : checkPivots sortWord3 spL words4_5
    words3_5 cert.pivCols cert.pivRows cert.pivTargets = true := by decide) (hker : checkKernels
    sortWord3 spL words4_5 cert.kerCols cert.kerRows cert.kerTargets = true := by decide) :
    kerDim (cotangentSuper c hc) 4 (-5) = k := triangular_of_checks c hc 3 cert.pivCols.length k
  (-5) x0 x1 x2 x3 sortWord3 (wordEval_cotangent_three c hc · · ·) spL hsp words4_5 words3_5 (by
  decide) (by decide) (by decide) ((cotangentSuper_spaceDim_wtNeg5 c hc).2.2.2.2.1.trans
  hcard.symm) cert.pivCols cert.pivRows cert.pivTargets rfl hp hpNZ cert.kerCols cert.kerRows
  cert.kerTargets hk hker hkNZ

private abbrev c1 := pC 1
private abbrev cm1 := pC (-1)
private abbrev c2 := pC 2
private abbrev cm2 := pC (-2)
private abbrev pH3 : List (List (ℕ × Poly4)) := [[(4, c1)], [(5, c1)], [(5, cm1), (11, c2)]]
private abbrev certT1_z13 : SparseCert := ⟨pH3 ++ [[(5, m4 (pX0 1) (pX2 1)), (7, c2)],
  [(4, pX2 1), (8, c2)], [(5, pX0 (-1)), (9, c2)], [(4, cm1), (10, c2)]], [0, 1, 17, 4, 5, 10, 11],
  rep 3 c2 ++ rep 4 cm2, [[(0, c1)], [(6, c1)], [(1, c1), (5, m4 (pX0 1) (pX2 1))],
  [(2, c1), (5, pX0 (-1))], [(3, c1), (4, pX2 1)]], [0, 6, 1, 2, 3], rep 5 c1⟩
private abbrev certT1_z0A : SparseCert := ⟨pH3 ++ [[(7, c1)], [(9, c1)], [(4, pX2 1), (8, c2)],
  [(4, cm1), (10, c2)]], [0, 1, 17, 4, 10, 5, 11], rep 3 c2 ++ [cm1, cm1, cm2, cm2], [[(0, c1)],
  [(1, c1)], [(2, c1)], [(6, c1)], [(3, c1), (4, pX2 1)]], [0, 1, 2, 6, 3], rep 5 c1⟩
private abbrev certT1_c144z : SparseCert := ⟨pH3 ++ [[(5, pX0 (-1)), (9, c2)], [(4, cm1),
  (10, c2)], [(4, pX3 1), (5, m4 (pX0 1) (pX2 1)), (7, c2)], [(4, pX2 1), (5, pX3 1), (8, c2)],
  [(3, c1), (4, pX2 1), (5, pX3 1)]], [0, 1, 17, 10, 11, 4, 5, 3], rep 3 c2 ++ rep 4 cm2 ++
  [m4 (pX3 2) (pX3 2)], [[(0, c1)], [(6, c1)], [(1, pX3 1), (3, m4 (pX0 (-1)) (pX2 1)), (4, a4
  (m4 (pX0 (-1)) (m4 (pX2 1) (pX2 1))) (m4 (pX3 1) (pX3 1)))], [(2, pX3 1), (3, pX0 1),
  (4, m4 (pX0 1) (pX2 1))]], [0, 6, 1, 2], [c1, c1, pX3 1, pX3 1]⟩
private abbrev certT1_c143z : SparseCert := ⟨pH3 ++ [[(9, c1)], [(4, cm1), (10, c2)], [(4, q12),
  (5, m4 (pX1 1) q12'), (7, c2)], [(4, pX2 1), (5, q12), (8, c2)], [(3, c1), (4, pX2 1),
  (5, q12)]], [0, 1, 17, 10, 11, 4, 5, 2], rep 3 c2 ++ [cm1] ++ rep 3 cm2 ++
  [m4 (pX1 (-2)) q12'], [[(0, c1)], [(2, c1)], [(6, c1)], [(1, cm1), (3, pX1 (-1)),
  (4, pX3 (-1))]], [0, 2, 6, 1], rep 3 c1 ++ [cm1]⟩
private abbrev certT1_gen : SparseCert := ⟨pH3 ++ [[(5, pX0 (-1)), (9, c2)], [(4, cm1), (10, c2)],
  [(4, q12), (5, a4 (m4 (pX0 1) (pX2 1)) (m4 (pX1 1) q12')), (7, c2)], [(4, pX2 1), (5, q12),
  (8, c2)], [(2, c1), (5, pX0 (-1))]], [0, 1, 17, 10, 11, 4, 5, 2], rep 3 c2 ++ rep 4 cm2 ++
  [m4 (pX0 (-2)) (pX1 1)], [[(0, c1)], [(6, c1)], [(1, pX0 (-1)), (2, a4 (m4 (pX0 (-1)) (pX2 1))
  (m4 (pX1 (-1)) q12')), (4, m4 (pX0 1) q12')], [(2, q12'), (3, pX0 (-1)), (4, m4 (pX0 (-1))
  (pX2 1))]], [0, 6, 1, 3], [c1, c1, pX0 (-1), pX0 (-1)]⟩
private abbrev certT4 : SparseCert := ⟨pH3 ++ [[(9, c1)], [(4, c1), (7, c2)], [(4, cm1), (10, c2)],
  [(4, c1), (5, c1), (8, c2)], [(6, c1)], [(3, c1), (4, c1), (5, c1)]], [0, 1, 17, 10, 4, 11, 5,
  12, 3], rep 3 c2 ++ [cm1] ++ rep 3 cm2 ++ [pX0 1, a4 (pX0 2) (pC 4)], [[(0, c1)], [(2, c1)],
  [(1, c1), (4, c1)]], [0, 2, 1], rep 3 c1⟩
private abbrev certT35 (lastTgt : List Poly4) : SparseCert := ⟨pH3 ++ [[(7, c1)], [(8, c1)],
  [(5, pX1 (-1)), (9, c2)], [(4, cm1), (10, c2)], [(6, c1)], [(2, c1), (5, pX1 (-1))]], [0, 1, 17,
  4, 5, 10, 11, 7, 2], rep 3 c2 ++ [cm1, cm1, cm2, cm2] ++ lastTgt, [[(0, c1)], [(1, c1)],
  [(3, c1)]], [0, 1, 3], rep 3 c1⟩
private abbrev certT6z : SparseCert := ⟨pH3 ++ [[(7, c1)], [(8, c1)], [(5, pX0 (-1)), (9, c2)],
  [(4, cm1), (10, c2)], [(6, c1)], [(3, c1)]], [0, 1, 17, 4, 5, 10, 11, 12, 3], rep 3 c2 ++ [cm1,
  cm1, cm2, cm2, pX1 1, pX1 2], [[(1, c1)], [(0, c1), (3, pX0 1)], [(2, c1), (5, pX0 (-1))]],
  [1, 0, 2], rep 3 c1⟩
private abbrev certT6n : SparseCert := ⟨[[(7, c1)], [(8, c1)], [(6, c1)], [(9, c1)], [(10, c1)],
  [(11, c1)], [(0, c1)], [(1, c1)], [(3, c1)]], [4, 5, 6, 10, 11, 17, 0, 1, 2], [cm1, cm1,
  pX2 (-1), cm1, cm1, c1] ++ rep 3 (pX2 (-2)), [[(1, pX0 1), (2, pX2 1)], [(0, c1), (3, pX0 1),
  (4, pX2 1)], [(1, c1), (5, pX2 1)]], [2, 4, 5], rep 3 (pX2 1)⟩
private abbrev certM3_01 (piv3 : Poly4) : SparseCert :=
  ⟨[[(2, c1)], [(3, c1)], [(1, c1)]], [0, 1, 3], [pC 3, pC 3, piv3], [[(0, c1)]], [0], [c1]⟩
private abbrev certM3_1 (piv3 : Poly4) : SparseCert :=
  ⟨[[(2, c1)], [(3, c1)], [(0, c1)]], [0, 1, 2], [pC 3, pC 3, piv3], [[(1, c1)]], [1], [c1]⟩

end BasisData

/-! ### Weight `-5` Homology, Remark 3.1 Degenerate Branches, and Three-Class Separation -/

section WeightNeg5
variable {K : Type*} [Field K]

private abbrev stdPolys : List Poly4 := [c1, cm1, c2, cm2]
private lemma nzL {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0) (qs : List Poly4) (hqs : ∀ q ∈ qs,
    evalPoly4 x0 x1 x2 x3 q ≠ 0) {l : List Poly4} (hl : l.all (fun p ↦ (stdPolys ++ qs).any
    (p == ·)) = true) : ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  evalPoly4_mem_of_mem (stdPolys ++ qs) l (forall_mem_append (fun _ h ↦ by
    simp only [stdPolys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [evalPoly4_pC, h2]) hqs) hl
private lemma nz0 {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0) {l : List Poly4} (hl : l.all (fun p ↦
    stdPolys.any (p == ·)) = true := by decide) : ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  nzL h2 [] (by simp) hl
private lemma nz1 {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0) (q : Poly4) (hq : evalPoly4 x0 x1 x2 x3 q
    ≠ 0) {l : List Poly4} (hl : l.all (fun p ↦ (stdPolys ++ [q]).any (p == ·)) = true := by
      decide) :
    ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 := nzL h2 [q] (fun _ hp ↦
  (List.mem_singleton.mp hp).symm ▸ hq) hl
private lemma nz2 {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0) (q₁ q₂ : Poly4) (hq₁ : evalPoly4 x0 x1 x2 x3
    q₁ ≠ 0) (hq₂ : evalPoly4 x0 x1 x2 x3 q₂ ≠ 0) {l : List Poly4} (hl : l.all (fun p ↦ (stdPolys ++
    [q₁, q₂]).any (p == ·)) = true := by decide) : ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  nzL h2 [q₁, q₂] (fun _ hp ↦ (List.mem_cons.mp hp).elim (· ▸ hq₁) fun h ↦
    (List.mem_singleton.mp h).symm ▸ hq₂) hl
private lemma nzC3 {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (q : Poly4)
    (hq : evalPoly4 x0 x1 x2 x3 q ≠ 0) {l : List Poly4} (hl : l.all (fun p ↦ (stdPolys ++
    [pC 3, q]).any (p == ·)) = true := by decide) : ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  nz2 h2 (pC 3) q (by simp [evalPoly4_pC, h3]) hq hl

private abbrev WtNeg5Prop (c : StructConst4 K) (hc : c.IsJacobi) (k2 k3 k4 b1 b2 b3 : ℕ) :
    Prop := let S := cotangentSuper c hc
  kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = k2 ∧ kerDim S 3 (-5) = k3 ∧ kerDim S 4 (-5) = k4 ∧
  kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = b1 ∧ betti S 2 (-5) = b2 ∧ betti S 3 (-5) = b3 ∧
  betti S 4 (-5) = k4 ∧ betti S 5 (-5) = 1

private lemma wtNeg5_summary (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0)
    {k2 k3 k4 b1 b2 b3 : ℕ} (hk2 : kerDim (cotangentSuper c hc) 2 (-5) = k2) (hk3 : kerDim
    (cotangentSuper c hc) 3 (-5) = k3) (hk4 : kerDim (cotangentSuper c hc) 4 (-5) = k4) (hb1 :
    1 - (28 - k2) = b1 := by rfl) (hb2 : k2 - (12 - k3) = b2 := by rfl) (hb3 : k3 - (4 - k4) = b3
    := by rfl) : WtNeg5Prop c hc k2 k3 k4 b1 b2 b3 := by
  have hsp := cotangentSuper_spaceDim_wtNeg5 c hc
  have htop : spaceDim (cotangentSuper c hc) 5 (-5) = 1 ∧ spaceDim (cotangentSuper c hc) 6 (-5)
      = 0 ∧ kerDim (cotangentSuper c hc) 5 (-5) = 1 ∧ betti (cotangentSuper c hc) 5 (-5) = 1 := by
    simpa using cotangentSuper_spaceDim_neg_top c hc h2 (k := 5) (by omega)
  have hk1 : kerDim (cotangentSuper c hc) 1 (-5) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (boundary (cotangentSuper c hc) 0 (-5))
    have h0 := (Submodule.finrank_le (LinearMap.range (boundary (cotangentSuper c hc) 0
      (-5)))).trans_eq (by rw [← spaceDim_def, hsp.1])
    rw [← spaceDim_def, hsp.2.1] at hrn; rw [kerDim_succ]; omega
  exact ⟨hk1, hk2, hk3, hk4, htop.2.2.1, by rw [betti_eq_sub_kerDim, hk1, hk2, hsp.2.2.1, hb1],
    by rw [betti_eq_sub_kerDim, hk2, hk3, hsp.2.2.2.1, hb2], by rw [betti_eq_sub_kerDim, hk3, hk4,
    hsp.2.2.2.2.1, hb3], by rw [betti_eq_sub_kerDim, hk4, htop.2.2.1, hsp.2.2.2.2.2.1]; omega,
    htop.2.2.2⟩

private lemma wtNeg5_of_certs {c c' : StructConst4 K} {hc : c.IsJacobi} {hc' : c'.IsJacobi}
    (h2 : (2 : K) ≠ 0) (e : Lie4 c hc ≃ₗ⁅K⁆ Lie4 c' hc') (x0 x1 x2 x3 : K) (spL : List (Fin 6 ×
    Fin 4 × Poly4)) (hsp : SpExpand c' x0 x1 x2 x3 spL) (k2 k3 k4 b1 b2 b3 : ℕ) (hk2 : kerDim
    (cotangentSuper c' hc') 2 (-5) = k2) (c3 : SparseCert) (hp3 : ∀ p ∈ c3.pivTargets, evalPoly4
    x0 x1 x2 x3 p ≠ 0) (hk3p : ∀ p ∈ c3.kerTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (c4 : SparseCert)
    (hp4 : ∀ p ∈ c4.pivTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0) (hk4p : ∀ p ∈ c4.kerTargets,
    evalPoly4 x0 x1 x2 x3 p ≠ 0) (hc3 : c3.pivCols.length + k3 = 12 := by rfl) (hk3 :
    c3.kerCols.length = k3 := by rfl) (hpiv3 : checkPivots sortWord2 spL words3_5 words2_5
    c3.pivCols c3.pivRows c3.pivTargets = true := by decide) (hker3 : checkKernels sortWord2 spL
    words3_5 c3.kerCols c3.kerRows c3.kerTargets = true := by decide) (hc4 : c4.pivCols.length + k4
    = 4 := by rfl) (hk4 : c4.kerCols.length = k4 := by rfl) (hpiv4 : checkPivots sortWord3 spL
    words4_5 words3_5 c4.pivCols c4.pivRows c4.pivTargets = true := by decide) (hker4 :
    checkKernels sortWord3 spL words4_5 c4.kerCols c4.kerRows c4.kerTargets = true := by decide)
    (hb1 : 1 - (28 - k2) = b1 := by rfl) (hb2 : k2 - (12 - k3) = b2 := by rfl) (hb3 : k3 - (4 - k4)
    = b3 := by rfl) : WtNeg5Prop c hc k2 k3 k4 b1 b2 b3 := wtNeg5_summary c hc h2
  ((cotangentSuper_kerDim_eq e h2 2 (-5)).trans hk2) ((cotangentSuper_kerDim_eq e h2 3 (-5)).trans
  (wtNeg5_m2_check c' hc' k3 x0 x1 x2 x3 spL hsp c3 hp3 hk3p hc3 hk3 hpiv3 hker3))
  ((cotangentSuper_kerDim_eq e h2 4 (-5)).trans (wtNeg5_m3_check c' hc' k4 x0 x1 x2 x3 spL hsp c4
  hp4 hk4p hc4 hk4 hpiv4 hker4)) hb1 hb2 hb3

/-- Remark 3.1 (`Type 1, m = 2`): `kerDim 2 (-5) = 28` if `c144 = 0 ∧ c244 = 0`, else `27`. -/
theorem remark_3_1_type1_m2 [DecidableEq K] (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) :
    kerDim (cotangentSuper (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)) 2 (-5) = if c144 = 0 ∧ c244 = 0 then 28 else 27 := by
  by_cases h1 : c144 = 0
  · by_cases h3 : c244 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h3⟩ h]; subst h1 h3
      exact kerDim_m1_wtNeg5_zero (type1Struct c143 0 c234 0) _ c143 0 c234 0 spType1_z13
        (spType1_z13_ok c143 c234) words2_5
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 h3]
      exact kerDim_m1_wtNeg5_one (type1Struct c143 c144 c234 c244) _ c143 c144 c234 c244 spType1
        (spType1_ok c143 c144 c234 c244) ![0, 13] ![15] (a4 (m4 (pX1 1) (pX2 1)) (pX3 (-2)))
        (by simp [evalPoly4_add, evalPoly4_mul, evalPoly4_pX1, evalPoly4_pX2, evalPoly4_pX3, h1,
          h2, h3])
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1]
    exact kerDim_m1_wtNeg5_one (type1Struct c143 c144 c234 c244) _ c143 c144 c234 c244 spType1
      (spType1_ok c143 c144 c234 c244) ![0, 14] ![15] (pX1 1) (by simpa [evalPoly4_pX1] using h1)

/-- Sharp repaired Remark 3.1 (`Type 1, m = 3`): `kerDim 3 (-5) = 4` iff
`(c144 ≠ 0 ∨ c244 ≠ 0) ∧ (c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0)`, and `5` otherwise. -/
theorem remark_3_1_type1_m3 [DecidableEq K] (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) :
    kerDim (cotangentSuper (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)) 3 (-5) =
      if (c144 ≠ 0 ∨ c244 ≠ 0) ∧ (c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0) then 4 else 5 := by
  by_cases h13 : c144 = 0 ∧ c244 = 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by tauto)]; rcases h13 with ⟨rfl, rfl⟩
    exact wtNeg5_m2_check (type1Struct c143 0 c234 0) _ 5 c143 0 c234 0 spType1_z13
      (spType1_z13_ok c143 c234) certT1_z13 (nz0 h2) (nz0 h2)
  · by_cases h0A : c143 = 0 ∧ c144 * c234 - c244 = 0
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by tauto)]; rcases h0A with ⟨rfl, hA⟩
      have hc244 : c244 = c144 * c234 := (sub_eq_zero.mp hA).symm; subst hc244
      exact wtNeg5_m2_check (type1Struct 0 c144 c234 (c144 * c234)) _ 5 0 c144 c234 0
        spType1_z0A (spType1_z0A_ok c144 c234) certT1_z0A (nz0 h2) (nz0 h2)
    · have ht : (c144 ≠ 0 ∨ c244 ≠ 0) ∧ (c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0) := by tauto
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; by_cases hc144 : c144 = 0
      · have hc244 : c244 ≠ 0 := by tauto
        subst hc144; exact wtNeg5_m2_check (type1Struct c143 0 c234 c244) _ 4 c143 0 c234 c244
          spType1_c144z (spType1_c144z_ok c143 c234 c244) certT1_c144z (nz1 h2 (m4 (pX3 2) (pX3
          2)) (by simp [evalPoly4_mul, evalPoly4_pX3, h2, hc244])) (nz1 h2 (pX3 1) (by simp
          [evalPoly4_pX3, hc244]))
      · by_cases hc143 : c143 = 0
        · have hA : c144 * c234 - c244 ≠ 0 := by tauto
          have hnz : evalPoly4 0 c144 c234 c244 (m4 (pX1 (-2)) q12') ≠ 0 := by
            simp only [evalPoly4_mul, evalPoly4_add, evalPoly4_pX1, evalPoly4_pX2, evalPoly4_pX3,
              Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, neg_mul]
            rw [show -(2 * c144 * (c144 * c234 + -c244)) = (-2 * c144) * (c144 * c234 - c244) by
              ring]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hc144) hA
          subst hc143; exact wtNeg5_m2_check (type1Struct 0 c144 c234 c244) _ 4 0 c144 c234 c244
            spType1_c143z (spType1_c143z_ok c144 c234 c244) certT1_c143z
            (nz1 h2 (m4 (pX1 (-2)) q12') hnz) (nz0 h2)
        · exact wtNeg5_m2_check (type1Struct c143 c144 c234 c244) _ 4 c143 c144 c234 c244 spType1
            (spType1_ok c143 c144 c234 c244) certT1_gen (nz1 h2 (m4 (pX0 (-2)) (pX1 1)) (by simp
            [evalPoly4_mul, evalPoly4_pX0, evalPoly4_pX1, h2, hc143, hc144])) (nz1 h2 (pX0 (-1))
            (by simp [evalPoly4_pX0, hc143]))

/-- Remark 3.1 Case 1 refutation: `kerDim 3 (-5) = 6` never occurs for `Type 1`. -/
theorem remark_3_1_type1_m3_ne_six (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0) :
    kerDim (cotangentSuper (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)) 3 (-5) ≠ 6 := by
  classical
  rw [remark_3_1_type1_m3 c143 c144 c234 c244 h2]; split_ifs <;> decide
/-- Remark 3.1 Case 1 refutation (`engel-like-w3.tex:1061`): at `(1, 0, 0, 0)`, `c143 ≠ 0` yet
`kerDim 3 (-5) = 5 ≠ 4`. -/
theorem remark_3_1_type1_m3_c143_false (h2 : (2 : K) ≠ 0) : (1 : K) ≠ 0 ∧ kerDim
    (cotangentSuper (type1Struct (1 : K) 0 0 0) (type1_isJacobi 1 0 0 0)) 3 (-5) ≠ 4 := by
  classical
  refine ⟨one_ne_zero, ?_⟩; rw [remark_3_1_type1_m3 (1 : K) 0 0 0 h2]; simp
/-- Remark 3.1 Case 1 refutation (`engel-like-w3.tex:1082`): at `(0, 1, 1, 1)`, `c143 = 0` and
`c144 * c234 - c244 = 0`, yet `kerDim 3 (-5) = 5 ≠ 6`. -/
theorem remark_3_1_type1_m3_A_zero_false (h2 : (2 : K) ≠ 0) : (0 : K) = 0 ∧ (1 : K) * 1 - 1 = 0 ∧
    kerDim (cotangentSuper (type1Struct (0 : K) 1 1 1) (type1_isJacobi 0 1 1 1)) 3 (-5) ≠ 6 :=
  ⟨rfl, by ring, remark_3_1_type1_m3_ne_six 0 1 1 1 h2⟩
/-- Remark 3.1 Case 1 refutation (`engel-like-w3.tex:1088`): at `(0, 1, 1, 0)`, `c143 = 0`,
`c144 * c234 - c244 ≠ 0`, and `c244 = 0`, yet `kerDim 3 (-5) = 4 ≠ 5`. -/
theorem remark_3_1_type1_m3_c244_zero_false (h2 : (2 : K) ≠ 0) : (0 : K) = 0 ∧ (1 : K) * 1 - 0 ≠ 0 ∧
    (0 : K) = 0 ∧ kerDim (cotangentSuper (type1Struct (0 : K) 1 1 0) (type1_isJacobi 0 1 1 0)) 3
      (-5) ≠ 5 := by
  classical
  refine ⟨rfl, by simp, rfl, ?_⟩; rw [remark_3_1_type1_m3 (0 : K) 1 1 0 h2]; simp

/-- Exact `wt = -5` homology table for generic `Type 1` over any field `K` with `(2 : K) ≠ 0`
and `(3 : K) ≠ 0`: `KerD = [1, 27, 4, 2, 1]` and `Bett = [0, 19, 2, 2, 1]`. -/
theorem cotangentSuper_wtNeg5_type1 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h1 : c144 ≠ 0 ∨ c244 ≠ 0) (h2' : c143 ≠ 0 ∨ c144 * c234 - c244 ≠ 0) :
    let S := cotangentSuper (type1Struct c143 c144 c234 c244)
      (type1_isJacobi c143 c144 c234 c244)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 27 ∧ kerDim S 3 (-5) = 4 ∧
    kerDim S 4 (-5) = 2 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 0 ∧
    betti S 2 (-5) = 19 ∧ betti S 3 (-5) = 2 ∧ betti S 4 (-5) = 2 ∧ betti S 5 (-5) = 1 := by
  classical
  have hk2 := remark_3_1_type1_m2 c143 c144 c234 c244 h2
  rw [ite_eq_right_iff.mpr (by tauto)] at hk2
  have hk3 := remark_3_1_type1_m3 c143 c144 c234 c244 h2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2'⟩ h] at hk3
  exact wtNeg5_summary _ _ h2 hk2 hk3 (wtNeg5_m3_check (type1Struct c143 c144 c234 c244)
    (type1_isJacobi c143 c144 c234 c244) 2 c143 c144 c234 c244 spType1 (spType1_ok c143 c144 c234
    c244) ⟨[[(2, c1)], [(3, c1)]], [0, 1], [pC 3, pC 3], [[(0, c1)], [(1, c1)]], [0, 1], [c1, c1]⟩
    (evalPoly4_mem_rep (n := 2) (by simp [evalPoly4_pC, h3])) (nz0 h2))

/-- Remark 3.1 (`Type 4, m = 2`): `kerDim 2 (-5) = 28` if `c244 = 0`, else `27`. -/
theorem remark_3_1_type4_m2 [DecidableEq K] (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0) :
    kerDim (cotangentSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)) 2 (-5)
      = if c244 = 0 then 28 else 27 := by
  by_cases hc244 : c244 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc244 h]; subst hc244
    exact kerDim_m1_wtNeg5_zero (type4Struct c231 c234 0) _ c231 0 c234 0 spType4z
      (spType4z_ok c231 c234) words2_5
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc244,
      cotangentSuper_kerDim_eq (type4_normalize_iso c231 c234 c244 hc244) h2 2 (-5)]
    exact kerDim_m1_wtNeg5_one (type4Struct (c231 / c244 ^ 2) 1 1) _ (c231 / c244 ^ 2) 0 0 0
      spType4n (spType4n_ok _) ![0, 13] ![15] cm2 (by simpa [evalPoly4_pC] using neg_ne_zero.mpr h2)

/-- Exact `wt = -5` homology table for generic `Type 4` (`c244 ≠ 0`, `c231 ≠ 0`,
`c231 + 2 * c244 ^ 2 ≠ 0`): `KerD = [1, 27, 3, 1, 1]` and `Bett = [0, 18, 0, 1, 1]`. -/
theorem cotangentSuper_wtNeg5_type4 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hc244 : c244 ≠ 0) (hc231 : c231 ≠ 0) (hc231' : c231 + 2 * c244 ^ 2 ≠ 0) :
    let S := cotangentSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 27 ∧ kerDim S 3 (-5) = 3 ∧
    kerDim S 4 (-5) = 1 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 0 ∧
    betti S 2 (-5) = 18 ∧ betti S 3 (-5) = 0 ∧ betti S 4 (-5) = 1 ∧ betti S 5 (-5) = 1 := by
  let α : K := c231 / c244 ^ 2; have hα : α ≠ 0 := div_ne_zero hc231 (pow_ne_zero 2 hc244)
  have hα2 : 2 * α + 4 ≠ 0 := by rw [show 2 * α + 4 = 2 * (c231 + 2 * c244 ^ 2) / c244 ^ 2 by
    dsimp [α]; field_simp; ring]; exact div_ne_zero (mul_ne_zero h2 hc231') (pow_ne_zero 2 hc244)
  exact wtNeg5_of_certs h2 (type4_normalize_iso c231 c234 c244 hc244) α 0 0 0 spType4n
    (spType4n_ok α) 27 3 1 0 18 0 (kerDim_m1_wtNeg5_one (type4Struct α 1 1) _ α 0 0 0 spType4n
    (spType4n_ok α) ![0, 13] ![15] cm2 (by simp [evalPoly4_pC, h2])) certT4 (nz2 h2 (pX0 1)
    (a4 (pX0 2) (pC 4)) (by simp [evalPoly4_pX0, hα]) (by simp [evalPoly4_add, evalPoly4_pX0,
    evalPoly4_pC, hα2])) (nz0 h2) (certM3_1 (pX0 3)) (nzC3 h2 h3 (pX0 3) (by simp [evalPoly4_pX0,
    h3, hα])) (nz0 h2)

/-- Exact `wt = -5` homology table for generic `Type 2` via `type2_iso_type4`. -/
theorem cotangentSuper_wtNeg5_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0)
    (hD' : c144 ^ 2 - 4 * c143 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    let S := cotangentSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 27 ∧ kerDim S 3 (-5) = 3 ∧
    kerDim S 4 (-5) = 1 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 0 ∧
    betti S 2 (-5) = 18 ∧ betti S 3 (-5) = 0 ∧ betti S 4 (-5) = 1 ∧ betti S 5 (-5) = 1 := by
  have e := type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA
  have hD2 : -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 * (1 : K) ^ 2 ≠ 0 := by
    rw [show -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 * (1 : K) ^ 2 = (c144 ^ 2 - 4 * c143) /
      c144 ^ 2 by field_simp; ring]; exact div_ne_zero hD' (pow_ne_zero 2 hc144)
  have h4 := cotangentSuper_wtNeg5_type4 (-(c144 ^ 2 + 4 * c143) / c144 ^ 2)
    (1 / (c144 * c234 - c244)) 1 h2 h3 one_ne_zero
    (div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero 2 hc144)) hD2
  exact wtNeg5_summary _ (type2_isJacobi c143 c144 c234 c244 h2 hc144) h2
    ((cotangentSuper_kerDim_eq e h2 2 (-5)).trans h4.2.1) ((cotangentSuper_kerDim_eq e h2 3
    (-5)).trans h4.2.2.1) ((cotangentSuper_kerDim_eq e h2 4 (-5)).trans h4.2.2.2.1)

/-- Exact `wt = -5` homology table for generic `Type 3` (`c144 ≠ 0`, `c142 ≠ 0`,
`c142 + c143 * c144 ≠ 0`): `KerD = [1, 27, 3, 1, 1]` and `Bett = [0, 18, 0, 1, 1]`. -/
theorem cotangentSuper_wtNeg5_type3 (c142 c143 c144 c244 : K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0) (hsum : c142 + c143 * c144 ≠ 0) :
    let S := cotangentSuper (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 27 ∧ kerDim S 3 (-5) = 3 ∧
    kerDim S 4 (-5) = 1 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 0 ∧
    betti S 2 (-5) = 18 ∧ betti S 3 (-5) = 0 ∧ betti S 4 (-5) = 1 ∧ betti S 5 (-5) = 1 := by
  let a : K := c142 / c144 ^ 3; let b : K := c143 / c144 ^ 2
  have ha : a ≠ 0 := div_ne_zero hc142 (pow_ne_zero 3 hc144)
  have hab : -(2 * a) + -(2 * b) ≠ 0 := by
    rw [show -(2 * a) + -(2 * b) = -2 * (c142 + c143 * c144) / c144 ^ 3 by
      dsimp [a, b]; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hsum) (pow_ne_zero 3 hc144)
  exact wtNeg5_of_certs h2 (type3NormIso c142 c143 c144 c244 hc144) a b 0 0 spType3n
    (spType3n_ok a b) 27 3 1 0 18 0 (kerDim_m1_wtNeg5_one (type3Struct a b 1 0) _ a b 0 0
    spType3n (spType3n_ok a b) ![0, 14] ![15] c1 (by simp [evalPoly4_pC])) (certT35 [pX0 (-1),
    a4 (pX0 (-2)) (pX1 (-2))]) (nz2 h2 (pX0 (-1)) (a4 (pX0 (-2)) (pX1 (-2))) (by simp
    [evalPoly4_pX0, ha]) (by simp [evalPoly4_add, evalPoly4_pX0, evalPoly4_pX1, hab])) (nz0 h2)
    (certM3_01 (pX0 3)) (nzC3 h2 h3 (pX0 3) (by simp [evalPoly4_pX0, h3, ha])) (nz0 h2)

/-- Exact `wt = -5` homology table for generic `Type 5` (`c142 ≠ 0`): `KerD = [1, 28, 3, 1, 1]`
and `Bett = [1, 19, 0, 1, 1]`. -/
theorem cotangentSuper_wtNeg5_type5 (c142 c143 c234 : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hc142 : c142 ≠ 0) :
    let S := cotangentSuper (type5Struct c142 c143 c234) (type5_isJacobi c142 c143 c234)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 28 ∧ kerDim S 3 (-5) = 3 ∧
    kerDim S 4 (-5) = 1 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 1 ∧
    betti S 2 (-5) = 19 ∧ betti S 3 (-5) = 0 ∧ betti S 4 (-5) = 1 ∧ betti S 5 (-5) = 1 :=
  wtNeg5_of_certs h2 (type5ZeroIso c142 c143 c234) c142 c143 0 0 spType5n (spType5n_ok c142 c143)
    28 3 1 1 19 0 (kerDim_m1_wtNeg5_zero (type5Struct c142 c143 0) _ c142 c143 0 0 spType5n
    (spType5n_ok c142 c143) words2_5) (certT35 [pX0 (-1), pX0 (-2)]) (nz2 h2 (pX0 (-1)) (pX0 (-2))
    (by simp [evalPoly4_pX0, hc142]) (by simp [evalPoly4_pX0, h2, hc142])) (nz0 h2)
    (certM3_01 (pX0 3)) (nzC3 h2 h3 (pX0 3) (by simp [evalPoly4_pX0, h3, hc142])) (nz0 h2)

/-- Exact `wt = -5` homology table for generic `Type 6` (`c231 ≠ 0 ∨ c344 ≠ 0`):
`KerD = [1, 28, 3, 1, 1]` and `Bett = [1, 19, 0, 1, 1]`. -/
theorem cotangentSuper_wtNeg5_type6 (c143 c231 c234 c344 : K) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h6 : c231 ≠ 0 ∨ c344 ≠ 0) :
    let S := cotangentSuper (type6Struct c143 c231 c234 c344)
      (type6_isJacobi c143 c231 c234 c344)
    kerDim S 1 (-5) = 1 ∧ kerDim S 2 (-5) = 28 ∧ kerDim S 3 (-5) = 3 ∧
    kerDim S 4 (-5) = 1 ∧ kerDim S 5 (-5) = 1 ∧ betti S 1 (-5) = 1 ∧
    betti S 2 (-5) = 19 ∧ betti S 3 (-5) = 0 ∧ betti S 4 (-5) = 1 ∧ betti S 5 (-5) = 1 := by
  let c231' : K := c231 + c344 * c234; have e := type6ZeroIso c143 c231 c234 c344
  by_cases hc344 : c344 = 0
  · have hc231' : c231' ≠ 0 := h6.elim (fun h ↦ by simpa [c231', hc344] using h) (absurd hc344)
    subst hc344; exact wtNeg5_of_certs h2 e c143 c231' 0 0 spType6z (spType6z_ok c143 c231')
      28 3 1 1 19 0 (kerDim_m1_wtNeg5_zero (type6Struct c143 c231' 0 0) _ c143 c231' 0 0 spType6z
      (spType6z_ok c143 c231') words2_5) certT6z (nz2 h2 (pX1 1) (pX1 2) (by simp [evalPoly4_pX1,
      hc231']) (by simp [evalPoly4_pX1, h2, hc231'])) (nz0 h2) (certM3_1 (pX1 3)) (nzC3 h2 h3
      (pX1 3) (by simp [evalPoly4_pX1, h3, hc231'])) (nz0 h2)
  · exact wtNeg5_of_certs h2 e c143 c231' c344 0 spType6n (spType6n_ok c143 c231' c344) 28 3 1 1
      19 0 (kerDim_m1_wtNeg5_zero (type6Struct c143 c231' 0 c344) _ c143 c231' c344 0 spType6n
      (spType6n_ok c143 c231' c344) words2_5) certT6n (nz2 h2 (pX2 (-1)) (pX2 (-2)) (by simp
      [evalPoly4_pX2, hc344]) (by simp [evalPoly4_pX2, h2, hc344])) (nz1 h2 (pX2 1) (by simp
      [evalPoly4_pX2, hc344])) ⟨[[(2, c1)], [(3, c1)], [(1, c1)]], [0, 1, 2], [pC 3, pC 3, pX2 3],
      [[(0, pX2 1), (1, pX1 (-1))]], [0], [pX2 1]⟩ (nzC3 h2 h3 (pX2 3) (by simp [evalPoly4_pX2, h3,
      hc344])) (nz1 h2 (pX2 1) (by simp [evalPoly4_pX2, hc344]))

/-- Section 3 three-class separation at weight `-5` (`engel-like-w3.tex:909-911`): over any
field `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, weight-`-5` Betti numbers separate the
six generic Engel-like families into `{Type 1}`, `{Type 2, Type 3, Type 4}`, and `{Type 5,
Type 6}`. -/
theorem cotangent_wtNeg5_three_classes (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a143 a144 a234
    a244 : K) (ha1 : a144 ≠ 0 ∨ a244 ≠ 0) (ha2 : a143 ≠ 0 ∨ a144 * a234 - a244 ≠ 0) (b143 b144
    b234 b244 : K) (hb144 : b144 ≠ 0) (hbD : b144 ^ 2 + 4 * b143 ≠ 0) (hbD' : b144 ^ 2 - 4 * b143
    ≠ 0) (hbA : b144 * b234 - b244 ≠ 0) (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) (hc142 : c142
    ≠ 0) (hcsum : c142 + c143 * c144 ≠ 0) (d231 d234 d244 : K) (hd244 : d244 ≠ 0) (hd231 : d231 ≠
    0) (hd231' : d231 + 2 * d244 ^ 2 ≠ 0) (e142 e143 e234 : K) (he142 : e142 ≠ 0) (f143 f231 f234
    f344 : K) (hf : f231 ≠ 0 ∨ f344 ≠ 0) :
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type2Lie b143 b144 b234 b244 h2 hb144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type3Lie c142 c143 c144 c244 hc144) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type4Lie d231 d234 d244) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type1Lie a143 a144 a234 a244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type2Lie b143 b144 b234 b244 h2 hb144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type5Lie e142 e143 e234) ∧
    IsEmpty (Type4Lie d231 d234 d244 ≃ₗ⁅K⁆ Type6Lie f143 f231 f234 f344) := by
  have h1 := cotangentSuper_wtNeg5_type1 a143 a144 a234 a244 h2 h3 ha1 ha2
  have h2' := cotangentSuper_wtNeg5_type2 b143 b144 b234 b244 h2 h3 hb144 hbD hbD' hbA
  have h3' := cotangentSuper_wtNeg5_type3 c142 c143 c144 c244 h2 h3 hc144 hc142 hcsum
  have h4 := cotangentSuper_wtNeg5_type4 d231 d234 d244 h2 h3 hd244 hd231 hd231'
  have h5 := cotangentSuper_wtNeg5_type5 e142 e143 e234 h2 h3 he142
  have h6 := cotangentSuper_wtNeg5_type6 f143 f231 f234 f344 h2 h3 hf
  have f {m : ℕ} {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
      (h : betti (cotangentSuper c₁ hc₁) m (-5) ≠ betti (cotangentSuper c₂ hc₂) m (-5)) :
      IsEmpty (Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) := ⟨fun e ↦ h (cotangentSuper_betti_eq e h2 m (-5))⟩
  exact ⟨f (m := 3) (by omega), f (m := 3) (by omega), f (m := 3) (by omega), f (m := 3)
    (by omega), f (m := 3) (by omega), f (m := 1) (by omega), f (m := 1) (by omega), f (m := 1)
    (by omega), f (m := 1) (by omega), f (m := 1) (by omega), f (m := 1) (by omega)⟩

end WeightNeg5

end Papers.arxiv_2212_14495
