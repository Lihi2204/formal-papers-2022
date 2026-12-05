module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.OrthogonalWeingartenEnumeration
public import Papers.arxiv_2210_00639.LowOrderMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Order Orthogonal Weingarten Expansion of CV Moments

This module develops the general-order orthogonal Weingarten representation of the rotated CV
moments (Section 3.6 /  of `arXiv:2210.00639v1`):

1. **Double-sum joint orthogonality (Lemma 4 / )**:
   `Papers.arxiv_2210_00639.joint_orthogonality_multiKronecker` contracts $\mathbf{U}$ and
   $\mathbf{V}$ against `Matrix.pairingDelta σ` for arbitrary order $q$.
2. **Reference pairing, coset-type, and coset trace (Lemma 5 / )**:
   `Papers.arxiv_2210_00639.refMatching`, `Papers.arxiv_2210_00639.cosetTrace`,
   `Papers.arxiv_2210_00639.cosetTrace_eq`,
   `Papers.arxiv_2210_00639.cosetNormalizedTrace`,
   `Papers.arxiv_2210_00639.sum_multiKronecker_dupTuple`, and
   `Papers.arxiv_2210_00639.sum_multiKronecker_dupTuple_eq_cosetTrace`.
3. **General-order Weingarten moment formulas**:
   `Papers.arxiv_2210_00639.cvMoment_eq_sum_weingarten`,
   `Papers.arxiv_2210_00639.cvMoment_eq_sum_weingarten_cosetTrace`,
   and `Papers.arxiv_2210_00639.cvCenteredMoment_eq_sum_weingarten` (,
   via Lemma 6 /  in `LowOrderMoments.lean`).
   (Closed-form $q = 3, 4$ Weingarten matrices and $\mathbb{E}({\tt CV}_c^4)$ follow in
   `Papers.arxiv_2210_00639.WeingartenFourthOrder`.)

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.6 (, lines 666--751) & Appendix (, lines 986--998):
    `joint_orthogonality_multiKronecker` (Lemma 4 / ), `refMatching`,
    `cosetTrace`, `cosetTrace_eq`, `cosetNormalizedTrace`,
    `sum_multiKronecker_dupTuple`, `sum_multiKronecker_dupTuple_eq_cosetTrace`
    (Lemma 5 / ), `cvMoment_eq_sum_weingarten`,
    `cvMoment_eq_sum_weingarten_cosetTrace`, and
    `cvCenteredMoment_eq_sum_weingarten`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Reference Pairing, Duplicated Tuples, and Lemma 4 -/

section WeingartenLemmas

/-- Canonical pair-list `[(0, 1), (2, 3), ..., (2q - 2, 2q - 1)]` defining the reference
pairing $\sigma_0$. -/
def refPairingList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | q + 1 => (0, 1) :: (refPairingList q).map fun p ↦ (p.1 + 2, p.2 + 2)

/-- Membership of `refPairingList q` in `Matrix.allPairingLists q`. -/
theorem refPairingList_mem :
    ∀ q : ℕ, refPairingList q ∈ Matrix.allPairingLists q
  | 0 => by simp [refPairingList]
  | q + 1 => by
    rw [Matrix.allPairingLists_succ, List.mem_flatMap]
    refine ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨refPairingList q,
      refPairingList_mem q, ?_⟩⟩
    simp [refPairingList]

private lemma mem_refPairingList_pair :
    ∀ (q r : ℕ), r < q → (2 * r, 2 * r + 1) ∈ refPairingList q
  | 0, _, hr => by omega
  | q + 1, 0, _ => by simp [refPairingList]
  | q + 1, r + 1, hr => by
    simp only [refPairingList, List.mem_cons, List.mem_map, Prod.mk.injEq]
    right
    refine ⟨(2 * r, 2 * r + 1), mem_refPairingList_pair q r (by omega), by omega, by omega⟩

/-- The canonical reference pairing $\sigma_0 = (0\,1)(2\,3)\cdots(2q-2, 2q-1)$ on `Fin (2 * q)`. -/
def refMatching (q : ℕ) : TauCeti.PerfectMatching (Fin (2 * q)) :=
  Matrix.pairListToPairing q ⟨refPairingList q, refPairingList_mem q⟩

private lemma refMatching_apply_even (q : ℕ) (r : Fin q) :
    (refMatching q).val ⟨2 * r.val, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
  have hval : (refMatching q).val = Matrix.pairListToPerm q (refPairingList q) := rfl
  rw [hval, Matrix.pairListToPerm_apply_eq_iff q (refPairingList_mem q)]
  exact Or.inl (mem_refPairingList_pair q r.val r.isLt)

private lemma refMatching_apply_odd (q : ℕ) (r : Fin q) :
    (refMatching q).val ⟨2 * r.val + 1, by omega⟩ = ⟨2 * r.val, by omega⟩ := by
  have hval : (refMatching q).val = Matrix.pairListToPerm q (refPairingList q) := rfl
  rw [hval, Matrix.pairListToPerm_apply_eq_iff q (refPairingList_mem q)]
  exact Or.inr (mem_refPairingList_pair q r.val r.isLt)

private lemma refMatching_div_two (q : ℕ) (x : Fin (2 * q)) :
    ((refMatching q).val x).val / 2 = x.val / 2 := by
  rcases Nat.even_or_odd x.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hx : x = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, refMatching_apply_even q ⟨r, by omega⟩]
    dsimp only
    omega
  · have hx : x = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hx, refMatching_apply_odd q ⟨r, by omega⟩]
    dsimp only
    omega

private lemma refMatching_apply_two_mul {q r : ℕ} (hr : r < q) :
    ((refMatching q).val ⟨2 * r, by omega⟩).val = 2 * r + 1 := by
  simpa using congrArg Fin.val (refMatching_apply_even q ⟨r, hr⟩)

private lemma refMatching_apply_two_mul_add_one {q r : ℕ} (hr : r < q) :
    ((refMatching q).val ⟨2 * r + 1, by omega⟩).val = 2 * r := by
  simpa using congrArg Fin.val (refMatching_apply_odd q ⟨r, hr⟩)

/-- Duplicated multi-index $\bm{\alpha}\bm{\alpha} = (\alpha_1\alpha_1\dots\alpha_q\alpha_q)
\in [m]^{2q}$ constructed from $\bm{\alpha} \in [m]^q$. -/
def dupTuple {m q : ℕ} (α : Fin q → Fin m) : Fin (2 * q) → Fin m :=
  fun r ↦ α ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩

/-- Evaluation of `dupTuple` on an index `r : Fin (2 * q)`. -/
@[simp, grind =]
theorem dupTuple_apply {m q : ℕ} (α : Fin q → Fin m) (r : Fin (2 * q)) :
    dupTuple α r = α ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩ := rfl

private lemma pairingDelta_refMatching_dupTuple {m q : ℕ} (α : Fin q → Fin m) :
    Matrix.pairingDelta (refMatching q) (dupTuple α) = 1 := by
  rw [Matrix.pairingDelta_eq_one_iff]
  intro r
  simp only [dupTuple_apply]
  congr 1
  exact Fin.ext (refMatching_div_two q r)

private def splitTwoEquiv (q : ℕ) : Fin 2 ⊕ Fin (2 * q) ≃ Fin (2 * (q + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma splitTwoEquiv_inl_zero (q : ℕ) :
    splitTwoEquiv q (Sum.inl 0) = ⟨0, by omega⟩ := rfl

private lemma splitTwoEquiv_inl_one (q : ℕ) :
    splitTwoEquiv q (Sum.inl 1) = ⟨1, by omega⟩ := rfl

private lemma splitTwoEquiv_inr (q : ℕ) (r : Fin (2 * q)) :
    splitTwoEquiv q (Sum.inr r) = ⟨r.val + 2, by omega⟩ := by
  ext
  simp [splitTwoEquiv, finSumFinEquiv]

private lemma pairingDelta_refMatching_succ {m q : ℕ} (a : Fin (2 * (q + 1)) → Fin m) :
    Matrix.pairingDelta (refMatching (q + 1)) a =
      (if a ⟨0, by omega⟩ = a ⟨1, by omega⟩ then (1 : ℝ) else 0) *
        Matrix.pairingDelta (refMatching q)
          (fun r : Fin (2 * q) ↦ a ⟨r.val + 2, by omega⟩) := by
  have hiff : (∀ x : Fin (2 * (q + 1)), a ((refMatching (q + 1)).val x) = a x) ↔
      a ⟨0, by omega⟩ = a ⟨1, by omega⟩ ∧
        ∀ r : Fin (2 * q),
          a ⟨((refMatching q).val r).val + 2, by omega⟩ = a ⟨r.val + 2, by omega⟩ := by
    refine ⟨fun hall ↦ ⟨?_, fun r ↦ ?_⟩, fun ⟨h01, htail⟩ x ↦ ?_⟩
    · have h1 := hall ⟨1, by omega⟩
      have h0eq : (refMatching (q + 1)).val ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (refMatching_apply_two_mul_add_one (q := q + 1) (r := 0) (by omega))
      rw [h0eq] at h1
      exact h1
    · rcases Nat.mod_two_eq_zero_or_one r.val with hmod | hmod
      · have hs : r.val / 2 < q := by omega
        have hstep := hall ⟨2 * (r.val / 2 + 1) + 1, by omega⟩
        have heq1 : (refMatching (q + 1)).val ⟨2 * (r.val / 2 + 1) + 1, by omega⟩ =
            ⟨r.val + 2, by omega⟩ :=
          Fin.ext (by rw [refMatching_apply_two_mul_add_one (by omega)]; dsimp only; omega)
        have hL : (⟨((refMatching q).val r).val + 2, by omega⟩ : Fin (2 * (q + 1))) =
            ⟨2 * (r.val / 2 + 1) + 1, by omega⟩ := by
          have hr_eq : r = ⟨2 * (r.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          refine Fin.ext (by
            dsimp only
            rw [hr_eq, refMatching_apply_two_mul hs]
            omega)
        rw [heq1] at hstep
        rw [hL]
        exact hstep.symm
      · have hs : r.val / 2 < q := by omega
        have hstep := hall ⟨2 * (r.val / 2 + 1), by omega⟩
        have heq1 : (refMatching (q + 1)).val ⟨2 * (r.val / 2 + 1), by omega⟩ =
            ⟨r.val + 2, by omega⟩ :=
          Fin.ext (by rw [refMatching_apply_two_mul (by omega)]; dsimp only; omega)
        have hL : (⟨((refMatching q).val r).val + 2, by omega⟩ : Fin (2 * (q + 1))) =
            ⟨2 * (r.val / 2 + 1), by omega⟩ := by
          have hr_eq : r = ⟨2 * (r.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          refine Fin.ext (by
            dsimp only
            rw [hr_eq, refMatching_apply_two_mul_add_one hs]
            omega)
        rw [heq1] at hstep
        rw [hL]
        exact hstep.symm
    · rcases Nat.mod_two_eq_zero_or_one x.val with hmod | hmod
      · cases hxv : x.val with
        | zero =>
          have hx : x = ⟨0, by omega⟩ := Fin.ext hxv
          have heq : (refMatching (q + 1)).val ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
            Fin.ext (refMatching_apply_two_mul (q := q + 1) (r := 0) (by omega))
          rw [hx, heq]
          exact h01.symm
        | succ k =>
          have hs : (k + 1) / 2 - 1 < q := by omega
          have hx : x = ⟨2 * (((k + 1) / 2 - 1) + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have heq : (refMatching (q + 1)).val ⟨2 * (((k + 1) / 2 - 1) + 1), by omega⟩ =
              ⟨2 * ((k + 1) / 2 - 1) + 1 + 2, by omega⟩ :=
            Fin.ext (by rw [refMatching_apply_two_mul (by omega)]; dsimp only; omega)
          have hstep := htail ⟨2 * ((k + 1) / 2 - 1), by omega⟩
          have hL : (⟨((refMatching q).val ⟨2 * ((k + 1) / 2 - 1), by omega⟩).val + 2,
              by omega⟩ : Fin (2 * (q + 1))) =
              ⟨2 * ((k + 1) / 2 - 1) + 1 + 2, by omega⟩ :=
            Fin.ext (by dsimp only; rw [refMatching_apply_two_mul hs])
          have hR : (⟨(⟨2 * ((k + 1) / 2 - 1), by omega⟩ : Fin (2 * q)).val + 2,
              by omega⟩ : Fin (2 * (q + 1))) = x :=
            Fin.ext (by dsimp only; omega)
          nth_rw 1 [hx]
          rw [heq, ← hL, hstep, hR]
      · cases hxv : x.val with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            have hx : x = ⟨1, by omega⟩ := Fin.ext hxv
            have heq : (refMatching (q + 1)).val ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
              Fin.ext (refMatching_apply_two_mul_add_one (q := q + 1) (r := 0) (by omega))
            rw [hx, heq]
            exact h01
          | succ k' =>
            have hs : k' / 2 < q := by omega
            have hx : x = ⟨2 * (k' / 2 + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have heq : (refMatching (q + 1)).val ⟨2 * (k' / 2 + 1) + 1, by omega⟩ =
                ⟨2 * (k' / 2) + 2, by omega⟩ :=
              Fin.ext (by rw [refMatching_apply_two_mul_add_one (by omega)]; dsimp only; omega)
            have hstep := htail ⟨2 * (k' / 2) + 1, by omega⟩
            have hL : (⟨((refMatching q).val ⟨2 * (k' / 2) + 1, by omega⟩).val + 2,
                by omega⟩ : Fin (2 * (q + 1))) = ⟨2 * (k' / 2) + 2, by omega⟩ :=
              Fin.ext (by dsimp only; rw [refMatching_apply_two_mul_add_one hs])
            have hR : (⟨(⟨2 * (k' / 2) + 1, by omega⟩ : Fin (2 * q)).val + 2,
                by omega⟩ : Fin (2 * (q + 1))) = x :=
              Fin.ext (by dsimp only; omega)
            nth_rw 1 [hx]
            rw [heq, ← hL, hstep, hR]
  simp only [Matrix.pairingDelta_def]
  have h0eq : (⟨0, by omega⟩ : Fin (2 * (q + 1))) = 0 := rfl
  have h1eq : (⟨1, by omega⟩ : Fin (2 * (q + 1))) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  rw [h0eq, h1eq] at hiff ⊢
  by_cases h01 : a 0 = a 1
  · by_cases htail : ∀ r : Fin (2 * q),
        a ⟨((refMatching q).val r).val + 2, by omega⟩ = a ⟨r.val + 2, by omega⟩
    · have hall := hiff.mpr ⟨h01, htail⟩
      simp [hall, h01, htail]
    · have hnot : ¬ ∀ x : Fin (2 * (q + 1)), a ((refMatching (q + 1)).val x) = a x :=
        fun hall ↦ htail (hiff.mp hall).2
      simp [hnot, h01, htail]
  · have hnot : ¬ ∀ x : Fin (2 * (q + 1)), a ((refMatching (q + 1)).val x) = a x :=
      fun hall ↦ h01 (hiff.mp hall).1
    simp [hnot, h01]

private lemma joint_orthogonality_multiKronecker_refMatching {n m : ℕ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1) :
    ∀ (q : ℕ) (ω : Fin (2 * q) → Fin m),
      (∑ i : Fin (2 * q) → Fin n,
        (∏ r : Fin (2 * q), V (i r) (ω r)) *
          ∑ a : Fin (2 * q) → Fin m,
            Matrix.pairingDelta (refMatching q) a *
              ∏ r : Fin (2 * q), U (i r) (a r)) =
        Matrix.pairingDelta (refMatching q) ω
  | 0, ω => by
    simp [Matrix.pairingDelta_def]
  | q + 1, ω => by
    let e := splitTwoEquiv q
    let ei : (Fin 2 → Fin n) × (Fin (2 * q) → Fin n) ≃ (Fin (2 * (q + 1)) → Fin n) :=
      (Equiv.sumArrowEquivProdArrow (α := Fin 2) (β := Fin (2 * q)) (γ := Fin n)).symm.trans
        (Equiv.piCongrLeft' (fun _ ↦ Fin n) e)
    let ea : (Fin 2 → Fin m) × (Fin (2 * q) → Fin m) ≃ (Fin (2 * (q + 1)) → Fin m) :=
      (Equiv.sumArrowEquivProdArrow (α := Fin 2) (β := Fin (2 * q)) (γ := Fin m)).symm.trans
        (Equiv.piCongrLeft' (fun _ ↦ Fin m) e)
    have hein0 : ∀ p : (Fin 2 → Fin n) × (Fin (2 * q) → Fin n), ei p ⟨0, by omega⟩ = p.1 0 := by
      intro p; rw [← splitTwoEquiv_inl_zero q]; rfl
    have hein1 : ∀ p : (Fin 2 → Fin n) × (Fin (2 * q) → Fin n), ei p ⟨1, by omega⟩ = p.1 1 := by
      intro p; rw [← splitTwoEquiv_inl_one q]; rfl
    have heinr : ∀ (p : (Fin 2 → Fin n) × (Fin (2 * q) → Fin n)) (r : Fin (2 * q)),
        ei p ⟨r.val + 2, by omega⟩ = p.2 r := by
      intro p r
      rw [← splitTwoEquiv_inr q r]
      dsimp [ei, e, Equiv.sumArrowEquivProdArrow]
      simp
    have hea0 : ∀ p : (Fin 2 → Fin m) × (Fin (2 * q) → Fin m), ea p ⟨0, by omega⟩ = p.1 0 := by
      intro p; rw [← splitTwoEquiv_inl_zero q]; rfl
    have hea1 : ∀ p : (Fin 2 → Fin m) × (Fin (2 * q) → Fin m), ea p ⟨1, by omega⟩ = p.1 1 := by
      intro p; rw [← splitTwoEquiv_inl_one q]; rfl
    have hear : ∀ (p : (Fin 2 → Fin m) × (Fin (2 * q) → Fin m)) (r : Fin (2 * q)),
        ea p ⟨r.val + 2, by omega⟩ = p.2 r := by
      intro p r
      rw [← splitTwoEquiv_inr q r]
      dsimp [ea, e, Equiv.sumArrowEquivProdArrow]
      simp
    have hreindex_i :
        (∑ i : Fin (2 * (q + 1)) → Fin n,
          (∏ r : Fin (2 * (q + 1)), V (i r) (ω r)) *
            ∑ a : Fin (2 * (q + 1)) → Fin m,
              Matrix.pairingDelta (refMatching (q + 1)) a *
                ∏ r : Fin (2 * (q + 1)), U (i r) (a r)) =
        ∑ p : (Fin 2 → Fin n) × (Fin (2 * q) → Fin n),
          ((V (p.1 0) (ω ⟨0, by omega⟩) * V (p.1 1) (ω ⟨1, by omega⟩)) *
            ∑ a₀ : Fin 2 → Fin m,
              (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (p.1 0) (a₀ 0) * U (p.1 1) (a₀ 1))) *
          ((∏ r : Fin (2 * q), V (p.2 r) (ω ⟨r.val + 2, by omega⟩)) *
            ∑ a' : Fin (2 * q) → Fin m,
              Matrix.pairingDelta (refMatching q) a' *
                ∏ r : Fin (2 * q), U (p.2 r) (a' r)) := by
      refine (Fintype.sum_equiv ei _ _ fun p ↦ ?_).symm
      have hV : (∏ r : Fin (2 * (q + 1)), V (ei p r) (ω r)) =
          (V (p.1 0) (ω ⟨0, by omega⟩) * V (p.1 1) (ω ⟨1, by omega⟩)) *
            ∏ r : Fin (2 * q), V (p.2 r) (ω ⟨r.val + 2, by omega⟩) := by
        rw [← Fintype.prod_equiv e _ _ fun x ↦ rfl, Fintype.prod_sum_type, Fin.prod_univ_two]
        simp only [e, splitTwoEquiv_inl_zero, splitTwoEquiv_inl_one, splitTwoEquiv_inr,
          hein0, hein1, heinr]
      have ha_sum :
          (∑ a : Fin (2 * (q + 1)) → Fin m,
            Matrix.pairingDelta (refMatching (q + 1)) a *
              ∏ r : Fin (2 * (q + 1)), U (ei p r) (a r)) =
          (∑ a₀ : Fin 2 → Fin m,
            (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (p.1 0) (a₀ 0) * U (p.1 1) (a₀ 1))) *
          (∑ a' : Fin (2 * q) → Fin m,
            Matrix.pairingDelta (refMatching q) a' *
              ∏ r : Fin (2 * q), U (p.2 r) (a' r)) := by
        rw [← Fintype.sum_equiv ea _ _ fun q' ↦ rfl, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        have hU : (∏ r : Fin (2 * (q + 1)), U (ei p r) (ea (a₀, a') r)) =
            (U (p.1 0) (a₀ 0) * U (p.1 1) (a₀ 1)) *
              ∏ r : Fin (2 * q), U (p.2 r) (a' r) := by
          rw [← Fintype.prod_equiv e _ _ fun x ↦ rfl, Fintype.prod_sum_type, Fin.prod_univ_two]
          simp only [e, splitTwoEquiv_inl_zero, splitTwoEquiv_inl_one, splitTwoEquiv_inr,
            hein0, hein1, heinr, hea0, hea1, hear]
        have hwg : Matrix.pairingDelta (refMatching (q + 1)) (ea (a₀, a')) =
            (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) *
              Matrix.pairingDelta (refMatching q) a' := by
          rw [pairingDelta_refMatching_succ]
          have h2 : (fun r : Fin (2 * q) ↦ ea (a₀, a') ⟨r.val + 2, by omega⟩) = a' :=
            funext fun r ↦ hear (a₀, a') r
          rw [hea0, hea1, h2]
        rw [hwg, hU]
        ring
      rw [hV, ha_sum]
      ring
    rw [hreindex_i, Fintype.sum_prod_type]
    have hfactor :
        (∑ x : Fin 2 → Fin n, ∑ y : Fin (2 * q) → Fin n,
          (V (x 0) (ω ⟨0, by omega⟩) * V (x 1) (ω ⟨1, by omega⟩) *
            ∑ a₀ : Fin 2 → Fin m,
              (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (x 0) (a₀ 0) * U (x 1) (a₀ 1))) *
          ((∏ r : Fin (2 * q), V (y r) (ω ⟨r.val + 2, by omega⟩)) *
            ∑ a' : Fin (2 * q) → Fin m,
              Matrix.pairingDelta (refMatching q) a' *
                ∏ r : Fin (2 * q), U (y r) (a' r))) =
        (∑ x : Fin 2 → Fin n,
          V (x 0) (ω ⟨0, by omega⟩) * V (x 1) (ω ⟨1, by omega⟩) *
            ∑ a₀ : Fin 2 → Fin m,
              (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (x 0) (a₀ 0) * U (x 1) (a₀ 1))) *
        (∑ y : Fin (2 * q) → Fin n,
          (∏ r : Fin (2 * q), V (y r) (ω ⟨r.val + 2, by omega⟩)) *
            ∑ a' : Fin (2 * q) → Fin m,
              Matrix.pairingDelta (refMatching q) a' *
                ∏ r : Fin (2 * q), U (y r) (a' r)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor,
      joint_orthogonality_multiKronecker_refMatching hjoint q
        (fun r : Fin (2 * q) ↦ ω ⟨r.val + 2, by omega⟩),
      pairingDelta_refMatching_succ ω]
    congr 1
    have hhead_a : ∀ i₀ : Fin 2 → Fin n,
        (∑ a₀ : Fin 2 → Fin m,
          (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (i₀ 0) (a₀ 0) * U (i₀ 1) (a₀ 1))) =
        ∑ x : Fin m, U (i₀ 0) x * U (i₀ 1) x := by
      intro i₀
      rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin m))
        (fun a₀ : Fin 2 → Fin m ↦
          (if a₀ 0 = a₀ 1 then (1 : ℝ) else 0) * (U (i₀ 0) (a₀ 0) * U (i₀ 1) (a₀ 1)))
        (fun p : Fin m × Fin m ↦
          (if p.1 = p.2 then (1 : ℝ) else 0) * (U (i₀ 0) p.1 * U (i₀ 1) p.2))
        (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : ∀ y : Fin m,
          (if x = y then (1 : ℝ) else 0) * (U (i₀ 0) x * U (i₀ 1) y) =
          if y = x then U (i₀ 0) x * U (i₀ 1) y else 0 := fun y ↦ by
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hhead_a]
    rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
      (fun x : Fin 2 → Fin n ↦
        V (x 0) (ω ⟨0, by omega⟩) * V (x 1) (ω ⟨1, by omega⟩) * ∑ z : Fin m, U (x 0) z * U (x 1) z)
      (fun p : Fin n × Fin n ↦
        V p.1 (ω ⟨0, by omega⟩) * V p.2 (ω ⟨1, by omega⟩) * ∑ z : Fin m, U p.1 z * U p.2 z)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hdot : (∑ x : Fin n, ∑ y : Fin n,
        (V x (ω ⟨0, by omega⟩) * V y (ω ⟨1, by omega⟩)) * ∑ z : Fin m, U x z * U y z) =
        ∑ z : Fin m, (∑ x : Fin n, U x z * V x (ω ⟨0, by omega⟩)) *
          (∑ y : Fin n, U y z * V y (ω ⟨1, by omega⟩)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hswap : ∀ x : Fin n,
          (∑ y : Fin n, ∑ z : Fin m,
            V x (ω ⟨0, by omega⟩) * V y (ω ⟨1, by omega⟩) * (U x z * U y z)) =
          ∑ z : Fin m, ∑ y : Fin n,
            V x (ω ⟨0, by omega⟩) * V y (ω ⟨1, by omega⟩) * (U x z * U y z) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hdot]
    exact joint_orthogonality_dot hjoint (ω ⟨0, by omega⟩) (ω ⟨1, by omega⟩)

private lemma pairingJoinType_self_parts {q : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * q))) :
    (Matrix.pairingJoinType σ σ).parts = Multiset.replicate q 1 := by
  refine Multiset.eq_replicate.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.card_parts_pairingJoinType, Matrix.pairingLoopCount_self]
  · have hpos : 0 < x := (Matrix.pairingJoinType σ σ).parts_pos hx
    have hsum := (Matrix.pairingJoinType σ σ).parts_sum
    have hcard := Matrix.card_parts_pairingJoinType σ σ
    rw [Matrix.pairingLoopCount_self] at hcard
    have hle : (Matrix.pairingJoinType σ σ).parts.card + (x - 1) ≤
        (Matrix.pairingJoinType σ σ).parts.sum := by
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
      rw [hs, Multiset.card_cons, Multiset.sum_cons]
      have h1 : s.card ≤ s.sum := by
        have hpos_s : ∀ y ∈ s, 1 ≤ y := fun y hy ↦
          (Matrix.pairingJoinType σ σ).parts_pos (hs ▸ Multiset.mem_cons_of_mem hy)
        clear hs hsum hcard hpos hx
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha := hpos_s a (Multiset.mem_cons_self a s)
          have ih' := ih (fun y hy ↦ hpos_s y (Multiset.mem_cons_of_mem hy))
          simp only [Multiset.card_cons, Multiset.sum_cons]
          omega
      omega
    omega

/-- Lemma 4 (, Section 3.6 and Appendix lines 986--998 of
`arXiv:2210.00639v1`): general double-sum joint orthogonality against any pairing
$\sigma \in \mathcal{P}_{2q}$. -/
theorem joint_orthogonality_multiKronecker {n m q : ℕ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) (ω : Fin (2 * q) → Fin m) :
    (∑ i : Fin (2 * q) → Fin n,
      (∏ r : Fin (2 * q), V (i r) (ω r)) *
        ∑ a : Fin (2 * q) → Fin m,
          Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r)) =
      Matrix.pairingDelta σ ω := by
  have htype : Matrix.pairingJoinType (refMatching q) (refMatching q) =
      Matrix.pairingJoinType σ σ :=
    Nat.Partition.ext
      ((pairingJoinType_self_parts (refMatching q)).trans (pairingJoinType_self_parts σ).symm)
  obtain ⟨π, hπ, _⟩ := Matrix.exists_perm_congr_eq_of_pairingJoinType_eq htype
  subst hπ
  have hmk_ω : Matrix.pairingDelta ((refMatching q).congr π) ω =
      Matrix.pairingDelta (refMatching q) (ω ∘ π) := by
    convert Matrix.pairingDelta_congr (refMatching q) π (ω ∘ π) using 2
    ext r; simp
  rw [hmk_ω]
  have hreindex_i :
      (∑ i : Fin (2 * q) → Fin n,
        (∏ r : Fin (2 * q), V (i r) (ω r)) *
          ∑ a : Fin (2 * q) → Fin m,
            Matrix.pairingDelta ((refMatching q).congr π) a *
              ∏ r : Fin (2 * q), U (i r) (a r)) =
      ∑ i : Fin (2 * q) → Fin n,
        (∏ r : Fin (2 * q), V (i r) ((ω ∘ π) r)) *
          ∑ a : Fin (2 * q) → Fin m,
            Matrix.pairingDelta (refMatching q) a *
              ∏ r : Fin (2 * q), U (i r) (a r) := by
    refine (Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin n) π) _ _ fun i ↦ ?_).symm
    have hV : (∏ r : Fin (2 * q), V (Equiv.piCongrLeft' (fun _ ↦ Fin n) π i r) (ω r)) =
        ∏ r : Fin (2 * q), V (i r) ((ω ∘ π) r) := by
      rw [← Fintype.prod_equiv π _ _ fun r ↦ ?_]
      simp [Equiv.piCongrLeft']
    have ha_sum :
        (∑ a : Fin (2 * q) → Fin m,
          Matrix.pairingDelta ((refMatching q).congr π) a *
            ∏ r : Fin (2 * q), U (Equiv.piCongrLeft' (fun _ ↦ Fin n) π i r) (a r)) =
        ∑ a : Fin (2 * q) → Fin m,
          Matrix.pairingDelta (refMatching q) a *
            ∏ r : Fin (2 * q), U (i r) (a r) := by
      refine (Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin m) π) _ _ fun a ↦ ?_).symm
      have ha_comp : (Equiv.piCongrLeft' (fun _ ↦ Fin m) π a) ∘ π = a := by
        funext r; simp [Equiv.piCongrLeft']
      have hU : (∏ r : Fin (2 * q), U (Equiv.piCongrLeft' (fun _ ↦ Fin n) π i r)
          (Equiv.piCongrLeft' (fun _ ↦ Fin m) π a r)) = ∏ r : Fin (2 * q), U (i r) (a r) := by
        rw [← Fintype.prod_equiv π _ _ fun r ↦ ?_]
        simp [Equiv.piCongrLeft']
      have hmk_a : Matrix.pairingDelta ((refMatching q).congr π)
          (Equiv.piCongrLeft' (fun _ ↦ Fin m) π a) =
          Matrix.pairingDelta (refMatching q) a := by
        rw [← ha_comp]
        convert Matrix.pairingDelta_congr (refMatching q) π
          ((Equiv.piCongrLeft' (fun _ ↦ Fin m) π a) ∘ π) using 2
        ext r; simp
      rw [hmk_a, hU]
    rw [hV, ha_sum]
  rw [hreindex_i]
  exact joint_orthogonality_multiKronecker_refMatching hjoint q (ω ∘ π)

end WeingartenLemmas

/-! ### 2. Coset Traces, Lemma 5 (`Ksigma`), and Weingarten Moment Formulas -/

section CosetTraceAndWeingartenMoments

/-- Coset trace $\mathrm{Tr}_\sigma(\mathbf{K}) =
\prod_{c=1}^{N(\sigma \vee \sigma_0)} \mathrm{Tr}(\mathbf{K}^{l_c})$
(Section 3.6 /  of `arXiv:2210.00639v1`). -/
noncomputable def cosetTrace {n : ℕ} (q : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) : ℝ :=
  ((Matrix.pairingJoinType σ (refMatching q)).parts.map
    fun l ↦ Matrix.trace (K ^ l)).prod

/-- Definitional unfolding of `cosetTrace`. -/
theorem cosetTrace_def {n : ℕ} (q : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) :
    cosetTrace q K σ =
      ((Matrix.pairingJoinType σ (refMatching q)).parts.map
        fun l ↦ Matrix.trace (K ^ l)).prod := rfl

/-- Base-case evaluation `cosetTrace 0 K σ = 1`. -/
@[simp, grind =]
theorem cosetTrace_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * 0))) :
    cosetTrace 0 K σ = 1 := by
  have hparts : (Matrix.pairingJoinType σ (refMatching 0)).parts = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := (Matrix.pairingJoinType σ (refMatching 0)).parts_pos hx
    have hle : x ≤ (Matrix.pairingJoinType σ (refMatching 0)).parts.sum :=
      Multiset.le_sum_of_mem hx
    rw [(Matrix.pairingJoinType σ (refMatching 0)).parts_sum] at hle
    omega
  rw [cosetTrace_def, hparts, Multiset.map_zero, Multiset.prod_zero]

/-- Normalized coset trace $\mathrm{tr}_\sigma(\mathbf{K}) =
\prod_{c=1}^{N(\sigma \vee \sigma_0)} \overline{\bm{\lambda}^{l_c}}$
(Section 3.6 /  of `arXiv:2210.00639v1`). -/
noncomputable def cosetNormalizedTrace {m : ℕ} (q : ℕ) (lam : Fin m → ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) : ℝ :=
  ((Matrix.pairingJoinType σ (refMatching q)).parts.map
    fun l ↦ spectralMoment lam l).prod

/-- Definitional unfolding of `cosetNormalizedTrace`. -/
theorem cosetNormalizedTrace_def {m : ℕ} (q : ℕ) (lam : Fin m → ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) :
    cosetNormalizedTrace q lam σ =
      ((Matrix.pairingJoinType σ (refMatching q)).parts.map
        fun l ↦ spectralMoment lam l).prod := rfl

/-- Base-case evaluation `cosetNormalizedTrace 0 lam σ = 1`. -/
@[simp, grind =]
theorem cosetNormalizedTrace_zero {m : ℕ} (lam : Fin m → ℝ)
    (σ : TauCeti.PerfectMatching (Fin (2 * 0))) :
    cosetNormalizedTrace 0 lam σ = 1 := by
  have hparts : (Matrix.pairingJoinType σ (refMatching 0)).parts = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := (Matrix.pairingJoinType σ (refMatching 0)).parts_pos hx
    have hle : x ≤ (Matrix.pairingJoinType σ (refMatching 0)).parts.sum :=
      Multiset.le_sum_of_mem hx
    rw [(Matrix.pairingJoinType σ (refMatching 0)).parts_sum] at hle
    omega
  rw [cosetNormalizedTrace_def, hparts, Multiset.map_zero, Multiset.prod_zero]

/-- Relation between `cosetTrace` and `cosetNormalizedTrace` (Lemma 5 / , lines
693--696 of `arXiv:2210.00639v1`):
$\mathrm{Tr}_\sigma(\mathbf{K}) = m^{N(\sigma \vee \sigma_0)} \mathrm{tr}_\sigma(\mathbf{K})$
for $\mathbf{K} = \mathbf{U}\bm{\Lambda}\mathbf{U}^\top$ with
$\mathbf{U}^\top\mathbf{U} = \mathbf{I}_m$. -/
theorem cosetTrace_eq {n m q : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) :
    cosetTrace q K σ =
      ((m : ℝ) ^ Matrix.pairingLoopCount σ (refMatching q)) *
        cosetNormalizedTrace q lam σ := by
  have htr : ∀ l ∈ (Matrix.pairingJoinType σ (refMatching q)).parts,
      Matrix.trace (K ^ l) = (m : ℝ) * spectralMoment lam l := by
    intro l hl
    have hl_pos : 1 ≤ l := (Matrix.pairingJoinType σ (refMatching q)).parts_pos hl
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hU0 : U = 0 := by ext i j; exact Fin.elim0 j
      have hK0 : K = 0 := by simp [hK, hU0]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl_pos
      simp [hK0, pow_succ]
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [spectralMoment_eq_trace_pow hl_pos hK hU]
      field_simp
  rw [cosetTrace_def, cosetNormalizedTrace_def]
  have hmap : ((Matrix.pairingJoinType σ (refMatching q)).parts.map
      fun l ↦ Matrix.trace (K ^ l)) =
      (Matrix.pairingJoinType σ (refMatching q)).parts.map
        fun l ↦ (m : ℝ) * spectralMoment lam l :=
    Multiset.map_congr rfl htr
  rw [hmap]
  have hprod : ∀ (s : Multiset ℕ) (f : ℕ → ℝ),
      (s.map fun l ↦ (m : ℝ) * f l).prod = (m : ℝ) ^ s.card * (s.map f).prod := by
    intro s f
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
      ring
  rw [hprod, Matrix.card_parts_pairingJoinType]

private def cosetQuotientFunEquiv {α : Type*} (s : Setoid α) (β : Type*) :
    {f : α → β // ∀ a b, s.r a b → f a = f b} ≃ (Quotient s → β) where
  toFun f := Quotient.lift f.1 f.2
  invFun g := ⟨fun a ↦ g (Quotient.mk s a), fun _ _ h ↦ congrArg g (Quotient.sound h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun c ↦ Quotient.inductionOn c fun _ ↦ rfl

private lemma pairingDelta_dupTuple_eq_one_iff {m q : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) (α : Fin q → Fin m) :
    Matrix.pairingDelta σ (dupTuple α) = 1 ↔
      ∀ x y : Fin (2 * q),
        (Matrix.pairingJoin σ (refMatching q)).r x y →
          dupTuple α x = dupTuple α y := by
  rw [Matrix.pairingDelta_eq_one_iff]
  have href : ∀ x : Fin (2 * q),
      dupTuple α ((refMatching q).val x) = dupTuple α x :=
    (Matrix.pairingDelta_eq_one_iff (p := refMatching q) (i := dupTuple α)).mp
      (pairingDelta_refMatching_dupTuple α)
  refine ⟨fun hσ x y hxy ↦ ?_, fun h x ↦ ?_⟩
  · rw [Matrix.pairingJoin_rel] at hxy
    induction hxy with
    | rel a _ hab =>
      exact hab.elim (fun h ↦ h ▸ (href a).symm) (fun h ↦ h ▸ (hσ a).symm)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · exact (h x (σ.val x) ((Matrix.pairingJoin_rel σ (refMatching q) x (σ.val x)).mpr
      (Relation.EqvGen.rel x (σ.val x) (Or.inr rfl)))).symm

/-- Lemma 5 (, Section 3.6 lines 684--698 of `arXiv:2210.00639v1`): summing
duplicated-tuple weights against $\delta_\sigma(\bm{\alpha}\bm{\alpha})$ evaluates to the coset
trace $(n - 1)^{N(\sigma \vee \sigma_0)} \prod_{c=1}^{N(\sigma \vee \sigma_0)}
\overline{\bm{\lambda}^{l_c}}$. -/
theorem sum_multiKronecker_dupTuple {m q : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) (lam : Fin m → ℝ) :
    (∑ α : Fin q → Fin m,
      Matrix.pairingDelta σ (dupTuple α) * ∏ r : Fin q, lam (α r)) =
      ((m : ℝ) ^ Matrix.pairingLoopCount σ (refMatching q)) *
        cosetNormalizedTrace q lam σ := by
  classical
  let s := Matrix.pairingJoin σ (refMatching q)
  let _ := Fintype.ofFinite (Quotient s)
  have hterm : ∀ α : Fin q → Fin m,
      Matrix.pairingDelta σ (dupTuple α) * ∏ r : Fin q, lam (α r) =
      if ∀ x y : Fin (2 * q), s.r x y → dupTuple α x = dupTuple α y then
        ∏ r : Fin q, lam (α r) else 0 := by
    intro α
    by_cases h : ∀ x y : Fin (2 * q), s.r x y → dupTuple α x = dupTuple α y
    · have h1 : Matrix.pairingDelta σ (dupTuple α) = 1 :=
        (pairingDelta_dupTuple_eq_one_iff σ α).mpr h
      rw [h1, one_mul]
      simp only [eq_true h, ↓reduceIte]
    · have h0 : Matrix.pairingDelta σ (dupTuple α) = 0 :=
        Matrix.pairingDelta_eq_zero_iff.mpr
          (fun hall ↦ h ((pairingDelta_dupTuple_eq_one_iff σ α).mp
            (Matrix.pairingDelta_eq_one_iff.mpr hall)))
      rw [h0, zero_mul]
      simp only [eq_false h, ↓reduceIte]
  simp_rw [hterm, ← Finset.sum_filter]
  let compat : Finset (Fin q → Fin m) :=
    Finset.univ.filter fun α : Fin q → Fin m ↦ ∀ x y : Fin (2 * q), s.r x y →
      dupTuple α x = dupTuple α y
  have hrel_half : ∀ x : Fin (2 * q), s.r ⟨2 * (x.val / 2), by omega⟩ x := by
    intro x
    rw [Matrix.pairingJoin_rel]
    rcases Nat.mod_two_eq_zero_or_one x.val with hmod | hmod
    · have hx : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * q)) = x := Fin.ext (by dsimp; omega)
      rw [hx]
      exact Relation.EqvGen.refl _
    · let r : Fin q := ⟨x.val / 2, by omega⟩
      have hx0 : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * q)) = ⟨2 * r.val, by omega⟩ := rfl
      have hx1 : x = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have hrel' : Relation.EqvGen (fun a b ↦ b = (refMatching q).val a ∨ b = σ.val a)
          ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ := by
        rw [← refMatching_apply_even q r]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      convert hrel'
  let e : compat ≃ (Quotient s → Fin m) :=
    { toFun := fun α ↦
        (cosetQuotientFunEquiv s (Fin m)) ⟨dupTuple α.1, (Finset.mem_filter.mp α.2).2⟩
      invFun := fun g ↦ ⟨fun r ↦ g (Quotient.mk s ⟨2 * r.val, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y hxy ↦ by
          simp only [dupTuple_apply]
          exact congrArg g (Quotient.sound
            (Relation.EqvGen.trans _ _ _ (hrel_half x)
              (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ (hrel_half y)))))⟩⟩
      left_inv := fun α ↦ Subtype.ext (funext fun r ↦ by
        dsimp only [cosetQuotientFunEquiv, Equiv.coe_fn_mk]
        rw [Quotient.lift_mk, dupTuple_apply]
        exact congrArg α.1 (Fin.ext (by dsimp only; omega)))
      right_inv := fun g ↦ by
        funext c
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c
        dsimp [cosetQuotientFunEquiv]
        exact congrArg g (Quotient.sound (hrel_half x)) }
  let halfCard : Quotient s → ℕ := fun c ↦
    (Finset.univ.filter fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c).card
  have hsum_eq : (∑ α ∈ compat, ∏ r : Fin q, lam (α r)) =
      ∑ g : Quotient s → Fin m, ∏ c : Quotient s, lam (g c) ^ halfCard c := by
    rw [← Finset.sum_coe_sort compat]
    refine Fintype.sum_equiv e _ _ fun α ↦ ?_
    have hprod : (∏ r : Fin q, lam (α.1 r)) =
        ∏ c : Quotient s, ∏ r ∈ Finset.univ.filter
          (fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c), lam (α.1 r) :=
      (Finset.prod_fiberwise Finset.univ
        (fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩) (fun r ↦ lam (α.1 r))).symm
    rw [hprod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hconst : ∀ r ∈ Finset.univ.filter
        (fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c),
        lam (α.1 r) = lam (e α c) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [← hr.2]
      change lam (α.1 r) = lam (dupTuple α.1 ⟨2 * r.val, by omega⟩)
      rw [dupTuple_apply]
      exact congrArg (fun k ↦ lam (α.1 k)) (Fin.ext (by dsimp; omega))
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rw [hsum_eq, ← Fintype.prod_sum (fun (c : Quotient s) (x : Fin m) ↦ lam x ^ halfCard c),
    cosetNormalizedTrace_def]
  have hcard_block : ∀ c : Quotient s,
      (Finset.univ.filter fun x : Fin (2 * q) ↦ Quotient.mk s x = c).card = 2 * halfCard c := by
    intro c
    have hunion : (Finset.univ.filter fun x : Fin (2 * q) ↦ Quotient.mk s x = c) =
        (Finset.univ.filter fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c).image
          (fun r : Fin q ↦ (⟨2 * r.val, by omega⟩ : Fin (2 * q))) ∪
        (Finset.univ.filter fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c).image
          (fun r : Fin q ↦ (⟨2 * r.val + 1, by omega⟩ : Fin (2 * q))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      rcases Nat.mod_two_eq_zero_or_one x.val with hmod | hmod
      · let r : Fin q := ⟨x.val / 2, by omega⟩
        have hx : x = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hx]
        refine ⟨fun h ↦ Or.inl ⟨r, h, rfl⟩, ?_⟩
        rintro (⟨r', hr', h2⟩ | ⟨r', _, h2⟩)
        · have hrr : r' = r := Fin.ext (by
            have hval : 2 * r'.val = 2 * r.val := congrArg Fin.val h2
            omega)
          rwa [hrr] at hr'
        · exfalso
          have hval : 2 * r'.val + 1 = 2 * r.val := congrArg Fin.val h2
          omega
      · let r : Fin q := ⟨x.val / 2, by omega⟩
        have hrel : Quotient.mk s x = Quotient.mk s ⟨2 * r.val, by omega⟩ :=
          (Quotient.sound (hrel_half x)).symm
        rw [hrel]
        refine ⟨fun h ↦ Or.inr ⟨r, h, Fin.ext (by dsimp [r]; omega)⟩, ?_⟩
        rintro (⟨r', _, h2⟩ | ⟨r', hr', h2⟩)
        · exfalso
          have hval : 2 * r'.val = x.val := congrArg Fin.val h2
          omega
        · have hrr : r' = r := Fin.ext (by
            have hval : 2 * r'.val + 1 = x.val := congrArg Fin.val h2
            have hrx : r.val = x.val / 2 := rfl
            omega)
          rwa [hrr] at hr'
    have hdisj : Disjoint
        ((Finset.univ.filter fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c).image
          (fun r : Fin q ↦ (⟨2 * r.val, by omega⟩ : Fin (2 * q))))
        ((Finset.univ.filter fun r : Fin q ↦ Quotient.mk s ⟨2 * r.val, by omega⟩ = c).image
          (fun r : Fin q ↦ (⟨2 * r.val + 1, by omega⟩ : Fin (2 * q)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨r₁, _, rfl⟩ := hx1
      obtain ⟨r₂, _, h2⟩ := hx2
      have := congrArg Fin.val h2; dsimp at this; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]
    dsimp [halfCard]
    omega
  have hparts : (Matrix.pairingJoinType σ (refMatching q)).parts =
      (Finset.univ : Finset (Quotient s)).val.map halfCard := by
    rw [Matrix.parts_pairingJoinType]
    refine Multiset.map_congr (congrArg Finset.val (Finset.ext fun _ ↦ by simp)) fun c _ ↦ ?_
    have heq :
        (Finset.univ.filter fun x ↦ Quotient.mk (Matrix.pairingJoin σ (refMatching q)) x = c) =
        Finset.univ.filter fun x ↦ Quotient.mk s x = c := Finset.ext fun _ ↦ by simp [s]
    rw [heq, hcard_block c, Nat.mul_div_cancel_left _ (by decide)]
  rw [hparts, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  have hspec : ∀ c : Quotient s,
      (∑ x : Fin m, lam x ^ halfCard c) = (m : ℝ) * spectralMoment lam (halfCard c) := by
    intro c
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [spectralMoment_def]
      field_simp
  simp_rw [hspec, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Matrix.pairingLoopCount_eq_card_pairingJoin, Nat.card_eq_fintype_card]
  rfl

/-- Lemma 5 (, lines 692--696 of `arXiv:2210.00639v1`), unnormalized
coset-trace form:
$\sum_{\bm{\alpha} \in [m]^q} \delta_\sigma(\bm{\alpha}\bm{\alpha})\,\lambda_{\bm{\alpha}} =
\mathrm{Tr}_\sigma(\mathbf{K})$ for
$\mathbf{K} = \mathbf{U}\bm{\Lambda}\mathbf{U}^\top$ with
$\mathbf{U}^\top\mathbf{U} = \mathbf{I}_m$. -/
theorem sum_multiKronecker_dupTuple_eq_cosetTrace {n m q : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (σ : TauCeti.PerfectMatching (Fin (2 * q))) :
    (∑ α : Fin q → Fin m,
      Matrix.pairingDelta σ (dupTuple α) * ∏ r : Fin q, lam (α r)) =
      cosetTrace q K σ := by
  rw [sum_multiKronecker_dupTuple, cosetTrace_eq hK hU]

/-- General-order Weingarten representation of uncentered CV moments (Section 3.6,
, lines 666--674 of `arXiv:2210.00639v1`): for $q \le n - 1$,
$\mathbb{E}({\tt CV}^q) = \sum_{\sigma,\tau \in \mathcal{P}_{2q}}
(n - 1)^{N(\sigma \vee \sigma_0) + N(\tau \vee \sigma_0)} \mathrm{Wg}(\ell(\sigma \vee \tau))
\mathrm{tr}_\sigma(\mathbf{K}_X) \mathrm{tr}_\tau(\mathbf{K}_Y)$. -/
theorem cvMoment_eq_sum_weingarten {n q : ℕ} (hq : q ≤ n - 1)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvMoment U V lam μ q =
      ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          ((n : ℝ) - 1) ^ (Matrix.pairingLoopCount σ (refMatching q) +
            Matrix.pairingLoopCount τ (refMatching q)) *
          Matrix.orthWeingarten (n - 1) q σ τ *
          cosetNormalizedTrace q lam σ * cosetNormalizedTrace q μ τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : q = 0 := by omega
    subst hq0
    let : Unique (TauCeti.PerfectMatching (Fin (2 * 0))) :=
      ⟨⟨refMatching 0⟩, fun p ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
    rw [cvMoment_def]
    simp only [pow_zero, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
      smul_eq_mul, mul_one, Fintype.sum_unique]
    change (1 : ℝ) = _
    rw [Unique.eq_default (refMatching 0)]
    simp only [Matrix.pairingLoopCount_self, add_zero, pow_zero, Matrix.orthWeingarten_zero,
      Matrix.one_apply_eq, cosetNormalizedTrace_zero, mul_one]
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [cvMoment_eq_sum_orthHaarIntegral]
  have hterm : ∀ (α β : Fin q → Fin (n - 1)),
      (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
        (∑ i : Fin (2 * q) → Fin n,
          (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
          ∑ a : Fin (2 * q) → Fin (n - 1),
            orthHaarIntegral (n - 1) (2 * q) a (dupTuple α) *
            ∏ r : Fin (2 * q), U (i r) (a r)) =
      ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          Matrix.orthWeingarten (n - 1) q σ τ *
            (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
            (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s)) := by
    intro α β
    have hwg : ∀ (i : Fin (2 * q) → Fin n),
        (∑ a : Fin (2 * q) → Fin (n - 1),
          orthHaarIntegral (n - 1) (2 * q) a (dupTuple α) *
            ∏ r : Fin (2 * q), U (i r) (a r)) =
        ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
            Matrix.pairingDelta τ (dupTuple α) *
              Matrix.orthWeingarten (n - 1) q σ τ *
              (∑ a : Fin (2 * q) → Fin (n - 1),
                Matrix.pairingDelta σ a *
                  ∏ r : Fin (2 * q), U (i r) (a r)) := by
      intro i
      have h1 : ∀ a : Fin (2 * q) → Fin (n - 1),
          orthHaarIntegral (n - 1) (2 * q) a (dupTuple α) *
            ∏ r : Fin (2 * q), U (i r) (a r) =
          ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
            ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
              Matrix.pairingDelta τ (dupTuple α) *
                Matrix.orthWeingarten (n - 1) q σ τ *
                (Matrix.pairingDelta σ a *
                  ∏ r : Fin (2 * q), U (i r) (a r)) := by
        intro a
        rw [orthHaarIntegral_def,
          Matrix.integral_prod_orthogonalHaarProbMeasure hq a (dupTuple α), Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.mul_sum]
    simp_rw [hwg]
    have hV_push : ∀ i : Fin (2 * q) → Fin n,
        (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
          (∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
            ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
              Matrix.pairingDelta τ (dupTuple α) *
                Matrix.orthWeingarten (n - 1) q σ τ *
                (∑ a : Fin (2 * q) → Fin (n - 1),
                  Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r))) =
        ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
            (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
              (Matrix.pairingDelta τ (dupTuple α) *
                Matrix.orthWeingarten (n - 1) q σ τ *
                (∑ a : Fin (2 * q) → Fin (n - 1),
                  Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r))) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hV_push]
    have hi_swap :
        (∑ i : Fin (2 * q) → Fin n,
          ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
            ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
              (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
                (Matrix.pairingDelta τ (dupTuple α) *
                  Matrix.orthWeingarten (n - 1) q σ τ *
                  (∑ a : Fin (2 * q) → Fin (n - 1),
                    Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r)))) =
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
            ∑ i : Fin (2 * q) → Fin n,
              (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
                (Matrix.pairingDelta τ (dupTuple α) *
                  Matrix.orthWeingarten (n - 1) q σ τ *
                  (∑ a : Fin (2 * q) → Fin (n - 1),
                    Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r))) := by
      rw [Finset.sum_comm]
      have hmid : ∀ σ : TauCeti.PerfectMatching (Fin (2 * q)),
          (∑ i : Fin (2 * q) → Fin n,
            ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
              (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
                (Matrix.pairingDelta τ (dupTuple α) *
                  Matrix.orthWeingarten (n - 1) q σ τ *
                  (∑ a : Fin (2 * q) → Fin (n - 1),
                    Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r)))) =
          ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
            ∑ i : Fin (2 * q) → Fin n,
              (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
                (Matrix.pairingDelta τ (dupTuple α) *
                  Matrix.orthWeingarten (n - 1) q σ τ *
                  (∑ a : Fin (2 * q) → Fin (n - 1),
                    Matrix.pairingDelta σ a * ∏ r : Fin (2 * q), U (i r) (a r))) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hmid]
      exact Finset.sum_comm
    rw [hi_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpull : (∑ i : Fin (2 * q) → Fin n,
        (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
          (Matrix.pairingDelta τ (dupTuple α) *
            Matrix.orthWeingarten (n - 1) q σ τ *
            (∑ a : Fin (2 * q) → Fin (n - 1),
              Matrix.pairingDelta σ a *
                ∏ r : Fin (2 * q), U (i r) (a r)))) =
        (Matrix.pairingDelta τ (dupTuple α) *
          Matrix.orthWeingarten (n - 1) q σ τ) *
        (∑ i : Fin (2 * q) → Fin n,
          (∏ r : Fin (2 * q), V (i r) (dupTuple β r)) *
            ∑ a : Fin (2 * q) → Fin (n - 1),
              Matrix.pairingDelta σ a *
                ∏ r : Fin (2 * q), U (i r) (a r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpull, joint_orthogonality_multiKronecker hjoint σ (dupTuple β)]
    have hsymm : Matrix.orthWeingarten (n - 1) q τ σ =
        Matrix.orthWeingarten (n - 1) q σ τ := by
      have h := congrFun (congrFun (Matrix.orthWeingarten_transpose (n - 1) q) σ) τ
      simpa using h
    rw [hsymm]
    ring
  have hsum_αβ :
      (∑ α : Fin q → Fin (n - 1), ∑ β : Fin q → Fin (n - 1),
        (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
        ∑ i : Fin (2 * q) → Fin n,
          (∏ r : Fin (2 * q), V (i r) (β ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
          ∑ a : Fin (2 * q) → Fin (n - 1),
            orthHaarIntegral (n - 1) (2 * q) a
              (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩) *
            (∏ r : Fin (2 * q), U (i r) (a r))) =
      ∑ α : Fin q → Fin (n - 1), ∑ β : Fin q → Fin (n - 1),
        ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
            Matrix.orthWeingarten (n - 1) q σ τ *
              (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
              (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s)) :=
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm α β
  rw [hsum_αβ]
  have hswap1 : ∀ α : Fin q → Fin (n - 1),
      (∑ β : Fin q → Fin (n - 1),
        ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
            Matrix.orthWeingarten (n - 1) q σ τ *
              (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
              (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s))) =
      ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ β : Fin q → Fin (n - 1),
            Matrix.orthWeingarten (n - 1) q σ τ *
              (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
              (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s)) := by
    intro α
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hswap2 : ∀ σ : TauCeti.PerfectMatching (Fin (2 * q)),
      (∑ α : Fin q → Fin (n - 1),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          ∑ β : Fin q → Fin (n - 1),
            Matrix.orthWeingarten (n - 1) q σ τ *
              (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
              (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s))) =
      ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ α : Fin q → Fin (n - 1),
          ∑ β : Fin q → Fin (n - 1),
            Matrix.orthWeingarten (n - 1) q σ τ *
              (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
              (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap2]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : ∀ α : Fin q → Fin (n - 1),
      (∑ β : Fin q → Fin (n - 1),
        Matrix.orthWeingarten (n - 1) q σ τ *
          (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
          (Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s))) =
      Matrix.orthWeingarten (n - 1) q σ τ *
        (Matrix.pairingDelta σ (dupTuple α) * ∏ s : Fin q, lam (α s)) *
        ∑ β : Fin q → Fin (n - 1),
          Matrix.pairingDelta τ (dupTuple β) * ∏ s : Fin q, μ (β s) := by
    intro α
    rw [Finset.mul_sum]
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_multiKronecker_dupTuple σ lam, sum_multiKronecker_dupTuple τ μ, hm_cast, pow_add]
  ring

/-- Unnormalized coset-trace Weingarten representation of CV moments (Section 3.6,
 line 672 of `arXiv:2210.00639v1`): for $q \le n - 1$,
$\mathbb{E}({\tt CV}^q) = \sum_{\sigma,\tau \in \mathcal{P}_{2q}}
\mathrm{Wg}(\ell(\sigma \vee \tau))\,
\mathrm{Tr}_\sigma(\mathbf{K}_X)\,\mathrm{Tr}_\tau(\mathbf{K}_Y)$. -/
theorem cvMoment_eq_sum_weingarten_cosetTrace {n q : ℕ} (hq : q ≤ n - 1)
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {lam μ : Fin (n - 1) → ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1)
    (hKY : KY = V * Matrix.diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    cvMoment U V lam μ q =
      ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          Matrix.orthWeingarten (n - 1) q σ τ *
            cosetTrace q KX σ * cosetTrace q KY τ := by
  rw [cvMoment_eq_sum_weingarten hq hjoint lam μ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : q = 0 := by omega
    subst hq0
    simp only [cosetNormalizedTrace_zero, cosetTrace_zero, mul_one]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    let : Unique (TauCeti.PerfectMatching (Fin (2 * 0))) :=
      ⟨⟨refMatching 0⟩, fun p ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
    rw [Unique.eq_default σ, Unique.eq_default τ]
    simp
  · have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [cosetTrace_eq hKX hU σ, cosetTrace_eq hKY hV τ, hm_cast, pow_add]
    ring

/-- General-order Weingarten representation of centered CV moments (Section 3.6,
, lines 748--751 of `arXiv:2210.00639v1`): for $q \le n - 1$,
$\mathbb{E}({\tt CV}_c^q) = \sum_{\sigma,\tau \in \mathcal{P}_{2q}}
(n - 1)^{N(\sigma \vee \sigma_0) + N(\tau \vee \sigma_0)} \mathrm{Wg}(\ell(\sigma \vee \tau))
\prod_{c} \overline{\bm{\lambda}_c^{l_c}}
\prod_{\tilde{c}} \overline{\bm{\mu}_c^{l_{\tilde{c}}}}$. -/
theorem cvCenteredMoment_eq_sum_weingarten {n q : ℕ} (hn : 2 ≤ n) (hq : q ≤ n - 1)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (lam μ : Fin (n - 1) → ℝ) :
    cvCenteredMoment U V lam μ q =
      ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)),
        ∑ τ : TauCeti.PerfectMatching (Fin (2 * q)),
          ((n : ℝ) - 1) ^ (Matrix.pairingLoopCount σ (refMatching q) +
            Matrix.pairingLoopCount τ (refMatching q)) *
          Matrix.orthWeingarten (n - 1) q σ τ *
          cosetNormalizedTrace q (fun α ↦ lam α - spectralMoment lam 1) σ *
          cosetNormalizedTrace q (fun β ↦ μ β - spectralMoment μ 1) τ := by
  rw [cvCenteredMoment_eq_cvMoment_centered hn hU hU' hUs hV hV' hVs lam μ q]
  exact cvMoment_eq_sum_weingarten hq (joint_orthogonality hU hV' hVs) _ _

end CosetTraceAndWeingartenMoments

end Papers.arxiv_2210_00639
