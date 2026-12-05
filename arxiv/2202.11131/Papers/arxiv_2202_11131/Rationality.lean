module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11131.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Rationality Criteria and Kronecker's Lemma for Twisted Power Series

This module formalizes Sections 2.4–2.5 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`) under standard Lean axioms, for an arbitrary commutative field `K` and an
arbitrary field endomorphism `σ : K →+* K` (without requiring surjectivity of `σ`).

## Main declarations

- `Papers.arxiv_2202_11131.isRational_iff_linearRecurrence`: a twisted formal power series
  `f ∈ K[[T; σ]]` is rational if and only if its coefficients satisfy an eventual twisted linear
  recurrence `a_n + ∑_{i=1}^p c_i σ^i(a_{n-i}) = 0` for `n ≥ n₀ ≥ p`.
- `Papers.arxiv_2202_11131.exists_left_fraction_coeff_zero_eq_one`: every rational twisted series
  admits a left fraction representation `P⁻¹ Q` with `P(0) = 1`.
- `Papers.arxiv_2202_11131.hankelTwistedMatrix`: the `(m + 1) × (m + 1)` twisted Hankel matrix
  `D_m` with `(i, j)`-entry `σ^(m - j)(a_{i + j})`.
- `Papers.arxiv_2202_11131.isRational_iff_eventually_det_hankelTwistedMatrix_eq_zero`:
  Kronecker's lemma, characterizing rationality by the eventual vanishing of `det D_m`.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  - Section 2.4 (`L105-134`): `isRational_iff_linearRecurrence`,
    `exists_left_fraction_coeff_zero_eq_one`.
  - Section 2.5 (`L138-195`): `hankelTwistedMatrix`,
    `isRational_iff_eventually_det_hankelTwistedMatrix_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_11131

open MulOpposite
open scoped nonZeroDivisors

section RationalityCriterion

private lemma exists_linearDep_pullback_of_pow {K : Type*} [Field K] (τ : K →+* K)
    {p : ℕ} (b : Fin (p + 1) → K) (hb0 : b 0 ≠ 0) (w : Fin (p + 1) → ℕ → K)
    (hw : ∀ m : ℕ, ∑ i : Fin (p + 1), b i * τ (w i m) = 0) :
    ∃ c : Fin p → K, ∀ m : ℕ, w 0 m + ∑ i : Fin p, c i * w i.succ m = 0 := by
  classical
  let F : Subfield K := τ.fieldRange
  let B := Module.Free.chooseBasis F K
  obtain ⟨α, hα⟩ : ∃ α, B.coord α (b 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb0 (B.ext_elem fun α ↦ by simpa using hall α)
  have he_ex : ∀ i : Fin (p + 1), ∃ e : K, τ e = (B.coord α (b i) : K) :=
    fun i ↦ RingHom.mem_fieldRange.mp (B.coord α (b i)).2
  choose e he using he_ex
  have he0 : e 0 ≠ 0 := by
    intro h0
    apply hα
    exact Subtype.ext (by rw [← he 0, h0, map_zero, ZeroMemClass.coe_zero])
  refine ⟨fun i ↦ e i.succ * (e 0)⁻¹, fun m ↦ ?_⟩
  let r : Fin (p + 1) → F := fun i ↦ ⟨τ (w i m), RingHom.mem_fieldRange_self τ (w i m)⟩
  have hsmul : ∑ i : Fin (p + 1), r i • b i = 0 := by
    rw [← hw m]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcoord_sum : ∑ i : Fin (p + 1), r i * B.coord α (b i) = 0 := by
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg (B.coord α) hsmul
  have hτ_sum : τ (∑ i : Fin (p + 1), w i m * e i) = 0 := by
    have hval := congrArg F.subtype hcoord_sum
    rw [map_sum, map_zero] at hval
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hval
    rw [map_mul, map_mul, he i]
    rfl
  have hsum_zero : ∑ i : Fin (p + 1), w i m * e i = 0 :=
    τ.injective (hτ_sum.trans (map_zero τ).symm)
  rw [Fin.sum_univ_succ] at hsum_zero
  have hdiv := congrArg (· * (e 0)⁻¹) hsum_zero
  simp only [add_mul, zero_mul, Finset.sum_mul] at hdiv
  rw [mul_assoc, mul_inv_cancel₀ he0, mul_one] at hdiv
  refine (Eq.trans ?_ hdiv)
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma exists_poly_coeff_zero_eq_one_of_linearRecurrence {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} {p n₀ : ℕ} {c : Fin p → K} (hp : p ≤ n₀)
    (hrec : ∀ n : ℕ, n₀ ≤ n →
      f.coeff n + ∑ i : Fin p, c i * (σ^[i.1 + 1]) (f.coeff (n - (i.1 + 1))) = 0) :
    ∃ P Q : SkewPoly K σ, P ≠ 0 ∧ P.coeff 0 = 1 ∧
      polyToSeries K σ P * f = polyToSeries K σ Q := by
  let P : SkewPoly K σ :=
    1 + ∑ i : Fin p, TauCeti.OreExtension.C (c i) * TauCeti.OreExtension.X ^ (i.1 + 1)
  have hPseries :
      polyToSeries K σ P =
        1 + ∑ i : Fin p, Ring.SkewFormalPowerSeries.C (c i) *
          (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ (i.1 + 1) := by
    simp [P]
  have hP0 : P.coeff 0 = 1 := by
    rw [← coeff_polyToSeries P 0, hPseries]
    simp
  have hPne : P ≠ 0 := by
    intro h0
    have h := congrArg (fun q : SkewPoly K σ ↦ q.coeff 0) h0
    rw [hP0, TauCeti.OreExtension.coeff_zero] at h
    exact one_ne_zero h
  have hmem : polyToSeries K σ P * f ∈ Set.range (polyToSeries K σ) := by
    rw [mem_range_polyToSeries_iff]
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [hPseries, add_mul, one_mul, Finset.sum_mul, Ring.SkewFormalPowerSeries.coeff_add,
      coeff_sum]
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin p)),
          (Ring.SkewFormalPowerSeries.C (c i) *
            (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) ^ (i.1 + 1) * f).coeff n =
            c i * (σ^[i.1 + 1]) (f.coeff (n - (i.1 + 1))) := by
      intro i _
      rw [mul_assoc, coeff_C_mul', coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rw [Finset.sum_congr rfl hterm]
    exact hrec n hn
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨P, Q, hPne, hP0, hQ.symm⟩

/-- Theorem `(T)rationalitycriterion1` (`L105`): a twisted series `f ∈ K[[T; σ]]` is rational
if and only if its coefficients eventually satisfy a twisted linear recurrence relation. -/
theorem isRational_iff_linearRecurrence {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} :
    IsRational f ↔
      ∃ (p n₀ : ℕ) (c : Fin p → K), p ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n →
          f.coeff n + ∑ i : Fin p, c i * (σ^[i.1 + 1]) (f.coeff (n - (i.1 + 1))) = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · intro hf
    obtain ⟨P, Q, hP, hPQ⟩ := isRational_iff.mp hf
    have hex : ∃ k : ℕ, P.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP (TauCeti.OreExtension.ext fun k ↦ by rw [hall k, TauCeti.OreExtension.coeff_zero])
    let k := Nat.find hex
    have hk : P.coeff k ≠ 0 := Nat.find_spec hex
    have hk_min : ∀ j < k, P.coeff j = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
    have hk_le : k ≤ P.natDegree := by
      by_contra hlt
      push Not at hlt
      exact hk (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt)
    let p := P.natDegree - k
    let n₀ := max P.natDegree (Q.natDegree + 1)
    have hpk : k + p = P.natDegree := by omega
    have hpn₀ : p ≤ n₀ := by omega
    let b : Fin (p + 1) → K := fun i ↦ P.coeff (k + i.1)
    have hb0 : b 0 ≠ 0 := by simpa [b] using hk
    let w : Fin (p + 1) → ℕ → K := fun i m ↦ (σ^[i.1]) (f.coeff (n₀ + m - i.1))
    have hw : ∀ m : ℕ, ∑ i : Fin (p + 1), b i * (σ ^ k) (w i m) = 0 := by
      intro m
      have hQ0 : (polyToSeries K σ P * f).coeff (n₀ + m + k) = 0 := by
        rw [hPQ, coeff_polyToSeries]
        exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Ring.SkewFormalPowerSeries.coeff_mul] at hQ0
      let img : Finset (ℕ × ℕ) :=
        (Finset.univ : Finset (Fin (p + 1))).image fun i ↦ (k + i.1, n₀ + m - i.1)
      have himg_sub : img ⊆ Finset.antidiagonal (n₀ + m + k) := by
        rintro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_antidiagonal]
        dsimp only
        omega
      have houtside :
          ∀ x ∈ Finset.antidiagonal (n₀ + m + k), x ∉ img →
            (polyToSeries K σ P).coeff x.1 * (σ^[x.1]) (f.coeff x.2) = 0 := by
        rintro ⟨a, d⟩ had hnot
        rw [Finset.mem_antidiagonal] at had
        rw [coeff_polyToSeries]
        by_cases hak : a < k
        · rw [hk_min a hak, zero_mul]
        · by_cases hadeg : P.natDegree < a
          · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hadeg, zero_mul]
          · exact False.elim (hnot (Finset.mem_image.mpr ⟨⟨a - k, by omega⟩, Finset.mem_univ _,
              Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩))
      have hsum_img :
          ∑ x ∈ img, (polyToSeries K σ P).coeff x.1 * (σ^[x.1]) (f.coeff x.2) =
            ∑ i : Fin (p + 1), b i * (σ ^ k) (w i m) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [coeff_polyToSeries, b, w, RingHom.coe_pow]
          rw [← Function.iterate_add_apply σ k i.1]
        · intro i _ j _ hij
          ext
          have h1 := congrArg Prod.fst hij
          dsimp only at h1
          omega
      rw [← Finset.sum_subset himg_sub houtside, hsum_img] at hQ0
      exact hQ0
    obtain ⟨c, hc⟩ := exists_linearDep_pullback_of_pow (σ ^ k) b hb0 w hw
    refine ⟨p, n₀, c, hpn₀, fun n hn ↦ ?_⟩
    have hcm := hc (n - n₀)
    have hn_eq : n₀ + (n - n₀) = n := Nat.add_sub_cancel' hn
    simpa only [w, Fin.val_zero, Function.iterate_zero, id_eq, Nat.sub_zero, Fin.val_succ,
      hn_eq] using hcm
  · rintro ⟨p, n₀, c, hp, hrec⟩
    obtain ⟨P, Q, hP, _, hPQ⟩ := exists_poly_coeff_zero_eq_one_of_linearRecurrence hp hrec
    exact isRational_iff.mpr ⟨P, Q, hP, hPQ⟩

/-- Corollary `denominator1` (`L131`): any rational twisted series `f ∈ K[[T; σ]]` can be
written as `f = P⁻¹ Q` with `P(0) = 1`. -/
theorem exists_left_fraction_coeff_zero_eq_one {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} (hf : IsRational f) :
    ∃ P Q : SkewPoly K σ, P ≠ 0 ∧ P.coeff 0 = 1 ∧
      polyToSeries K σ P * f = polyToSeries K σ Q := by
  obtain ⟨p, n₀, c, hp, hrec⟩ := isRational_iff_linearRecurrence.mp hf
  exact exists_poly_coeff_zero_eq_one_of_linearRecurrence hp hrec

end RationalityCriterion

section KroneckerLemma

/-- The `(m + 1) × (m + 1)` twisted Hankel matrix `D_m` associated to `f ∈ K[[T; σ]]`
(`Section 2.5`), whose `(i, j)`-entry is `σ^(m - j)(a_{i + j})`. -/
def hankelTwistedMatrix {K : Type*} [Ring K] {σ : K →+* K}
    (f : SkewSeries K σ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦ (σ^[m - j.1]) (f.coeff (i.1 + j.1))

/-- Definitional unfolding of `hankelTwistedMatrix`. -/
theorem hankelTwistedMatrix_def {K : Type*} [Ring K] {σ : K →+* K}
    (f : SkewSeries K σ) (m : ℕ) :
    hankelTwistedMatrix f m =
      Matrix.of fun i j ↦ (σ^[m - j.1]) (f.coeff (i.1 + j.1)) := by
  rfl

@[simp, grind =]
theorem hankelTwistedMatrix_apply {K : Type*} [Ring K] {σ : K →+* K}
    (f : SkewSeries K σ) (m : ℕ) (i j : Fin (m + 1)) :
    hankelTwistedMatrix f m i j = (σ^[m - j.1]) (f.coeff (i.1 + j.1)) := by
  rfl

private lemma det_hankelTwistedMatrix_eq_zero_of_linearRecurrence {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} {p n₀ : ℕ} {c : Fin p → K} (hp : p ≤ n₀)
    (hrec : ∀ n : ℕ, n₀ ≤ n →
      f.coeff n + ∑ i : Fin p, c i * (σ^[i.1 + 1]) (f.coeff (n - (i.1 + 1))) = 0)
    {m : ℕ} (hm : n₀ < m) :
    (hankelTwistedMatrix f m).det = 0 := by
  classical
  let D := hankelTwistedMatrix f m
  let idx : Fin p → Fin (m + 1) := fun k ↦ ⟨m - (k.1 + 1), by omega⟩
  let v : Fin (m + 1) → K := fun j ↦
    (if j = Fin.last m then (1 : K) else 0) +
      ∑ k : Fin p, if idx k = j then c k else 0
  have hv_last : v (Fin.last m) = 1 := by
    simp only [v, ite_true]
    have hsum0 : ∑ k : Fin p, (if idx k = Fin.last m then c k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : idx k ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp only [idx, Fin.val_last] at this
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hsum0, add_zero]
  have hmul : Matrix.mulVec D v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Pi.zero_apply]
    have h1 : ∑ j : Fin (m + 1), D i j * (if j = Fin.last m then (1 : K) else 0) =
        f.coeff (i.1 + m) := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [D]
      · intro j _ hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have h2 :
        ∑ j : Fin (m + 1), ∑ k : Fin p, D i j * (if idx k = j then c k else 0) =
          ∑ k : Fin p, c k * (σ^[k.1 + 1]) (f.coeff (i.1 + m - (k.1 + 1))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (idx k)]
      · have hk1 : m - (m - (k.1 + 1)) = k.1 + 1 := by omega
        have hk2 : i.1 + (m - (k.1 + 1)) = i.1 + m - (k.1 + 1) := by omega
        simp [D, idx, hk1, hk2, mul_comm]
      · intro j _ hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.symm), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [h1, h2]
    exact hrec (i.1 + m) (by omega)
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul
    (mem_nonZeroDivisors_of_ne_zero (by rw [hv_last]; exact one_ne_zero))

private lemma coeff_eq_zero_of_forall_det_hankelTwistedMatrix_eq_zero {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ}
    (hdet : ∀ m : ℕ, (hankelTwistedMatrix f m).det = 0) :
    ∀ m : ℕ, f.coeff m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let D := hankelTwistedMatrix f m
    let N := D.submatrix Fin.revPerm id
    have hrev : ∀ x : Fin (m + 1), (Fin.revPerm x).1 = m - x.1 := by
      intro x
      change (Fin.rev x).1 = m - x.1
      rw [Fin.val_rev]
      omega
    have htri : N.BlockTriangular id := by
      intro i j hij
      have hi_rev := hrev i
      have hlt : (Fin.revPerm i).1 + j.1 < m := by
        change j.1 < i.1 at hij
        omega
      simp only [N, D, Matrix.submatrix_apply, hankelTwistedMatrix_apply, id_eq]
      rw [ih _ hlt, iterate_map_zero]
    have hNdet : N.det = 0 := by
      rw [Matrix.det_permute Fin.revPerm D, hdet m, mul_zero]
    rw [Matrix.BlockTriangular.det_eq_prod_diag htri Function.injective_id] at hNdet
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hNdet
    have hi_rev := hrev i
    have hii : (Fin.revPerm i).1 + i.1 = m := by omega
    simp only [N, D, Matrix.submatrix_apply, hankelTwistedMatrix_apply, id_eq, hii] at hi
    exact (σ.injective.iterate (m - i.1)) (hi.trans (iterate_map_zero σ _).symm)

private lemma exists_base_rec_of_det_ne_zero {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} {p : ℕ} (hp : 0 < p)
    (hdet : (hankelTwistedMatrix f (p - 1)).det ≠ 0) :
    ∃ c : Fin p → K, ∀ j : Fin p,
      f.coeff (j.1 + p) +
        ∑ k : Fin p, c k * (σ^[k.1 + 1]) (f.coeff (j.1 + p - (k.1 + 1))) = 0 := by
  let e : Fin (p - 1 + 1) ≃ Fin p := finCongr (by omega)
  let M₀ : Matrix (Fin p) (Fin p) K :=
    σ.mapMatrix ((hankelTwistedMatrix f (p - 1)).reindex e e)
  have hM₀_det : M₀.det ≠ 0 := by
    have hreindex : ((hankelTwistedMatrix f (p - 1)).reindex e e).det =
        (hankelTwistedMatrix f (p - 1)).det := Matrix.det_reindex_self e _
    rw [← RingHom.map_det, hreindex]
    intro h0
    exact hdet (σ.injective (h0.trans (map_zero σ).symm))
  let v₀ : Fin p → K := fun j ↦ f.coeff (j.1 + p)
  let d : Fin p → K := -(Matrix.mulVec M₀⁻¹ v₀)
  have hmul : v₀ + Matrix.mulVec M₀ d = 0 := by
    simp only [d, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv M₀ hM₀_det.isUnit, Matrix.one_mulVec, add_neg_cancel]
  refine ⟨fun k ↦ d (Fin.rev k), fun j ↦ ?_⟩
  have hj := congrFun hmul j
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, v₀] at hj
  refine (Eq.trans ?_ hj)
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin p))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev : (Fin.revPerm k).1 = p - (k.1 + 1) := Fin.val_rev k
  have hMentry : M₀ j (Fin.revPerm k) =
      (σ^[k.1 + 1]) (f.coeff (j.1 + p - (k.1 + 1))) := by
    simp only [M₀, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, hankelTwistedMatrix_apply, e, finCongr_symm,
      finCongr_apply_coe, hrev]
    have hk1 : (p - 1 - (p - (k.1 + 1))) + 1 = k.1 + 1 := by omega
    have hk2 : j.1 + (p - (k.1 + 1)) = j.1 + p - (k.1 + 1) := by omega
    rw [← Function.iterate_succ_apply' σ (p - 1 - (p - (k.1 + 1))), Nat.succ_eq_add_one,
      hk1, hk2]
  rw [hMentry, mul_comm]
  rfl

private lemma exists_linearRecurrence_of_det_hankelTwistedMatrix_ne_zero {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} {p : ℕ} (hp : 0 < p)
    (hprev : (hankelTwistedMatrix f (p - 1)).det ≠ 0)
    (hge : ∀ m : ℕ, p ≤ m → (hankelTwistedMatrix f m).det = 0) :
    ∃ c : Fin p → K, ∀ m : ℕ,
      f.coeff (m + p) +
        ∑ k : Fin p, c k * (σ^[k.1 + 1]) (f.coeff (m + p - (k.1 + 1))) = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_base_rec_of_det_ne_zero hp hprev
  let L : ℕ → K := fun m ↦
    f.coeff (m + p) + ∑ k : Fin p, c k * (σ^[k.1 + 1]) (f.coeff (m + p - (k.1 + 1)))
  refine ⟨c, fun m ↦ ?_⟩
  change L m = 0
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmp : m < p
    · exact hc ⟨m, hmp⟩
    · have hpm : p ≤ m := Nat.le_of_not_lt hmp
      let D := hankelTwistedMatrix f m
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun r j ↦
        if r = j then 1
        else if p ≤ j.1 ∧ j.1 - p ≤ r.1 ∧ r.1 < j.1 then
          (σ^[m - j.1]) (c ⟨min (j.1 - r.1 - 1) (p - 1),
            Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hp Nat.zero_lt_one)⟩)
        else 0
      have hA_zero : ∀ r j : Fin (m + 1), r ≠ j →
          ¬(p ≤ j.1 ∧ j.1 - p ≤ r.1 ∧ r.1 < j.1) → A r j = 0 := by
        intro r j hne hnot
        simp only [A, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      have hDA_left :
          ∀ (i j : Fin (m + 1)), j.1 < p →
            (D * A) i j = (σ^[m - j.1]) (f.coeff (i.1 + j.1)) := by
        intro i j hj
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [A, D]
        · intro r _ hrj
          rw [hA_zero r j hrj (fun h ↦ by omega), mul_zero]
        · exact fun hnot ↦ (hnot (Finset.mem_univ j)).elim
      have hDA_right :
          ∀ (i j : Fin (m + 1)), p ≤ j.1 →
            (D * A) i j = (σ^[m - j.1]) (L (i.1 + j.1 - p)) := by
        intro i j hj
        rw [Matrix.mul_apply]
        let idx : Fin p → Fin (m + 1) := fun k ↦ ⟨j.1 - (k.1 + 1), by omega⟩
        let s : Finset (Fin (m + 1)) :=
          insert j ((Finset.univ : Finset (Fin p)).image idx)
        have hzero : ∀ r ∈ Finset.univ, r ∉ s → D i r * A r j = 0 := by
          intro r _ hrs
          have hrj : r ≠ j := fun h ↦ hrs (by rw [h]; exact Finset.mem_insert_self j _)
          have hnot : ¬(p ≤ j.1 ∧ j.1 - p ≤ r.1 ∧ r.1 < j.1) := by
            rintro ⟨_, h1, h2⟩
            exact hrs (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j.1 - r.1 - 1, by omega⟩,
              Finset.mem_univ _, Fin.ext (by simp only [idx]; omega)⟩))
          rw [hA_zero r j hrj hnot, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ s) hzero]
        have hj_not : j ∉ (Finset.univ : Finset (Fin p)).image idx := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨k, hk⟩
          have hval : j.1 - (k.1 + 1) = j.1 := by simpa [idx] using congrArg Fin.val hk
          have := k.2
          omega
        rw [Finset.sum_insert hj_not]
        have hself : D i j * A j j = (σ^[m - j.1]) (f.coeff (i.1 + j.1)) := by simp [D, A]
        have hsum_idx :
            ∑ r ∈ (Finset.univ : Finset (Fin p)).image idx, D i r * A r j =
              ∑ k : Fin p,
                (σ^[m - j.1]) (c k * (σ^[k.1 + 1]) (f.coeff (i.1 + j.1 - (k.1 + 1)))) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hrj : idx k ≠ j := by
              intro h
              have hval : j.1 - (k.1 + 1) = j.1 := by simpa [idx] using congrArg Fin.val h
              have := k.2
              omega
            have hcond : p ≤ j.1 ∧ j.1 - p ≤ (idx k).1 ∧ (idx k).1 < j.1 := by
              simp only [idx]; omega
            have hAent : A (idx k) j = (σ^[m - j.1]) (c k) := by
              simp only [A, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hrj),
                ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
              congr 2; ext; simp only [idx]; have := k.2; omega
            have hDent :
                D i (idx k) =
                  (σ^[m - j.1]) ((σ^[k.1 + 1]) (f.coeff (i.1 + j.1 - (k.1 + 1)))) := by
              have hexp : m - (idx k).1 = (m - j.1) + (k.1 + 1) := by simp only [idx]; omega
              have hcoeff : i.1 + (idx k).1 = i.1 + j.1 - (k.1 + 1) := by simp only [idx]; omega
              simp only [D, hankelTwistedMatrix_apply, hexp, hcoeff]
              rw [Function.iterate_add_apply]
            rw [hDent, hAent, ← RingHom.coe_pow σ (m - j.1), ← map_mul, mul_comm]
          · intro k₁ _ k₂ _ hk
            have hval : j.1 - (k₁.1 + 1) = j.1 - (k₂.1 + 1) := by
              simpa [idx] using congrArg Fin.val hk
            have := k₁.2; have := k₂.2
            exact Fin.ext (by omega)
        rw [hself, hsum_idx, ← RingHom.coe_pow σ (m - j.1), ← map_sum, ← map_add]
        have hi_add : i.1 + j.1 - p + p = i.1 + j.1 := by omega
        simp only [L, hi_add]
      let e : Fin p ⊕ Fin (m + 1 - p) ≃ Fin (m + 1) :=
        finSumFinEquiv.trans (finCongr (by omega))
      let ep : Fin (p - 1 + 1) ≃ Fin p := finCongr (by omega)
      let B11 : Matrix (Fin p) (Fin p) K :=
        (σ ^ (m + 1 - p)).mapMatrix ((hankelTwistedMatrix f (p - 1)).reindex ep ep)
      let B21 : Matrix (Fin (m + 1 - p)) (Fin p) K :=
        Matrix.of fun i j ↦ (D * A) (e (Sum.inr i)) (e (Sum.inl j))
      let B22 : Matrix (Fin (m + 1 - p)) (Fin (m + 1 - p)) K :=
        Matrix.of fun i j ↦ (D * A) (e (Sum.inr i)) (e (Sum.inr j))
      have he_inl : ∀ i : Fin p, (e (Sum.inl i)).1 = i.1 := fun i ↦ by
        simp [e, finSumFinEquiv_apply_left]
      have he_inr : ∀ i : Fin (m + 1 - p), (e (Sum.inr i)).1 = p + i.1 := fun i ↦ by
        simp [e, finSumFinEquiv_apply_right]
      have hblocks : (D * A).reindex e.symm e.symm = Matrix.fromBlocks B11 0 B21 B22 := by
        ext a b
        rcases a with i | i <;> rcases b with j | j
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₁]
          rw [hDA_left _ _ (by rw [he_inl]; exact j.2), he_inl i, he_inl j]
          simp only [B11, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, hankelTwistedMatrix_apply, ep, finCongr_symm,
            finCongr_apply_coe, RingHom.coe_pow]
          rw [← Function.iterate_add_apply σ (m + 1 - p) (p - 1 - j.1)]
          have hexp : m + 1 - p + (p - 1 - j.1) = m - j.1 := by omega
          rw [hexp]
        · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          rw [hDA_right _ _ (by rw [he_inr]; omega), he_inl i, he_inr j]
          rw [ih _ (by omega), iterate_map_zero]
        · simp [B21]
        · simp [B22]
      have hdet_DA : (D * A).det = 0 := by rw [Matrix.det_mul, hge m hpm, zero_mul]
      have hprod_det : B11.det * B22.det = 0 := by
        rw [← Matrix.det_fromBlocks_zero₁₂ B11 B21 B22, ← hblocks,
          Matrix.det_reindex_self e.symm, hdet_DA]
      have hB11_ne : B11.det ≠ 0 := by
        have hreindex : ((hankelTwistedMatrix f (p - 1)).reindex ep ep).det =
            (hankelTwistedMatrix f (p - 1)).det := Matrix.det_reindex_self ep _
        rw [← RingHom.map_det, hreindex, RingHom.coe_pow]
        intro h0
        exact hprev ((σ.injective.iterate (m + 1 - p)) (h0.trans (iterate_map_zero σ _).symm))
      have hB22_det : B22.det = 0 := (mul_eq_zero.mp hprod_det).resolve_left hB11_ne
      let N22 := B22.submatrix Fin.revPerm id
      have hrev : ∀ x : Fin (m + 1 - p), (Fin.revPerm x).1 = m - p - x.1 := fun x ↦ by
        change (Fin.rev x).1 = m - p - x.1
        rw [Fin.val_rev]; omega
      have hN22_tri : N22.BlockTriangular id := by
        intro i j hij
        have hi_rev := hrev i
        change j.1 < i.1 at hij
        simp only [N22, Matrix.submatrix_apply, id_eq, B22, Matrix.of_apply]
        rw [hDA_right _ _ (by rw [he_inr]; omega), he_inr (Fin.revPerm i), he_inr j]
        rw [ih _ (by omega), iterate_map_zero]
      have hN22_det : N22.det = 0 := by
        rw [Matrix.det_permute Fin.revPerm B22, hB22_det, mul_zero]
      rw [Matrix.BlockTriangular.det_eq_prod_diag hN22_tri Function.injective_id] at hN22_det
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hN22_det
      have hi_rev := hrev i
      have hi_eq : p + (Fin.revPerm i).1 + (p + i.1) - p = m := by omega
      simp only [N22, Matrix.submatrix_apply, id_eq, B22, Matrix.of_apply] at hi
      rw [hDA_right _ _ (by rw [he_inr]; omega), he_inr (Fin.revPerm i), he_inr i, hi_eq] at hi
      exact (σ.injective.iterate (m - (p + i.1))) (hi.trans (iterate_map_zero σ _).symm)

/-- Kronecker's lemma (`Section 2.5`, ): a twisted series
`f ∈ K[[T; σ]]` is rational if and only if `det D_m = 0` for all sufficiently large `m`. -/
theorem isRational_iff_eventually_det_hankelTwistedMatrix_eq_zero
    {K : Type*} [Field K] {σ : K →+* K} {f : SkewSeries K σ} :
    IsRational f ↔ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → (hankelTwistedMatrix f m).det = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · intro hf
    obtain ⟨p, n₀, c, hp, hrec⟩ := isRational_iff_linearRecurrence.mp hf
    exact ⟨n₀, fun m hm ↦ det_hankelTwistedMatrix_eq_zero_of_linearRecurrence hp hrec hm⟩
  · rintro ⟨m₀, hm₀⟩
    by_cases hall : ∀ m : ℕ, (hankelTwistedMatrix f m).det = 0
    · have hf0 : f = 0 := by
        ext m
        rw [coeff_eq_zero_of_forall_det_hankelTwistedMatrix_eq_zero hall m,
          Ring.SkewFormalPowerSeries.coeff_zero]
      rw [hf0]
      exact isRational_zero
    · push Not at hall
      let S : Finset ℕ :=
        (Finset.range (m₀ + 1)).filter fun k ↦ (hankelTwistedMatrix f k).det ≠ 0
      have hS_ne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hall
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk⟩⟩
        by_contra hlt
        push Not at hlt
        exact hk (hm₀ k (by omega))
      let k₀ := S.max' hS_ne
      have hk₀_ne : (hankelTwistedMatrix f k₀).det ≠ 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      let p := k₀ + 1
      have hge : ∀ m : ℕ, p ≤ m → (hankelTwistedMatrix f m).det = 0 := by
        intro m hm
        by_cases hmm₀ : m ≤ m₀
        · by_contra hne
          have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
          have hle : m ≤ k₀ := Finset.le_max' S m hmS
          omega
        · exact hm₀ m (by omega)
      obtain ⟨c, hc⟩ :=
        exists_linearRecurrence_of_det_hankelTwistedMatrix_ne_zero (Nat.succ_pos k₀)
          (by simpa [p] using hk₀_ne) hge
      exact isRational_iff_linearRecurrence.mpr ⟨p, p, c, le_rfl, fun n hn ↦ by
        have := hc (n - p)
        rwa [Nat.sub_add_cancel hn] at this⟩

end KroneckerLemma

end Papers.arxiv_2202_11131
