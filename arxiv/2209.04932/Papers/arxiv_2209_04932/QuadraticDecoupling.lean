module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.Decoupling
public import Papers.arxiv_2209_04932.LinearBilinear
public import Papers.arxiv_2209_04932.QuadraticForm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Quadratic Bipartition and Box-Norm Decoupling (§2.3)

Coordinate bipartition $(X, X^c)$ capturing at least $\mathrm{erk}(q)/3$ of the bilinear rank,
box-norm decoupling identity `boxNormFourth_charOf_quad_eq_biasBilinPMF`, and exponential bias
decay `norm_biasSet_le_of_quadEssentialRank` (`main.tex`, equation `\label{biasestimate}`, line 404)
for Gowers and Karam (`arXiv:2209.04932`) under standard Lean axioms.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 2.3):
- Bipartition rank bound: `embedFinset`, `restrictBilin`, `bilinRank_restrictBilin_eq`,
  `exists_bipartition_bilinRank_ge`.
- Box-norm decoupling bound (equation `\label{biasestimate}`, line 404): `mergeBipartition`,
  `boxNormFourth_charOf_quad_eq_biasBilinPMF`, `norm_biasSet_le_of_quadEssentialRank`.
-/

public section

open scoped BigOperators Matrix Real

namespace Papers.arxiv_2209_04932

/-! ### Disjoint submatrix bipartition and box-norm decoupling -/

section BoxNormDecoupling

/-- Embeds a vector supported on `X : Finset (Fin n)` into `Fin n → R` by extending with `0`. -/
def embedFinset {n : ℕ} {R : Type*} [Zero R] (X : Finset (Fin n)) (u : X → R) : Fin n → R :=
  fun i ↦ if hi : i ∈ X then u ⟨i, hi⟩ else 0

lemma embedFinset_def {n : ℕ} {R : Type*} [Zero R] (X : Finset (Fin n)) (u : X → R) :
    embedFinset X u = fun i ↦ if hi : i ∈ X then u ⟨i, hi⟩ else 0 := by rfl

@[simp] lemma embedFinset_of_mem {n : ℕ} {R : Type*} [Zero R] {X : Finset (Fin n)} (u : X → R)
    {i : Fin n} (hi : i ∈ X) : embedFinset X u i = u ⟨i, hi⟩ := by
  simp [embedFinset_def, hi]

@[simp] lemma embedFinset_of_notMem {n : ℕ} {R : Type*} [Zero R] {X : Finset (Fin n)} (u : X → R)
    {i : Fin n} (hi : i ∉ X) : embedFinset X u i = 0 := by
  simp [embedFinset_def, hi]

lemma embedFinset_single {n : ℕ} {R : Type*} [Zero R] [One R] (X : Finset (Fin n)) (j : X) :
    embedFinset X (Pi.single j (1 : R)) = Pi.single j.1 1 := by
  ext i
  by_cases hi : i ∈ X
  · simp only [embedFinset_of_mem _ hi, Pi.single_apply]
    by_cases hji : (⟨i, hi⟩ : X) = j
    · subst hji; simp
    · simp [hji, show i ≠ j.1 from fun h ↦ hji (Subtype.ext h)]
  · simp [embedFinset_of_notMem _ hi, Pi.single_eq_of_ne (show i ≠ j.1 from fun h ↦ hi (h ▸ j.2))]

private lemma embedFinset_sub {n : ℕ} {R : Type*} [AddGroup R] (X : Finset (Fin n))
    (u v : X → R) : embedFinset X (u - v) = embedFinset X u - embedFinset X v := by
  ext i; by_cases hi : i ∈ X <;> simp [hi]

private lemma embedFinset_comp_equivFin {n : ℕ} {R : Type*} [Semiring R] (X : Finset (Fin n))
    (u : Fin X.card → R) :
    embedFinset X (u ∘ Finset.equivFin X) =
      ∑ i : Fin X.card, u i • Pi.single ((Finset.equivFin X).symm i).1 (1 : R) := by
  ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ X
  · rw [embedFinset_of_mem _ hk, Finset.sum_eq_single (Finset.equivFin X ⟨k, hk⟩)
      (fun i _ hne ↦ by
        have hk_ne : k ≠ ((Finset.equivFin X).symm i).1 := fun h ↦
          hne ((Equiv.symm_apply_eq (Finset.equivFin X)).mp (Subtype.ext h.symm))
        simp [Pi.single_eq_of_ne hk_ne]) (by simp)]
    simp
  · rw [embedFinset_of_notMem _ hk]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Pi.single_eq_of_ne (show k ≠ ((Finset.equivFin X).symm i).1 from
      fun h ↦ hk (h ▸ ((Finset.equivFin X).symm i).2))]

/-- Restricts a bilinear form `b` on `Fin n → R` to coordinates in `X × Y`. -/
noncomputable def restrictBilin {n : ℕ} {R : Type*} [CommSemiring R]
    (b : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R) (X Y : Finset (Fin n)) :
    (Fin X.card → R) →ₗ[R] (Fin Y.card → R) →ₗ[R] R :=
  Matrix.toLinearMap₂' R (Matrix.of fun (i : Fin X.card) (j : Fin Y.card) ↦
    b (Pi.single ((Finset.equivFin X).symm i).1 1)
      (Pi.single ((Finset.equivFin Y).symm j).1 1))

lemma restrictBilin_def {n : ℕ} {R : Type*} [CommSemiring R]
    (b : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R) (X Y : Finset (Fin n)) :
    restrictBilin b X Y =
      Matrix.toLinearMap₂' R (Matrix.of fun (i : Fin X.card) (j : Fin Y.card) ↦
        b (Pi.single ((Finset.equivFin X).symm i).1 1)
          (Pi.single ((Finset.equivFin Y).symm j).1 1)) := by rfl

lemma restrictBilin_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (b : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R) (X Y : Finset (Fin n))
    (u : Fin X.card → R) (v : Fin Y.card → R) :
    restrictBilin b X Y u v =
      b (embedFinset X (u ∘ Finset.equivFin X)) (embedFinset Y (v ∘ Finset.equivFin Y)) := by
  rw [restrictBilin_def, Matrix.toLinearMap₂'_apply,
    embedFinset_comp_equivFin X u, embedFinset_comp_equivFin Y v]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma embedFinset_single_comp_equivFin {n : ℕ} {R : Type*} [Semiring R]
    (X : Finset (Fin n)) (i : Fin X.card) :
    embedFinset X ((Pi.single i (1 : R)) ∘ Finset.equivFin X) =
      Pi.single ((Finset.equivFin X).symm i).1 1 := by
  ext k; by_cases hk : k ∈ X
  · have hiff : Finset.equivFin X ⟨k, hk⟩ = i ↔ k = ((Finset.equivFin X).symm i).1 :=
      ⟨fun h ↦ by subst h; simp,
       fun h ↦ ((Equiv.symm_apply_eq (Finset.equivFin X)).mp (Subtype.ext h.symm)).symm⟩
    simp [embedFinset_of_mem _ hk, Pi.single_apply, hiff]
  · simp [embedFinset_of_notMem _ hk, Pi.single_eq_of_ne (show k ≠ ((Finset.equivFin X).symm i).1
      from fun h ↦ hk (h ▸ ((Finset.equivFin X).symm i).2))]

theorem bilinRank_restrictBilin_eq {n : ℕ} {F : Type*} [Field F]
    (b : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) (X Y : Finset (Fin n)) :
    bilinRank (restrictBilin b X Y) =
      ((bilinMatrix b).submatrix (Subtype.val : X → Fin n) (Subtype.val : Y → Fin n)).rank := by
  have hmat : bilinMatrix (restrictBilin b X Y) =
      ((bilinMatrix b).submatrix (Subtype.val : X → Fin n) (Subtype.val : Y → Fin n)).submatrix
        (Finset.equivFin X).symm (Finset.equivFin Y).symm := by
    ext i j
    simp only [bilinMatrix_apply, restrictBilin_apply, Matrix.submatrix_apply,
      embedFinset_single_comp_equivFin]
  rw [bilinRank_def, hmat, Matrix.rank_submatrix]

/-- Existence of a coordinate bipartition `(X, Xᶜ)` capturing at least a third of the essential
rank of a homogeneous quadratic polynomial `q`. -/
theorem exists_bipartition_bilinRank_ge {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {q : MvPolynomial (Fin n) (ZMod p)} (hq : q.IsHomogeneous 2) :
    ∃ X : Finset (Fin n),
      quadEssentialRank q ≤ 3 * bilinRank (restrictBilin (quadBilinForm hp q) X Xᶜ) := by
  let b := quadBilinForm hp q
  let T : (Fin 2 → Fin n) → ZMod p := fun idx ↦ b (Pi.single (idx 0) 1) (Pi.single (idx 1) 1)
  have hdiag : ∀ D : Fin n → ZMod p,
      bilinEssentialRank b ≤ (bilinMatrix b + Matrix.diagonal D).rank := by
    intro D
    let V : (Fin 2 → Fin n) → ZMod p := fun idx ↦ if idx 0 = idx 1 then D (idx 0) else 0
    have hV : TensorRank.IsDiagSupported V := by
      rw [TensorRank.isDiagSupported_iff]; intro idx hinj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) (by decide)
    have hpr :
        PaperLib.Function.partitionRank (T + V) = (bilinMatrix b + Matrix.diagonal D).rank := by
      rw [TensorRank.partitionRank_two_eq_matrix_rank]
      congr 1; ext i j; by_cases hij : i = j <;> simp [T, V, bilinMatrix_apply, hij]
    rw [bilinEssentialRank_def, TensorRank.essentialPartitionRank_def, ← hpr]
    exact Nat.sInf_le
      (s := {k | ∃ V, TensorRank.IsDiagSupported V ∧ PaperLib.Function.partitionRank (T + V) = k})
      ⟨V, hV, rfl⟩
  obtain ⟨X, Y, hdisj, hrank⟩ :=
    TensorRank.matrix_exists_disjoint_submatrix_rank_ge (bilinMatrix b) (bilinEssentialRank b) hdiag
  let ι : Y → ↥(Xᶜ) := fun y ↦ ⟨y.1, Finset.subset_compl_iff_disjoint_left.mpr hdisj y.2⟩
  have hle_compl :
      ((bilinMatrix b).submatrix (Subtype.val : X → Fin n) (Subtype.val : Y → Fin n)).rank ≤
        bilinRank (restrictBilin (quadBilinForm hp q) X Xᶜ) := by
    dsimp only [b]; rw [bilinRank_restrictBilin_eq]
    exact Matrix.rank_submatrix_le ((bilinMatrix (quadBilinForm hp q)).submatrix
      (Subtype.val : X → Fin n) (Subtype.val : ↥(Xᶜ) → Fin n)) id ι
  have hq_le_b : quadEssentialRank q ≤ bilinEssentialRank b :=
    quadEssentialRank_le_bilinEssentialRank hq b
      fun x ↦ (quadBilinForm_diag_of_isHomogeneous hp hq x).symm
  exact ⟨X, by omega⟩

/-- Merges vectors on `X` and `Xᶜ` into a vector on `Fin n`. -/
noncomputable def mergeBipartition {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Finset (Fin n))
    (u₁ : Fin X.card → R) (u₂ : Fin Xᶜ.card → R) : Fin n → R :=
  embedFinset X (u₁ ∘ Finset.equivFin X) + embedFinset Xᶜ (u₂ ∘ Finset.equivFin Xᶜ)

lemma mergeBipartition_def {n : ℕ} {R : Type*} [AddCommMonoid R] (X : Finset (Fin n))
    (u₁ : Fin X.card → R) (u₂ : Fin Xᶜ.card → R) :
    mergeBipartition X u₁ u₂ =
      embedFinset X (u₁ ∘ Finset.equivFin X) + embedFinset Xᶜ (u₂ ∘ Finset.equivFin Xᶜ) := by rfl

private noncomputable def mergeBipartitionEquiv {n : ℕ} {R : Type*} (X : Finset (Fin n)) :
    (Fin X.card → R) × (Fin Xᶜ.card → R) ≃ (Fin n → R) where
  toFun p i := if hi : i ∈ X then p.1 (Finset.equivFin X ⟨i, hi⟩)
    else p.2 (Finset.equivFin Xᶜ ⟨i, Finset.mem_compl.mpr hi⟩)
  invFun z := (fun j ↦ z ((Finset.equivFin X).symm j).1,
    fun k ↦ z ((Finset.equivFin Xᶜ).symm k).1)
  left_inv p := by
    rcases p with ⟨u₁, u₂⟩; ext j
    · simp [((Finset.equivFin X).symm j).2]
    · simp [Finset.mem_compl.mp ((Finset.equivFin Xᶜ).symm j).2]
  right_inv z := by ext i; by_cases hi : i ∈ X <;> simp [hi]

private lemma sum_pmfPow_mul_sub {p m : ℕ} [NeZero p] (D : PMF (ZMod p))
    (g : (Fin m → ZMod p) → ℂ) :
    (∑ u : Fin m → ZMod p, ∑ u' : Fin m → ZMod p,
      ((pmfPow m D u).toReal : ℂ) * ((pmfPow m D u').toReal : ℂ) * g (u - u')) =
      ∑ d : Fin m → ZMod p, ((pmfPow m (pmfSub D D) d).toReal : ℂ) * g d := by
  have hreindex : ∀ u : Fin m → ZMod p,
      (∑ u' : Fin m → ZMod p, ((pmfPow m D u').toReal : ℂ) * g (u - u')) =
      ∑ d : Fin m → ZMod p, ((pmfPow m D (u - d)).toReal : ℂ) * g d := fun u ↦
    Fintype.sum_equiv (Equiv.subLeft u) _ _ fun u' ↦ by simp [Equiv.subLeft_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum, hreindex, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  simp_rw [pmfPow_toReal, pmfSub_toReal]; norm_cast; simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (j : Fin m) (v : ZMod p) ↦ (D v).toReal * (D (v - d j)).toReal).symm

/-- Box-norm decoupling identity for a quadratic polynomial along a coordinate bipartition
`(X, Xᶜ)`. -/
theorem boxNormFourth_charOf_quad_eq_biasBilinPMF {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    (X : Finset (Fin n)) (D : PMF (ZMod p)) (t : ZMod p) :
    boxNormFourth (pmfPow X.card D) (pmfPow Xᶜ.card D)
      (fun u ↦ charOf p t (MvPolynomial.eval (mergeBipartition X u.1 u.2) P)) =
      biasBilinPMF (2 * t) (pmfSub D D) (pmfSub D D)
        (restrictBilin (quadBilinForm hp (quadPart P)) X Xᶜ) := by
  rw [boxNormFourth_def, biasBilinPMF_def]
  let eX := fun u : Fin X.card → ZMod p ↦ embedFinset X (u ∘ Finset.equivFin X)
  let eXc := fun u : Fin Xᶜ.card → ZMod p ↦ embedFinset Xᶜ (u ∘ Finset.equivFin Xᶜ)
  let b := restrictBilin (quadBilinForm hp (quadPart P)) X Xᶜ
  let w₁ : (Fin X.card → ZMod p) → ℂ := fun u ↦ ((pmfPow X.card D u).toReal : ℂ)
  let w₂ : (Fin Xᶜ.card → ZMod p) → ℂ := fun u ↦ ((pmfPow Xᶜ.card D u).toReal : ℂ)
  let w₁' : (Fin X.card → ZMod p) → ℂ := fun d ↦ ((pmfPow X.card (pmfSub D D) d).toReal : ℂ)
  let w₂' : (Fin Xᶜ.card → ZMod p) → ℂ := fun d ↦ ((pmfPow Xᶜ.card (pmfSub D D) d).toReal : ℂ)
  have hchar : ∀ u₁ u₁' u₂ u₂',
      charOf p t (MvPolynomial.eval (mergeBipartition X u₁ u₂) P) *
        starRingEnd ℂ (charOf p t (MvPolynomial.eval (mergeBipartition X u₁ u₂') P)) *
        starRingEnd ℂ (charOf p t (MvPolynomial.eval (mergeBipartition X u₁' u₂) P)) *
        charOf p t (MvPolynomial.eval (mergeBipartition X u₁' u₂') P) =
      charOf p (2 * t) (b (u₁ - u₁') (u₂ - u₂')) := by
    intro u₁ u₁' u₂ u₂'
    rw [star_charOf, star_charOf, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    simp only [mergeBipartition_def]
    have hpol := poly_polarization_eq hp hP (eX u₁) (eX u₁') (eXc u₂) (eXc u₂')
    have harg : MvPolynomial.eval (eX u₁ + eXc u₂) P + -(MvPolynomial.eval (eX u₁ + eXc u₂') P) +
        -(MvPolynomial.eval (eX u₁' + eXc u₂) P) + MvPolynomial.eval (eX u₁' + eXc u₂') P =
        2 * b (u₁ - u₁') (u₂ - u₂') := by
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, hpol, ← embedFinset_sub X, ← embedFinset_sub Xᶜ]
      exact congrArg (2 * ·) (restrictBilin_apply _ _ _ (u₁ - u₁') (u₂ - u₂')).symm
    change charOf p t (MvPolynomial.eval (eX u₁ + eXc u₂) P +
      -(MvPolynomial.eval (eX u₁ + eXc u₂') P) + -(MvPolynomial.eval (eX u₁' + eXc u₂) P) +
      MvPolynomial.eval (eX u₁' + eXc u₂') P) = _
    rw [harg, mul_comm 2 t, charOf_mul_left]
  simp_rw [hchar]
  change (∑ u₁, ∑ u₁', ∑ u₂, ∑ u₂', w₁ u₁ * w₁ u₁' * w₂ u₂ * w₂ u₂' *
    charOf p (2 * t) (b (u₁ - u₁') (u₂ - u₂'))) = _
  have hinner : ∀ u₁ u₁',
      (∑ u₂, ∑ u₂', w₁ u₁ * w₁ u₁' * w₂ u₂ * w₂ u₂' *
        charOf p (2 * t) (b (u₁ - u₁') (u₂ - u₂'))) =
      ∑ d₂, w₁ u₁ * w₁ u₁' * w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂) := by
    intro u₁ u₁'
    have h1 := sum_pmfPow_mul_sub D (fun d₂ ↦ charOf p (2 * t) (b (u₁ - u₁') d₂))
    have hL : (∑ u₂, ∑ u₂', w₁ u₁ * w₁ u₁' * w₂ u₂ * w₂ u₂' *
        charOf p (2 * t) (b (u₁ - u₁') (u₂ - u₂'))) =
        (w₁ u₁ * w₁ u₁') * ∑ u₂, ∑ u₂',
          ((pmfPow Xᶜ.card D u₂).toReal : ℂ) * ((pmfPow Xᶜ.card D u₂').toReal : ℂ) *
            charOf p (2 * t) (b (u₁ - u₁') (u₂ - u₂')) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₂' _ ↦ by dsimp only [w₁, w₂]; ring
    rw [hL, h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun d₂ _ ↦ by dsimp only [w₂']; ring
  simp_rw [hinner]
  have hswap : ∀ u₁, (∑ u₁', ∑ d₂, w₁ u₁ * w₁ u₁' * w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂)) =
      ∑ d₂, ∑ u₁', w₁ u₁ * w₁ u₁' * w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  have houter_eq : (∑ d₂, ∑ u₁, ∑ u₁',
      w₁ u₁ * w₁ u₁' * w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂)) =
      ∑ d₂, ∑ d₁, w₁' d₁ * w₂' d₂ * charOf p (2 * t) (b d₁ d₂) := by
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have houter := sum_pmfPow_mul_sub D (fun d₁ ↦ w₂' d₂ * charOf p (2 * t) (b d₁ d₂))
    have hR : (∑ u₁, ∑ u₁', w₁ u₁ * w₁ u₁' * w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂)) =
        ∑ u₁, ∑ u₁', ((pmfPow X.card D u₁).toReal : ℂ) * ((pmfPow X.card D u₁').toReal : ℂ) *
          (w₂' d₂ * charOf p (2 * t) (b (u₁ - u₁') d₂)) :=
      Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₁' _ ↦ by dsimp only [w₁]; ring
    rw [hR, houter]; exact Finset.sum_congr rfl fun d₁ _ ↦ by dsimp only [w₁']; ring
  rw [houter_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by
    dsimp only [w₁', w₂']; simp only [pmfPow_toReal, Complex.ofReal_prod]; ring

private lemma biasSet_eq_sum_bipartition {p n : ℕ} [NeZero p] (t : ZMod p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (X : Finset (Fin n)) (f : (Fin n → ZMod p) → ZMod p) :
    biasSet t S f =
      ∑ u₁ : Fin X.card → ZMod p, ∑ u₂ : Fin Xᶜ.card → ZMod p,
        ((pmfPow X.card (pmfUniformFinset S hS) u₁).toReal : ℂ) *
        ((pmfPow Xᶜ.card (pmfUniformFinset S hS) u₂).toReal : ℂ) *
        charOf p t (f (mergeBipartition X u₁ u₂)) := by
  let μ := pmfUniformFinset S hS
  rw [biasSet_eq_biasPMF_uniform t hS f, biasPMF_def]; symm
  rw [← Fintype.sum_prod_type (f := fun q : (Fin X.card → ZMod p) × (Fin Xᶜ.card → ZMod p) ↦
    ((pmfPow X.card μ q.1).toReal : ℂ) * ((pmfPow Xᶜ.card μ q.2).toReal : ℂ) *
      charOf p t (f (mergeBipartition X q.1 q.2)))]
  refine Fintype.sum_equiv (mergeBipartitionEquiv X) _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  have hmerge : mergeBipartition X u₁ u₂ = mergeBipartitionEquiv X (u₁, u₂) := by
    ext i; by_cases hi : i ∈ X <;> simp [mergeBipartition, mergeBipartitionEquiv, hi]
  rw [hmerge]; congr 1
  simp only [pmfPow_toReal, Complex.ofReal_prod]; norm_cast
  let z := mergeBipartitionEquiv X (u₁, u₂)
  have hp1 : (∏ j : Fin X.card, (μ (u₁ j)).toReal) = ∏ i : X, (μ (z i.1)).toReal :=
    Fintype.prod_equiv (Finset.equivFin X).symm _ _ fun j ↦ by
      simp [z, mergeBipartitionEquiv, ((Finset.equivFin X).symm j).2]
  have hp2 : (∏ k : Fin Xᶜ.card, (μ (u₂ k)).toReal) =
      ∏ i : {i : Fin n // ¬ i ∈ X}, (μ (z i.1)).toReal :=
    Fintype.prod_equiv ((Finset.equivFin Xᶜ).symm.trans (Equiv.subtypeEquivRight fun _ ↦
      Finset.mem_compl)) _ _ fun k ↦ by
      have hnot : ((Finset.equivFin Xᶜ).symm k).1 ∉ X :=
        Finset.mem_compl.mp ((Finset.equivFin Xᶜ).symm k).2
      simp [z, mergeBipartitionEquiv, hnot]
  rw [hp1, hp2]
  convert Fintype.prod_subtype_mul_prod_subtype (fun x ↦ x ∈ X) (fun i ↦ (μ (z i)).toReal)

private lemma pmfSub_uniform_toReal_le_half {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS2 : 2 ≤ S.card) (u : ZMod p) :
    (pmfSub (pmfUniformFinset S (Finset.card_pos.mp (by omega)))
      (pmfUniformFinset S (Finset.card_pos.mp (by omega))) u).toReal ≤ 1 / 2 := by
  let hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let μ := pmfUniformFinset S hS
  rw [pmfSub_toReal]
  have hle_inv : ∀ w : ZMod p, (μ w).toReal ≤ (S.card : ℝ)⁻¹ := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [pmfUniformFinset_toReal_of_mem hS hw]
    · rw [pmfUniformFinset_toReal_of_notMem hS hw]; positivity
  calc ∑ v : ZMod p, (μ v).toReal * (μ (v - u)).toReal
      ≤ ∑ v : ZMod p, (μ v).toReal * (S.card : ℝ)⁻¹ :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hle_inv _) ENNReal.toReal_nonneg
    _ = (∑ v : ZMod p, (μ v).toReal) * (S.card : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (S.card : ℝ)⁻¹ := by rw [sum_pmf_toReal_eq_one μ, one_mul]
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hS2)

/-- Box-norm decoupling bound (`main.tex`, equation `\label{biasestimate}`, line 404). -/
theorem norm_biasSet_le_of_quadEssentialRank {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      3 * Real.exp (-Real.pi ^ 2 * (quadEssentialRank (quadPart P) : ℝ) /
        (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p))) := by
  obtain ⟨X, hXrank⟩ := exists_bipartition_bilinRank_ge hp (quadPart_isHomogeneous P)
  let hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let μ := pmfUniformFinset S hS_ne
  let D := pmfSub μ μ
  let b_res := restrictBilin (quadBilinForm hp (quadPart P)) X Xᶜ
  let f : (Fin X.card → ZMod p) × (Fin Xᶜ.card → ZMod p) → ℂ :=
    fun u ↦ charOf p t (MvPolynomial.eval (mergeBipartition X u.1 u.2) P)
  have hdec : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      boxNorm (pmfPow X.card μ) (pmfPow Xᶜ.card μ) f := by
    rw [biasSet_eq_sum_bipartition t hS_ne X]; exact norm_expect_le_boxNorm _ _ f
  have hpow4 : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ 4 ≤
      ‖biasBilinPMF (2 * t) D D b_res‖ := by
    calc ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ 4
        ≤ (boxNorm (pmfPow X.card μ) (pmfPow Xᶜ.card μ) f) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hdec 4
      _ = (boxNormFourth (pmfPow X.card μ) (pmfPow Xᶜ.card μ) f).re := boxNorm_pow_four _ _ f
      _ ≤ ‖boxNormFourth (pmfPow X.card μ) (pmfPow Xᶜ.card μ) f‖ := Complex.re_le_norm _
      _ = ‖biasBilinPMF (2 * t) D D b_res‖ := by
          rw [boxNormFourth_charOf_quad_eq_biasBilinPMF hp hP X μ t]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    exact absurd hv (by decide)
  have hbilin := norm_biasBilin_le hp (c₁ := 1 / 2) (c₂ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) le_rfl D D
    (fun u ↦ by linarith [pmfSub_uniform_toReal_le_half hS u])
    (fun u ↦ by linarith [pmfSub_uniform_toReal_le_half hS u]) b_res
    (mul_ne_zero h2ne ht)
  set A : ℝ :=
    Real.pi ^ 2 * (bilinRank b_res : ℝ) / (8 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p))
  have hbilin' : ‖biasBilinPMF (2 * t) D D b_res‖ ≤ 3 * Real.exp (-A) := by
    refine hbilin.trans_eq ?_; congr 2; simp only [A]
    have h4 : 2 * Real.exp 1 * (p : ℝ) / (1 / 2 : ℝ) = 4 * Real.exp 1 * p := by ring
    rw [h4]; ring
  have h4th : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ 4 ≤ (3 * Real.exp (-A / 4)) ^ 4 := by
    calc ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ 4
        ≤ 3 * Real.exp (-A) := hpow4.trans hbilin'
      _ ≤ 81 * Real.exp (-A) := by nlinarith [Real.exp_pos (-A)]
      _ = (3 * Real.exp (-A / 4)) ^ 4 := by
          rw [show (81 : ℝ) = 3 ^ 4 by norm_num, mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  have hstep : ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤ 3 * Real.exp (-A / 4) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) h4th
  refine hstep.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog_pos : 0 < Real.log (4 * Real.exp 1 * p) := by
    have : (24 : ℝ) ≤ 4 * Real.exp 1 * p := by nlinarith [Real.exp_one_gt_d9]
    exact Real.log_pos (by linarith)
  have hr_le : (quadEssentialRank (quadPart P) : ℝ) ≤ 3 * (bilinRank b_res : ℝ) := by
    exact_mod_cast hXrank
  have hden_pos : 0 < 96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p) := by positivity
  have hneg_eq : -Real.pi ^ 2 * (quadEssentialRank (quadPart P) : ℝ) /
      (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) =
      -(Real.pi ^ 2 * (quadEssentialRank (quadPart P) : ℝ) /
        (96 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p))) := by ring
  rw [hneg_eq, neg_div, neg_le_neg_iff]
  simp only [A]
  rw [div_div, div_le_div_iff₀ hden_pos (by positivity)]
  have hmul : Real.pi ^ 2 * (quadEssentialRank (quadPart P) : ℝ) *
      (32 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) ≤
      Real.pi ^ 2 * (3 * (bilinRank b_res : ℝ)) *
      (32 * (p : ℝ) ^ 2 * Real.log (4 * Real.exp 1 * p)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (sq_nonneg Real.pi))
      (by positivity)
  linarith

end BoxNormDecoupling

end Papers.arxiv_2209_04932
