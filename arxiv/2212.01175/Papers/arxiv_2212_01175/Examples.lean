module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Jakob Moosbauer, "Flip
   Graphs for Matrix Multiplication", arXiv:2212.01175, https://arxiv.org/abs/2212.01175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01175.Completeness
public import Papers.arxiv_2212_01175.FlipGraph

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Strassen's Scheme, Irreducibility of Standard Schemes, and the Unique Neighbor Phenomenon

This module formalizes Strassen's rank-7 `(2, 2, 2)` scheme (Section 2), irreducibility of
standard schemes over arbitrary fields, and the unique-neighbor property of the standard
`(2, 2, 2)` scheme over `ZMod 2` (Section 4) from Manuel Kauers and Jakob Moosbauer, *"Flip Graphs
for Matrix Multiplication"* (`arXiv:2212.01175`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_01175.strassenScheme`: Strassen's rank-7 `(2, 2, 2)`-matrix multiplication
  scheme over an arbitrary field `K` (Section 2).
* `Papers.arxiv_2212_01175.canonicalFlip222`: the canonical rank-8 flip of the standard
  `(2, 2, 2)` scheme over `ZMod 2` (Section 4).

## Main results

* `Papers.arxiv_2212_01175.strassenScheme_rank` and
  `Papers.arxiv_2212_01175.tensorRank_matrixMulTensor_two_le`: Strassen's scheme has rank `7`,
  hence the tensor rank of `matrixMulTensor K 2 2 2` is at most `7` over every field `K`.
* `Papers.arxiv_2212_01175.standardScheme_not_isReducible`: the standard `(n, m, p)` scheme is
  irreducible over every field `K`.
* `Papers.arxiv_2212_01175.standardScheme_two_unique_neighbor`: over `ZMod 2`, the orbit of
  `standardScheme (ZMod 2) 2 2 2` has a unique neighbor (`toSchemeOrbit canonicalFlip222`) in
  `boundedFlipGraph (ZMod 2) 2 2 2 8` (Section 4).
-/

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

public section

/-! ### Part 1: Strassen's rank-7 `(2, 2, 2)` scheme over an arbitrary field `K` -/

section Strassen

private def strassenAInt : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 0], ![1, 1]]
  | 2 => ![![1, 0], ![0, 0]]
  | 3 => ![![0, 0], ![0, 1]]
  | 4 => ![![1, 1], ![0, 0]]
  | 5 => ![![-1, 0], ![1, 0]]
  | 6 => ![![0, 1], ![0, -1]]

private def strassenBInt : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![1, 0], ![0, 0]]
  | 2 => ![![0, 1], ![0, -1]]
  | 3 => ![![-1, 0], ![1, 0]]
  | 4 => ![![0, 0], ![0, 1]]
  | 5 => ![![1, 1], ![0, 0]]
  | 6 => ![![0, 0], ![1, 1]]

private def strassenCInt : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 1], ![0, -1]]
  | 2 => ![![0, 0], ![1, 1]]
  | 3 => ![![1, 1], ![0, 0]]
  | 4 => ![![-1, 0], ![1, 0]]
  | 5 => ![![0, 0], ![0, 1]]
  | 6 => ![![1, 0], ![0, 0]]

private lemma strassen_brent_int :
    ∀ i₁ j₁ j₂ k₁ k₂ i₂ : Fin 2,
      ∑ r : Fin 7, strassenAInt r i₁ j₁ * strassenBInt r j₂ k₁ * strassenCInt r k₂ i₂ =
        if j₁ = j₂ ∧ k₁ = k₂ ∧ i₂ = i₁ then (1 : ℤ) else 0 := by
  decide

private def strassenAOneIdx : Fin 7 → Fin 2 × Fin 2 :=
  ![(0, 0), (1, 0), (0, 0), (1, 1), (0, 0), (1, 0), (0, 1)]

private def strassenBOneIdx : Fin 7 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 0), (0, 1), (1, 0), (1, 1), (0, 0), (1, 0)]

private def strassenCOneIdx : Fin 7 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 1), (1, 0), (0, 0), (1, 0), (1, 1), (0, 0)]

private lemma strassenAInt_one :
    ∀ r : Fin 7, strassenAInt r (strassenAOneIdx r).1 (strassenAOneIdx r).2 = 1 := by
  decide

private lemma strassenBInt_one :
    ∀ r : Fin 7, strassenBInt r (strassenBOneIdx r).1 (strassenBOneIdx r).2 = 1 := by
  decide

private lemma strassenCInt_one :
    ∀ r : Fin 7, strassenCInt r (strassenCOneIdx r).1 (strassenCOneIdx r).2 = 1 := by
  decide

private def isUnitDiff (x y : ℤ) : Bool :=
  ((x == 1 || x == -1) && y == 0) || (x == 0 && (y == 1 || y == -1))

private lemma strassenAInt_diff_support :
    ∀ r₁ r₂ : Fin 7, r₁ ≠ r₂ →
      isUnitDiff (strassenAInt r₁ 0 0) (strassenAInt r₂ 0 0) = true ∨
      isUnitDiff (strassenAInt r₁ 0 1) (strassenAInt r₂ 0 1) = true ∨
      isUnitDiff (strassenAInt r₁ 1 0) (strassenAInt r₂ 1 0) = true ∨
      isUnitDiff (strassenAInt r₁ 1 1) (strassenAInt r₂ 1 1) = true := by
  decide

/-- The `r`-th first-slot factor matrix of Strassen's `(2, 2, 2)` scheme over a field `K`. -/
def strassenA (K : Type*) [Field K] (r : Fin 7) : Matrix (Fin 2) (Fin 2) K :=
  fun i j ↦ (strassenAInt r i j : K)

/-- The `r`-th second-slot factor matrix of Strassen's `(2, 2, 2)` scheme over a field `K`. -/
def strassenB (K : Type*) [Field K] (r : Fin 7) : Matrix (Fin 2) (Fin 2) K :=
  fun i j ↦ (strassenBInt r i j : K)

/-- The `r`-th third-slot factor matrix of Strassen's `(2, 2, 2)` scheme over a field `K`. -/
def strassenC (K : Type*) [Field K] (r : Fin 7) : Matrix (Fin 2) (Fin 2) K :=
  fun i j ↦ (strassenCInt r i j : K)

/-- The `r`-th rank-one tensor of Strassen's `(2, 2, 2)` scheme over a field `K`. -/
noncomputable def strassenTensor (K : Type*) [Field K] (r : Fin 7) :
    MatrixMulTensorSpace K 2 2 2 :=
  strassenA K r ⊗ₜ[K] strassenB K r ⊗ₜ[K] strassenC K r

private lemma strassenTensor_ne_zero (K : Type*) [Field K] (r : Fin 7) :
    strassenTensor K r ≠ 0 := by
  rw [strassenTensor, tmul3_ne_zero_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hv := congrFun (congrFun h0 (strassenAOneIdx r).1) (strassenAOneIdx r).2
    simp [strassenA, strassenAInt_one r] at hv
  · intro h0
    have hv := congrFun (congrFun h0 (strassenBOneIdx r).1) (strassenBOneIdx r).2
    simp [strassenB, strassenBInt_one r] at hv
  · intro h0
    have hv := congrFun (congrFun h0 (strassenCOneIdx r).1) (strassenCOneIdx r).2
    simp [strassenC, strassenCInt_one r] at hv

private lemma strassenTensor_injective (K : Type*) [Field K] :
    Function.Injective (strassenTensor K) := by
  intro r₁ r₂ hEq
  by_contra hne
  obtain ⟨α, _, _, hprod, hA, _, _⟩ :=
    exists_smul_of_tmul3_eq hEq (strassenTensor_ne_zero K r₁)
  have hα : α ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hcontra : ∀ i j : Fin 2,
      isUnitDiff (strassenAInt r₁ i j) (strassenAInt r₂ i j) = true → False := by
    intro i j hdiff
    have hv := congrFun (congrFun hA i) j
    simp only [Matrix.smul_apply, smul_eq_mul, strassenA] at hv
    simp only [isUnitDiff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdiff
    rcases hdiff with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2] at hv; exact hα (by simpa using hv.symm)
    · rw [h1, h2] at hv; exact hα (by simpa using hv)
    · rw [h1, h2] at hv; simp at hv
    · rw [h1, h2] at hv; simp at hv
  rcases strassenAInt_diff_support r₁ r₂ hne with h | h | h | h
  · exact hcontra 0 0 h
  · exact hcontra 0 1 h
  · exact hcontra 1 0 h
  · exact hcontra 1 1 h

/-- Strassen's rank-7 `(2, 2, 2)`-matrix multiplication scheme over an arbitrary field `K`
(Section 2 of `arXiv:2212.01175`). -/
noncomputable def strassenScheme (K : Type*) [Field K] : MatrixMulScheme K 2 2 2 where
  tensors := by
    classical
    exact Finset.univ.image (strassenTensor K)
  rankOne_mem t ht := by
    classical
    rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
    exact IsRankOne.of_tmul_ne_zero K (strassenTensor_ne_zero K r)
  sum_eq := by
    classical
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ strassenTensor_injective K h)]
    change ∑ r : Fin 7, strassenA K r ⊗ₜ[K] strassenB K r ⊗ₜ[K] strassenC K r =
      matrixMulTensor K 2 2 2
    rw [sum_eq_matrixMulTensor_iff_brent]
    intro i₁ j₁ j₂ k₁ k₂ i₂
    have hZ := congrArg (Int.cast : ℤ → K) (strassen_brent_int i₁ j₁ j₂ k₁ k₂ i₂)
    simpa [strassenA, strassenB, strassenC, apply_ite] using hZ

/-- Strassen's `(2, 2, 2)` scheme has rank `7` over every field `K`. -/
theorem strassenScheme_rank (K : Type*) [Field K] :
    (strassenScheme K).rank = 7 := by
  classical
  rw [MatrixMulScheme.rank_eq_card]
  change (Finset.univ.image (strassenTensor K)).card = 7
  rw [Finset.card_image_of_injective _ (strassenTensor_injective K), Finset.card_univ,
    Fintype.card_fin]

/-- Over every field `K`, the tensor rank of `matrixMulTensor K 2 2 2` is at most `7` (Strassen's
upper bound, Section 2 of `arXiv:2212.01175`). -/
theorem tensorRank_matrixMulTensor_two_le (K : Type*) [Field K] :
    tensorRank K (matrixMulTensor K 2 2 2) ≤ 7 := by
  calc tensorRank K (matrixMulTensor K 2 2 2)
      ≤ (strassenScheme K).rank := tensorRank_le_scheme_rank (strassenScheme K)
    _ = 7 := strassenScheme_rank K

end Strassen

/-! ### Part 2: Irreducibility of the standard `(n, m, p)` scheme over every field `K` -/

section StandardIrreducible

variable {K : Type*} [Field K]

private lemma single_eq_smul_single_idx {a b : ℕ} {i₁ i₂ : Fin a} {j₁ j₂ : Fin b} {c : K}
    (h : Matrix.single i₁ j₁ (1 : K) = c • Matrix.single i₂ j₂ (1 : K)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrFun (congrFun h i₁) j₁
  simp only [Matrix.single_apply, Matrix.smul_apply, and_self, ↓reduceIte, smul_eq_mul] at hv
  by_contra hc
  have h0 : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun ⟨hi, hj⟩ ↦ hc ⟨hi.symm, hj.symm⟩
  simp [h0] at hv

private lemma linearIndependent_smul_single {ι : Type*} [Finite ι] {a b : ℕ}
    {r : ι → Fin a} {s : ι → Fin b} {c : ι → K}
    (hc : ∀ x, c x ≠ 0) (hinj : Function.Injective (fun x ↦ (r x, s x))) :
    LinearIndependent K (fun x : ι ↦ c x • Matrix.single (r x) (s x) (1 : K)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  have hv := congrFun (congrFun hf (r x)) (s x)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.zero_apply] at hv
  have honly : ∑ y : ι, f y * (c y * if r y = r x ∧ s y = s x then (1 : K) else 0) =
      f x * c x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : ¬ (r y = r x ∧ s y = s x) := fun ⟨hr, hs⟩ ↦
        hyx (hinj (Prod.ext hr hs))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [honly] at hv
  exact (mul_eq_zero.mp hv).resolve_right (hc x)

private lemma not_isReducibleAB_of_std_units {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    {T : Finset (Matrix (Fin a₁) (Fin b₁) K ⊗[K] Matrix (Fin a₂) (Fin b₂) K ⊗[K]
      Matrix (Fin a₃) (Fin b₃) K)}
    (hunits : ∀ t ∈ T, ∃ (p : Fin a₁ × Fin b₁) (q : Fin a₂ × Fin b₂) (r : Fin a₃ × Fin b₃),
      t = Matrix.single p.1 p.2 (1 : K) ⊗ₜ[K] Matrix.single q.1 q.2 (1 : K) ⊗ₜ[K]
        Matrix.single r.1 r.2 (1 : K))
    (hdet : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      ∀ (p : Fin a₁ × Fin b₁) (q : Fin a₂ × Fin b₂) (r₁ r₂ : Fin a₃ × Fin b₃),
        t₁ = Matrix.single p.1 p.2 (1 : K) ⊗ₜ[K] Matrix.single q.1 q.2 (1 : K) ⊗ₜ[K]
          Matrix.single r₁.1 r₁.2 (1 : K) →
        t₂ = Matrix.single p.1 p.2 (1 : K) ⊗ₜ[K] Matrix.single q.1 q.2 (1 : K) ⊗ₜ[K]
          Matrix.single r₂.1 r₂.2 (1 : K) →
        t₁ = t₂) :
    ¬ IsReducibleAB (K := K) T := by
  intro hred
  rw [isReducibleAB_iff] at hred
  rcases hred with ⟨I, hIT, ⟨x₀, hx₀⟩, A, B, Γ, hfac, hdimA, hdepB⟩
  have hrep : ∀ x : ↥I, ∃ (p : Fin a₁ × Fin b₁) (q : Fin a₂ × Fin b₂) (r : Fin a₃ × Fin b₃)
      (α β : K), α ≠ 0 ∧ β ≠ 0 ∧
      A x = α • Matrix.single p.1 p.2 (1 : K) ∧
      B x = β • Matrix.single q.1 q.2 (1 : K) ∧
      x.1 = Matrix.single p.1 p.2 (1 : K) ⊗ₜ[K] Matrix.single q.1 q.2 (1 : K) ⊗ₜ[K]
        Matrix.single r.1 r.2 (1 : K) := by
    intro x
    rcases hunits x.1 (hIT x.2) with ⟨p, q, r, hxt⟩
    have hne : Matrix.single p.1 p.2 (1 : K) ⊗ₜ[K] Matrix.single q.1 q.2 (1 : K) ⊗ₜ[K]
        Matrix.single r.1 r.2 (1 : K) ≠ 0 := by
      rw [tmul3_ne_zero_iff]
      refine ⟨?_, ?_, ?_⟩ <;> intro h0
      · have hv := congrFun (congrFun h0 p.1) p.2; simp at hv
      · have hv := congrFun (congrFun h0 q.1) q.2; simp at hv
      · have hv := congrFun (congrFun h0 r.1) r.2; simp at hv
    obtain ⟨α, β, _, hprod, hA, hB, _⟩ :=
      exists_smul_of_tmul3_eq (hxt.symm.trans (hfac x)) hne
    have hα : α ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have hβ : β ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    exact ⟨p, q, r, α, β, hα, hβ, hA, hB, hxt⟩
  choose p q r α β hα hβ hA hB hxt using hrep
  have hp_eq : ∀ x : ↥I, p x = p ⟨x₀, hx₀⟩ := by
    intro x
    have hAx0 : A ⟨x₀, hx₀⟩ ≠ 0 := by
      intro h0
      have hv := congrFun (congrFun (h0 ▸ hA ⟨x₀, hx₀⟩) (p ⟨x₀, hx₀⟩).1) (p ⟨x₀, hx₀⟩).2
      simp at hv
      exact hα ⟨x₀, hx₀⟩ hv.symm
    have _ : FiniteDimensional K (Submodule.span K (Set.range A)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range A)
    have hspan_eq : Submodule.span K ({A ⟨x₀, hx₀⟩} : Set _) = Submodule.span K (Set.range A) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨⟨x₀, hx₀⟩, rfl⟩
      · rw [finrank_span_singleton hAx0, hdimA]
    have hmem : A x ∈ Submodule.span K ({A ⟨x₀, hx₀⟩} : Set _) :=
      hspan_eq ▸ Submodule.subset_span ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hv := congrFun (congrFun (hc.trans (hA x)) (p x).1) (p x).2
    rw [hA ⟨x₀, hx₀⟩] at hv
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, and_self, ↓reduceIte,
      mul_one] at hv
    by_contra hpne
    have hnot : ¬ ((p ⟨x₀, hx₀⟩).1 = (p x).1 ∧ (p ⟨x₀, hx₀⟩).2 = (p x).2) :=
      fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1.symm h2.symm)
    simp [hnot] at hv
    exact hα x hv.symm
  have hq_inj : Function.Injective (fun x : ↥I ↦ ((q x).1, (q x).2)) := by
    intro x y hxy
    have hqeq : q x = q y := Prod.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    have hpeq : p x = p y := (hp_eq x).trans (hp_eq y).symm
    apply Subtype.ext
    exact hdet x.1 (hIT x.2) y.1 (hIT y.2) (p x) (q x) (r x) (r y) (hxt x)
      (hpeq ▸ hqeq ▸ hxt y)
  apply hdepB
  have hBeq : B = fun x : ↥I ↦ β x • Matrix.single (q x).1 (q x).2 (1 : K) := funext hB
  rw [hBeq]
  exact linearIndependent_smul_single hβ hq_inj

/-- Generic helper discharging `¬ IsReducibleAB` on a slot permutation of `standardScheme`. -/
private lemma not_isReducibleAB_std_perm {n m p a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (E : MatrixMulTensorSpace K n m p ≃ₗ[K]
      Matrix (Fin a₁) (Fin b₁) K ⊗[K] Matrix (Fin a₂) (Fin b₂) K ⊗[K] Matrix (Fin a₃) (Fin b₃) K)
    (f₁ : Fin n → Fin m → Fin p → Fin a₁ × Fin b₁)
    (f₂ : Fin n → Fin m → Fin p → Fin a₂ × Fin b₂)
    (f₃ : Fin n → Fin m → Fin p → Fin a₃ × Fin b₃)
    (hE : ∀ i j k, E (stdBasisTensor K i j k) =
      Matrix.single (f₁ i j k).1 (f₁ i j k).2 (1 : K) ⊗ₜ[K]
      Matrix.single (f₂ i j k).1 (f₂ i j k).2 (1 : K) ⊗ₜ[K]
      Matrix.single (f₃ i j k).1 (f₃ i j k).2 (1 : K))
    (hinj : ∀ i₁ j₁ k₁ i₂ j₂ k₂,
      f₁ i₁ j₁ k₁ = f₁ i₂ j₂ k₂ → f₂ i₁ j₁ k₁ = f₂ i₂ j₂ k₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂) :
    ¬ IsReducibleAB (K := K) ((standardScheme K n m p).tensors.map E.toEquiv.toEmbedding) := by
  refine not_isReducibleAB_of_std_units ?_ ?_
  · intro t ht
    rcases Finset.mem_map.mp ht with ⟨x, hx, rfl⟩
    rcases (mem_standardScheme_tensors K).mp hx with ⟨i, j, k, rfl⟩
    exact ⟨f₁ i j k, f₂ i j k, f₃ i j k, hE i j k⟩
  · intro t₁ ht₁ t₂ ht₂ u v r₁ r₂ h1 h2
    rcases Finset.mem_map.mp ht₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp ht₂ with ⟨x₂, hx₂, rfl⟩
    rcases (mem_standardScheme_tensors K).mp hx₁ with ⟨i₁, j₁, k₁, rfl⟩
    rcases (mem_standardScheme_tensors K).mp hx₂ with ⟨i₂, j₂, k₂, rfl⟩
    change E (stdBasisTensor K i₁ j₁ k₁) = _ at h1
    change E (stdBasisTensor K i₂ j₂ k₂) = _ at h2
    rw [hE] at h1 h2
    have hne1 : Matrix.single (f₁ i₁ j₁ k₁).1 (f₁ i₁ j₁ k₁).2 (1 : K) ⊗ₜ[K]
        Matrix.single (f₂ i₁ j₁ k₁).1 (f₂ i₁ j₁ k₁).2 (1 : K) ⊗ₜ[K]
        Matrix.single (f₃ i₁ j₁ k₁).1 (f₃ i₁ j₁ k₁).2 (1 : K) ≠ 0 := by
      rw [← hE]
      exact fun hz ↦ (isRankOne_stdBasisTensor K i₁ j₁ k₁).ne_zero K
        (E.injective (by simpa using hz))
    have hne2 : Matrix.single (f₁ i₂ j₂ k₂).1 (f₁ i₂ j₂ k₂).2 (1 : K) ⊗ₜ[K]
        Matrix.single (f₂ i₂ j₂ k₂).1 (f₂ i₂ j₂ k₂).2 (1 : K) ⊗ₜ[K]
        Matrix.single (f₃ i₂ j₂ k₂).1 (f₃ i₂ j₂ k₂).2 (1 : K) ≠ 0 := by
      rw [← hE]
      exact fun hz ↦ (isRankOne_stdBasisTensor K i₂ j₂ k₂).ne_zero K
        (E.injective (by simpa using hz))
    obtain ⟨_, _, _, _, hA1, hB1, _⟩ := exists_smul_of_tmul3_eq h1 hne1
    obtain ⟨_, _, _, _, hA2, hB2, _⟩ := exists_smul_of_tmul3_eq h2 hne2
    have hu1 := single_eq_smul_single_idx hA1
    have hv1 := single_eq_smul_single_idx hB1
    have hu2 := single_eq_smul_single_idx hA2
    have hv2 := single_eq_smul_single_idx hB2
    have hf1 : f₁ i₁ j₁ k₁ = f₁ i₂ j₂ k₂ :=
      (Prod.ext hu1.1.symm hu1.2.symm).trans (Prod.ext hu2.1 hu2.2)
    have hf2 : f₂ i₁ j₁ k₁ = f₂ i₂ j₂ k₂ :=
      (Prod.ext hv1.1.symm hv1.2.symm).trans (Prod.ext hv2.1 hv2.2)
    rcases hinj i₁ j₁ k₁ i₂ j₂ k₂ hf1 hf2 with ⟨rfl, rfl, rfl⟩
    rfl

end StandardIrreducible

/-- The standard `(n, m, p)`-matrix multiplication scheme is irreducible over every field `K`. -/
theorem standardScheme_not_isReducible (K : Type*) [Field K] (n m p : ℕ) :
    ¬ IsReducible (standardScheme K n m p) := by
  rw [isReducible_iff]
  push Not
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hid : (standardScheme K n m p).tensors.map
        (LinearEquiv.refl K (MatrixMulTensorSpace K n m p)).toEquiv.toEmbedding =
        (standardScheme K n m p).tensors := by
      ext x; simp
    rw [← hid]
    exact not_isReducibleAB_std_perm (LinearEquiv.refl K _)
      (fun i j _ ↦ (i, j)) (fun _ j k ↦ (j, k)) (fun i _ k ↦ (k, i))
      (fun i j k ↦ stdBasisTensor_eq K i j k)
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd h2⟩)
  · exact not_isReducibleAB_std_perm (swapAB (K := K))
      (fun _ j k ↦ (j, k)) (fun i j _ ↦ (i, j)) (fun i _ k ↦ (k, i))
      (fun i j k ↦ by rw [stdBasisTensor_eq, swapAB_tmul])
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.fst h2, congrArg Prod.fst h1, congrArg Prod.snd h1⟩)
  · exact not_isReducibleAB_std_perm (swapBC (K := K))
      (fun i j _ ↦ (i, j)) (fun i _ k ↦ (k, i)) (fun _ j k ↦ (j, k))
      (fun i j k ↦ by rw [stdBasisTensor_eq, swapBC_tmul])
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2⟩)
  · exact not_isReducibleAB_std_perm (rotRight (K := K))
      (fun i _ k ↦ (k, i)) (fun i j _ ↦ (i, j)) (fun _ j k ↦ (j, k))
      (fun i j k ↦ by rw [stdBasisTensor_eq, rotRight_tmul])
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.snd h1, congrArg Prod.snd h2, congrArg Prod.fst h1⟩)
  · exact not_isReducibleAB_std_perm (rotLeft (K := K))
      (fun _ j k ↦ (j, k)) (fun i _ k ↦ (k, i)) (fun i j _ ↦ (i, j))
      (fun i j k ↦ by rw [stdBasisTensor_eq, rotLeft_tmul])
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.snd h2, congrArg Prod.fst h1, congrArg Prod.snd h1⟩)
  · exact not_isReducibleAB_std_perm (swapAC (K := K))
      (fun i _ k ↦ (k, i)) (fun _ j k ↦ (j, k)) (fun i j _ ↦ (i, j))
      (fun i j k ↦ by rw [stdBasisTensor_eq, swapAC_tmul])
      (fun _ _ _ _ _ _ h1 h2 ↦ ⟨congrArg Prod.snd h1, congrArg Prod.fst h2, congrArg Prod.fst h1⟩)

/-! ### Part 3: Unique neighbor of the standard `(2, 2, 2)` scheme over `ZMod 2` -/

section StandardTwoUniqueNeighbor

/-- Over `ZMod 2`, equality of nonzero rank-one 3-tensors implies equality of all three factors. -/
theorem eq_of_tmul3_eq_zmod2 {U V W : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    {a₁ a₂ : U} {b₁ b₂ : V} {c₁ c₂ : W}
    (h : a₁ ⊗ₜ[ZMod 2] b₁ ⊗ₜ[ZMod 2] c₁ = a₂ ⊗ₜ[ZMod 2] b₂ ⊗ₜ[ZMod 2] c₂)
    (hne : a₁ ⊗ₜ[ZMod 2] b₁ ⊗ₜ[ZMod 2] c₁ ≠ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨α, β, γ, hprod, ha, hb, hc⟩ := exists_smul_of_tmul3_eq h hne
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz ↦ by
    fin_cases z
    · exact absurd rfl hz
    · rfl
  have hα : α = 1 := h1 α (fun h0 ↦ by simp [h0] at hprod)
  have hβ : β = 1 := h1 β (fun h0 ↦ by simp [h0] at hprod)
  have hγ : γ = 1 := h1 γ (fun h0 ↦ by simp [h0] at hprod)
  simp [hα, hβ, hγ] at ha hb hc
  exact ⟨ha.symm, hb.symm, hc.symm⟩

/-- Over `ZMod 2`, `x - y = x + y` in any `ZMod 2`-module. -/
private lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have h2 : y + y = 0 := by
    have hc : (2 : ZMod 2) = 0 := rfl
    rw [← two_smul (ZMod 2) y, hc, zero_smul]
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_right h2).symm]

private def permGL2 (x : Fin 2) : GL (Fin 2) (ZMod 2) where
  val := if x = 0 then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else ![![0, 1], ![1, 0]]
  inv := if x = 0 then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else ![![0, 1], ![1, 0]]
  val_inv := by
    fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma permGL2_inv_val (x : Fin 2) : (permGL2 x)⁻¹.1 = (permGL2 x).1 := rfl

private lemma permGL2_mul_single (a b u v : Fin 2) :
    (permGL2 a).1 * Matrix.single u v (1 : ZMod 2) * (permGL2 b)⁻¹.1 =
      Matrix.single (u + a) (v + b) (1 : ZMod 2) := by
  rw [permGL2_inv_val]
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [permGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;> decide

private lemma sandwichEquiv_permGL2_stdBasis (a b c i j k : Fin 2) :
    sandwichEquiv (permGL2 a) (permGL2 b) (permGL2 c) (stdBasisTensor (ZMod 2) i j k) =
      stdBasisTensor (ZMod 2) (i + a) (j + b) (k + c) := by
  rw [stdBasisTensor_eq, stdBasisTensor_eq, sandwichEquiv_tmul,
    permGL2_mul_single, permGL2_mul_single, permGL2_mul_single]

private lemma stdBasisTensor_ne_of_triple_ne {i₁ j₁ k₁ i₂ j₂ k₂ : Fin 2}
    (h : (i₁, j₁, k₁) ≠ (i₂, j₂, k₂)) :
    stdBasisTensor (ZMod 2) i₁ j₁ k₁ ≠ stdBasisTensor (ZMod 2) i₂ j₂ k₂ :=
  fun hEq ↦ h (stdBasisTensor_injective (ZMod 2) (a₁ := (i₁, j₁, k₁)) (a₂ := (i₂, j₂, k₂)) hEq)

private lemma canonicalFlip_disj_and_ne :
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
    let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
    let u₁ := e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)
    let u₂ := e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10
    u₁ ∉ (standardScheme (ZMod 2) 2 2 2).tensors ∧
    u₂ ∉ (standardScheme (ZMod 2) 2 2 2).tensors ∧
    u₁ ≠ u₂ := by
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  let u₁ := e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)
  let u₂ := e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10
  have hu1ne : u₁ ≠ 0 := by
    rw [tmul3_ne_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intro h0
    · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
    · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
    · have hv := congrFun (congrFun h0 0) 0; simp [e00, e10] at hv
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    rcases (mem_standardScheme_tensors (ZMod 2)).mp hmem with ⟨i, j, k, hEq⟩
    rw [stdBasisTensor_eq] at hEq
    obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 hEq.symm hu1ne
    have hv0 := congrFun (congrFun hC 0) 0
    have hv1 := congrFun (congrFun hC 1) 0
    simp only [Matrix.add_apply, Matrix.single_apply] at hv0 hv1
    fin_cases k <;> fin_cases i <;> simp at hv0 hv1
  · intro hmem
    rcases (mem_standardScheme_tensors (ZMod 2)).mp hmem with ⟨i, j, k, hEq⟩
    rw [stdBasisTensor_eq] at hEq
    have hne : Matrix.single i j (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j k (1 : ZMod 2) ⊗ₜ[ZMod 2]
        Matrix.single k i (1 : ZMod 2) ≠ 0 := by
      rw [← stdBasisTensor_eq]; exact (isRankOne_stdBasisTensor (ZMod 2) i j k).ne_zero (ZMod 2)
    obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 hEq hne
    have hv0 := congrFun (congrFun hB 0) 0
    have hv1 := congrFun (congrFun hB 0) 1
    simp only [Matrix.add_apply, Matrix.single_apply] at hv0 hv1
    fin_cases j <;> fin_cases k <;> simp at hv0 hv1
  · intro hEq
    obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 hEq hu1ne
    have hv := congrFun (congrFun hB 0) 1
    simp at hv

/-- The canonical rank-8 flip of `standardScheme (ZMod 2) 2 2 2` obtained by flipping
`E_{0,0} ⊗ E_{0,0} ⊗ E_{0,0}` and `E_{0,0} ⊗ E_{0,1} ⊗ E_{1,0}` via
`T = E_{0,0} ⊗ E_{0,0} ⊗ E_{1,0}` (Section 4 of `arXiv:2212.01175`). -/
noncomputable def canonicalFlip222 : MatrixMulScheme (ZMod 2) 2 2 2 where
  tensors := by
    classical
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
    let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
    exact ((standardScheme (ZMod 2) 2 2 2).tensors \
        {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1}) ∪
      {e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10),
       e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10}
  rankOne_mem t ht := by
    classical
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨htS, _⟩ | rfl | rfl
    · exact (standardScheme (ZMod 2) 2 2 2).rankOne_mem t htS
    · apply IsRankOne.of_tmul_ne_zero (ZMod 2)
      rw [tmul3_ne_zero_iff]
      refine ⟨?_, ?_, ?_⟩ <;> intro h0
      · have hv := congrFun (congrFun h0 0) 0; simp at hv
      · have hv := congrFun (congrFun h0 0) 0; simp at hv
      · have hv := congrFun (congrFun h0 0) 0; simp at hv
    · apply IsRankOne.of_tmul_ne_zero (ZMod 2)
      rw [tmul3_ne_zero_iff]
      refine ⟨?_, ?_, ?_⟩ <;> intro h0
      · have hv := congrFun (congrFun h0 0) 0; simp at hv
      · have hv := congrFun (congrFun h0 0) 0; simp at hv
      · have hv := congrFun (congrFun h0 1) 0; simp at hv
  sum_eq := by
    classical
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
    let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
    let u₁ := e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)
    let u₂ := e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10
    obtain ⟨hu1not, hu2not, hu12⟩ := canonicalFlip_disj_and_ne
    have hdisj : Disjoint
        ((standardScheme (ZMod 2) 2 2 2).tensors \
          {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1})
        {u₁, u₂} := by
      rw [Finset.disjoint_right]
      intro y hy hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hu1not (Finset.sdiff_subset hyS)
      · exact hu2not (Finset.sdiff_subset hyS)
    have hs12 : stdBasisTensor (ZMod 2) 0 0 0 ≠ stdBasisTensor (ZMod 2) 0 0 1 :=
      stdBasisTensor_ne_of_triple_ne (by decide)
    have hsub : ({stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1} : Finset _) ⊆
        (standardScheme (ZMod 2) 2 2 2).tensors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [mem_standardScheme_tensors]
      · exact ⟨0, 0, 0, rfl⟩
      · exact ⟨0, 0, 1, rfl⟩
    have hsum_pair : u₁ + u₂ =
        stdBasisTensor (ZMod 2) 0 0 0 + stdBasisTensor (ZMod 2) 0 0 1 := by
      rw [stdBasisTensor_eq, stdBasisTensor_eq]
      change e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10) +
        e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10 =
        e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
      have h2 : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 = 0 := by
        have hc : (2 : ZMod 2) = 0 := rfl
        rw [← two_smul (ZMod 2), hc, zero_smul]
      calc e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 +
            (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10)
          = e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 +
            (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10) +
            e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 := by abel
        _ = e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 := by
            rw [h2, add_zero]
    change ∑ t ∈ (((standardScheme (ZMod 2) 2 2 2).tensors \
        {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1}) ∪ {u₁, u₂}), t = _
    rw [Finset.sum_union hdisj, Finset.sum_pair hu12, hsum_pair,
      ← Finset.sum_pair (f := fun x ↦ x) hs12, Finset.sum_sdiff hsub]
    exact (standardScheme (ZMod 2) 2 2 2).sum_eq

/-- Membership characterization for `canonicalFlip222.tensors`. -/
theorem mem_canonicalFlip222_tensors (t : MatrixMulTensorSpace (ZMod 2) 2 2 2) :
    t ∈ canonicalFlip222.tensors ↔
      (t ∈ (standardScheme (ZMod 2) 2 2 2).tensors ∧
        t ≠ stdBasisTensor (ZMod 2) 0 0 0 ∧ t ≠ stdBasisTensor (ZMod 2) 0 0 1) ∨
      t = Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single 0 0 (1 : ZMod 2) + Matrix.single 1 0 (1 : ZMod 2)) ∨
      t = Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single 0 0 (1 : ZMod 2) + Matrix.single 0 1 (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single 1 0 (1 : ZMod 2) := by
  classical
  unfold canonicalFlip222
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]

/-- `canonicalFlip222` is a slot-`A` flip of `standardScheme (ZMod 2) 2 2 2`. -/
theorem isFlip_standardScheme_canonicalFlip222 :
    IsFlip (standardScheme (ZMod 2) 2 2 2) canonicalFlip222 := by
  classical
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  let u₁ := e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)
  let u₂ := e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10
  obtain ⟨hu1not, hu2not, hu12⟩ := canonicalFlip_disj_and_ne
  have hdisj : Disjoint
      ((standardScheme (ZMod 2) 2 2 2).tensors \
        {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1})
      {u₁, u₂} := by
    rw [Finset.disjoint_right]
    intro y hy hyS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hu1not (Finset.sdiff_subset hyS)
    · exact hu2not (Finset.sdiff_subset hyS)
  have hs12 : stdBasisTensor (ZMod 2) 0 0 0 ≠ stdBasisTensor (ZMod 2) 0 0 1 :=
    stdBasisTensor_ne_of_triple_ne (by decide)
  have hsub : ({stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1} : Finset _) ⊆
      (standardScheme (ZMod 2) 2 2 2).tensors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [mem_standardScheme_tensors]
    · exact ⟨0, 0, 0, rfl⟩
    · exact ⟨0, 0, 1, rfl⟩
  have hcan_eq : canonicalFlip222.tensors =
      ((standardScheme (ZMod 2) 2 2 2).tensors \
        {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1}) ∪ {u₁, u₂} := by
    ext x
    rw [mem_canonicalFlip222_tensors]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or, u₁, u₂, e00, e01, e10]
  have hcard : (standardScheme (ZMod 2) 2 2 2).tensors.card = canonicalFlip222.tensors.card := by
    rw [hcan_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub,
      Finset.card_pair hs12, Finset.card_pair hu12]
    have h8 : (standardScheme (ZMod 2) 2 2 2).tensors.card = 8 := by
      rw [← MatrixMulScheme.rank_eq_card, standardScheme_rank]
    omega
  rw [isFlip_iff]
  left
  rw [isFlipA_iff]
  refine ⟨hcard, e00, e00, e01, e00, e10, e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10, ?_, ?_, Or.inl rfl, ?_⟩
  · rw [← stdBasisTensor_eq, mem_standardScheme_tensors]; exact ⟨0, 0, 0, rfl⟩
  · rw [← stdBasisTensor_eq, mem_standardScheme_tensors]; exact ⟨0, 0, 1, rfl⟩
  · rw [hcan_eq]
    have h1 : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 = u₁ := by
      simp [u₁, TensorProduct.tmul_add]
    have h2 : e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 - e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 = u₂ := by
      rw [sub_eq_add_zmod2]
      simp [u₂, TensorProduct.tmul_add, TensorProduct.add_tmul, add_comm]
    rw [h1, h2, ← stdBasisTensor_eq (ZMod 2) 0 0 0, ← stdBasisTensor_eq (ZMod 2) 0 0 1]

/-- `canonicalFlip222` has rank `8`. -/
theorem canonicalFlip222_rank : canonicalFlip222.rank = 8 := by
  rw [← rank_eq_of_isFlip isFlip_standardScheme_canonicalFlip222, standardScheme_rank]

/-- Symmetry-invariant property asserting that every tensor in a `(2, 2, 2)` scheme over `ZMod 2`
shares each of its three factor matrices with another distinct tensor in the scheme. -/
private def AllSlotsRepeated (S : MatrixMulScheme (ZMod 2) 2 2 2) : Prop :=
  ∀ t ∈ S.tensors, ∀ A B Γ : Matrix (Fin 2) (Fin 2) (ZMod 2),
    t = A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ →
    (∃ B' Γ', A ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ' ∈ S.tensors ∧ A ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ' ≠ t) ∧
    (∃ A' Γ', A' ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ' ∈ S.tensors ∧ A' ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ' ≠ t) ∧
    (∃ A' B', A' ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ ∈ S.tensors ∧ A' ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ ≠ t)

private lemma allSlotsRepeated_smul (g : symmetryGroup (ZMod 2) 2 2 2)
    (S : MatrixMulScheme (ZMod 2) 2 2 2) (hS : AllSlotsRepeated S) :
    AllSlotsRepeated (g • S) := by
  let P : (MatrixMulTensorSpace (ZMod 2) 2 2 2 ≃ₗ[ZMod 2]
      MatrixMulTensorSpace (ZMod 2) 2 2 2) → Prop := fun e ↦
    ∀ (he : e ∈ symmetryGroup (ZMod 2) 2 2 2) (T : MatrixMulScheme (ZMod 2) 2 2 2),
      AllSlotsRepeated T →
        AllSlotsRepeated ((⟨e, he⟩ : symmetryGroup (ZMod 2) 2 2 2) • T) ∧
        AllSlotsRepeated ((⟨e⁻¹, Subgroup.inv_mem _ he⟩ : symmetryGroup (ZMod 2) 2 2 2) • T)
  suffices hP : ∀ e ∈ symmetryGroup (ZMod 2) 2 2 2, P e from (hP g.1 g.2 g.2 S hS).1
  intro e he
  rw [symmetryGroup_eq_closure_three_generators (ZMod 2) 2] at he
  induction he using Subgroup.closure_induction with
  | mem e he =>
    intro hg T hT
    have hstep : ∀ (g₀ : symmetryGroup (ZMod 2) 2 2 2)
        (f₁ f₂ f₃ : Matrix (Fin 2) (Fin 2) (ZMod 2) ≃ₗ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2)),
        (∀ A B Γ, g₀.1 (A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ) = f₁ A ⊗ₜ[ZMod 2] f₂ B ⊗ₜ[ZMod 2] f₃ Γ) ∨
        (∀ A B Γ, g₀.1 (A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ) = f₂ B ⊗ₜ[ZMod 2] f₃ Γ ⊗ₜ[ZMod 2] f₁ A) ∨
        (∀ A B Γ, g₀.1 (A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ) = f₃ Γ ⊗ₜ[ZMod 2] f₁ A ⊗ₜ[ZMod 2] f₂ B) ∨
        (∀ A B Γ, g₀.1 (A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ) = f₂ B ⊗ₜ[ZMod 2] f₁ A ⊗ₜ[ZMod 2] f₃ Γ) →
        AllSlotsRepeated (g₀ • T) := by
      intro g₀ f₁ f₂ f₃ hg₀ t ht A B Γ htEq
      rw [smul_tensors, Finset.mem_map] at ht
      rcases ht with ⟨x, hxT, rfl⟩
      obtain ⟨hxne, A₀, B₀, Γ₀, rfl⟩ := (isRankOne_iff (ZMod 2)).mp (T.rankOne_mem x hxT)
      have hgxne : g₀.1 (A₀ ⊗ₜ[ZMod 2] B₀ ⊗ₜ[ZMod 2] Γ₀) ≠ 0 :=
        fun h0 ↦ hxne (g₀.1.injective (by simpa using h0))
      obtain ⟨⟨B', Γ', h1, h1ne⟩, ⟨A', Γ'', h2, h2ne⟩, ⟨A'', B'', h3, h3ne⟩⟩ :=
        hT _ hxT A₀ B₀ Γ₀ rfl
      rcases hg₀ with hg₀ | hg₀ | hg₀ | hg₀
      · obtain ⟨hA, hB, hC⟩ :=
          eq_of_tmul3_eq_zmod2 ((hg₀ A₀ B₀ Γ₀).symm.trans htEq) (hg₀ A₀ B₀ Γ₀ ▸ hgxne)
        refine ⟨⟨f₂ B', f₃ Γ', ?_, ?_⟩, ⟨f₁ A', f₃ Γ'', ?_, ?_⟩, ⟨f₁ A'', f₂ B'', ?_, ?_⟩⟩
        · rw [← hA, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        · rw [← hA, ← hg₀]; exact fun h ↦ h1ne (g₀.1.injective h)
        · rw [← hB, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        · rw [← hB, ← hg₀]; exact fun h ↦ h2ne (g₀.1.injective h)
        · rw [← hC, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
        · rw [← hC, ← hg₀]; exact fun h ↦ h3ne (g₀.1.injective h)
      · obtain ⟨hB, hC, hA⟩ :=
          eq_of_tmul3_eq_zmod2 ((hg₀ A₀ B₀ Γ₀).symm.trans htEq) (hg₀ A₀ B₀ Γ₀ ▸ hgxne)
        refine ⟨⟨f₃ Γ'', f₁ A', ?_, ?_⟩, ⟨f₂ B'', f₁ A'', ?_, ?_⟩, ⟨f₂ B', f₃ Γ', ?_, ?_⟩⟩
        · rw [← hB, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        · rw [← hB, ← hg₀]; exact fun h ↦ h2ne (g₀.1.injective h)
        · rw [← hC, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
        · rw [← hC, ← hg₀]; exact fun h ↦ h3ne (g₀.1.injective h)
        · rw [← hA, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        · rw [← hA, ← hg₀]; exact fun h ↦ h1ne (g₀.1.injective h)
      · obtain ⟨hC, hA, hB⟩ :=
          eq_of_tmul3_eq_zmod2 ((hg₀ A₀ B₀ Γ₀).symm.trans htEq) (hg₀ A₀ B₀ Γ₀ ▸ hgxne)
        refine ⟨⟨f₁ A'', f₂ B'', ?_, ?_⟩, ⟨f₃ Γ', f₂ B', ?_, ?_⟩, ⟨f₃ Γ'', f₁ A', ?_, ?_⟩⟩
        · rw [← hC, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
        · rw [← hC, ← hg₀]; exact fun h ↦ h3ne (g₀.1.injective h)
        · rw [← hA, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        · rw [← hA, ← hg₀]; exact fun h ↦ h1ne (g₀.1.injective h)
        · rw [← hB, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        · rw [← hB, ← hg₀]; exact fun h ↦ h2ne (g₀.1.injective h)
      · obtain ⟨hB, hA, hC⟩ :=
          eq_of_tmul3_eq_zmod2 ((hg₀ A₀ B₀ Γ₀).symm.trans htEq) (hg₀ A₀ B₀ Γ₀ ▸ hgxne)
        refine ⟨⟨f₁ A', f₃ Γ'', ?_, ?_⟩, ⟨f₂ B', f₃ Γ', ?_, ?_⟩, ⟨f₂ B'', f₁ A'', ?_, ?_⟩⟩
        · rw [← hB, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h2, rfl⟩
        · rw [← hB, ← hg₀]; exact fun h ↦ h2ne (g₀.1.injective h)
        · rw [← hA, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h1, rfl⟩
        · rw [← hA, ← hg₀]; exact fun h ↦ h1ne (g₀.1.injective h)
        · rw [← hC, ← hg₀]; exact Finset.mem_map.mpr ⟨_, h3, rfl⟩
        · rw [← hC, ← hg₀]; exact fun h ↦ h3ne (g₀.1.injective h)
    rcases he with (rfl | rfl) | ⟨U, rfl⟩
    · constructor
      · exact hstep _ (matTransposeEquiv 2 2) (matTransposeEquiv 2 2) (matTransposeEquiv 2 2)
          (Or.inr (Or.inr (Or.inr fun A B Γ ↦ by simp)))
      · exact hstep _ (matTransposeEquiv 2 2) (matTransposeEquiv 2 2) (matTransposeEquiv 2 2)
          (Or.inr (Or.inr (Or.inr fun A B Γ ↦ by
            apply (transpose13Equiv (K := ZMod 2) (m := 2) rfl).injective
            change transpose13Equiv (K := ZMod 2) (m := 2) rfl
              ((transpose13Equiv (K := ZMod 2) (m := 2) rfl).symm _) = _
            rw [LinearEquiv.apply_symm_apply]
            simp)))
    · constructor
      · exact hstep _ (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
          (Or.inr (Or.inl fun A B Γ ↦ by simp))
      · exact hstep _ (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
          (Or.inr (Or.inr (Or.inl fun A B Γ ↦ by
            apply (cyclicEquiv (K := ZMod 2) rfl rfl).injective
            change cyclicEquiv (K := ZMod 2) rfl rfl
              ((cyclicEquiv (K := ZMod 2) rfl rfl).symm _) = _
            rw [LinearEquiv.apply_symm_apply]
            simp)))
    · constructor
      · exact hstep _ (matSandwich 1 U) (matSandwich U 1) (matSandwich 1 1)
          (Or.inl fun A B Γ ↦ by simp)
      · exact hstep _ (matSandwich 1 U⁻¹) (matSandwich U⁻¹ 1) (matSandwich 1 1)
          (Or.inl fun A B Γ ↦ by
            apply (sandwichEquiv (1 : GL (Fin 2) (ZMod 2)) U 1).injective
            change sandwichEquiv (1 : GL (Fin 2) (ZMod 2)) U 1
              ((sandwichEquiv (1 : GL (Fin 2) (ZMod 2)) U 1).symm _) = _
            rw [LinearEquiv.apply_symm_apply, sandwichEquiv_tmul]
            simp [Matrix.mul_assoc])
  | one =>
    intro hg T hT
    have h1 : (⟨1, hg⟩ : symmetryGroup (ZMod 2) 2 2 2) = 1 := rfl
    have h2 : (⟨1⁻¹, Subgroup.inv_mem _ hg⟩ : symmetryGroup (ZMod 2) 2 2 2) = 1 := by ext; simp
    rw [h1, h2, one_smul]
    exact ⟨hT, hT⟩
  | mul e₁ e₂ he₁ he₂ ih₁ ih₂ =>
    intro hg T hT
    have h1mem : e₁ ∈ symmetryGroup (ZMod 2) 2 2 2 := by
      rw [symmetryGroup_eq_closure_three_generators (ZMod 2) 2]; exact he₁
    have h2mem : e₂ ∈ symmetryGroup (ZMod 2) 2 2 2 := by
      rw [symmetryGroup_eq_closure_three_generators (ZMod 2) 2]; exact he₂
    constructor
    · have hm : (⟨e₁ * e₂, hg⟩ : symmetryGroup (ZMod 2) 2 2 2) • T =
          (⟨e₁, h1mem⟩ : symmetryGroup (ZMod 2) 2 2 2) •
            ((⟨e₂, h2mem⟩ : symmetryGroup (ZMod 2) 2 2 2) • T) := by
        rw [← mul_smul]
        rfl
      rw [hm]
      exact (ih₁ h1mem _ (ih₂ h2mem T hT).1).1
    · have hm : (⟨(e₁ * e₂)⁻¹, Subgroup.inv_mem _ hg⟩ : symmetryGroup (ZMod 2) 2 2 2) • T =
          (⟨e₂⁻¹, Subgroup.inv_mem _ h2mem⟩ : symmetryGroup (ZMod 2) 2 2 2) •
            ((⟨e₁⁻¹, Subgroup.inv_mem _ h1mem⟩ : symmetryGroup (ZMod 2) 2 2 2) • T) := by
        rw [← mul_smul]
        exact congrArg (· • T) (Subtype.ext (mul_inv_rev e₁ e₂))
      rw [hm]
      exact (ih₂ h2mem _ (ih₁ h1mem T hT).2).2
  | inv e he ih =>
    intro hg T hT
    have hmem : e ∈ symmetryGroup (ZMod 2) 2 2 2 := by
      rw [symmetryGroup_eq_closure_three_generators (ZMod 2) 2]; exact he
    refine ⟨(ih hmem T hT).2, ?_⟩
    have hm : (⟨e⁻¹⁻¹, Subgroup.inv_mem _ hg⟩ : symmetryGroup (ZMod 2) 2 2 2) = ⟨e, hmem⟩ := by
      ext; simp
    rw [hm]
    exact (ih hmem T hT).1

private lemma allSlotsRepeated_standardScheme222 :
    AllSlotsRepeated (standardScheme (ZMod 2) 2 2 2) := by
  intro t ht A B Γ htEq
  rcases (mem_standardScheme_tensors (ZMod 2)).mp ht with ⟨i, j, k, rfl⟩
  rw [stdBasisTensor_eq] at htEq
  have hne : Matrix.single i j (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j k (1 : ZMod 2) ⊗ₜ[ZMod 2]
      Matrix.single k i (1 : ZMod 2) ≠ 0 := by
    rw [← stdBasisTensor_eq]; exact (isRankOne_stdBasisTensor (ZMod 2) i j k).ne_zero (ZMod 2)
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_tmul3_eq_zmod2 htEq hne
  refine ⟨⟨Matrix.single j (k + 1) 1, Matrix.single (k + 1) i 1, ?_, ?_⟩,
    ⟨Matrix.single (i + 1) j 1, Matrix.single k (i + 1) 1, ?_, ?_⟩,
    ⟨Matrix.single i (j + 1) 1, Matrix.single (j + 1) k 1, ?_, ?_⟩⟩
  · rw [← stdBasisTensor_eq, mem_standardScheme_tensors]; exact ⟨i, j, k + 1, rfl⟩
  · rw [← stdBasisTensor_eq]
    exact stdBasisTensor_ne_of_triple_ne (by fin_cases k <;> simp)
  · rw [← stdBasisTensor_eq, mem_standardScheme_tensors]; exact ⟨i + 1, j, k, rfl⟩
  · rw [← stdBasisTensor_eq]
    exact stdBasisTensor_ne_of_triple_ne (by fin_cases i <;> simp)
  · rw [← stdBasisTensor_eq, mem_standardScheme_tensors]; exact ⟨i, j + 1, k, rfl⟩
  · rw [← stdBasisTensor_eq]
    exact stdBasisTensor_ne_of_triple_ne (by fin_cases j <;> simp)

/-- `canonicalFlip222` is not symmetry-equivalent to `standardScheme (ZMod 2) 2 2 2`. -/
theorem toSchemeOrbit_canonicalFlip222_ne_standard :
    toSchemeOrbit canonicalFlip222 ≠ toSchemeOrbit (standardScheme (ZMod 2) 2 2 2) := by
  intro hEq
  rw [toSchemeOrbit_eq_iff] at hEq
  rcases hEq with ⟨g, hg⟩
  have hall : AllSlotsRepeated canonicalFlip222 := by
    rw [← hg]
    exact allSlotsRepeated_smul g _ allSlotsRepeated_standardScheme222
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  let u₂ := e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10
  have hu2mem : u₂ ∈ canonicalFlip222.tensors :=
    (mem_canonicalFlip222_tensors u₂).mpr (Or.inr (Or.inr rfl))
  obtain ⟨_, ⟨A', Γ', hmem', hne'⟩, _⟩ := hall u₂ hu2mem e00 (e00 + e01) e10 rfl
  have hne0 : A' ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] Γ' ≠ 0 :=
    (canonicalFlip222.rankOne_mem _ hmem').ne_zero (ZMod 2)
  rw [mem_canonicalFlip222_tensors] at hmem'
  rcases hmem' with ⟨hstd, _, _⟩ | h1 | h2
  · rcases (mem_standardScheme_tensors (ZMod 2)).mp hstd with ⟨i, j, k, hEq⟩
    rw [stdBasisTensor_eq] at hEq
    obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 hEq.symm hne0
    have hv0 := congrFun (congrFun hB 0) 0
    have hv1 := congrFun (congrFun hB 0) 1
    simp only [e00, e01, Matrix.add_apply, Matrix.single_apply] at hv0 hv1
    fin_cases j <;> fin_cases k <;> simp at hv0 hv1
  · obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 h1 hne0
    have hv := congrFun (congrFun hB 0) 1
    simp [e00, e01] at hv
  · exact hne' h2

private lemma orbit_eq_canonicalFlip222_of_isFlipA {S' : MatrixMulScheme (ZMod 2) 2 2 2}
    (hflip : IsFlipA (K := ZMod 2) (standardScheme (ZMod 2) 2 2 2).tensors S'.tensors) :
    toSchemeOrbit S' = toSchemeOrbit canonicalFlip222 := by
  classical
  rw [isFlipA_iff] at hflip
  rcases hflip with ⟨_, A, B, B', Γ, Γ', T, h1, h2, hT, hS'eq⟩
  rcases (mem_standardScheme_tensors (ZMod 2)).mp h1 with ⟨i₁, j₁, k₁, h1eq⟩
  rcases (mem_standardScheme_tensors (ZMod 2)).mp h2 with ⟨i₂, j₂, k₂, h2eq⟩
  rw [stdBasisTensor_eq] at h1eq h2eq
  have h1ne := (standardScheme (ZMod 2) 2 2 2).rankOne_mem _ h1 |>.ne_zero (ZMod 2)
  have h2ne := (standardScheme (ZMod 2) 2 2 2).rankOne_mem _ h2 |>.ne_zero (ZMod 2)
  obtain ⟨hA1, hB1, hC1⟩ := eq_of_tmul3_eq_zmod2 h1eq.symm h1ne
  obtain ⟨hA2, hB2, hC2⟩ := eq_of_tmul3_eq_zmod2 h2eq.symm h2ne
  have hij : i₁ = i₂ ∧ j₁ = j₂ := by
    have hAeq : Matrix.single i₁ j₁ (1 : ZMod 2) = Matrix.single i₂ j₂ (1 : ZMod 2) :=
      hA1.symm.trans hA2
    have hv := congrFun (congrFun hAeq i₁) j₁
    simp only [Matrix.single_apply, and_self, ↓reduceIte] at hv
    by_contra hc
    have h0 : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun ⟨a, b⟩ ↦ hc ⟨a.symm, b.symm⟩
    simp [h0] at hv
  rcases hij with ⟨rfl, rfl⟩
  have hk12 : k₁ ≠ k₂ := by
    intro hkEq
    subst hkEq
    have hT_eq : T = A ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ' := by
      rcases hT with rfl | rfl
      · rw [hB1, hB2]
      · rw [hC1, hC2]
    have h0mem : (0 : MatrixMulTensorSpace (ZMod 2) 2 2 2) ∈ S'.tensors := by
      rw [← hS'eq, Finset.mem_union]
      right
      simp [hT_eq]
    exact (S'.rankOne_mem 0 h0mem).ne_zero (ZMod 2) rfl
  have hk_choice : ∀ (a b : Fin 2), a ≠ b →
      S'.tensors =
        ((standardScheme (ZMod 2) 2 2 2).tensors \
          {stdBasisTensor (ZMod 2) i₁ j₁ a, stdBasisTensor (ZMod 2) i₁ j₁ b}) ∪
        {Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ a (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single a i₁ (1 : ZMod 2) + Matrix.single b i₁ (1 : ZMod 2)),
         Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single j₁ a (1 : ZMod 2) + Matrix.single j₁ b (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single b i₁ (1 : ZMod 2)} →
      toSchemeOrbit S' = toSchemeOrbit canonicalFlip222 := by
    intro a b hab hEqT
    let g : symmetryGroup (ZMod 2) 2 2 2 :=
      ⟨sandwichEquiv (permGL2 i₁) (permGL2 j₁) (permGL2 a),
        sandwichEquiv_mem_symmetryGroup (permGL2 i₁) (permGL2 j₁) (permGL2 a)⟩
    have hmap : g • S' = canonicalFlip222 := by
      apply MatrixMulScheme.ext
      rw [smul_tensors, hEqT]
      have hstd_fix : (standardScheme (ZMod 2) 2 2 2).tensors.map g.1.toEquiv.toEmbedding =
          (standardScheme (ZMod 2) 2 2 2).tensors := by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv,
          mem_standardScheme_tensors]
        constructor
        · rintro ⟨_, ⟨u, v, w, rfl⟩, rfl⟩
          exact ⟨u + i₁, v + j₁, w + a, (sandwichEquiv_permGL2_stdBasis i₁ j₁ a u v w).symm⟩
        · rintro ⟨u, v, w, rfl⟩
          refine ⟨stdBasisTensor (ZMod 2) (u + i₁) (v + j₁) (w + a),
            ⟨u + i₁, v + j₁, w + a, rfl⟩, ?_⟩
          rw [sandwichEquiv_permGL2_stdBasis]
          have hu : u + i₁ + i₁ = u := by fin_cases u <;> fin_cases i₁ <;> decide
          have hv : v + j₁ + j₁ = v := by fin_cases v <;> fin_cases j₁ <;> decide
          have hw : w + a + a = w := by fin_cases w <;> fin_cases a <;> decide
          rw [hu, hv, hw]
      have hi0 : i₁ + i₁ = 0 := by fin_cases i₁ <;> decide
      have hj0 : j₁ + j₁ = 0 := by fin_cases j₁ <;> decide
      have ha0 : a + a = 0 := by fin_cases a <;> decide
      have hba1 : b + a = 1 := by fin_cases a <;> fin_cases b <;> simp_all
      have hmap_a : g.1 (stdBasisTensor (ZMod 2) i₁ j₁ a) = stdBasisTensor (ZMod 2) 0 0 0 := by
        change sandwichEquiv (permGL2 i₁) (permGL2 j₁) (permGL2 a) _ = _
        rw [sandwichEquiv_permGL2_stdBasis, hi0, hj0, ha0]
      have hmap_b : g.1 (stdBasisTensor (ZMod 2) i₁ j₁ b) = stdBasisTensor (ZMod 2) 0 0 1 := by
        change sandwichEquiv (permGL2 i₁) (permGL2 j₁) (permGL2 a) _ = _
        rw [sandwichEquiv_permGL2_stdBasis, hi0, hj0, hba1]
      have hmap_u1 : g.1 (Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single j₁ a (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single a i₁ (1 : ZMod 2) + Matrix.single b i₁ (1 : ZMod 2))) =
          Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single 0 0 (1 : ZMod 2) + Matrix.single 1 0 (1 : ZMod 2)) := by
        change sandwichEquiv (permGL2 i₁) (permGL2 j₁) (permGL2 a) _ = _
        rw [sandwichEquiv_tmul, Matrix.mul_add, Matrix.add_mul,
          permGL2_mul_single, permGL2_mul_single, permGL2_mul_single, permGL2_mul_single,
          hi0, hj0, ha0, hba1]
      have hmap_u2 : g.1 (Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single j₁ a (1 : ZMod 2) + Matrix.single j₁ b (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single b i₁ (1 : ZMod 2)) =
          Matrix.single 0 0 (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single 0 0 (1 : ZMod 2) + Matrix.single 0 1 (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single 1 0 (1 : ZMod 2) := by
        change sandwichEquiv (permGL2 i₁) (permGL2 j₁) (permGL2 a) _ = _
        rw [sandwichEquiv_tmul, Matrix.mul_add, Matrix.add_mul,
          permGL2_mul_single, permGL2_mul_single, permGL2_mul_single, permGL2_mul_single,
          hi0, hj0, ha0, hba1]
      ext y
      rw [mem_canonicalFlip222_tensors]
      simp only [Finset.mem_map, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, not_or]
      constructor
      · rintro ⟨x, ⟨hxS, hxnot⟩ | rfl | rfl, rfl⟩
        · left
          refine ⟨hstd_fix ▸ Finset.mem_map.mpr ⟨x, hxS, rfl⟩,
            fun h ↦ hxnot.1 (g.1.injective (h.trans hmap_a.symm)),
            fun h ↦ hxnot.2 (g.1.injective (h.trans hmap_b.symm))⟩
        · exact Or.inr (Or.inl hmap_u1)
        · exact Or.inr (Or.inr hmap_u2)
      · rintro (⟨hyS, hyna, hynb⟩ | rfl | rfl)
        · rw [← hstd_fix, Finset.mem_map] at hyS
          rcases hyS with ⟨x, hxS, rfl⟩
          refine ⟨x, Or.inl ⟨hxS, fun h ↦ hyna (h ▸ hmap_a), fun h ↦ hynb (h ▸ hmap_b)⟩, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hmap_u1⟩
        · exact ⟨_, Or.inr (Or.inr rfl), hmap_u2⟩
    exact ((toSchemeOrbit_eq_iff _ _).mpr ⟨g⁻¹, by rw [← hmap, inv_smul_smul]⟩)
  rcases hT with rfl | rfl
  · refine hk_choice k₁ k₂ hk12 ?_
    rw [← hS'eq, hA1, hB1, hB2, hC1, hC2]
    congr 1
    · rw [← stdBasisTensor_eq, ← stdBasisTensor_eq]
    · rw [sub_eq_add_zmod2]
      have h1' :
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₁ i₁ (1 : ZMod 2) +
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₂ i₁ (1 : ZMod 2) =
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single k₁ i₁ (1 : ZMod 2) + Matrix.single k₂ i₁ (1 : ZMod 2)) := by
        rw [TensorProduct.tmul_add]
      have h2' :
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₂ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₂ i₁ (1 : ZMod 2) +
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₂ i₁ (1 : ZMod 2) =
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single j₁ k₁ (1 : ZMod 2) + Matrix.single j₁ k₂ (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single k₂ i₁ (1 : ZMod 2) := by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, add_comm]
      rw [h1', h2']
  · refine hk_choice k₂ k₁ hk12.symm ?_
    rw [← hS'eq, hA1, hB1, hB2, hC1, hC2]
    congr 1
    · rw [← stdBasisTensor_eq, ← stdBasisTensor_eq,
        Finset.pair_comm (stdBasisTensor (ZMod 2) i₁ j₁ k₁)]
    · rw [sub_eq_add_zmod2, Finset.pair_comm]
      have h1' :
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₂ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₂ i₁ (1 : ZMod 2) +
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₂ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₁ i₁ (1 : ZMod 2) =
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₂ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single k₂ i₁ (1 : ZMod 2) + Matrix.single k₁ i₁ (1 : ZMod 2)) := by
        rw [TensorProduct.tmul_add]
      have h2' :
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₁ i₁ (1 : ZMod 2) +
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2] Matrix.single j₁ k₂ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            Matrix.single k₁ i₁ (1 : ZMod 2) =
          Matrix.single i₁ j₁ (1 : ZMod 2) ⊗ₜ[ZMod 2]
            (Matrix.single j₁ k₂ (1 : ZMod 2) + Matrix.single j₁ k₁ (1 : ZMod 2)) ⊗ₜ[ZMod 2]
            Matrix.single k₁ i₁ (1 : ZMod 2) := by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, add_comm]
      rw [h1', h2']

private lemma orbit_eq_canonicalFlip222_of_flipEdge {w : SchemeOrbit (ZMod 2) 2 2 2}
    (hF : FlipEdge (toSchemeOrbit (standardScheme (ZMod 2) 2 2 2)) w) :
    w = toSchemeOrbit canonicalFlip222 := by
  obtain ⟨T, rfl⟩ := toSchemeOrbit_surjective w
  rw [flipEdge_mk_iff] at hF
  rcases hF with ⟨g, hflip⟩
  have horb : toSchemeOrbit T = toSchemeOrbit (g • T) :=
    (toSchemeOrbit_eq_iff T (g • T)).mpr ⟨g⁻¹, inv_smul_smul g T⟩
  rw [horb]
  let cyc : symmetryGroup (ZMod 2) 2 2 2 :=
    ⟨cyclicEquiv (K := ZMod 2) rfl rfl, cyclicEquiv_mem_symmetryGroup rfl rfl⟩
  have hcyc_std : cyc • standardScheme (ZMod 2) 2 2 2 = standardScheme (ZMod 2) 2 2 2 := by
    apply MatrixMulScheme.ext
    ext y
    rw [smul_tensors, Finset.mem_map, mem_standardScheme_tensors]
    constructor
    · rintro ⟨_, hx, rfl⟩
      rcases (mem_standardScheme_tensors (ZMod 2)).mp hx with ⟨i, j, k, rfl⟩
      refine ⟨j, k, i, ?_⟩
      symm
      change cyclicEquiv (K := ZMod 2) rfl rfl (stdBasisTensor (ZMod 2) i j k) = _
      rw [stdBasisTensor_eq, stdBasisTensor_eq, cyclicEquiv_tmul_square]
    · rintro ⟨i, j, k, rfl⟩
      refine ⟨stdBasisTensor (ZMod 2) k i j,
        (mem_standardScheme_tensors (ZMod 2)).mpr ⟨k, i, j, rfl⟩, ?_⟩
      change cyclicEquiv (K := ZMod 2) rfl rfl (stdBasisTensor (ZMod 2) k i j) = _
      rw [stdBasisTensor_eq, stdBasisTensor_eq, cyclicEquiv_tmul_square]
  have hcycinv_std : cyc⁻¹ • standardScheme (ZMod 2) 2 2 2 = standardScheme (ZMod 2) 2 2 2 := by
    calc cyc⁻¹ • standardScheme (ZMod 2) 2 2 2
        = cyc⁻¹ • (cyc • standardScheme (ZMod 2) 2 2 2) := by rw [hcyc_std]
      _ = standardScheme (ZMod 2) 2 2 2 := inv_smul_smul cyc _
  rw [isFlip_iff] at hflip
  rcases hflip with hA | hB | hC
  · exact orbit_eq_canonicalFlip222_of_isFlipA hA
  · have hmap_eq : ∀ U : MatrixMulScheme (ZMod 2) 2 2 2,
        (U.tensors.map (swapAB (K := ZMod 2)).toEquiv.toEmbedding).map
          (swapBC (K := ZMod 2)).toEquiv.toEmbedding = (cyc • U).tensors := by
      intro U
      rw [smul_tensors]
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      have hcomp : ∀ x : MatrixMulTensorSpace (ZMod 2) 2 2 2, swapBC (swapAB x) = cyc.1 x := by
        intro x
        refine TensorProduct.inductionOn x (fun ab c ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
          rw [map_add, map_add, map_add, h₁, h₂])
        refine TensorProduct.inductionOn ab (fun a b ↦ by simp [cyc]) (fun x₁ x₂ h₁ h₂ ↦ by
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, h₁, h₂])
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hcomp x).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨swapAB x, ⟨x, hx, rfl⟩, hcomp x⟩
    have hA' : IsFlipA (K := ZMod 2) (standardScheme (ZMod 2) 2 2 2).tensors
        (cyc • (g • T)).tensors := by
      rw [← hcyc_std, ← hmap_eq, ← hmap_eq, isFlipA_map_swapBC]
      exact hB
    rw [(toSchemeOrbit_eq_iff _ _).mpr ⟨cyc⁻¹, inv_smul_smul cyc _⟩]
    exact orbit_eq_canonicalFlip222_of_isFlipA hA'
  · have hmap_eq : ∀ U : MatrixMulScheme (ZMod 2) 2 2 2,
        (U.tensors.map (swapAC (K := ZMod 2)).toEquiv.toEmbedding).map
          (swapBC (K := ZMod 2)).toEquiv.toEmbedding = (cyc⁻¹ • U).tensors := by
      intro U
      rw [smul_tensors]
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      have hcomp : ∀ x : MatrixMulTensorSpace (ZMod 2) 2 2 2, swapBC (swapAC x) = cyc⁻¹.1 x := by
        intro x
        refine TensorProduct.inductionOn x (fun ab c ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
          rw [map_add, map_add, map_add, h₁, h₂])
        refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, h₁, h₂])
        apply cyc.1.injective
        change cyc.1 (swapBC (swapAC (a ⊗ₜ[ZMod 2] b ⊗ₜ[ZMod 2] c))) =
          cyc.1 (cyc.1.symm (a ⊗ₜ[ZMod 2] b ⊗ₜ[ZMod 2] c))
        rw [LinearEquiv.apply_symm_apply]
        simp [cyc]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hcomp x).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨swapAC x, ⟨x, hx, rfl⟩, hcomp x⟩
    have hA' : IsFlipA (K := ZMod 2) (standardScheme (ZMod 2) 2 2 2).tensors
        (cyc⁻¹ • (g • T)).tensors := by
      rw [← hcycinv_std, ← hmap_eq, ← hmap_eq, isFlipA_map_swapBC]
      exact hC
    rw [(toSchemeOrbit_eq_iff _ _).mpr ⟨cyc, smul_inv_smul cyc _⟩]
    exact orbit_eq_canonicalFlip222_of_isFlipA hA'

/-- **Section 4 unique-neighbor theorem** (`arXiv:2212.01175`):
Over `ZMod 2`, although the standard `(2, 2, 2)` algorithm allows many flips, all flips of
`standardScheme (ZMod 2) 2 2 2` are symmetry-equivalent, so its orbit has a unique neighbor
(`toSchemeOrbit canonicalFlip222`) in `boundedFlipGraph (ZMod 2) 2 2 2 8`. -/
theorem standardScheme_two_unique_neighbor :
    let vStd : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
      ⟨toSchemeOrbit (standardScheme (ZMod 2) 2 2 2), by simp [standardScheme_rank]⟩
    let vFlip : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
      ⟨toSchemeOrbit canonicalFlip222, by simp [canonicalFlip222_rank]⟩
    (boundedFlipGraph (ZMod 2) 2 2 2 8).Adj vStd vFlip ∧
      ∀ w, (boundedFlipGraph (ZMod 2) 2 2 2 8).Adj vStd w → w = vFlip := by
  let vStd : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
    ⟨toSchemeOrbit (standardScheme (ZMod 2) 2 2 2), by simp [standardScheme_rank]⟩
  let vFlip : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
    ⟨toSchemeOrbit canonicalFlip222, by simp [canonicalFlip222_rank]⟩
  constructor
  · rw [boundedFlipGraph_adj_iff, undirectedFlipGraph_adj_iff]
    refine ⟨toSchemeOrbit_canonicalFlip222_ne_standard.symm, Or.inl ?_⟩
    rw [flipGraphAdj_iff]
    left
    exact (flipEdge_mk_iff _ _).mpr ⟨1, by simpa using isFlip_standardScheme_canonicalFlip222⟩
  · rintro ⟨w, hw⟩ hadj
    rw [boundedFlipGraph_adj_iff, undirectedFlipGraph_adj_iff, flipGraphAdj_iff,
      flipGraphAdj_iff] at hadj
    rcases hadj with ⟨_, (hF | hR) | (hF | hR)⟩
    · exact Subtype.ext (orbit_eq_canonicalFlip222_of_flipEdge hF)
    · obtain ⟨T, rfl⟩ := toSchemeOrbit_surjective w
      rw [reductionEdge_mk_iff] at hR
      rcases hR with ⟨_, hred⟩
      exact absurd (isReducible_of_isReduction hred)
        (standardScheme_not_isReducible (ZMod 2) 2 2 2)
    · exact Subtype.ext (orbit_eq_canonicalFlip222_of_flipEdge (flipEdge_symm hF))
    · have hlt : (toSchemeOrbit (standardScheme (ZMod 2) 2 2 2)).rank < w.rank :=
        reductionEdge_rank_lt hR
      simp only [SchemeOrbit.rank_mk, standardScheme_rank] at hlt
      omega

end StandardTwoUniqueNeighbor

end

end Papers.arxiv_2212_01175
