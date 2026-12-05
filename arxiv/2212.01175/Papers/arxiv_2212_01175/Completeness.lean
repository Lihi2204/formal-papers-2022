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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2212_01175.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Completeness of Flips over `ZMod 2` (Corollary 10)

This module formalizes Corollary 10 of Manuel Kauers and Jakob
Moosbauer, *"Flip Graphs for Matrix Multiplication"* (`arXiv:2212.01175`): over `ZMod 2`, any
replacement of two rank-one tensors in an irreducible matrix multiplication scheme by two other
rank-one tensors is necessarily a flip.

## Main results

- `isFlip_of_irreducible_diff_two_zmod2`: **Corollary 10**, proving that if `S` and `S'` are
  equal-rank `(n, m, p)`-matrix
  multiplication schemes over `ZMod 2` differing in two elements and `S` is irreducible (note
  that irreducibility of `S'` is not even needed), then `S'` is a flip of `S`.
-/

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

public section

/-- Two-dimensional rank-one pair classification over `ZMod 2`:
if `u₃, u₄, v₃, v₄ ∈ {(1,0), (0,1), (1,1)} ⊆ (ZMod 2)²` satisfy `u₃ v₃ᵀ + u₄ v₄ᵀ = I₂`, then
`{(u₃, v₃), (u₄, v₄)}` is either the identity pair or one of the two flip pairs. -/
private lemma zmod2_rankOne_pair_classification :
    let vec : Fin 3 → Fin 2 → ZMod 2 :=
      ![![1, 0], ![0, 1], ![1, 1]]
    ∀ b₃ b₄ g₃ g₄ : Fin 3,
      (∀ i j : Fin 2, (if i = j then (1 : ZMod 2) else 0) =
        vec b₃ i * vec g₃ j + vec b₄ i * vec g₄ j) →
      ((b₃ = 0 ∧ g₃ = 0 ∧ b₄ = 1 ∧ g₄ = 1) ∨
       (b₃ = 1 ∧ g₃ = 1 ∧ b₄ = 0 ∧ g₄ = 0) ∨
       (b₃ = 0 ∧ g₃ = 2 ∧ b₄ = 2 ∧ g₄ = 1) ∨
       (b₃ = 2 ∧ g₃ = 1 ∧ b₄ = 0 ∧ g₄ = 2) ∨
       (b₃ = 2 ∧ g₃ = 0 ∧ b₄ = 1 ∧ g₄ = 2) ∨
       (b₃ = 1 ∧ g₃ = 2 ∧ b₄ = 2 ∧ g₄ = 0)) := by
  decide

/-- Every element of `ZMod 2` is `0` or `1`. -/
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper: every nonzero element of `span {x, y}` over `ZMod 2` equals `x`, `y`, or `x + y`. -/
private lemma mem_span_pair_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y v : V} (hv : v ∈ Submodule.span (ZMod 2) ({x, y} : Set V)) (hv0 : v ≠ 0) :
    v = x ∨ v = y ∨ v = x + y := by
  rw [Submodule.mem_span_pair] at hv
  rcases hv with ⟨a, b, rfl⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp at hv0
  · right; left; simp
  · left; simp
  · right; right; simp

/-- Helper: over `ZMod 2`, two nonzero elements in a 1-dimensional subspace are equal. -/
private lemma eq_of_finrank_span_four_eq_one_zmod2 {U : Type*} [AddCommGroup U]
    [Module (ZMod 2) U] {a₁ a₂ a₃ a₄ : U}
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a₁, a₂, a₃, a₄} : Set U)) = 1)
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) (h4 : a₄ ≠ 0) :
    a₂ = a₁ ∧ a₃ = a₁ ∧ a₄ = a₁ := by
  have _ : FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) ({a₁, a₂, a₃, a₄} : Set U)) :=
    FiniteDimensional.span_of_finite (ZMod 2) (Set.toFinite _)
  have hspan : Submodule.span (ZMod 2) ({a₁} : Set U) =
      Submodule.span (ZMod 2) ({a₁, a₂, a₃, a₄} : Set U) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (by simp)
    · rw [finrank_span_singleton h1, hdim]
  have hmem_eq : ∀ x : U, x ∈ Submodule.span (ZMod 2) ({a₁, a₂, a₃, a₄} : Set U) → x ≠ 0 →
      x = a₁ := fun x hx hx0 ↦ by
    rw [← hspan, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp at hx0
    · simp
  exact ⟨hmem_eq a₂ (Submodule.subset_span (by simp)) h2,
    hmem_eq a₃ (Submodule.subset_span (by simp)) h3,
    hmem_eq a₄ (Submodule.subset_span (by simp)) h4⟩

/-- Slot-`A` core of Corollary 10 over `ZMod 2`: if `T₁ + T₂ = T₃ + T₄` with `{T₁, T₂}` disjoint
from `{T₃, T₄}`, `dim ⟨B₁, B₂⟩ = 2`, and `dim ⟨Γ₁, Γ₂⟩ = 2`, then `S'` is a slot-`A` flip of
`S`. -/
private lemma isFlipA_of_diff_two_zmod2 {U V W : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    [DecidableEq (U ⊗[ZMod 2] V ⊗[ZMod 2] W)]
    {S S' : Finset (U ⊗[ZMod 2] V ⊗[ZMod 2] W)}
    (hcard : S.card = S'.card)
    {A₁ A₂ A₃ A₄ : U} {B₁ B₂ B₃ B₄ : V} {Γ₁ Γ₂ Γ₃ Γ₄ : W}
    (h1ne : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ ≠ 0)
    (h2ne : A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ ≠ 0)
    (h3ne : A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ ≠ 0)
    (h4ne : A₄ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄ ≠ 0)
    (h1S : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ ∈ S)
    (h2S : A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ ∈ S)
    (hsum : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ + A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ =
      A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ + A₄ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄)
    (hdisj : A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ ≠ A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ ∧
      A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ ≠ A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂)
    (hreplace : (S \ {A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁, A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂}) ∪
      {A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃, A₄ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄} = S')
    (hdimB : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({B₁, B₂} : Set V)) = 2)
    (hdimΓ : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Γ₁, Γ₂} : Set W)) = 2) :
    IsFlipA (K := ZMod 2) S S' := by
  have h1 := tmul3_ne_zero_iff.mp h1ne
  have h2 := tmul3_ne_zero_iff.mp h2ne
  have h3 := tmul3_ne_zero_iff.mp h3ne
  have h4 := tmul3_ne_zero_iff.mp h4ne
  have hpairne : ({A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁, A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂} :
      Set (U ⊗[ZMod 2] V ⊗[ZMod 2] W)) ≠
      {A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃, A₄ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄} := by
    intro hEq
    have hmem : A₃ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ ∈
        ({A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁, A₂ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂} : Set _) := by
      rw [hEq]; simp
    rcases hmem with h | h
    · exact hdisj.1 h
    · exact hdisj.2 h
  obtain ⟨hdimA, hspanB, hspanΓ⟩ :=
    two_tensor_replacement_structure (K := ZMod 2) h1.1 h2.1 hsum hdimB hdimΓ hpairne
  obtain ⟨hA2, hA3, hA4⟩ :=
    eq_of_finrank_span_four_eq_one_zmod2 hdimA h1.1 h2.1 h3.1 h4.1
  subst A₂ A₃ A₄
  obtain ⟨χ, hχ⟩ := exists_dual_apply_eq_one (K := ZMod 2) h1.1
  obtain ⟨φ₁, φ₂, hφ11, hφ12, hφ21, hφ22⟩ :=
    exists_dual_pair_of_linearIndependent (K := ZMod 2)
      ((finrank_span_pair_eq_two_iff (K := ZMod 2)).mp hdimB)
  obtain ⟨ψ₁, ψ₂, hψ11, hψ12, hψ21, hψ22⟩ :=
    exists_dual_pair_of_linearIndependent (K := ZMod 2)
      ((finrank_span_pair_eq_two_iff (K := ZMod 2)).mp hdimΓ)
  have hmemB3 : B₃ ∈ Submodule.span (ZMod 2) ({B₁, B₂} : Set V) :=
    hspanB ▸ Submodule.subset_span (by simp)
  have hmemB4 : B₄ ∈ Submodule.span (ZMod 2) ({B₁, B₂} : Set V) :=
    hspanB ▸ Submodule.subset_span (by simp)
  have hmemΓ3 : Γ₃ ∈ Submodule.span (ZMod 2) ({Γ₁, Γ₂} : Set W) :=
    hspanΓ ▸ Submodule.subset_span (by simp)
  have hmemΓ4 : Γ₄ ∈ Submodule.span (ZMod 2) ({Γ₁, Γ₂} : Set W) :=
    hspanΓ ▸ Submodule.subset_span (by simp)
  let bvec : Fin 3 → V := ![B₁, B₂, B₁ + B₂]
  let gvec : Fin 3 → W := ![Γ₁, Γ₂, Γ₁ + Γ₂]
  have hexB : ∀ X : V, X ∈ Submodule.span (ZMod 2) ({B₁, B₂} : Set V) → X ≠ 0 →
      ∃ idx : Fin 3, X = bvec idx := fun X hX hX0 ↦ by
    rcases mem_span_pair_zmod2 hX hX0 with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hexΓ : ∀ Y : W, Y ∈ Submodule.span (ZMod 2) ({Γ₁, Γ₂} : Set W) → Y ≠ 0 →
      ∃ idx : Fin 3, Y = gvec idx := fun Y hY hY0 ↦ by
    rcases mem_span_pair_zmod2 hY hY0 with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨b₃, hb₃⟩ := hexB B₃ hmemB3 h3.2.1
  obtain ⟨b₄, hb₄⟩ := hexB B₄ hmemB4 h4.2.1
  obtain ⟨g₃, hg₃⟩ := hexΓ Γ₃ hmemΓ3 h3.2.2
  obtain ⟨g₄, hg₄⟩ := hexΓ Γ₄ hmemΓ4 h4.2.2
  let φ : Fin 2 → Module.Dual (ZMod 2) V := ![φ₁, φ₂]
  let ψ : Fin 2 → Module.Dual (ZMod 2) W := ![ψ₁, ψ₂]
  let vec : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]
  have hφ_bvec : ∀ idx : Fin 3, ∀ i : Fin 2, φ i (bvec idx) = vec idx i := by
    intro idx i
    fin_cases idx <;> fin_cases i <;> simp [φ, bvec, vec, hφ11, hφ12, hφ21, hφ22]
  have hψ_gvec : ∀ idx : Fin 3, ∀ j : Fin 2, ψ j (gvec idx) = vec idx j := by
    intro idx j
    fin_cases idx <;> fin_cases j <;> simp [ψ, gvec, vec, hψ11, hψ12, hψ21, hψ22]
  have hmat : ∀ i j : Fin 2, (if i = j then (1 : ZMod 2) else 0) =
      vec b₃ i * vec g₃ j + vec b₄ i * vec g₄ j := by
    intro i j
    have hev := congrArg (contractTriple χ (φ i) (ψ j)) hsum
    simp only [map_add, contractTriple_tmul, hχ, one_mul, hb₃, hb₄, hg₃, hg₄,
      hφ_bvec, hψ_gvec] at hev
    rw [← hev]
    fin_cases i <;> fin_cases j <;> simp [φ, ψ, hφ11, hφ12, hφ21, hφ22, hψ11, hψ12, hψ21, hψ22]
  have hchar : (2 : ZMod 2) = 0 := rfl
  have hsub_eq_add : ∀ x y : U ⊗[ZMod 2] V ⊗[ZMod 2] W, x - y = x + y := fun x y ↦ by
    have h2y : y + y = 0 := by rw [← two_smul (ZMod 2) y, hchar, zero_smul]
    rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_right h2y).symm]
  have hclass := zmod2_rankOne_pair_classification b₃ b₄ g₃ g₄ hmat
  rw [isFlipA_iff]
  rcases hclass with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd (by rw [hb₃, hg₃]; rfl) hdisj.1
  · exact absurd (by rw [hb₃, hg₃]; rfl) hdisj.2
  · refine ⟨hcard, A₁, B₁, B₂, Γ₁, Γ₂, A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂, h1S, h2S, Or.inl rfl, ?_⟩
    rw [← hreplace]
    congr 1
    have h3eq : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ + A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂ =
        A₁ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ := by
      rw [hb₃, hg₃]; simp [bvec, gvec, TensorProduct.tmul_add]
    have h4eq : A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ - A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂ =
        A₁ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄ := by
      rw [hsub_eq_add, hb₄, hg₄]
      simp [bvec, gvec, TensorProduct.add_tmul, TensorProduct.tmul_add, add_comm]
    rw [h3eq, h4eq]
  · refine ⟨hcard, A₁, B₁, B₂, Γ₁, Γ₂, A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂, h1S, h2S, Or.inl rfl, ?_⟩
    rw [← hreplace]
    congr 1
    have h4eq : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ + A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂ =
        A₁ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄ := by
      rw [hb₄, hg₄]; simp [bvec, gvec, TensorProduct.tmul_add]
    have h3eq : A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ - A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₂ =
        A₁ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ := by
      rw [hsub_eq_add, hb₃, hg₃]
      simp [bvec, gvec, TensorProduct.add_tmul, TensorProduct.tmul_add, add_comm]
    rw [h4eq, h3eq, Finset.pair_comm]
  · refine ⟨hcard, A₁, B₁, B₂, Γ₁, Γ₂, A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁, h1S, h2S, Or.inr rfl, ?_⟩
    rw [← hreplace]
    congr 1
    have h3eq : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ + A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁ =
        A₁ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ := by
      rw [hb₃, hg₃]; simp [bvec, gvec, TensorProduct.add_tmul, TensorProduct.tmul_add]
    have h4eq : A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ - A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁ =
        A₁ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄ := by
      rw [hsub_eq_add, hb₄, hg₄]
      simp [bvec, gvec, TensorProduct.tmul_add, add_comm]
    rw [h3eq, h4eq]
  · refine ⟨hcard, A₁, B₁, B₂, Γ₁, Γ₂, A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁, h1S, h2S, Or.inr rfl, ?_⟩
    rw [← hreplace]
    congr 1
    have h4eq : A₁ ⊗ₜ[ZMod 2] B₁ ⊗ₜ[ZMod 2] Γ₁ + A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁ =
        A₁ ⊗ₜ[ZMod 2] B₄ ⊗ₜ[ZMod 2] Γ₄ := by
      rw [hb₄, hg₄]; simp [bvec, gvec, TensorProduct.add_tmul, TensorProduct.tmul_add]
    have h3eq : A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₂ - A₁ ⊗ₜ[ZMod 2] B₂ ⊗ₜ[ZMod 2] Γ₁ =
        A₁ ⊗ₜ[ZMod 2] B₃ ⊗ₜ[ZMod 2] Γ₃ := by
      rw [hsub_eq_add, hb₃, hg₃]
      simp [bvec, gvec, TensorProduct.tmul_add, add_comm]
    rw [h4eq, h3eq, Finset.pair_comm]

/-- Helper: if `T` is not slot-`(1, 2)` reducible, two distinct tensors in `T` cannot have both
first-factor span dimension `≠ 2` and second-factor span dimension `≠ 2`. -/
private lemma not_both_finrank_ne_two_of_not_isReducibleAB {K : Type*} [Field K] {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {T : Finset (U ⊗[K] V ⊗[K] W)} {X₁ X₂ : U} {Y₁ Y₂ : V} {Z₁ Z₂ : W}
    (hnirr : ¬ IsReducibleAB (K := K) T)
    (hX1 : X₁ ⊗ₜ[K] Y₁ ⊗ₜ[K] Z₁ ∈ T) (hX2 : X₂ ⊗ₜ[K] Y₂ ⊗ₜ[K] Z₂ ∈ T)
    (hXne : X₁ ⊗ₜ[K] Y₁ ⊗ₜ[K] Z₁ ≠ X₂ ⊗ₜ[K] Y₂ ⊗ₜ[K] Z₂)
    (hX10 : X₁ ≠ 0) (hX20 : X₂ ≠ 0) (hY10 : Y₁ ≠ 0) (hY20 : Y₂ ≠ 0)
    (hXdim : Module.finrank K (Submodule.span K ({X₁, X₂} : Set U)) ≠ 2)
    (hYdim : Module.finrank K (Submodule.span K ({Y₁, Y₂} : Set V)) ≠ 2) : False := by
  classical
  obtain ⟨c, _, hc⟩ := exists_smul_of_not_linearIndependent_pair (K := K) hX10 hX20
    (fun hli ↦ hXdim ((finrank_span_pair_eq_two_iff (K := K)).mpr hli))
  obtain ⟨d, _, hd⟩ := exists_smul_of_not_linearIndependent_pair (K := K) hY10 hY20
    (fun hli ↦ hYdim ((finrank_span_pair_eq_two_iff (K := K)).mpr hli))
  set u₁ := X₁ ⊗ₜ[K] Y₁ ⊗ₜ[K] Z₁
  set u₂ := X₂ ⊗ₜ[K] Y₂ ⊗ₜ[K] Z₂
  apply hnirr
  rw [isReducibleAB_iff]
  refine ⟨{u₁, u₂}, ?_, ⟨u₁, by simp⟩,
    fun x ↦ if x.1 = u₁ then X₁ else X₂,
    fun x ↦ if x.1 = u₁ then Y₁ else Y₂,
    fun x ↦ if x.1 = u₁ then Z₁ else Z₂, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x
    have hx := x.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · simp [h, u₁]
    · simp [h, Ne.symm hXne, u₂]
  · have hspan : Submodule.span K (Set.range (fun x : ↥({u₁, u₂} : Finset _) ↦
        if x.1 = u₁ then X₁ else X₂)) = Submodule.span K ({X₁} : Set U) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        by_cases hx : x.1 = u₁
        · simp only [hx, ↓reduceIte, SetLike.mem_coe]
          exact Submodule.subset_span (Set.mem_singleton _)
        · simp only [hx, ↓reduceIte, SetLike.mem_coe, Submodule.mem_span_singleton]
          exact ⟨c, hc.symm⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨⟨u₁, by simp⟩, by simp⟩
    rw [hspan, finrank_span_singleton hX10]
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun x ↦ if x.1 = u₁ then d else -1, ?_, ⟨u₂, by simp⟩,
      by simp [Ne.symm hXne]⟩
    have hsum : ∑ x : ↥({u₁, u₂} : Finset _),
        (if x.1 = u₁ then d else -1) • (if x.1 = u₁ then Y₁ else Y₂) =
        d • Y₁ + (-1 : K) • Y₂ := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x ↦
        (if x = u₁ then d else -1) • (if x = u₁ then Y₁ else Y₂)),
        Finset.sum_pair hXne]
      simp [Ne.symm hXne]
    rw [hsum, ← hd, neg_one_smul, add_neg_cancel]

/-- Helper: in an irreducible scheme, for any two distinct tensors `A₁ ⊗ B₁ ⊗ Γ₁` and
`A₂ ⊗ B₂ ⊗ Γ₂`, at least two of `dim ⟨A₁, A₂⟩`, `dim ⟨B₁, B₂⟩`, `dim ⟨Γ₁, Γ₂⟩` equal `2`. -/
private lemma two_of_three_finrank_eq_two_of_not_isReducible {K : Type*} [Field K] {n m p : ℕ}
    {S : MatrixMulScheme K n m p} (hirr : ¬ IsReducible S)
    {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
    {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K}
    (h1 : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S.tensors) (h2 : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S.tensors)
    (hne : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂) :
    (Module.finrank K (Submodule.span K ({B₁, B₂} : Set _)) = 2 ∧
     Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set _)) = 2) ∨
    (Module.finrank K (Submodule.span K ({A₁, A₂} : Set _)) = 2 ∧
     Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set _)) = 2) ∨
    (Module.finrank K (Submodule.span K ({A₁, A₂} : Set _)) = 2 ∧
     Module.finrank K (Submodule.span K ({B₁, B₂} : Set _)) = 2) := by
  have h1ne := tmul3_ne_zero_iff.mp ((S.rankOne_mem _ h1).ne_zero K)
  have h2ne := tmul3_ne_zero_iff.mp ((S.rankOne_mem _ h2).ne_zero K)
  rw [isReducible_iff] at hirr
  push Not at hirr
  by_cases hA : Module.finrank K (Submodule.span K ({A₁, A₂} : Set _)) = 2
  · by_cases hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set _)) = 2
    · exact Or.inr (Or.inr ⟨hA, hB⟩)
    · by_cases hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set _)) = 2
      · exact Or.inr (Or.inl ⟨hA, hΓ⟩)
      · exact False.elim (not_both_finrank_ne_two_of_not_isReducibleAB hirr.2.2.2.2.1
          (Finset.mem_map.mpr ⟨_, h1, rotLeft_tmul A₁ B₁ Γ₁⟩)
          (Finset.mem_map.mpr ⟨_, h2, rotLeft_tmul A₂ B₂ Γ₂⟩)
          (fun h ↦ hne ((rotLeft (K := K)).injective (by simpa using h)))
          h1ne.2.1 h2ne.2.1 h1ne.2.2 h2ne.2.2 hB hΓ)
  · by_cases hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set _)) = 2
    · by_cases hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set _)) = 2
      · exact Or.inl ⟨hB, hΓ⟩
      · exact False.elim (not_both_finrank_ne_two_of_not_isReducibleAB hirr.2.2.1
          (Finset.mem_map.mpr ⟨_, h1, swapBC_tmul A₁ B₁ Γ₁⟩)
          (Finset.mem_map.mpr ⟨_, h2, swapBC_tmul A₂ B₂ Γ₂⟩)
          (fun h ↦ hne ((swapBC (K := K)).injective (by simpa using h)))
          h1ne.1 h2ne.1 h1ne.2.2 h2ne.2.2 hA hΓ)
    · exact False.elim (not_both_finrank_ne_two_of_not_isReducibleAB hirr.1
        h1 h2 hne h1ne.1 h2ne.1 h1ne.2.1 h2ne.2.1 hA hB)

/-- **Corollary 10** ( of `arXiv:2212.01175`):
Let `S` and `S'` be two equal-rank `(n, m, p)`-matrix multiplication schemes over `ZMod 2` that
differ in exactly two elements (`(S.tensors \ S'.tensors).card = 2`). If `S` is irreducible (note
that irreducibility of `S'` is not even required), then `S'` is a flip of `S`. -/
theorem isFlip_of_irreducible_diff_two_zmod2 {n m p : ℕ}
    [DecidableEq (MatrixMulTensorSpace (ZMod 2) n m p)]
    {S S' : MatrixMulScheme (ZMod 2) n m p}
    (hS : ¬ IsReducible S) (hrank : S.rank = S'.rank)
    (hdiff : (S.tensors \ S'.tensors).card = 2) :
    IsFlip S S' := by
  have hcard : S.tensors.card = S'.tensors.card := by
    rw [← MatrixMulScheme.rank_eq_card, ← MatrixMulScheme.rank_eq_card]; exact hrank
  have hdiff' : (S'.tensors \ S.tensors).card = 2 := by
    have h1 := Finset.card_sdiff_add_card_inter S.tensors S'.tensors
    have h2 := Finset.card_sdiff_add_card_inter S'.tensors S.tensors
    rw [Finset.inter_comm] at h2
    omega
  rcases Finset.card_eq_two.mp hdiff with ⟨T₁, T₂, hT12, hSdiff⟩
  rcases Finset.card_eq_two.mp hdiff' with ⟨T₃, T₄, hT34, hS'diff⟩
  have hT1S : T₁ ∈ S.tensors := Finset.sdiff_subset (hSdiff.symm ▸ Finset.mem_insert_self _ _)
  have hT2S : T₂ ∈ S.tensors :=
    Finset.sdiff_subset (hSdiff.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hT3S' : T₃ ∈ S'.tensors := Finset.sdiff_subset (hS'diff.symm ▸ Finset.mem_insert_self _ _)
  have hT4S' : T₄ ∈ S'.tensors :=
    Finset.sdiff_subset (hS'diff.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hT3notS : T₃ ∉ S.tensors :=
    (Finset.mem_sdiff.mp (hS'diff.symm ▸ Finset.mem_insert_self _ _)).2
  have hdisj : T₃ ≠ T₁ ∧ T₃ ≠ T₂ := ⟨fun h ↦ hT3notS (h ▸ hT1S), fun h ↦ hT3notS (h ▸ hT2S)⟩
  have hinter_eq : S.tensors \ {T₁, T₂} = S'.tensors \ {T₃, T₄} := by
    ext x
    rw [← hSdiff, ← hS'diff]
    simp only [Finset.mem_sdiff]
    tauto
  have hreplace : (S.tensors \ {T₁, T₂}) ∪ {T₃, T₄} = S'.tensors := by
    rw [hinter_eq, ← hS'diff]
    exact Finset.sdiff_union_of_subset Finset.sdiff_subset
  have hsum : T₁ + T₂ = T₃ + T₄ := by
    have hsub1 : ({T₁, T₂} : Finset _) ⊆ S.tensors := by rw [← hSdiff]; exact Finset.sdiff_subset
    have hsub2 : ({T₃, T₄} : Finset _) ⊆ S'.tensors := by rw [← hS'diff]; exact Finset.sdiff_subset
    have hs1 := Finset.sum_sdiff hsub1 (f := fun x ↦ x)
    have hs2 := Finset.sum_sdiff hsub2 (f := fun x ↦ x)
    rw [Finset.sum_pair hT12, S.sum_eq] at hs1
    rw [Finset.sum_pair hT34, S'.sum_eq, ← hinter_eq] at hs2
    exact add_left_cancel (hs1.trans hs2.symm)
  obtain ⟨h1ne, A₁, B₁, Γ₁, rfl⟩ := (isRankOne_iff (ZMod 2)).mp (S.rankOne_mem T₁ hT1S)
  obtain ⟨h2ne, A₂, B₂, Γ₂, rfl⟩ := (isRankOne_iff (ZMod 2)).mp (S.rankOne_mem T₂ hT2S)
  obtain ⟨h3ne, A₃, B₃, Γ₃, rfl⟩ := (isRankOne_iff (ZMod 2)).mp (S'.rankOne_mem T₃ hT3S')
  obtain ⟨h4ne, A₄, B₄, Γ₄, rfl⟩ := (isRankOne_iff (ZMod 2)).mp (S'.rankOne_mem T₄ hT4S')
  rw [isFlip_iff]
  rcases two_of_three_finrank_eq_two_of_not_isReducible hS hT1S hT2S hT12 with
      ⟨hB, hΓ⟩ | ⟨hA, hΓ⟩ | ⟨hA, hB⟩
  · exact Or.inl (isFlipA_of_diff_two_zmod2 hcard h1ne h2ne h3ne h4ne hT1S hT2S
      hsum hdisj hreplace hB hΓ)
  · right; left
    classical
    let E := swapAB (K := ZMod 2) (U := Matrix (Fin n) (Fin m) (ZMod 2))
      (V := Matrix (Fin m) (Fin p) (ZMod 2)) (W := Matrix (Fin p) (Fin n) (ZMod 2))
    refine isFlipA_of_diff_two_zmod2 (by simpa [Finset.card_map] using hcard)
      (fun h0 ↦ h1ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h2ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h3ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h4ne (E.injective (by simpa [E] using h0)))
      (Finset.mem_map.mpr ⟨_, hT1S, swapAB_tmul A₁ B₁ Γ₁⟩)
      (Finset.mem_map.mpr ⟨_, hT2S, swapAB_tmul A₂ B₂ Γ₂⟩)
      (by
        have := congrArg E hsum
        simpa [E] using this)
      ⟨fun h ↦ hdisj.1 (E.injective (by simpa [E] using h)),
       fun h ↦ hdisj.2 (E.injective (by simpa [E] using h))⟩
      ?_ hA hΓ
    rw [← hreplace]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    constructor
    · rintro (⟨⟨x, hx, rfl⟩, hnot⟩ | (rfl | rfl))
      · refine ⟨x, Or.inl ⟨hx, ?_⟩, rfl⟩
        rintro (rfl | rfl)
        · exact hnot (Or.inl (swapAB_tmul A₁ B₁ Γ₁))
        · exact hnot (Or.inr (swapAB_tmul A₂ B₂ Γ₂))
      · exact ⟨_, Or.inr (Or.inl rfl), swapAB_tmul A₃ B₃ Γ₃⟩
      · exact ⟨_, Or.inr (Or.inr rfl), swapAB_tmul A₄ B₄ Γ₄⟩
    · rintro ⟨x, (⟨hx, hnot⟩ | (rfl | rfl)), rfl⟩
      · left
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rintro (h | h)
        · exact hnot (Or.inl (E.injective (h.trans (swapAB_tmul A₁ B₁ Γ₁).symm)))
        · exact hnot (Or.inr (E.injective (h.trans (swapAB_tmul A₂ B₂ Γ₂).symm)))
      · exact Or.inr (Or.inl (swapAB_tmul A₃ B₃ Γ₃))
      · exact Or.inr (Or.inr (swapAB_tmul A₄ B₄ Γ₄))
  · right; right
    classical
    let E := swapAC (K := ZMod 2) (U := Matrix (Fin n) (Fin m) (ZMod 2))
      (V := Matrix (Fin m) (Fin p) (ZMod 2)) (W := Matrix (Fin p) (Fin n) (ZMod 2))
    refine isFlipA_of_diff_two_zmod2 (by simpa [Finset.card_map] using hcard)
      (fun h0 ↦ h1ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h2ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h3ne (E.injective (by simpa [E] using h0)))
      (fun h0 ↦ h4ne (E.injective (by simpa [E] using h0)))
      (Finset.mem_map.mpr ⟨_, hT1S, swapAC_tmul A₁ B₁ Γ₁⟩)
      (Finset.mem_map.mpr ⟨_, hT2S, swapAC_tmul A₂ B₂ Γ₂⟩)
      (by
        have := congrArg E hsum
        simpa [E] using this)
      ⟨fun h ↦ hdisj.1 (E.injective (by simpa [E] using h)),
       fun h ↦ hdisj.2 (E.injective (by simpa [E] using h))⟩
      ?_ hB hA
    rw [← hreplace]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    constructor
    · rintro (⟨⟨x, hx, rfl⟩, hnot⟩ | (rfl | rfl))
      · refine ⟨x, Or.inl ⟨hx, ?_⟩, rfl⟩
        rintro (rfl | rfl)
        · exact hnot (Or.inl (swapAC_tmul A₁ B₁ Γ₁))
        · exact hnot (Or.inr (swapAC_tmul A₂ B₂ Γ₂))
      · exact ⟨_, Or.inr (Or.inl rfl), swapAC_tmul A₃ B₃ Γ₃⟩
      · exact ⟨_, Or.inr (Or.inr rfl), swapAC_tmul A₄ B₄ Γ₄⟩
    · rintro ⟨x, (⟨hx, hnot⟩ | (rfl | rfl)), rfl⟩
      · left
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rintro (h | h)
        · exact hnot (Or.inl (E.injective (h.trans (swapAC_tmul A₁ B₁ Γ₁).symm)))
        · exact hnot (Or.inr (E.injective (h.trans (swapAC_tmul A₂ B₂ Γ₂).symm)))
      · exact Or.inr (Or.inl (swapAC_tmul A₃ B₃ Γ₃))
      · exact Or.inr (Or.inr (swapAC_tmul A₄ B₄ Γ₄))

end

end Papers.arxiv_2212_01175
