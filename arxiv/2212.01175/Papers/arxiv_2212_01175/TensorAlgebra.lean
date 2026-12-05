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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Three-Tensor Rank and Two-Term Replacement Structure

This module formalizes the vector-space tensor algebra results from Section 3 of
Manuel Kauers and Jakob Moosbauer, *"Flip Graphs for Matrix Multiplication"*
(`arXiv:2212.01175`), over an arbitrary field `K` and arbitrary (possibly infinite-dimensional)
`K`-vector spaces `U`, `V`, `W`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_01175.IsRankOne`: non-zero pure tensors `a ⊗ₜ b ⊗ₜ c` in
  `U ⊗[K] V ⊗[K] W`.
* `Papers.arxiv_2212_01175.tensorRank`: the tensor rank of `T : U ⊗[K] V ⊗[K] W`, defined as
  the least `r : ℕ` such that `T` is a sum of `r` rank-one tensors.

## Main results

* `Papers.arxiv_2212_01175.tmul3_ne_zero_iff`: a pure 3-tensor `a ⊗ₜ b ⊗ₜ c` over a field is
  nonzero iff all three factors are nonzero.
* `Papers.arxiv_2212_01175.eq_pair_of_sum_tprod_eq_of_finrank_eq_two` (`lemma:1`): if
  `A₁ ⊗ B₁ ⊗ Γ₁ + A₂ ⊗ B₂ ⊗ Γ₂ = A₃ ⊗ B₃ ⊗ Γ₃ + A₄ ⊗ B₄ ⊗ Γ₄` and the spans of `{A₁, A₂}`,
  `{B₁, B₂}`, and `{Γ₁, Γ₂}` all have dimension `2`, then the unordered pairs of rank-one tensors
  coincide.
* `Papers.arxiv_2212_01175.span_eq_of_sum_tmul_eq` (`lemma:2`): if
  `B₁ ⊗ Γ₁ + B₂ ⊗ Γ₂ = B₃ ⊗ Γ₃ + B₄ ⊗ Γ₄` and the spans of `{B₁, B₂}` and `{Γ₁, Γ₂}` both have
  dimension `2`, then `span {B₁, B₂} = span {B₃, B₄}` and `span {Γ₁, Γ₂} = span {Γ₃, Γ₄}`
  (generalizing the paper's Lemma by omitting the redundant `Γ₃, Γ₄ ≠ 0` hypotheses).
* `Papers.arxiv_2212_01175.two_tensor_replacement_structure` (`th:completeness`): any nontrivial
  replacement of two rank-one 3-tensors with `dim ⟨B₁, B₂⟩ = dim ⟨Γ₁, Γ₂⟩ = 2` forces
  `dim ⟨A₁, A₂, A₃, A₄⟩ = 1`, `⟨B₁, B₂⟩ = ⟨B₃, B₄⟩`, and `⟨Γ₁, Γ₂⟩ = ⟨Γ₃, Γ₄⟩`.
-/

public section

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

section Contractions

variable {K : Type*} [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Contract the left factor of `U ⊗[K] V` with a linear functional `f : U →ₗ[K] K`. -/
noncomputable def contractLeft (f : U →ₗ[K] K) : U ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map f LinearMap.id)

/-- Contract the right factor of `U ⊗[K] V` with a linear functional `g : V →ₗ[K] K`. -/
noncomputable def contractRight (g : V →ₗ[K] K) : U ⊗[K] V →ₗ[K] U :=
  (TensorProduct.rid K U).toLinearMap.comp (TensorProduct.map LinearMap.id g)

/-- Contract both factors of `U ⊗[K] V` with linear functionals `f` and `g`. -/
noncomputable def contractPair (f : U →ₗ[K] K) (g : V →ₗ[K] K) : U ⊗[K] V →ₗ[K] K :=
  g.comp (contractLeft f)

/-- Contract all three factors of `U ⊗[K] V ⊗[K] W` with linear functionals `f`, `g`, `h`. -/
noncomputable def contractTriple (f : U →ₗ[K] K) (g : V →ₗ[K] K) (h : W →ₗ[K] K) :
    U ⊗[K] V ⊗[K] W →ₗ[K] K :=
  contractPair (contractPair f g) h

@[simp]
theorem contractLeft_tmul (f : U →ₗ[K] K) (u : U) (v : V) :
    contractLeft f (u ⊗ₜ[K] v) = f u • v := by
  simp [contractLeft]

@[simp]
theorem contractRight_tmul (g : V →ₗ[K] K) (u : U) (v : V) :
    contractRight g (u ⊗ₜ[K] v) = g v • u := by
  simp [contractRight]

@[simp]
theorem contractPair_tmul (f : U →ₗ[K] K) (g : V →ₗ[K] K) (u : U) (v : V) :
    contractPair f g (u ⊗ₜ[K] v) = f u * g v := by
  simp [contractPair, smul_eq_mul]

@[simp]
theorem contractTriple_tmul (f : U →ₗ[K] K) (g : V →ₗ[K] K) (h : W →ₗ[K] K)
    (u : U) (v : V) (w : W) :
    contractTriple f g h (u ⊗ₜ[K] v ⊗ₜ[K] w) = f u * g v * h w := by
  simp [contractTriple]

/-- Given a nonzero vector `x : U`, there exists a linear functional `f : U →ₗ[K] K` with
`f x = 1`. -/
theorem exists_dual_apply_eq_one {x : U} (hx : x ≠ 0) : ∃ f : U →ₗ[K] K, f x = 1 := by
  let S : Submodule K U := Submodule.span K (Set.range (fun _ : Unit ↦ x))
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  have hli : LinearIndependent K (fun _ : Unit ↦ x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc _
    simp only [Fintype.sum_unique] at hc
    exact (smul_eq_zero.mp hc).resolve_right hx
  let b : Module.Basis Unit K S := Module.Basis.span hli
  let proj : U →ₗ[K] S := S.projectionOnto Q hQ
  refine ⟨(b.coord ()).comp proj, ?_⟩
  have hxS : x ∈ S := Submodule.subset_span ⟨(), rfl⟩
  have hb : b () = ⟨x, hxS⟩ := Subtype.ext (by rw [Module.Basis.span_apply])
  change (b.coord ()) (proj x) = 1
  have hpx : proj x = ⟨x, hxS⟩ := Submodule.projectionOnto_apply_left hQ ⟨x, hxS⟩
  rw [hpx, ← hb]
  simp

/-- If `x, y : U` are nonzero and linearly dependent over a field `K`, then `y = c • x` for some
`c ≠ 0`. -/
theorem exists_smul_of_not_linearIndependent_pair {x y : U} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdep : ¬ LinearIndependent K ![x, y]) :
    ∃ c : K, c ≠ 0 ∧ y = c • x := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hsum, i, hgi⟩ := hdep
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hg1 : g 1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hx
    fin_cases i
    · exact hgi hg0
    · exact hgi h0
  refine ⟨-(g 1)⁻¹ * g 0, ?_, ?_⟩
  · have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hsum
      exact hg1 ((smul_eq_zero.mp hsum).resolve_right hy)
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hg1)) hg0
  · have hy_eq : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hsum
    calc y = (g 1)⁻¹ • (g 1 • y) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • x)) := by rw [hy_eq]
      _ = (-(g 1)⁻¹ * g 0) • x := by rw [smul_neg, smul_smul, neg_mul, neg_smul]

/-- A pair `{x, y}` has `finrank` equal to `2` iff `![x, y]` is linearly independent. -/
theorem finrank_span_pair_eq_two_iff {x y : U} :
    Module.finrank K (Submodule.span K ({x, y} : Set U)) = 2 ↔ LinearIndependent K ![x, y] := by
  have hrange : Set.range ![x, y] = ({x, y} : Set U) := by
    ext u
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  constructor
  · intro hdim
    by_contra hdep
    have hle1 : Module.finrank K (Submodule.span K ({x, y} : Set U)) ≤ 1 := by
      by_cases hx : x = 0
      · subst hx
        have hsp : Submodule.span K ({(0 : U), y} : Set U) = Submodule.span K ({y} : Set U) := by
          simp [Submodule.span_insert_zero]
        rw [hsp]
        by_cases hy : y = 0
        · subst hy
          rw [Submodule.span_zero_singleton]
          simp
        · rw [finrank_span_singleton hy]
      · by_cases hy : y = 0
        · subst hy
          have hsp : Submodule.span K ({x, (0 : U)} : Set U) = Submodule.span K ({x} : Set U) := by
            rw [Set.pair_comm, Submodule.span_insert_zero]
          rw [hsp, finrank_span_singleton hx]
        · obtain ⟨c, _, rfl⟩ := exists_smul_of_not_linearIndependent_pair hx hy hdep
          have hsp : Submodule.span K ({x, c • x} : Set U) = Submodule.span K ({x} : Set U) := by
            apply le_antisymm
            · rw [Submodule.span_le]
              rintro u (rfl | rfl)
              · exact Submodule.subset_span rfl
              · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            · exact Submodule.span_mono (by simp)
          rw [hsp, finrank_span_singleton hx]
    omega
  · intro hli
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Given two linearly independent vectors `x, y : U`, there exist dual functionals `f₁, f₂`
picking out coordinates along `x` and `y`. -/
theorem exists_dual_pair_of_linearIndependent {x y : U} (hli : LinearIndependent K ![x, y]) :
    ∃ f₁ f₂ : U →ₗ[K] K, f₁ x = 1 ∧ f₁ y = 0 ∧ f₂ x = 0 ∧ f₂ y = 1 := by
  let S : Submodule K U := Submodule.span K (Set.range ![x, y])
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  let b : Module.Basis (Fin 2) K S := Module.Basis.span hli
  let proj : U →ₗ[K] S := S.projectionOnto Q hQ
  let f₁ : U →ₗ[K] K := (b.coord 0).comp proj
  let f₂ : U →ₗ[K] K := (b.coord 1).comp proj
  have hxS : x ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hyS : y ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hb0 : b 0 = ⟨x, hxS⟩ := Subtype.ext (by rw [Module.Basis.span_apply]; rfl)
  have hb1 : b 1 = ⟨y, hyS⟩ := Subtype.ext (by rw [Module.Basis.span_apply]; rfl)
  have hpx : proj x = ⟨x, hxS⟩ := Submodule.projectionOnto_apply_left hQ ⟨x, hxS⟩
  have hpy : proj y = ⟨y, hyS⟩ := Submodule.projectionOnto_apply_left hQ ⟨y, hyS⟩
  refine ⟨f₁, f₂, ?_, ?_, ?_, ?_⟩
  · change (b.coord 0) (proj x) = 1
    rw [hpx, ← hb0]
    simp
  · change (b.coord 0) (proj y) = 0
    rw [hpy, ← hb1]
    simp
  · change (b.coord 1) (proj x) = 0
    rw [hpx, ← hb0]
    simp
  · change (b.coord 1) (proj y) = 1
    rw [hpy, ← hb1]
    simp

/-- A pure 2-tensor `u ⊗ₜ v` over a field is nonzero iff both factors are nonzero. -/
theorem tmul_ne_zero_iff {u : U} {v : V} : u ⊗ₜ[K] v ≠ 0 ↔ u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun hu ↦ h (by simp [hu]), fun hv ↦ h (by simp [hv])⟩
  · rintro ⟨hu, hv⟩ hzero
    obtain ⟨f, hf⟩ := exists_dual_apply_eq_one (K := K) hu
    obtain ⟨g, hg⟩ := exists_dual_apply_eq_one (K := K) hv
    have h1 : contractPair f g (u ⊗ₜ[K] v) = 0 := by rw [hzero, map_zero]
    rw [contractPair_tmul, hf, hg, mul_one] at h1
    exact one_ne_zero h1

/-- A pure 3-tensor `a ⊗ₜ b ⊗ₜ c` over a field is nonzero iff all three factors are nonzero. -/
theorem tmul3_ne_zero_iff {a : U} {b : V} {c : W} :
    a ⊗ₜ[K] b ⊗ₜ[K] c ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  rw [tmul_ne_zero_iff, tmul_ne_zero_iff, and_assoc]

/-- Two equal nonzero pure 2-tensors over a field differ by inverse nonzero scalars. -/
theorem exists_smul_of_tmul_eq {u₁ u₂ : U} {v₁ v₂ : V}
    (h : u₁ ⊗ₜ[K] v₁ = u₂ ⊗ₜ[K] v₂) (h₁ : u₁ ⊗ₜ[K] v₁ ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  have ⟨hu₁, hv₁⟩ := tmul_ne_zero_iff.mp h₁
  obtain ⟨f, hf⟩ := exists_dual_apply_eq_one (K := K) hu₁
  obtain ⟨g, hg⟩ := exists_dual_apply_eq_one (K := K) hv₁
  have h1 : contractLeft f (u₁ ⊗ₜ[K] v₁) = contractLeft f (u₂ ⊗ₜ[K] v₂) := congrArg _ h
  have h2 : contractRight g (u₁ ⊗ₜ[K] v₁) = contractRight g (u₂ ⊗ₜ[K] v₂) := congrArg _ h
  have h3 : contractPair f g (u₁ ⊗ₜ[K] v₁) = contractPair f g (u₂ ⊗ₜ[K] v₂) := congrArg _ h
  simp only [contractLeft_tmul, contractRight_tmul, contractPair_tmul, hf, hg, one_smul,
    one_mul] at h1 h2 h3
  have hfu₂ : f u₂ ≠ 0 := fun h0 ↦ hv₁ (by rw [h1, h0, zero_smul])
  have hgv₂ : g v₂ ≠ 0 := fun h0 ↦ hu₁ (by rw [h2, h0, zero_smul])
  refine ⟨(g v₂)⁻¹, inv_ne_zero hgv₂, ?_, ?_⟩
  · rw [h2, inv_smul_smul₀ hgv₂]
  · rw [inv_inv]
    have hfg : f u₂ * g v₂ = 1 := h3.symm
    calc v₂ = (f u₂)⁻¹ • (f u₂ • v₂) := by rw [inv_smul_smul₀ hfu₂]
      _ = (f u₂)⁻¹ • v₁ := by rw [h1]
      _ = g v₂ • v₁ := by
        congr 1
        exact inv_eq_of_mul_eq_one_right hfg

/-- Two equal nonzero pure 3-tensors over a field differ by nonzero scalars whose product is `1`. -/
theorem exists_smul_of_tmul3_eq {a₁ a₂ : U} {b₁ b₂ : V} {c₁ c₂ : W}
    (h : a₁ ⊗ₜ[K] b₁ ⊗ₜ[K] c₁ = a₂ ⊗ₜ[K] b₂ ⊗ₜ[K] c₂) (h₁ : a₁ ⊗ₜ[K] b₁ ⊗ₜ[K] c₁ ≠ 0) :
    ∃ α β γ : K, α * β * γ = 1 ∧ a₂ = α • a₁ ∧ b₂ = β • b₁ ∧ c₂ = γ • c₁ := by
  obtain ⟨d, hd, hab, hc⟩ := exists_smul_of_tmul_eq h h₁
  have hab' : (d • a₁) ⊗ₜ[K] b₁ = a₂ ⊗ₜ[K] b₂ := by
    rw [← TensorProduct.smul_tmul', ← hab]
  have hab_ne : (d • a₁) ⊗ₜ[K] b₁ ≠ 0 := by
    rw [← TensorProduct.smul_tmul', smul_ne_zero_iff]
    exact ⟨hd, (tmul_ne_zero_iff.mp h₁).1⟩
  obtain ⟨e, he, ha, hb⟩ := exists_smul_of_tmul_eq hab' hab_ne
  refine ⟨e * d, e⁻¹, d⁻¹, ?_, ?_, hb, hc⟩
  · field_simp [hd, he]
  · rw [ha, smul_smul]

end Contractions

section RankOneAndRank

variable (K : Type*) [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A rank-one tensor in `U ⊗[K] V ⊗[K] W` is a nonzero pure tensor `a ⊗ₜ b ⊗ₜ c`
(Definition 1 of `arXiv:2212.01175`). -/
def IsRankOne (t : U ⊗[K] V ⊗[K] W) : Prop :=
  t ≠ 0 ∧ ∃ (a : U) (b : V) (c : W), t = a ⊗ₜ[K] b ⊗ₜ[K] c

/-- Characterization of `IsRankOne K t`. -/
theorem isRankOne_iff {t : U ⊗[K] V ⊗[K] W} :
    IsRankOne K t ↔ t ≠ 0 ∧ ∃ (a : U) (b : V) (c : W), t = a ⊗ₜ[K] b ⊗ₜ[K] c := Iff.rfl

/-- A rank-one tensor is nonzero. -/
theorem IsRankOne.ne_zero {t : U ⊗[K] V ⊗[K] W} (h : IsRankOne K t) : t ≠ 0 := h.1

/-- Every rank-one tensor factors as `a ⊗ₜ b ⊗ₜ c`. -/
theorem IsRankOne.exists_tmul {t : U ⊗[K] V ⊗[K] W} (h : IsRankOne K t) :
    ∃ (a : U) (b : V) (c : W), t = a ⊗ₜ[K] b ⊗ₜ[K] c := h.2

/-- A nonzero pure tensor `a ⊗ₜ b ⊗ₜ c` is rank-one. -/
theorem IsRankOne.of_tmul_ne_zero {a : U} {b : V} {c : W}
    (hne : a ⊗ₜ[K] b ⊗ₜ[K] c ≠ 0) : IsRankOne K (a ⊗ₜ[K] b ⊗ₜ[K] c) :=
  ⟨hne, a, b, c, rfl⟩

/-- A pure tensor `a ⊗ₜ b ⊗ₜ c` is rank-one iff all three factors are nonzero. -/
theorem isRankOne_tmul_iff {a : U} {b : V} {c : W} :
    IsRankOne K (a ⊗ₜ[K] b ⊗ₜ[K] c) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  constructor
  · intro h
    exact tmul3_ne_zero_iff.mp h.1
  · intro h
    exact ⟨tmul3_ne_zero_iff.mpr h, a, b, c, rfl⟩

/-- Scaling a rank-one tensor by a nonzero scalar preserves rank-one-ness. -/
theorem IsRankOne.smul {t : U ⊗[K] V ⊗[K] W} (ht : IsRankOne K t) {c : K} (hc : c ≠ 0) :
    IsRankOne K (c • t) := by
  rcases ht with ⟨hne, a, b, d, rfl⟩
  refine ⟨smul_ne_zero hc hne, c • a, b, d, ?_⟩
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']

/-- Every element of `U ⊗[K] V ⊗[K] W` can be written as a finite sum of rank-one tensors. -/
theorem exists_fin_sum_isRankOne (T : U ⊗[K] V ⊗[K] W) :
    ∃ (r : ℕ) (f : Fin r → U ⊗[K] V ⊗[K] W), (∀ i, IsRankOne K (f i)) ∧ ∑ i, f i = T := by
  have hpure : ∀ (x : U ⊗[K] V) (w : W),
      ∃ (r : ℕ) (f : Fin r → U ⊗[K] V ⊗[K] W),
        (∀ i, IsRankOne K (f i)) ∧ ∑ i, f i = x ⊗ₜ[K] w := by
    intro x w
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      by_cases h : u ⊗ₜ[K] v ⊗ₜ[K] w = 0
      · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp [h]⟩
      · exact ⟨1, fun _ ↦ u ⊗ₜ[K] v ⊗ₜ[K] w, fun _ ↦ ⟨h, u, v, w, rfl⟩, by simp⟩
    | add x₁ x₂ ih₁ ih₂ =>
      obtain ⟨r₁, f₁, hf₁, hs₁⟩ := ih₁
      obtain ⟨r₂, f₂, hf₂, hs₂⟩ := ih₂
      refine ⟨r₁ + r₂, Fin.append f₁ f₂, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [Fin.append_left] using hf₁ j
        · simpa [Fin.append_right] using hf₂ j
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right, hs₁, hs₂, TensorProduct.add_tmul]
  induction T using TensorProduct.inductionOn with
  | tmul x w =>
    exact hpure x w
  | add T₁ T₂ ih₁ ih₂ =>
    obtain ⟨r₁, f₁, hf₁, hs₁⟩ := ih₁
    obtain ⟨r₂, f₂, hf₂, hs₂⟩ := ih₂
    refine ⟨r₁ + r₂, Fin.append f₁ f₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using hf₁ j
      · simpa [Fin.append_right] using hf₂ j
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hs₁, hs₂]

/-- The tensor rank of `T : U ⊗[K] V ⊗[K] W` is the smallest `r : ℕ` such that `T` can be
written as a sum of `r` rank-one tensors (Definition 1 of `arXiv:2212.01175`). -/
noncomputable def tensorRank (T : U ⊗[K] V ⊗[K] W) : ℕ :=
  @Nat.find (fun r ↦ ∃ f : Fin r → U ⊗[K] V ⊗[K] W, (∀ i, IsRankOne K (f i)) ∧ ∑ i, f i = T)
    (Classical.decPred _) (exists_fin_sum_isRankOne K T)

/-- Characterization of `tensorRank K T ≤ r` in terms of sums of at most `r` rank-one tensors. -/
theorem tensorRank_le_iff {T : U ⊗[K] V ⊗[K] W} {r : ℕ} :
    tensorRank K T ≤ r ↔
      ∃ (k : ℕ), k ≤ r ∧ ∃ (f : Fin k → U ⊗[K] V ⊗[K] W),
        (∀ i, IsRankOne K (f i)) ∧ ∑ i, f i = T := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf, hsum⟩ :=
      @Nat.find_spec _ (Classical.decPred _) (exists_fin_sum_isRankOne K T)
    exact ⟨tensorRank K T, h, f, hf, hsum⟩
  · rintro ⟨k, hk, f, hf, hsum⟩
    exact (@Nat.find_min' _ (Classical.decPred _) (exists_fin_sum_isRankOne K T) k
      ⟨f, hf, hsum⟩).trans hk

/-- Any finite set of rank-one tensors summing to `T` upper-bounds `tensorRank K T`. -/
theorem tensorRank_le_card_of_finset_sum {S : Finset (U ⊗[K] V ⊗[K] W)} {T : U ⊗[K] V ⊗[K] W}
    (h1 : ∀ t ∈ S, IsRankOne K t) (hsum : ∑ t ∈ S, t = T) :
    tensorRank K T ≤ S.card := by
  rw [tensorRank_le_iff]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, le_rfl, fun i ↦ (e i).1, fun i ↦ h1 _ (e i).2, ?_⟩
  calc ∑ i : Fin S.card, (e i).1
      = ∑ x : S, (x : U ⊗[K] V ⊗[K] W) := Equiv.sum_comp e (fun x : S ↦ (x : U ⊗[K] V ⊗[K] W))
    _ = ∑ t ∈ S, t := Finset.sum_attach S (fun t ↦ t)
    _ = T := hsum

/-- A tensor has rank `0` iff it is zero. -/
@[simp]
theorem tensorRank_eq_zero_iff {T : U ⊗[K] V ⊗[K] W} :
    tensorRank K T = 0 ↔ T = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, f, _, hsum⟩ := (tensorRank_le_iff K).mp h.le
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [← hsum]
    simp
  · rintro rfl
    exact Nat.eq_zero_of_le_zero <|
      (tensorRank_le_iff K).mpr ⟨0, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- A tensor has rank `1` iff it is rank-one. -/
theorem tensorRank_eq_one_iff {T : U ⊗[K] V ⊗[K] W} :
    tensorRank K T = 1 ↔ IsRankOne K T := by
  constructor
  · intro h
    obtain ⟨k, hk, f, hf, hsum⟩ := (tensorRank_le_iff K).mp h.le
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have := (tensorRank_eq_zero_iff K).mpr hsum.symm
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    rw [← hsum, Fin.sum_univ_one]
    exact hf 0
  · intro h
    have hle : tensorRank K T ≤ 1 :=
      (tensorRank_le_iff K).mpr ⟨1, le_rfl, fun _ ↦ T, fun _ ↦ h, by simp⟩
    have hne : tensorRank K T ≠ 0 := by
      rw [ne_eq, tensorRank_eq_zero_iff]
      exact h.1
    omega

end RankOneAndRank

section CompletenessTheorems

variable {K : Type*} [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Scalar core of Lemma 1 (`lemma:1`): solves the 8 bilinear-trilinear coefficient equations
over any field `K`. -/
private lemma scalar_system_lemma1
    {α₁ α₂ α₁' α₂' β₁ β₂ β₁' β₂' γ₁ γ₂ γ₁' γ₂' : K}
    (h111 : α₁ * β₁ * γ₁ + α₁' * β₁' * γ₁' = 1)
    (h112 : α₁ * β₁ * γ₂ + α₁' * β₁' * γ₂' = 0)
    (h121 : α₁ * β₂ * γ₁ + α₁' * β₂' * γ₁' = 0)
    (h122 : α₁ * β₂ * γ₂ + α₁' * β₂' * γ₂' = 0)
    (h211 : α₂ * β₁ * γ₁ + α₂' * β₁' * γ₁' = 0)
    (h212 : α₂ * β₁ * γ₂ + α₂' * β₁' * γ₂' = 0)
    (h221 : α₂ * β₂ * γ₁ + α₂' * β₂' * γ₁' = 0)
    (h222 : α₂ * β₂ * γ₂ + α₂' * β₂' * γ₂' = 1) :
    (α₁ * β₁ * γ₁ = 1 ∧ α₂' * β₂' * γ₂' = 1 ∧
      α₂ = 0 ∧ β₂ = 0 ∧ γ₂ = 0 ∧ α₁' = 0 ∧ β₁' = 0 ∧ γ₁' = 0) ∨
    (α₂ * β₂ * γ₂ = 1 ∧ α₁' * β₁' * γ₁' = 1 ∧
      α₁ = 0 ∧ β₁ = 0 ∧ γ₁ = 0 ∧ α₂' = 0 ∧ β₂' = 0 ∧ γ₂' = 0) := by
  have hdet_ne : α₁ * α₂' - α₂ * α₁' ≠ 0 := by
    intro hdet
    have hB : (α₁ * α₂' - α₂ * α₁') * (β₂ * γ₂) = -α₁' := by
      linear_combination α₂' * h122 - α₁' * h222
    have hD : (α₁ * α₂' - α₂ * α₁') * (β₂' * γ₂') = α₁ := by
      linear_combination -α₂ * h122 + α₁ * h222
    rw [hdet, zero_mul] at hB hD
    have ha1' : α₁' = 0 := neg_eq_zero.mp hB.symm
    have ha1 : α₁ = 0 := hD.symm
    rw [ha1, ha1'] at h111
    simp at h111
  set Δ := α₁ * α₂' - α₂ * α₁' with hΔ
  have hM11 : Δ * (β₁ * γ₁) = α₂' := by linear_combination α₂' * h111 - α₁' * h211
  have hM12 : Δ * (β₁ * γ₂) = 0 := by linear_combination α₂' * h112 - α₁' * h212
  have hM21 : Δ * (β₂ * γ₁) = 0 := by linear_combination α₂' * h121 - α₁' * h221
  have hM22 : Δ * (β₂ * γ₂) = -α₁' := by linear_combination α₂' * h122 - α₁' * h222
  have hN11 : Δ * (β₁' * γ₁') = -α₂ := by linear_combination -α₂ * h111 + α₁ * h211
  have hN12 : Δ * (β₁' * γ₂') = 0 := by linear_combination -α₂ * h112 + α₁ * h212
  have hN21 : Δ * (β₂' * γ₁') = 0 := by linear_combination -α₂ * h121 + α₁ * h221
  have hN22 : Δ * (β₂' * γ₂') = α₁ := by linear_combination -α₂ * h122 + α₁ * h222
  have hprod1 : α₁' * α₂' = 0 := by
    have : -(α₁' * α₂') = 0 := by
      calc -(α₁' * α₂')
          = (Δ * (β₁ * γ₁)) * (Δ * (β₂ * γ₂)) - (Δ * (β₁ * γ₂)) * (Δ * (β₂ * γ₁)) := by
            rw [hM11, hM12, hM21, hM22]; ring
        _ = 0 := by ring
    exact neg_eq_zero.mp this
  have hprod2 : α₁ * α₂ = 0 := by
    have : -(α₁ * α₂) = 0 := by
      calc -(α₁ * α₂)
          = (Δ * (β₁' * γ₁')) * (Δ * (β₂' * γ₂')) - (Δ * (β₁' * γ₂')) * (Δ * (β₂' * γ₁')) := by
            rw [hN11, hN12, hN21, hN22]; ring
        _ = 0 := by ring
    exact neg_eq_zero.mp this
  rcases mul_eq_zero.mp hprod2 with ha1 | ha2
  · right
    have ha1'_ne : α₁' ≠ 0 := fun h0 ↦ hdet_ne (by rw [hΔ, ha1, h0]; ring)
    have ha2_ne : α₂ ≠ 0 := fun h0 ↦ hdet_ne (by rw [hΔ, ha1, h0]; ring)
    have ha2' : α₂' = 0 := (mul_eq_zero.mp hprod1).resolve_left ha1'_ne
    rw [ha1] at h111 h112 h121 h122
    rw [ha2'] at h211 h212 h221 h222
    simp only [zero_mul, zero_add, add_zero] at h111 h112 h121 h122 h211 h212 h221 h222
    have hβ₂ : β₂ ≠ 0 := fun h0 ↦ by simp [h0] at h222
    have hγ₂ : γ₂ ≠ 0 := fun h0 ↦ by simp [h0] at h222
    have hβ₁' : β₁' ≠ 0 := fun h0 ↦ by simp [h0] at h111
    have hγ₁' : γ₁' ≠ 0 := fun h0 ↦ by simp [h0] at h111
    have hβ₁ : β₁ = 0 := by
      have : (α₂ * γ₂) * β₁ = 0 := by linear_combination h212
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha2_ne hγ₂)
    have hγ₁ : γ₁ = 0 := by
      have : (α₂ * β₂) * γ₁ = 0 := by linear_combination h221
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha2_ne hβ₂)
    have hβ₂' : β₂' = 0 := by
      have : (α₁' * γ₁') * β₂' = 0 := by linear_combination h121
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha1'_ne hγ₁')
    have hγ₂' : γ₂' = 0 := by
      have : (α₁' * β₁') * γ₂' = 0 := by linear_combination h112
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha1'_ne hβ₁')
    exact ⟨h222, h111, ha1, hβ₁, hγ₁, ha2', hβ₂', hγ₂'⟩
  · left
    have ha1_ne : α₁ ≠ 0 := fun h0 ↦ hdet_ne (by rw [hΔ, ha2, h0]; ring)
    have ha2'_ne : α₂' ≠ 0 := fun h0 ↦ hdet_ne (by rw [hΔ, ha2, h0]; ring)
    have ha1' : α₁' = 0 := (mul_eq_zero.mp hprod1).resolve_right ha2'_ne
    rw [ha1'] at h111 h112 h121 h122
    rw [ha2] at h211 h212 h221 h222
    simp only [zero_mul, zero_add, add_zero] at h111 h112 h121 h122 h211 h212 h221 h222
    have hβ₁ : β₁ ≠ 0 := fun h0 ↦ by simp [h0] at h111
    have hγ₁ : γ₁ ≠ 0 := fun h0 ↦ by simp [h0] at h111
    have hβ₂' : β₂' ≠ 0 := fun h0 ↦ by simp [h0] at h222
    have hγ₂' : γ₂' ≠ 0 := fun h0 ↦ by simp [h0] at h222
    have hβ₂ : β₂ = 0 := by
      have : (α₁ * γ₁) * β₂ = 0 := by linear_combination h121
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha1_ne hγ₁)
    have hγ₂ : γ₂ = 0 := by
      have : (α₁ * β₁) * γ₂ = 0 := by linear_combination h112
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha1_ne hβ₁)
    have hβ₁' : β₁' = 0 := by
      have : (α₂' * γ₂') * β₁' = 0 := by linear_combination h212
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha2'_ne hγ₂')
    have hγ₁' : γ₁' = 0 := by
      have : (α₂' * β₂') * γ₁' = 0 := by linear_combination h221
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha2'_ne hβ₂')
    exact ⟨h111, h222, ha2, hβ₂, hγ₂, ha1', hβ₁', hγ₁'⟩

/-- Helper: recombine scalar multiples of the three factors of a pure 3-tensor. -/
private lemma smul_tmul3_eq_of_mul_eq_one {a b c : K} {u : U} {v : V} {w : W}
    (h : a * b * c = 1) :
    ((c * b) • u) ⊗ₜ[K] ((c * a) • v) ⊗ₜ[K] ((a * b) • w) = u ⊗ₜ[K] v ⊗ₜ[K] w := by
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_smul, smul_smul]
  have hsc : a * b * (c * a) * (c * b) = 1 := by
    calc a * b * (c * a) * (c * b) = (a * b * c) * (a * b * c) := by ring
      _ = 1 * 1 := by rw [h]
      _ = 1 := one_mul 1
  rw [hsc, one_smul]

/-- **Lemma 5** ( of `arXiv:2212.01175`):
If `A₁ ⊗ B₁ ⊗ Γ₁ + A₂ ⊗ B₂ ⊗ Γ₂ = A₃ ⊗ B₃ ⊗ Γ₃ + A₄ ⊗ B₄ ⊗ Γ₄` in `U ⊗[K] V ⊗[K] W` and
`dim ⟨A₁, A₂⟩ = dim ⟨B₁, B₂⟩ = dim ⟨Γ₁, Γ₂⟩ = 2`, then
`{A₁ ⊗ B₁ ⊗ Γ₁, A₂ ⊗ B₂ ⊗ Γ₂} = {A₃ ⊗ B₃ ⊗ Γ₃, A₄ ⊗ B₄ ⊗ Γ₄}`. -/
theorem eq_pair_of_sum_tprod_eq_of_finrank_eq_two
    {A₁ A₂ A₃ A₄ : U} {B₁ B₂ B₃ B₄ : V} {Γ₁ Γ₂ Γ₃ Γ₄ : W}
    (hsum : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ + A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ =
      A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃ + A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄)
    (hA : Module.finrank K (Submodule.span K ({A₁, A₂} : Set U)) = 2)
    (hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set V)) = 2)
    (hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set W)) = 2) :
    ({A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁, A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂} : Set (U ⊗[K] V ⊗[K] W)) =
      {A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃, A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄} := by
  obtain ⟨f₁, f₂, hf11, hf12, hf21, hf22⟩ :=
    exists_dual_pair_of_linearIndependent (finrank_span_pair_eq_two_iff.mp hA)
  obtain ⟨g₁, g₂, hg11, hg12, hg21, hg22⟩ :=
    exists_dual_pair_of_linearIndependent (finrank_span_pair_eq_two_iff.mp hB)
  obtain ⟨h₁, h₂, hh11, hh12, hh21, hh22⟩ :=
    exists_dual_pair_of_linearIndependent (finrank_span_pair_eq_two_iff.mp hΓ)
  have heval (f : U →ₗ[K] K) (g : V →ₗ[K] K) (h : W →ₗ[K] K) :
      f A₃ * g B₃ * h Γ₃ + f A₄ * g B₄ * h Γ₄ =
        f A₁ * g B₁ * h Γ₁ + f A₂ * g B₂ * h Γ₂ := by
    have := congrArg (contractTriple f g h) hsum.symm
    simpa only [map_add, contractTriple_tmul] using this
  have h111 : f₁ A₃ * g₁ B₃ * h₁ Γ₃ + f₁ A₄ * g₁ B₄ * h₁ Γ₄ = 1 := by
    simpa [hf11, hf12, hg11, hg12, hh11, hh12] using heval f₁ g₁ h₁
  have h112 : f₁ A₃ * g₁ B₃ * h₂ Γ₃ + f₁ A₄ * g₁ B₄ * h₂ Γ₄ = 0 := by
    simpa [hf11, hf12, hg11, hg12, hh21, hh22] using heval f₁ g₁ h₂
  have h121 : f₁ A₃ * g₂ B₃ * h₁ Γ₃ + f₁ A₄ * g₂ B₄ * h₁ Γ₄ = 0 := by
    simpa [hf11, hf12, hg21, hg22, hh11, hh12] using heval f₁ g₂ h₁
  have h122 : f₁ A₃ * g₂ B₃ * h₂ Γ₃ + f₁ A₄ * g₂ B₄ * h₂ Γ₄ = 0 := by
    simpa [hf11, hf12, hg21, hg22, hh21, hh22] using heval f₁ g₂ h₂
  have h211 : f₂ A₃ * g₁ B₃ * h₁ Γ₃ + f₂ A₄ * g₁ B₄ * h₁ Γ₄ = 0 := by
    simpa [hf21, hf22, hg11, hg12, hh11, hh12] using heval f₂ g₁ h₁
  have h212 : f₂ A₃ * g₁ B₃ * h₂ Γ₃ + f₂ A₄ * g₁ B₄ * h₂ Γ₄ = 0 := by
    simpa [hf21, hf22, hg11, hg12, hh21, hh22] using heval f₂ g₁ h₂
  have h221 : f₂ A₃ * g₂ B₃ * h₁ Γ₃ + f₂ A₄ * g₂ B₄ * h₁ Γ₄ = 0 := by
    simpa [hf21, hf22, hg21, hg22, hh11, hh12] using heval f₂ g₂ h₁
  have h222 : f₂ A₃ * g₂ B₃ * h₂ Γ₃ + f₂ A₄ * g₂ B₄ * h₂ Γ₄ = 1 := by
    simpa [hf21, hf22, hg21, hg22, hh21, hh22] using heval f₂ g₂ h₂
  let extU (g : V →ₗ[K] K) (h : W →ₗ[K] K) : U ⊗[K] V ⊗[K] W →ₗ[K] U :=
    (contractRight g).comp (contractRight h)
  let extV (f : U →ₗ[K] K) (h : W →ₗ[K] K) : U ⊗[K] V ⊗[K] W →ₗ[K] V :=
    (contractLeft f).comp (contractRight h)
  let extW (f : U →ₗ[K] K) (g : V →ₗ[K] K) : U ⊗[K] V ⊗[K] W →ₗ[K] W :=
    contractLeft (contractPair f g)
  have hextU (g : V →ₗ[K] K) (h : W →ₗ[K] K) (a : U) (b : V) (c : W) :
      extU g h (a ⊗ₜ[K] b ⊗ₜ[K] c) = (h c * g b) • a := by
    simp [extU, mul_smul]
  have hextV (f : U →ₗ[K] K) (h : W →ₗ[K] K) (a : U) (b : V) (c : W) :
      extV f h (a ⊗ₜ[K] b ⊗ₜ[K] c) = (h c * f a) • b := by
    simp [extV, mul_smul]
  have hextW (f : U →ₗ[K] K) (g : V →ₗ[K] K) (a : U) (b : V) (c : W) :
      extW f g (a ⊗ₜ[K] b ⊗ₜ[K] c) = (f a * g b) • c := by
    simp [extW]
  rcases scalar_system_lemma1 h111 h112 h121 h122 h211 h212 h221 h222 with
    ⟨hp1, hp2, hfa2, hgb2, hhc2, hfa1', hgb1', hhc1'⟩ |
    ⟨hp1, hp2, hfa1, hgb1, hhc1, hfa2', hgb2', hhc2'⟩
  · have hA3 : (h₁ Γ₃ * g₁ B₃) • A₃ = A₁ := by
      have := congrArg (extU g₁ h₁) hsum.symm
      simpa only [map_add, hextU, hg11, hg12, hh11, hh12, hgb1', hhc1',
        mul_zero, zero_smul, add_zero, mul_one, one_smul] using this
    have hB3 : (h₁ Γ₃ * f₁ A₃) • B₃ = B₁ := by
      have := congrArg (extV f₁ h₁) hsum.symm
      simpa only [map_add, hextV, hf11, hf12, hh11, hh12, hfa1', hhc1',
        mul_zero, zero_smul, add_zero, mul_one, one_smul] using this
    have hΓ3 : (f₁ A₃ * g₁ B₃) • Γ₃ = Γ₁ := by
      have := congrArg (extW f₁ g₁) hsum.symm
      simpa only [map_add, hextW, hf11, hf12, hg11, hg12, hfa1', hgb1',
        mul_zero, zero_smul, add_zero, mul_one, one_smul] using this
    have hA4 : (h₂ Γ₄ * g₂ B₄) • A₄ = A₂ := by
      have := congrArg (extU g₂ h₂) hsum.symm
      simpa only [map_add, hextU, hg21, hg22, hh21, hh22, hgb2, hhc2,
        mul_zero, zero_smul, zero_add, mul_one, one_smul] using this
    have hB4 : (h₂ Γ₄ * f₂ A₄) • B₄ = B₂ := by
      have := congrArg (extV f₂ h₂) hsum.symm
      simpa only [map_add, hextV, hf21, hf22, hh21, hh22, hfa2, hhc2,
        mul_zero, zero_smul, zero_add, mul_one, one_smul] using this
    have hΓ4 : (f₂ A₄ * g₂ B₄) • Γ₄ = Γ₂ := by
      have := congrArg (extW f₂ g₂) hsum.symm
      simpa only [map_add, hextW, hf21, hf22, hg21, hg22, hfa2, hgb2,
        mul_zero, zero_smul, zero_add, mul_one, one_smul] using this
    have hT1 : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ = A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃ := by
      rw [← hA3, ← hB3, ← hΓ3]
      exact smul_tmul3_eq_of_mul_eq_one hp1
    have hT2 : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ = A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄ := by
      rw [← hA4, ← hB4, ← hΓ4]
      exact smul_tmul3_eq_of_mul_eq_one hp2
    rw [hT1, hT2]
  · have hA4 : (h₁ Γ₄ * g₁ B₄) • A₄ = A₁ := by
      have := congrArg (extU g₁ h₁) hsum.symm
      simpa only [map_add, hextU, hg11, hg12, hh11, hh12, hgb1, hhc1,
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hB4 : (h₁ Γ₄ * f₁ A₄) • B₄ = B₁ := by
      have := congrArg (extV f₁ h₁) hsum.symm
      simpa only [map_add, hextV, hf11, hf12, hh11, hh12, hfa1, hhc1,
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hΓ4 : (f₁ A₄ * g₁ B₄) • Γ₄ = Γ₁ := by
      have := congrArg (extW f₁ g₁) hsum.symm
      simpa only [map_add, hextW, hf11, hf12, hg11, hg12, hfa1, hgb1,
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hA3 : (h₂ Γ₃ * g₂ B₃) • A₃ = A₂ := by
      have := congrArg (extU g₂ h₂) hsum.symm
      simpa only [map_add, hextU, hg21, hg22, hh21, hh22, hgb2', hhc2',
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hB3 : (h₂ Γ₃ * f₂ A₃) • B₃ = B₂ := by
      have := congrArg (extV f₂ h₂) hsum.symm
      simpa only [map_add, hextV, hf21, hf22, hh21, hh22, hfa2', hhc2',
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hΓ3 : (f₂ A₃ * g₂ B₃) • Γ₃ = Γ₂ := by
      have := congrArg (extW f₂ g₂) hsum.symm
      simpa only [map_add, hextW, hf21, hf22, hg21, hg22, hfa2', hgb2',
        mul_zero, zero_smul, zero_add, add_zero, mul_one, one_smul] using this
    have hT1 : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ = A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄ := by
      rw [← hA4, ← hB4, ← hΓ4]
      exact smul_tmul3_eq_of_mul_eq_one hp2
    have hT2 : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ = A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃ := by
      rw [← hA3, ← hB3, ← hΓ3]
      exact smul_tmul3_eq_of_mul_eq_one hp1
    rw [hT1, hT2, Set.pair_comm]

/-- Helper: if `S₁ ≤ S₂` are subspaces with `finrank S₁ = 2` and `S₂` is spanned by two vectors,
then `S₁ = S₂`. -/
private lemma eq_of_le_span_pair_of_finrank_eq_two {S₁ : Submodule K U} {x y : U}
    (hle : S₁ ≤ Submodule.span K ({x, y} : Set U))
    (h1 : Module.finrank K S₁ = 2) :
    S₁ = Submodule.span K ({x, y} : Set U) := by
  classical
  have : FiniteDimensional K (Submodule.span K ({x, y} : Set U)) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have h2 : Module.finrank K (Submodule.span K ({x, y} : Set U)) ≤ 2 := by
    calc Module.finrank K (Submodule.span K ({x, y} : Set U))
        ≤ ({x, y} : Set U).toFinset.card := finrank_span_le_card ({x, y} : Set U)
      _ ≤ 2 := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using Finset.card_insert_le x {y}
  have hge : 2 ≤ Module.finrank K (Submodule.span K ({x, y} : Set U)) := by
    rw [← h1]
    exact Submodule.finrank_mono hle
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Lemma 6** ( of `arXiv:2212.01175`, generalized without redundant
`Γ₃, Γ₄ ≠ 0` assumptions):
If `B₁ ⊗ Γ₁ + B₂ ⊗ Γ₂ = B₃ ⊗ Γ₃ + B₄ ⊗ Γ₄` in `U ⊗[K] V` with
`dim ⟨B₁, B₂⟩ = dim ⟨Γ₁, Γ₂⟩ = 2`, then `⟨B₁, B₂⟩ = ⟨B₃, B₄⟩` and `⟨Γ₁, Γ₂⟩ = ⟨Γ₃, Γ₄⟩`. -/
theorem span_eq_of_sum_tmul_eq
    {B₁ B₂ B₃ B₄ : U} {Γ₁ Γ₂ Γ₃ Γ₄ : V}
    (hsum : B₁ ⊗ₜ[K] Γ₁ + B₂ ⊗ₜ[K] Γ₂ = B₃ ⊗ₜ[K] Γ₃ + B₄ ⊗ₜ[K] Γ₄)
    (hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set U)) = 2)
    (hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set V)) = 2) :
    Submodule.span K ({B₁, B₂} : Set U) = Submodule.span K ({B₃, B₄} : Set U) ∧
      Submodule.span K ({Γ₁, Γ₂} : Set V) = Submodule.span K ({Γ₃, Γ₄} : Set V) := by
  obtain ⟨f₁, f₂, hf11, hf12, hf21, hf22⟩ :=
    exists_dual_pair_of_linearIndependent (finrank_span_pair_eq_two_iff.mp hB)
  obtain ⟨g₁, g₂, hg11, hg12, hg21, hg22⟩ :=
    exists_dual_pair_of_linearIndependent (finrank_span_pair_eq_two_iff.mp hΓ)
  have hB1 : B₁ ∈ Submodule.span K ({B₃, B₄} : Set U) := by
    have := congrArg (contractRight g₁) hsum
    simp only [map_add, contractRight_tmul, hg11, hg12, one_smul, zero_smul, add_zero] at this
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hB2 : B₂ ∈ Submodule.span K ({B₃, B₄} : Set U) := by
    have := congrArg (contractRight g₂) hsum
    simp only [map_add, contractRight_tmul, hg21, hg22, one_smul, zero_smul, zero_add] at this
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hΓ1 : Γ₁ ∈ Submodule.span K ({Γ₃, Γ₄} : Set V) := by
    have := congrArg (contractLeft f₁) hsum
    simp only [map_add, contractLeft_tmul, hf11, hf12, one_smul, zero_smul, add_zero] at this
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hΓ2 : Γ₂ ∈ Submodule.span K ({Γ₃, Γ₄} : Set V) := by
    have := congrArg (contractLeft f₂) hsum
    simp only [map_add, contractLeft_tmul, hf21, hf22, one_smul, zero_smul, zero_add] at this
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hBle : Submodule.span K ({B₁, B₂} : Set U) ≤ Submodule.span K ({B₃, B₄} : Set U) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hB1
    · exact hB2
  have hΓle : Submodule.span K ({Γ₁, Γ₂} : Set V) ≤ Submodule.span K ({Γ₃, Γ₄} : Set V) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hΓ1
    · exact hΓ2
  exact ⟨eq_of_le_span_pair_of_finrank_eq_two hBle hB,
    eq_of_le_span_pair_of_finrank_eq_two hΓle hΓ⟩

/-- Under the hypotheses of Lemma 6, all four vectors `B₃, B₄, Γ₃, Γ₄` are
automatically nonzero. -/
theorem ne_zero_of_sum_tmul_eq
    {B₁ B₂ B₃ B₄ : U} {Γ₁ Γ₂ Γ₃ Γ₄ : V}
    (hsum : B₁ ⊗ₜ[K] Γ₁ + B₂ ⊗ₜ[K] Γ₂ = B₃ ⊗ₜ[K] Γ₃ + B₄ ⊗ₜ[K] Γ₄)
    (hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set U)) = 2)
    (hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set V)) = 2) :
    B₃ ≠ 0 ∧ B₄ ≠ 0 ∧ Γ₃ ≠ 0 ∧ Γ₄ ≠ 0 := by
  obtain ⟨hBeq, hΓeq⟩ := span_eq_of_sum_tmul_eq hsum hB hΓ
  have hB34 : LinearIndependent K ![B₃, B₄] :=
    finrank_span_pair_eq_two_iff.mp (hBeq ▸ hB)
  have hΓ34 : LinearIndependent K ![Γ₃, Γ₄] :=
    finrank_span_pair_eq_two_iff.mp (hΓeq ▸ hΓ)
  exact ⟨hB34.ne_zero 0, hB34.ne_zero 1, hΓ34.ne_zero 0, hΓ34.ne_zero 1⟩

/-- Scaling the two generators of a 2-vector span by nonzero scalars preserves the span. -/
private lemma span_pair_smul_eq {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x y : V) :
    Submodule.span K ({c₁ • x, c₂ • y} : Set V) = Submodule.span K ({x, y} : Set V) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro u (rfl | rfl)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro u (rfl | rfl)
    · have hm : c₁⁻¹ • (c₁ • u) ∈ Submodule.span K ({c₁ • u, c₂ • y} : Set V) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      rwa [inv_smul_smul₀ hc₁] at hm
    · have hm : c₂⁻¹ • (c₂ • u) ∈ Submodule.span K ({c₁ • x, c₂ • u} : Set V) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      rwa [inv_smul_smul₀ hc₂] at hm

/-- **Theorem 7** ( of `arXiv:2212.01175`):
If `A₁ ⊗ B₁ ⊗ Γ₁ + A₂ ⊗ B₂ ⊗ Γ₂ = A₃ ⊗ B₃ ⊗ Γ₃ + A₄ ⊗ B₄ ⊗ Γ₄` in `U ⊗[K] V ⊗[K] W` with
`A₁, A₂ ≠ 0`, `dim ⟨B₁, B₂⟩ = dim ⟨Γ₁, Γ₂⟩ = 2`, and `{T₁, T₂} ≠ {T₃, T₄}`, then
1. `dim ⟨A₁, A₂, A₃, A₄⟩ = 1`,
2. `⟨B₁, B₂⟩ = ⟨B₃, B₄⟩`, and
3. `⟨Γ₁, Γ₂⟩ = ⟨Γ₃, Γ₄⟩`.

(This strictly generalizes the paper's statement by omitting the redundant hypotheses
`A₃, A₄, B₁, B₂, B₃, B₄, Γ₁, Γ₂, Γ₃, Γ₄ ≠ 0`, all of which follow automatically.) -/
theorem two_tensor_replacement_structure
    {A₁ A₂ A₃ A₄ : U} {B₁ B₂ B₃ B₄ : V} {Γ₁ Γ₂ Γ₃ Γ₄ : W}
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (hsum : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ + A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ =
      A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃ + A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄)
    (hB : Module.finrank K (Submodule.span K ({B₁, B₂} : Set V)) = 2)
    (hΓ : Module.finrank K (Submodule.span K ({Γ₁, Γ₂} : Set W)) = 2)
    (hne : ({A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁, A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂} : Set (U ⊗[K] V ⊗[K] W)) ≠
      {A₃ ⊗ₜ[K] B₃ ⊗ₜ[K] Γ₃, A₄ ⊗ₜ[K] B₄ ⊗ₜ[K] Γ₄}) :
    Module.finrank K (Submodule.span K ({A₁, A₂, A₃, A₄} : Set U)) = 1 ∧
      Submodule.span K ({B₁, B₂} : Set V) = Submodule.span K ({B₃, B₄} : Set V) ∧
      Submodule.span K ({Γ₁, Γ₂} : Set W) = Submodule.span K ({Γ₃, Γ₄} : Set W) := by
  -- Step 1: A₁ and A₂ must be linearly dependent by Lemma 1.
  have hAdep : ¬ LinearIndependent K ![A₁, A₂] := fun hli ↦
    hne (eq_pair_of_sum_tprod_eq_of_finrank_eq_two hsum
      (finrank_span_pair_eq_two_iff.mpr hli) hB hΓ)
  obtain ⟨α, hα, hA2_eq⟩ := exists_smul_of_not_linearIndependent_pair hA₁ hA₂ hAdep
  -- Step 2: Reassociate to U ⊗[K] (V ⊗[K] W).
  let assoc : U ⊗[K] V ⊗[K] W ≃ₗ[K] U ⊗[K] (V ⊗[K] W) := TensorProduct.assoc K U V W
  have hsum_assoc : A₁ ⊗ₜ[K] (B₁ ⊗ₜ[K] Γ₁ + (α • B₂) ⊗ₜ[K] Γ₂) =
      A₃ ⊗ₜ[K] (B₃ ⊗ₜ[K] Γ₃) + A₄ ⊗ₜ[K] (B₄ ⊗ₜ[K] Γ₄) := by
    have h := congrArg assoc hsum
    simp only [map_add, assoc, TensorProduct.assoc_tmul] at h
    rw [hA2_eq, TensorProduct.smul_tmul, ← TensorProduct.tmul_add,
      TensorProduct.smul_tmul'] at h
    exact h
  -- Step 3: Contract U with a functional φ(A₁) = 1 and apply Lemma 2.
  have hBspanL : Submodule.span K ({B₁, α • B₂} : Set V) =
      Submodule.span K ({B₁, B₂} : Set V) := by
    simpa only [one_smul] using span_pair_smul_eq (one_ne_zero (α := K)) hα B₁ B₂
  have hB' : Module.finrank K (Submodule.span K ({B₁, α • B₂} : Set V)) = 2 := by
    rw [hBspanL, hB]
  obtain ⟨φ, hφ⟩ := exists_dual_apply_eq_one (K := K) hA₁
  have hBC_sum : B₁ ⊗ₜ[K] Γ₁ + (α • B₂) ⊗ₜ[K] Γ₂ =
      (φ A₃ • B₃) ⊗ₜ[K] Γ₃ + (φ A₄ • B₄) ⊗ₜ[K] Γ₄ := by
    have := congrArg (contractLeft φ) hsum_assoc
    simp only [map_add, contractLeft_tmul, hφ, one_smul, TensorProduct.smul_tmul'] at this
    exact this
  have ⟨hφB₃_ne, hφB₄_ne, _, _⟩ := ne_zero_of_sum_tmul_eq hBC_sum hB' hΓ
  have hφA₃ : φ A₃ ≠ 0 := fun h0 ↦ hφB₃_ne (by simp [h0])
  have hφA₄ : φ A₄ ≠ 0 := fun h0 ↦ hφB₄_ne (by simp [h0])
  have ⟨hBspan', hΓspan⟩ := span_eq_of_sum_tmul_eq hBC_sum hB' hΓ
  have hB34_li : LinearIndependent K ![φ A₃ • B₃, φ A₄ • B₄] :=
    finrank_span_pair_eq_two_iff.mp (hBspan' ▸ hB')
  have hΓ34_li : LinearIndependent K ![Γ₃, Γ₄] :=
    finrank_span_pair_eq_two_iff.mp (hΓspan ▸ hΓ)
  -- Step 4: Show B₃ ⊗ Γ₃ and B₄ ⊗ Γ₄ are linearly independent and deduce A₃, A₄ ∈ K • A₁.
  have hBC_indep : LinearIndependent K ![B₃ ⊗ₜ[K] Γ₃, B₄ ⊗ₜ[K] Γ₄] := by
    obtain ⟨g₁, g₂, hg11, hg12, hg21, hg22⟩ := exists_dual_pair_of_linearIndependent hB34_li
    obtain ⟨h₁, h₂, hh11, hh12, hh21, hh22⟩ := exists_dual_pair_of_linearIndependent hΓ34_li
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    fin_cases i
    · have := congrArg (contractPair g₁ h₁) hc
      simp only [map_add, map_smul, map_zero, contractPair_tmul, smul_eq_mul, hh11, hh12,
        mul_one, mul_zero, add_zero] at this
      have hg1B3 : g₁ B₃ ≠ 0 := fun h0 ↦ by
        have : g₁ (φ A₃ • B₃) = 0 := by rw [map_smul, h0, smul_zero]
        rw [hg11] at this
        exact one_ne_zero this
      exact (mul_eq_zero.mp this).resolve_right hg1B3
    · have := congrArg (contractPair g₂ h₂) hc
      simp only [map_add, map_smul, map_zero, contractPair_tmul, smul_eq_mul, hh21, hh22,
        mul_one, mul_zero, zero_add] at this
      have hg2B4 : g₂ B₄ ≠ 0 := fun h0 ↦ by
        have : g₂ (φ A₄ • B₄) = 0 := by rw [map_smul, h0, smul_zero]
        rw [hg22] at this
        exact one_ne_zero this
      exact (mul_eq_zero.mp this).resolve_right hg2B4
  obtain ⟨ψ₁, ψ₂, hψ11, hψ12, hψ21, hψ22⟩ := exists_dual_pair_of_linearIndependent hBC_indep
  have hA3_mem : A₃ ∈ Submodule.span K ({A₁} : Set U) := by
    have := congrArg (contractRight ψ₁) hsum_assoc
    simp only [map_add, contractRight_tmul, hψ11, hψ12, one_smul, zero_smul, add_zero] at this
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hA4_mem : A₄ ∈ Submodule.span K ({A₁} : Set U) := by
    have := congrArg (contractRight ψ₂) hsum_assoc
    simp only [map_add, contractRight_tmul, hψ21, hψ22, one_smul, zero_smul, zero_add] at this
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hAspan : Submodule.span K ({A₁, A₂, A₃, A₄} : Set U) = Submodule.span K ({A₁} : Set U) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl | rfl)
      · exact Submodule.subset_span rfl
      · rw [hA2_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact hA3_mem
      · exact hA4_mem
    · exact Submodule.span_mono (by simp)
  have hAdim : Module.finrank K (Submodule.span K ({A₁, A₂, A₃, A₄} : Set U)) = 1 := by
    rw [hAspan, finrank_span_singleton hA₁]
  -- Step 5: Remove nonzero scalars from ⟨B₁, α • B₂⟩ = ⟨φ A₃ • B₃, φ A₄ • B₄⟩.
  have hBspanR : Submodule.span K ({φ A₃ • B₃, φ A₄ • B₄} : Set V) =
      Submodule.span K ({B₃, B₄} : Set V) :=
    span_pair_smul_eq hφA₃ hφA₄ B₃ B₄
  exact ⟨hAdim, by rw [← hBspanL, hBspan', hBspanR], hΓspan⟩

end CompletenessTheorems

end Papers.arxiv_2212_01175
