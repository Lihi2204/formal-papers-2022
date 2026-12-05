module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2201_07113.DualParity

/-!
# Non-Degenerate Sign-Set Subspaces, Orthogonal Cosets, and Dual Sizes

This module formalizes non-degenerate subspaces, orthogonal coset decompositions of $B_\pm(f^*)$,
and dual sign-set cardinalities from Section 2 (`\label{matback}`) of Rumi Melih Pelen, *Three
Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- Non-degenerate subspaces $W \le V$ (`IsNonDegenerateSubspace`) and direct-sum decompositions
  $V = W \oplus W^\perp$.
- Orthogonal coset decompositions of $B_+(f^*)$ and $B_-(f^*)$ and constancy of $f$ on cosets
  (`dual_posSet_negSet_coset_decomp`).
- Cardinality formulas $|B_\pm(f^*)| = p^r$ (`card_dual_posSet_or_negSet_of_nondegenerate`).

## Main declarations

- `IsNonDegenerateSubspace`, `isCompl_orthogonal_of_nondegenerate`,
  `existsUnique_add_orthogonal_of_nondegenerate`: non-degenerate subspaces and $V = W \oplus
  W^\perp$.
- `dual_posSet_negSet_coset_decomp`: coset decomposition of $B_\pm(f^*)$ and constancy of $f$ on
  orthogonal cosets.
- `card_dual_posSet_or_negSet_of_nondegenerate`: dual sign-set size $|B_\pm(f^*)| = p^{\dim W}$.

## Source correspondence

- Section 2 (`\label{matback}`): `IsNonDegenerateSubspace` (`main.tex:366-368`),
  `existsUnique_add_orthogonal_of_nondegenerate` (`main.tex:369`),
  `dual_posSet_negSet_coset_decomp` (Lemma `\ref{sonn}`, Cases `\label{wd++}`, `\label{wd+-}`,
  `\label{wd-+}`, `\label{wd--}`), and `card_dual_posSet_or_negSet_of_nondegenerate` (Proposition
  `\ref{dualsize}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction
open scoped BigOperators

section NonDegenerateSubspaces

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- A subspace $W \le V$ is **non-degenerate** with respect to a bilinear form $B$ if the
restricted form $B|_W$ is nondegenerate:
$\{x \in W \mid \forall y \in W,\, B(x, y) = 0\} = \{0\}$. -/
def IsNonDegenerateSubspace (B : LinearMap.BilinForm (ZMod p) V) (W : Submodule (ZMod p) V) :
    Prop :=
  (B.restrict W).Nondegenerate

/-- Definitional unfolding of `IsNonDegenerateSubspace`. -/
lemma isNonDegenerateSubspace_def (B : LinearMap.BilinForm (ZMod p) V)
    (W : Submodule (ZMod p) V) :
    IsNonDegenerateSubspace B W = (B.restrict W).Nondegenerate :=
  rfl

/-- Elementwise characterization of `IsNonDegenerateSubspace` for reflexive bilinear forms. -/
lemma isNonDegenerateSubspace_iff {B : LinearMap.BilinForm (ZMod p) V} (hB_refl : B.IsRefl)
    {W : Submodule (ZMod p) V} :
    IsNonDegenerateSubspace B W ↔ ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0 := by
  refine ⟨fun h x hx hortho ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · exact congrArg Subtype.val (h.1 ⟨x, hx⟩ fun ⟨y, hy⟩ ↦ hortho y hy)
  · rintro ⟨x, hx⟩ hortho
    exact Subtype.ext (h x hx fun y hy ↦ hortho ⟨y, hy⟩)
  · rintro ⟨y, hy⟩ hortho
    exact Subtype.ext (h y hy fun x hx ↦ hB_refl x y (hortho ⟨x, hx⟩))

/-- Direct-sum decomposition $V = W \oplus W^\perp$ for a non-degenerate subspace $W$ with respect
to a reflexive bilinear form $B$. -/
theorem isCompl_orthogonal_of_nondegenerate [Fact p.Prime] [FiniteDimensional (ZMod p) V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_refl : B.IsRefl) {W : Submodule (ZMod p) V}
    (hW : IsNonDegenerateSubspace B W) :
    IsCompl W (B.orthogonal W) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB_refl hW

/-- Dimension identity $\dim W + \dim W^\perp = \dim V$ when $B$ is nondegenerate on $V$. -/
theorem finrank_add_finrank_orthogonal_of_nondegenerate [Fact p.Prime]
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_nd : B.Nondegenerate) (W : Submodule (ZMod p) V) :
    Module.finrank (ZMod p) W + Module.finrank (ZMod p) (B.orthogonal W) =
      Module.finrank (ZMod p) V := by
  rw [LinearMap.BilinForm.finrank_orthogonal hB_nd W]
  exact Nat.add_sub_of_le (Submodule.finrank_le W)

/-- Every element $\alpha \in V$ decomposes uniquely as $\alpha = u + v$ with $u \in W$ and
$v \in W^\perp$ when $W$ is non-degenerate. -/
theorem existsUnique_add_orthogonal_of_nondegenerate [Fact p.Prime] [FiniteDimensional (ZMod p) V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_refl : B.IsRefl) {W : Submodule (ZMod p) V}
    (hW : IsNonDegenerateSubspace B W) (α : V) :
    ∃! uv : W × B.orthogonal W, (uv.1 : V) + (uv.2 : V) = α := by
  have hcompl := isCompl_orthogonal_of_nondegenerate hB_refl hW
  have hmem : α ∈ W ⊔ B.orthogonal W := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv, ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ huv'
  have hsub : u - u' = v' - v := by
    have h1 : u + v = u' + v' := huv.trans huv'.symm
    exact sub_eq_sub_iff_add_eq_add.mpr (h1.trans (add_comm u' v'))
  have hmem_inf : u - u' ∈ W ⊓ B.orthogonal W :=
    ⟨W.sub_mem hu hu', hsub ▸ (B.orthogonal W).sub_mem hv' hv⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
  have hu_eq : u' = u := (sub_eq_zero.mp hmem_inf).symm
  have hv_eq : v' = v := sub_eq_zero.mp (hsub.symm.trans hmem_inf)
  ext <;> simp [hu_eq, hv_eq]

/-- Product of two non-degenerate subspaces is non-degenerate under `B₁.prod B₂`. -/
lemma isNonDegenerateSubspace_prod {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₁_symm : B₁.IsSymm) (hB₂_symm : B₂.IsSymm)
    {W₁ : Submodule (ZMod p) V₁} {W₂ : Submodule (ZMod p) V₂}
    (hW₁ : IsNonDegenerateSubspace B₁ W₁) (hW₂ : IsNonDegenerateSubspace B₂ W₂) :
    IsNonDegenerateSubspace (B₁.prod B₂) (W₁.prod W₂) := by
  have hprod_symm : (B₁.prod B₂).IsSymm := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_⟩
    simp only [LinearMap.BilinForm.prod_apply, hB₁_symm.eq x₁ y₁, hB₂_symm.eq x₂ y₂]
  rw [isNonDegenerateSubspace_iff hprod_symm.isRefl]
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ hortho
  ext
  · refine (isNonDegenerateSubspace_iff hB₁_symm.isRefl).mp hW₁ x₁ hx₁ fun y₁ hy₁ ↦ ?_
    simpa using hortho (y₁, 0) ⟨hy₁, W₂.zero_mem⟩
  · refine (isNonDegenerateSubspace_iff hB₂_symm.isRefl).mp hW₂ x₂ hx₂ fun y₂ hy₂ ↦ ?_
    simpa using hortho (0, y₂) ⟨W₁.zero_mem, hy₂⟩

/-- The full space `⊤` is non-degenerate whenever $B$ is nondegenerate. -/
lemma isNonDegenerateSubspace_univ {B : LinearMap.BilinForm (ZMod p) V}
    (hB_refl : B.IsRefl) (hB_nd : B.Nondegenerate) :
    IsNonDegenerateSubspace B ⊤ := by
  rw [isNonDegenerateSubspace_iff hB_refl]
  intro x _ hx
  exact hB_nd.1 x fun y ↦ hx y trivial

/-- The trivial subspace `⊥` is non-degenerate. -/
lemma isNonDegenerateSubspace_bot (B : LinearMap.BilinForm (ZMod p) V) :
    IsNonDegenerateSubspace B ⊥ := by
  refine ⟨fun ⟨x, hx⟩ _ ↦ Subtype.ext ?_, fun ⟨y, hy⟩ _ ↦ Subtype.ext ?_⟩
  · exact (Submodule.mem_bot (ZMod p)).mp hx
  · exact (Submodule.mem_bot (ZMod p)).mp hy

/-- Coset decomposition of $B_+(f^*)$ and $B_-(f^*)$ and constancy of $f$ on orthogonal cosets
when $B_+(f)$ or $B_-(f)$ is a non-degenerate subspace. -/
theorem dual_posSet_negSet_coset_decomp [Fact p.Prime] (hp2 : p ≠ 2) [Fintype V]
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod p}
    (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x)) :
    (∀ W : Submodule (ZMod p) V, (W : Set V) = paryBentPosSet B f →
      IsNonDegenerateSubspace B W →
      let I₀_pos := paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f)
      let I₀_neg := paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f)
      Disjoint I₀_pos I₀_neg ∧ I₀_pos ∪ I₀_neg = paryBentPosSet B f ∧
      (paryBentPosSet B (paryBentDual B f) =
        ⋃ u ∈ I₀_pos, {x : V | ∃ v ∈ B.orthogonal W, x = u + v}) ∧
      (paryBentNegSet B (paryBentDual B f) =
        ⋃ u ∈ I₀_neg, {x : V | ∃ v ∈ B.orthogonal W, x = u + v}) ∧
      (p ^ Module.finrank (ZMod p) V % 4 = 1 →
        ∀ u ∈ I₀_pos, ∀ v ∈ B.orthogonal W, f (u + v) = f u) ∧
      (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
        ∀ u ∈ I₀_neg, ∀ v ∈ B.orthogonal W, f (u + v) = f u)) ∧
    (∀ W : Submodule (ZMod p) V, (W : Set V) = paryBentNegSet B f →
      IsNonDegenerateSubspace B W →
      let I₁_pos := paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f)
      let I₁_neg := paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f)
      Disjoint I₁_pos I₁_neg ∧ I₁_pos ∪ I₁_neg = paryBentNegSet B f ∧
      (paryBentPosSet B (paryBentDual B f) =
        ⋃ u ∈ I₁_pos, {x : V | ∃ v ∈ B.orthogonal W, x = u + v}) ∧
      (paryBentNegSet B (paryBentDual B f) =
        ⋃ u ∈ I₁_neg, {x : V | ∃ v ∈ B.orthogonal W, x = u + v}) ∧
      (p ^ Module.finrank (ZMod p) V % 4 = 1 →
        ∀ u ∈ I₁_neg, ∀ v ∈ B.orthogonal W, f (u + v) = f u) ∧
      (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
        ∀ u ∈ I₁_pos, ∀ v ∈ B.orthogonal W, f (u + v) = f u)) := by
  classical
  have hp : p.Prime := Fact.out
  have hdual_even := (paryBentDual_neg_and_zero_of_even hp2 hf.1 rfl heven).1
  have htype_shift (y : V) :
      paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true ↔
        y ∈ paryBentPosSet B (paryBentDual B f) := by
    have hwalsh :
        paryWalshTransform B (fun x ↦ paryBentDual B f x + B x y) 0 =
          paryWalshTransform B (paryBentDual B f) y := by
      rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Equiv.neg_apply, ← hdual_even x, map_neg, LinearMap.neg_apply, map_zero,
        LinearMap.zero_apply, hB_symm.eq y x]
      congr 1
      ring
    have hbent : IsPAryBent B (fun x ↦ paryBentDual B f x + B x y) :=
      isPAryBent_add_bilin hB_symm hf.2 y
    rw [paryBentSign_dual_add_bilin_iff_typePlus hB_symm hf y,
      isBentTypePlus_iff_walsh hp2, mem_paryBentPosSet_iff_walsh hp2 hf.2 y]
    refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ⟨hbent, ?_⟩⟩
    · have heq : paryWalshTransform B (paryBentDual B f) y =
          (if true then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B (fun x ↦ paryBentDual B f x + B x y) 0) := by
        simpa using hwalsh.symm.trans hw
      have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
      simpa [hd] using hwalsh.symm.trans hw
    · have heq : paryWalshTransform B (fun x ↦ paryBentDual B f x + B x y) 0 =
          (if true then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B (paryBentDual B f) y) := by
        simpa using hwalsh.trans hw
      have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
      simpa [hd] using hwalsh.trans hw
  have hS0_clean (y : V) :
      bentPosCharSum B f y =
        if p ^ Module.finrank (ZMod p) V % 4 = 1 then
          (if y ∈ paryBentPosSet B (paryBentDual B f) then
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
              pRootOfUnityZMod p (f y)
          else 0)
        else
          (if y ∈ paryBentPosSet B (paryBentDual B f) then 0
          else
            -Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
              pRootOfUnityZMod p (f y)) := by
    rw [bentPosCharSum_eq hp2 hB_symm hB_nd hf y]
    by_cases hmod : p ^ Module.finrank (ZMod p) V % 4 = 1 <;>
      by_cases hy : y ∈ paryBentPosSet B (paryBentDual B f)
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true :=
        (htype_shift y).mpr hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = false := by
        cases hs : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0
        · rfl
        · exact absurd ((htype_shift y).mp hs) hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true :=
        (htype_shift y).mpr hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = false := by
        cases hs : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0
        · rfl
        · exact absurd ((htype_shift y).mp hs) hy
      simp [hmod, hy, hy']
  have hS1_clean (y : V) :
      bentNegCharSum B f y =
        if p ^ Module.finrank (ZMod p) V % 4 = 1 then
          (if y ∈ paryBentPosSet B (paryBentDual B f) then 0
          else
            -Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
              pRootOfUnityZMod p (f y))
        else
          (if y ∈ paryBentPosSet B (paryBentDual B f) then
            Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
              pRootOfUnityZMod p (f y)
          else 0) := by
    rw [bentNegCharSum_eq hp2 hB_symm hB_nd hf y]
    by_cases hmod : p ^ Module.finrank (ZMod p) V % 4 = 1 <;>
      by_cases hy : y ∈ paryBentPosSet B (paryBentDual B f)
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true :=
        (htype_shift y).mpr hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = false := by
        cases hs : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0
        · rfl
        · exact absurd ((htype_shift y).mp hs) hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true :=
        (htype_shift y).mpr hy
      simp [hmod, hy, hy']
    · have hy' : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = false := by
        cases hs : paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0
        · rfl
        · exact absurd ((htype_shift y).mp hs) hy
      simp [hmod, hy, hy']
  have hrpow_ne :
      Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
  have hpos_iff_not_neg (y : V) :
      y ∈ paryBentNegSet B (paryBentDual B f) ↔ y ∉ paryBentPosSet B (paryBentDual B f) := by
    rw [mem_paryBentNegSet_iff, mem_paryBentPosSet_iff]
    cases paryBentSign B (paryBentDual B f) y <;> simp
  refine ⟨fun W hW_eq hW_nd ↦ ?_, fun W hW_eq hW_nd ↦ ?_⟩
  · have hS0_inv (u : V) {v : V} (hv : v ∈ B.orthogonal W) :
        bentPosCharSum B f (u + v) = bentPosCharSum B f u := by
      rw [bentPosCharSum_def, bentPosCharSum_def]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxW : x ∈ W := by
        change x ∈ (W : Set V)
        rw [hW_eq]
        exact Set.mem_toFinset.mp hx
      have hBxv : B x v = 0 := hB_symm.eq v x ▸ hv x hxW
      rw [map_add, hBxv, add_zero]
    have hmem_pos_inv (u : V) {v : V} (hv : v ∈ B.orthogonal W) :
        u + v ∈ paryBentPosSet B (paryBentDual B f) ↔ u ∈ paryBentPosSet B (paryBentDual B f) := by
      have h1 := hS0_clean (u + v)
      have h2 := hS0_clean u
      rw [hS0_inv u hv] at h1
      by_cases hmod : p ^ Module.finrank (ZMod p) V % 4 = 1
      · simp only [hmod, ↓reduceIte] at h1 h2
        by_cases huv : u + v ∈ paryBentPosSet B (paryBentDual B f) <;>
          by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f) <;>
          simp only [huv, hu, ↓reduceIte] at h1 h2
        · exact iff_of_true huv hu
        · exfalso; rw [h2] at h1; exact mul_ne_zero hrpow_ne (pRootOfUnityZMod_ne_zero p _) h1.symm
        · exfalso; rw [h1] at h2; exact mul_ne_zero hrpow_ne (pRootOfUnityZMod_ne_zero p _) h2.symm
        · exact iff_of_false huv hu
      · simp only [hmod, ↓reduceIte] at h1 h2
        by_cases huv : u + v ∈ paryBentPosSet B (paryBentDual B f) <;>
          by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f) <;>
          simp only [huv, hu, ↓reduceIte] at h1 h2
        · exact iff_of_true huv hu
        · exfalso; rw [h1] at h2
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrpow_ne)
            (pRootOfUnityZMod_ne_zero p _) h2.symm
        · exfalso; rw [h2] at h1
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrpow_ne)
            (pRootOfUnityZMod_ne_zero p _) h1.symm
        · exact iff_of_false huv hu
    have hdisj : Disjoint (paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f))
        (paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f)) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B (paryBentDual B f)) hu1.2 hu2.2
    have hunion : (paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f)) ∪
        (paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f)) = paryBentPosSet B f := by
      ext u
      simp only [Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
      by_cases hd : u ∈ paryBentPosSet B (paryBentDual B f)
      · exact Or.inl ⟨hu, hd⟩
      · exact Or.inr ⟨hu, (hpos_iff_not_neg u).mpr hd⟩
    refine ⟨hdisj, hunion, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hxv⟩ ↦ ?_⟩
      · obtain ⟨⟨⟨u, huW⟩, ⟨v, hv⟩⟩, huv, _⟩ :=
          existsUnique_add_orthogonal_of_nondegenerate hB_symm.isRefl hW_nd x
        have hu_pos : u ∈ paryBentPosSet B f := hW_eq ▸ huW
        have hu_dpos : u ∈ paryBentPosSet B (paryBentDual B f) :=
          (hmem_pos_inv u hv).mp (huv ▸ hx)
        exact ⟨u, ⟨hu_pos, hu_dpos⟩, v, hv, huv.symm⟩
      · rw [hxv]
        exact (hmem_pos_inv u hv).mpr hu.2
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hxv⟩ ↦ ?_⟩
      · obtain ⟨⟨⟨u, huW⟩, ⟨v, hv⟩⟩, huv, _⟩ :=
          existsUnique_add_orthogonal_of_nondegenerate hB_symm.isRefl hW_nd x
        have hu_pos : u ∈ paryBentPosSet B f := hW_eq ▸ huW
        have hu_dneg : u ∈ paryBentNegSet B (paryBentDual B f) := by
          rw [hpos_iff_not_neg, ← hmem_pos_inv u hv, huv, ← hpos_iff_not_neg]
          exact hx
        exact ⟨u, ⟨hu_pos, hu_dneg⟩, v, hv, huv.symm⟩
      · rw [hxv, hpos_iff_not_neg, hmem_pos_inv u hv, ← hpos_iff_not_neg]
        exact hu.2
    · intro hmod u hu v hv
      have h1 := hS0_clean (u + v)
      have h2 := hS0_clean u
      have huv_d : u + v ∈ paryBentPosSet B (paryBentDual B f) := (hmem_pos_inv u hv).mpr hu.2
      simp only [hmod, ↓reduceIte, huv_d, hu.2] at h1 h2
      have heq := (hS0_inv u hv).symm.trans h1
      rw [h2] at heq
      exact injective_pRootOfUnityZMod p (mul_left_cancel₀ hrpow_ne heq.symm)
    · intro hmod u hu v hv
      have h1 := hS0_clean (u + v)
      have h2 := hS0_clean u
      have hu_not : u ∉ paryBentPosSet B (paryBentDual B f) := (hpos_iff_not_neg u).mp hu.2
      have huv_not : u + v ∉ paryBentPosSet B (paryBentDual B f) :=
        mt (hmem_pos_inv u hv).mp hu_not
      simp only [hmod, ↓reduceIte, huv_not, hu_not] at h1 h2
      have heq := (hS0_inv u hv).symm.trans h1
      rw [h2] at heq
      exact injective_pRootOfUnityZMod p
        (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrpow_ne) heq.symm)
  · have hS1_inv (u : V) {v : V} (hv : v ∈ B.orthogonal W) :
        bentNegCharSum B f (u + v) = bentNegCharSum B f u := by
      rw [bentNegCharSum_def, bentNegCharSum_def]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxW : x ∈ W := by
        change x ∈ (W : Set V)
        rw [hW_eq]
        exact Set.mem_toFinset.mp hx
      have hBxv : B x v = 0 := hB_symm.eq v x ▸ hv x hxW
      rw [map_add, hBxv, add_zero]
    have hmem_pos_inv (u : V) {v : V} (hv : v ∈ B.orthogonal W) :
        u + v ∈ paryBentPosSet B (paryBentDual B f) ↔ u ∈ paryBentPosSet B (paryBentDual B f) := by
      have h1 := hS1_clean (u + v)
      have h2 := hS1_clean u
      rw [hS1_inv u hv] at h1
      by_cases hmod : p ^ Module.finrank (ZMod p) V % 4 = 1
      · simp only [hmod, ↓reduceIte] at h1 h2
        by_cases huv : u + v ∈ paryBentPosSet B (paryBentDual B f) <;>
          by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f) <;>
          simp only [huv, hu, ↓reduceIte] at h1 h2
        · exact iff_of_true huv hu
        · exfalso; rw [h1] at h2
          exact mul_ne_zero (neg_ne_zero.mpr hrpow_ne) (pRootOfUnityZMod_ne_zero p _) h2.symm
        · exfalso; rw [h2] at h1
          exact mul_ne_zero (neg_ne_zero.mpr hrpow_ne) (pRootOfUnityZMod_ne_zero p _) h1.symm
        · exact iff_of_false huv hu
      · simp only [hmod, ↓reduceIte] at h1 h2
        by_cases huv : u + v ∈ paryBentPosSet B (paryBentDual B f) <;>
          by_cases hu : u ∈ paryBentPosSet B (paryBentDual B f) <;>
          simp only [huv, hu, ↓reduceIte] at h1 h2
        · exact iff_of_true huv hu
        · exfalso; rw [h2] at h1
          exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hrpow_ne)
            (pRootOfUnityZMod_ne_zero p _) h1.symm
        · exfalso; rw [h1] at h2
          exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hrpow_ne)
            (pRootOfUnityZMod_ne_zero p _) h2.symm
        · exact iff_of_false huv hu
    have hdisj : Disjoint (paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f))
        (paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f)) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact Set.disjoint_left.mp (disjoint_paryBentPosSet_negSet B (paryBentDual B f)) hu1.2 hu2.2
    have hunion : (paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f)) ∪
        (paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f)) = paryBentNegSet B f := by
      ext u
      simp only [Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
      by_cases hd : u ∈ paryBentPosSet B (paryBentDual B f)
      · exact Or.inl ⟨hu, hd⟩
      · exact Or.inr ⟨hu, (hpos_iff_not_neg u).mpr hd⟩
    refine ⟨hdisj, hunion, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hxv⟩ ↦ ?_⟩
      · obtain ⟨⟨⟨u, huW⟩, ⟨v, hv⟩⟩, huv, _⟩ :=
          existsUnique_add_orthogonal_of_nondegenerate hB_symm.isRefl hW_nd x
        have hu_neg : u ∈ paryBentNegSet B f := hW_eq ▸ huW
        have hu_dpos : u ∈ paryBentPosSet B (paryBentDual B f) :=
          (hmem_pos_inv u hv).mp (huv ▸ hx)
        exact ⟨u, ⟨hu_neg, hu_dpos⟩, v, hv, huv.symm⟩
      · rw [hxv]
        exact (hmem_pos_inv u hv).mpr hu.2
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hxv⟩ ↦ ?_⟩
      · obtain ⟨⟨⟨u, huW⟩, ⟨v, hv⟩⟩, huv, _⟩ :=
          existsUnique_add_orthogonal_of_nondegenerate hB_symm.isRefl hW_nd x
        have hu_neg : u ∈ paryBentNegSet B f := hW_eq ▸ huW
        have hu_dneg : u ∈ paryBentNegSet B (paryBentDual B f) := by
          rw [hpos_iff_not_neg, ← hmem_pos_inv u hv, huv, ← hpos_iff_not_neg]
          exact hx
        exact ⟨u, ⟨hu_neg, hu_dneg⟩, v, hv, huv.symm⟩
      · rw [hxv, hpos_iff_not_neg, hmem_pos_inv u hv, ← hpos_iff_not_neg]
        exact hu.2
    · intro hmod u hu v hv
      have h1 := hS1_clean (u + v)
      have h2 := hS1_clean u
      have hu_not : u ∉ paryBentPosSet B (paryBentDual B f) := (hpos_iff_not_neg u).mp hu.2
      have huv_not : u + v ∉ paryBentPosSet B (paryBentDual B f) :=
        mt (hmem_pos_inv u hv).mp hu_not
      simp only [hmod, ↓reduceIte, huv_not, hu_not] at h1 h2
      have heq := (hS1_inv u hv).symm.trans h1
      rw [h2] at heq
      exact injective_pRootOfUnityZMod p (mul_left_cancel₀ (neg_ne_zero.mpr hrpow_ne) heq.symm)
    · intro hmod u hu v hv
      have h1 := hS1_clean (u + v)
      have h2 := hS1_clean u
      have huv_d : u + v ∈ paryBentPosSet B (paryBentDual B f) := (hmem_pos_inv u hv).mpr hu.2
      simp only [hmod, ↓reduceIte, huv_d, hu.2] at h1 h2
      have heq := (hS1_inv u hv).symm.trans h1
      rw [h2] at heq
      exact injective_pRootOfUnityZMod p
        (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hrpow_ne) heq.symm)

/-- Size of $B_+(f^*)$ or $B_-(f^*)$ when $B_+(f)$ or $B_-(f)$ is an $r$-dimensional
non-degenerate subspace: $|B_+(f^*)| = p^r$ or $|B_-(f^*)| = p^r$ according to
$p^n \bmod 4$. -/
theorem card_dual_posSet_or_negSet_of_nondegenerate [Fact p.Prime] (hp2 : p ≠ 2) [Fintype V]
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod p}
    (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x)) :
    (∀ W : Submodule (ZMod p) V, (W : Set V) = paryBentPosSet B f →
      IsNonDegenerateSubspace B W →
      (p ^ Module.finrank (ZMod p) V % 4 = 1 →
        (paryBentPosSet B (paryBentDual B f)).toFinset.card =
          p ^ Module.finrank (ZMod p) W) ∧
      (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
        (paryBentNegSet B (paryBentDual B f)).toFinset.card =
          p ^ Module.finrank (ZMod p) W)) ∧
    (∀ W : Submodule (ZMod p) V, (W : Set V) = paryBentNegSet B f →
      IsNonDegenerateSubspace B W →
      (p ^ Module.finrank (ZMod p) V % 4 = 1 →
        (paryBentNegSet B (paryBentDual B f)).toFinset.card =
          p ^ Module.finrank (ZMod p) W) ∧
      (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
        (paryBentPosSet B (paryBentDual B f)).toFinset.card =
          p ^ Module.finrank (ZMod p) W)) := by
  classical
  have hp : p.Prime := Fact.out
  let n := Module.finrank (ZMod p) V
  have hdual_even := (paryBentDual_neg_and_zero_of_even hp2 hf.1 rfl heven).1
  have hdual_pos_sym : ∀ u : V, -u ∈ paryBentPosSet B (paryBentDual B f) ↔
      u ∈ paryBentPosSet B (paryBentDual B f) := by
    intro u
    rw [← Set.mem_neg, neg_posSet_eq_of_even hp2 hf.2 hdual_even]
  have htype_shift (y : V) :
      paryBentSign B (fun x ↦ paryBentDual B f x + B x y) 0 = true ↔
        y ∈ paryBentPosSet B (paryBentDual B f) := by
    have hwalsh :
        paryWalshTransform B (fun x ↦ paryBentDual B f x + B x y) 0 =
          paryWalshTransform B (paryBentDual B f) y := by
      rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Equiv.neg_apply, ← hdual_even x, map_neg, LinearMap.neg_apply, map_zero,
        LinearMap.zero_apply, hB_symm.eq y x]
      congr 1
      ring
    have hbent : IsPAryBent B (fun x ↦ paryBentDual B f x + B x y) :=
      isPAryBent_add_bilin hB_symm hf.2 y
    rw [paryBentSign_dual_add_bilin_iff_typePlus hB_symm hf y,
      isBentTypePlus_iff_walsh hp2, mem_paryBentPosSet_iff_walsh hp2 hf.2 y]
    refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ⟨hbent, ?_⟩⟩
    · have heq : paryWalshTransform B (paryBentDual B f) y =
          (if true then 1 else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B (fun x ↦ paryBentDual B f x + B x y) 0) := by
        simpa using hwalsh.symm.trans hw
      have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
      simpa [hd] using hwalsh.symm.trans hw
    · have heq : paryWalshTransform B (fun x ↦ paryBentDual B f x + B x y) 0 =
          (if true then 1 else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B (paryBentDual B f) y) := by
        simpa using hwalsh.trans hw
      have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
      simpa [hd] using hwalsh.trans hw
  have hcoset_card (W : Submodule (ZMod p) V) (hW_nd : IsNonDegenerateSubspace B W)
      (I : Set V) [Fintype I] (hIW : I ⊆ W) (D : Set V) [Fintype D]
      (hD : D = ⋃ u ∈ I, {x : V | ∃ v ∈ B.orthogonal W, x = u + v}) :
      D.toFinset.card = I.toFinset.card * p ^ (n - Module.finrank (ZMod p) W) := by
    have hbij : D.toFinset.card = Fintype.card (I.toFinset × (B.orthogonal W)) := by
      rw [Set.toFinset_card]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun x ↦ ?_
          invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
            ⟨u + v, hD ▸ Set.mem_biUnion (Set.mem_toFinset.mp hu) ⟨v, hv, rfl⟩⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hxD : x.1 ∈ ⋃ u ∈ I, {x : V | ∃ v ∈ B.orthogonal W, x = u + v} := hD ▸ x.2
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxD
        let u₀ : V := Classical.choose hxD
        have hu₀_spec : u₀ ∈ I ∧ ∃ v ∈ B.orthogonal W, x.1 = u₀ + v :=
          Classical.choose_spec hxD
        let v₀ : V := Classical.choose hu₀_spec.2
        have hv₀_spec : v₀ ∈ B.orthogonal W ∧ x.1 = u₀ + v₀ :=
          Classical.choose_spec hu₀_spec.2
        exact (⟨u₀, Set.mem_toFinset.mpr hu₀_spec.1⟩, ⟨v₀, hv₀_spec.1⟩)
      · intro x
        ext
        have hxD : x.1 ∈ ⋃ u ∈ I, {x : V | ∃ v ∈ B.orthogonal W, x = u + v} := hD ▸ x.2
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxD
        exact (Classical.choose_spec (Classical.choose_spec hxD).2).2.symm
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        have hxD : u + v ∈ ⋃ u' ∈ I, {x : V | ∃ v' ∈ B.orthogonal W, x = u' + v'} :=
          Set.mem_biUnion (Set.mem_toFinset.mp hu) ⟨v, hv, rfl⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxD
        have huniq : ∀ y : W × B.orthogonal W, (y.1 : V) + (y.2 : V) = u + v →
            y = (⟨u, hIW (Set.mem_toFinset.mp hu)⟩, ⟨v, hv⟩) := by
          intro y hy
          obtain ⟨_, _, h1⟩ :=
            existsUnique_add_orthogonal_of_nondegenerate hB_symm.isRefl hW_nd (u + v)
          exact (h1 y hy).trans (h1 (⟨u, hIW (Set.mem_toFinset.mp hu)⟩, ⟨v, hv⟩) rfl).symm
        let u₀ := Classical.choose hxD
        have hu₀_spec : u₀ ∈ I ∧ ∃ v' ∈ B.orthogonal W, u + v = u₀ + v' :=
          Classical.choose_spec hxD
        let v₀ := Classical.choose hu₀_spec.2
        have hv₀_spec : v₀ ∈ B.orthogonal W ∧ u + v = u₀ + v₀ :=
          Classical.choose_spec hu₀_spec.2
        have heq := huniq (⟨u₀, hIW hu₀_spec.1⟩, ⟨v₀, hv₀_spec.1⟩) hv₀_spec.2.symm
        ext
        · exact congrArg (fun z ↦ z.1.1) heq
        · exact congrArg (fun z ↦ z.2.1) heq
    rw [hbij, Fintype.card_prod, Fintype.card_coe, card_eq_pow_finrank (p := p),
      LinearMap.BilinForm.finrank_orthogonal hB_nd W]
  have hparseval_card (W : Submodule (ZMod p) V) (hW_nd : IsNonDegenerateSubspace B W)
      (I : Set V) [Fintype I] (hIW : I ⊆ W)
      (hnorm : ∀ u : W,
        ‖paryWalshTransform (B.restrict W) (fun x : W ↦ paryBentDual B f x.1) u‖ ^ 2 =
          if u.1 ∈ I then (p : ℝ) ^ n else 0) :
      I.toFinset.card * p ^ (n - Module.finrank (ZMod p) W) = p ^ Module.finrank (ZMod p) W := by
    let r := Module.finrank (ZMod p) W
    have hpar := sum_normSq_paryWalshTransform hW_nd (fun x : W ↦ paryBentDual B f x.1)
    simp_rw [hnorm] at hpar
    have hW_card : Fintype.card W = p ^ r := card_eq_pow_finrank (p := p)
    have hsum_I : (∑ u : W, if u.1 ∈ I then (p : ℝ) ^ n else 0) =
        (I.toFinset.card : ℝ) * (p : ℝ) ^ n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_flt : (Finset.univ.filter (fun u : W ↦ u.1 ∈ I)).card = I.toFinset.card := by
        refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ Set.mem_toFinset.mpr
          (Finset.mem_filter.mp hu).2) (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hIW (Set.mem_toFinset.mp hx)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mp hx⟩, rfl⟩)
      exact_mod_cast hcard_flt
    rw [hsum_I, hW_card] at hpar
    have hnat : I.toFinset.card * p ^ n = p ^ (2 * r) := by
      have hcast : ((I.toFinset.card * p ^ n : ℕ) : ℝ) = ((p ^ (2 * r) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, hpar]
        norm_cast
        rw [← pow_mul, mul_comm]
      exact Nat.cast_injective hcast
    have hr_le : r ≤ n := Submodule.finrank_le W
    have hn_split : n = r + (n - r) := (Nat.add_sub_of_le hr_le).symm
    have hnat' : (I.toFinset.card * p ^ (n - r)) * p ^ r = p ^ r * p ^ r := by
      calc (I.toFinset.card * p ^ (n - r)) * p ^ r
        _ = I.toFinset.card * (p ^ r * p ^ (n - r)) := by ring
        _ = I.toFinset.card * p ^ n := by rw [← pow_add, ← hn_split]
        _ = p ^ (2 * r) := hnat
        _ = p ^ r * p ^ r := by rw [two_mul, pow_add]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) hnat'
  obtain ⟨hdecomp_pos, hdecomp_neg⟩ := dual_posSet_negSet_coset_decomp hp2 hB_symm hB_nd hf heven
  refine ⟨fun W hW_eq hW_nd ↦ ?_, fun W hW_eq hW_nd ↦ ?_⟩
  · obtain ⟨_, _, hpos_cos, hneg_cos, _, _⟩ := hdecomp_pos W hW_eq hW_nd
    have hW_walsh (u : W) :
        paryWalshTransform (B.restrict W) (fun x : W ↦ paryBentDual B f x.1) u =
          bentPosCharSum B f (-u.1) := by
      rw [paryWalshTransform_def, bentPosCharSum_def]
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x _ ↦ Set.mem_toFinset.mpr (hW_eq ▸ x.2))
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, show x ∈ (W : Set V) by rw [hW_eq]; exact Set.mem_toFinset.mp hx⟩,
          Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ ?_)
      simp [LinearMap.BilinForm.restrict_apply, map_neg, sub_eq_add_neg, hB_symm.eq u.1 x.1]
    have hsubW_pos : paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f) ⊆ W :=
      fun _ h ↦ hW_eq ▸ h.1
    have hsubW_neg : paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f) ⊆ W :=
      fun _ h ↦ hW_eq ▸ h.1
    refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
    · rw [hcoset_card W hW_nd _ hsubW_pos _ hpos_cos]
      refine hparseval_card W hW_nd _ hsubW_pos fun u ↦ ?_
      rw [hW_walsh u, bentPosCharSum_eq hp2 hB_symm hB_nd hf (-u.1)]
      simp only [hmod, ↓reduceIte, htype_shift (-u.1), hdual_pos_sym u.1]
      by_cases hu : u.1 ∈ paryBentPosSet B (paryBentDual B f)
      · have huI : u.1 ∈ paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
          ⟨hW_eq ▸ u.2, hu⟩
        simp only [hu, ↓reduceIte, huI]
        rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _),
          norm_pRootOfUnityZMod, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      · have huI : u.1 ∉ paryBentPosSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
          fun h ↦ hu h.2
        simp [hu, huI]
    · rw [hcoset_card W hW_nd _ hsubW_neg _ hneg_cos]
      refine hparseval_card W hW_nd _ hsubW_neg fun u ↦ ?_
      rw [hW_walsh u, bentPosCharSum_eq hp2 hB_symm hB_nd hf (-u.1)]
      simp only [hmod, ↓reduceIte, htype_shift (-u.1), hdual_pos_sym u.1]
      have hpos_iff : u.1 ∈ paryBentNegSet B (paryBentDual B f) ↔
          u.1 ∉ paryBentPosSet B (paryBentDual B f) := by
        rw [mem_paryBentNegSet_iff, mem_paryBentPosSet_iff]
        cases paryBentSign B (paryBentDual B f) u.1 <;> simp
      by_cases hu : u.1 ∈ paryBentPosSet B (paryBentDual B f)
      · have huI : u.1 ∉ paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
          fun h ↦ (hpos_iff.mp h.2) hu
        simp [hu, huI]
      · have huI : u.1 ∈ paryBentPosSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
          ⟨hW_eq ▸ u.2, hpos_iff.mpr hu⟩
        simp only [hu, ↓reduceIte, huI]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _),
          norm_pRootOfUnityZMod, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  · obtain ⟨_, _, hpos_cos, hneg_cos, _, _⟩ := hdecomp_neg W hW_eq hW_nd
    have hW_walsh (u : W) :
        paryWalshTransform (B.restrict W) (fun x : W ↦ paryBentDual B f x.1) u =
          bentNegCharSum B f (-u.1) := by
      rw [paryWalshTransform_def, bentNegCharSum_def]
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x _ ↦ Set.mem_toFinset.mpr (hW_eq ▸ x.2))
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, show x ∈ (W : Set V) by rw [hW_eq]; exact Set.mem_toFinset.mp hx⟩,
          Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ ?_)
      simp [LinearMap.BilinForm.restrict_apply, map_neg, sub_eq_add_neg, hB_symm.eq u.1 x.1]
    have hsubW_neg : paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f) ⊆ W :=
      fun _ h ↦ hW_eq ▸ h.1
    have hsubW_pos : paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f) ⊆ W :=
      fun _ h ↦ hW_eq ▸ h.1
    refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
    · rw [hcoset_card W hW_nd _ hsubW_neg _ hneg_cos]
      refine hparseval_card W hW_nd _ hsubW_neg fun u ↦ ?_
      rw [hW_walsh u, bentNegCharSum_eq hp2 hB_symm hB_nd hf (-u.1)]
      simp only [hmod, ↓reduceIte, htype_shift (-u.1), hdual_pos_sym u.1]
      have hpos_iff : u.1 ∈ paryBentNegSet B (paryBentDual B f) ↔
          u.1 ∉ paryBentPosSet B (paryBentDual B f) := by
        rw [mem_paryBentNegSet_iff, mem_paryBentPosSet_iff]
        cases paryBentSign B (paryBentDual B f) u.1 <;> simp
      by_cases hu : u.1 ∈ paryBentPosSet B (paryBentDual B f)
      · have huI : u.1 ∉ paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
          fun h ↦ (hpos_iff.mp h.2) hu
        simp [hu, huI]
      · have huI : u.1 ∈ paryBentNegSet B f ∩ paryBentNegSet B (paryBentDual B f) :=
          ⟨hW_eq ▸ u.2, hpos_iff.mpr hu⟩
        simp only [hu, ↓reduceIte, huI]
        rw [norm_mul, norm_neg, Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _),
          norm_pRootOfUnityZMod, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    · rw [hcoset_card W hW_nd _ hsubW_pos _ hpos_cos]
      refine hparseval_card W hW_nd _ hsubW_pos fun u ↦ ?_
      rw [hW_walsh u, bentNegCharSum_eq hp2 hB_symm hB_nd hf (-u.1)]
      simp only [hmod, ↓reduceIte, htype_shift (-u.1), hdual_pos_sym u.1]
      by_cases hu : u.1 ∈ paryBentPosSet B (paryBentDual B f)
      · have huI : u.1 ∈ paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
          ⟨hW_eq ▸ u.2, hu⟩
        simp only [hu, ↓reduceIte, huI]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _),
          norm_pRootOfUnityZMod, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      · have huI : u.1 ∉ paryBentNegSet B f ∩ paryBentPosSet B (paryBentDual B f) :=
          fun h ↦ hu h.2
        simp [hu, huI]

end NonDegenerateSubspaces

end Papers.arxiv_2201_07113
