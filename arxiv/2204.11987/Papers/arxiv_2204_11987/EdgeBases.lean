module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2204_11987.EdgeSpaces

import Mathlib.Data.Sym.Card

/-!
# Pair Bases and Dimensions of $\mathbb{G}_A^n$, $\mathbb{G}_S^n$, and $\mathbb{G}^n$

This module constructs explicit orthonormal bases (with respect to `WeightedGraph.edgeInnerE`) for
the skew-symmetric edge space $\mathbb{G}_A^n$ and the symmetric zero-diagonal edge space
$\mathbb{G}_S^n$, and establishes their exact finite dimensions $\binom{n}{2}$, $\binom{n}{2}$,
and $n(n - 1)$ for $\mathbb{G}^n$.

## Main declarations

- **Orthonormality helper**: `linearIndependent_orthonormal_edgeInnerE`.
- **Skew-symmetric pair basis ($\mathbb{G}_A^n$)**: `skewPairFun`, `skewPairVec`,
  `skewEdgeBasis`, `finrank_skewEdgeSubmodule`.
- **Symmetric pair basis ($\mathbb{G}_S^n$) and $\mathbb{G}^n$ dimension**: `symPairFun`,
  `symPairVec`, `symEdgeBasis`, `finrank_symEdgeSubmodule`, `finrank_zeroDiagEdgeSubmodule`.

## Source correspondence

Foundational basis and dimension theorems corresponding to `main.tex`
(`arXiv:2204.11987v1`):
- Identification $\mathbb{G}_A^n \cong \mathbb{R}_A^{\binom{n}{2}}$ (Section 2.2,
  ): `skewEdgeBasis`, `finrank_skewEdgeSubmodule`.
- Identification $\mathbb{G}_S^n \cong \mathbb{R}_S^{\binom{n}{2}}$ (Section 3,
  ): `symEdgeBasis`, `finrank_symEdgeSubmodule`.
- Total dimension of $\mathbb{G}^n$ (Section 4): `finrank_zeroDiagEdgeSubmodule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

/-! ### Pair Basis and Dimension of `skewEdgeSubmodule V` -/

section SkewPairBasis

variable {V : Type*}

private lemma exists_lt_mk_eq [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    ∃ a b : V, a < b ∧ s(a, b) = e.1 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.1
  have hne : x ≠ y := fun h ↦ e.2 (by rw [← hxy, h]; exact Sym2.diag_isDiag y)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, h, hxy⟩
  · exact ⟨y, x, h, by rw [Sym2.eq_swap]; exact hxy⟩

/-- The canonical skew-symmetric edge function supported on an unordered non-diagonal pair
`e = s(a, b)`, oriented from `min a b` to `max a b`. -/
@[expose] def skewPairFun [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ fun i j ↦
    if i = min a b ∧ j = max a b then 1
    else if i = max a b ∧ j = min a b then -1
    else 0,
    fun a b ↦ by ext i j; simp only [min_comm, max_comm]⟩ e.1 i j

lemma skewPairFun_def [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) :
    skewPairFun e i j = Sym2.lift ⟨fun a b ↦ fun i j ↦
      if i = min a b ∧ j = max a b then 1
      else if i = max a b ∧ j = min a b then -1
      else 0,
      fun a b ↦ by ext i j; simp only [min_comm, max_comm]⟩ e.1 i j := rfl

lemma skewPairFun_mk_of_lt [LinearOrder V] {a b : V} (hab : a < b)
    (he : ¬(s(a, b) : Sym2 V).IsDiag) (i j : V) :
    skewPairFun ⟨s(a, b), he⟩ i j =
      if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0 := by
  rw [skewPairFun_def, Sym2.lift_mk]
  simp [min_eq_left hab.le, max_eq_right hab.le]

lemma isSkewEdgeField_skewPairFun [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    IsSkewEdgeField (skewPairFun e) := by
  obtain ⟨a, b, hab, he⟩ := exists_lt_mk_eq e
  have hne : a ≠ b := hab.ne
  have he' : e = ⟨s(a, b), by rw [he]; exact e.2⟩ := Subtype.ext he.symm
  rw [he']
  intro i j
  rw [skewPairFun_mk_of_lt hab, skewPairFun_mk_of_lt hab]
  by_cases hi1 : i = a ∧ j = b
  · rcases hi1 with ⟨rfl, rfl⟩; simp [hne]
  · by_cases hi2 : i = b ∧ j = a
    · rcases hi2 with ⟨rfl, rfl⟩; simp [hne.symm]
    · have hj1 : ¬(j = a ∧ i = b) := fun h ↦ hi2 ⟨h.2, h.1⟩
      have hj2 : ¬(j = b ∧ i = a) := fun h ↦ hi1 ⟨h.2, h.1⟩
      simp [hi1, hi2, hj1, hj2]

/-- The canonical skew-symmetric basis vector in `skewEdgeSubmodule V` associated with an
unordered non-diagonal pair `e`. -/
@[expose] def skewPairVec [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) : skewEdgeSubmodule V :=
  ⟨edgeVec (skewPairFun e), edgeVec_mem_skewEdgeSubmodule (isSkewEdgeField_skewPairFun e)⟩

lemma skewPairVec_def [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    skewPairVec e =
      ⟨edgeVec (skewPairFun e), edgeVec_mem_skewEdgeSubmodule (isSkewEdgeField_skewPairFun e)⟩ :=
  rfl

@[simp, grind =] lemma skewPairVec_apply [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag})
    (i j : V) :
    (skewPairVec e : EuclideanSpace ℝ (V × V)) (i, j) = skewPairFun e i j := rfl

lemma skewPairVec_apply_eq_zero_of_ne [LinearOrder V] {e : {e : Sym2 V // ¬e.IsDiag}}
    {i j : V} (hne : s(i, j) ≠ e.1) :
    (skewPairVec e : EuclideanSpace ℝ (V × V)) (i, j) = 0 := by
  obtain ⟨a, b, hab, he⟩ := exists_lt_mk_eq e
  have he' : e = ⟨s(a, b), by rw [he]; exact e.2⟩ := Subtype.ext he.symm
  rw [he', skewPairVec_apply, skewPairFun_mk_of_lt hab]
  have h1 : ¬(i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hne he
  have h2 : ¬(i = b ∧ j = a) := by
    rintro ⟨rfl, rfl⟩; exact hne (by rw [Sym2.eq_swap]; exact he)
  simp [h1, h2]

lemma edgeInnerE_skewPairVec_self [Fintype V] [LinearOrder V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    edgeInnerE (skewPairVec e : EuclideanSpace ℝ (V × V))
      (skewPairVec e : EuclideanSpace ℝ (V × V)) = 1 := by
  obtain ⟨a, b, hab, he⟩ := exists_lt_mk_eq e
  have hne : a ≠ b := hab.ne
  have he' : e = ⟨s(a, b), by rw [he]; exact e.2⟩ := Subtype.ext he.symm
  rw [he', edgeInnerE_eq_edgeInner, edgeInner_def]
  have hfun : ∀ i j : V,
      (skewPairVec ⟨s(a, b), by rw [he]; exact e.2⟩ : EuclideanSpace ℝ (V × V)) (i, j) =
      skewPairFun ⟨s(a, b), by rw [he]; exact e.2⟩ i j := fun _ _ ↦ rfl
  simp_rw [hfun]
  have hi : ∀ i : V, ∑ j : V,
      skewPairFun ⟨s(a, b), by rw [he]; exact e.2⟩ i j *
        skewPairFun ⟨s(a, b), by rw [he]; exact e.2⟩ i j =
      (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) := fun i ↦ by
    by_cases hia : i = a
    · subst hia
      rw [Finset.sum_eq_single b]
      · simp [skewPairFun_mk_of_lt hab, hne]
      · intro j _ hjb; simp [skewPairFun_mk_of_lt hab, hjb, hne]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · by_cases hib : i = b
      · subst hib
        rw [Finset.sum_eq_single a]
        · simp [skewPairFun_mk_of_lt hab, hne.symm]
        · intro j _ hja; simp [skewPairFun_mk_of_lt hab, hja, hne.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · simp only [hia, hib, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [skewPairFun_mk_of_lt hab, hia, hib]
  simp_rw [hi, Finset.sum_add_distrib]
  norm_num

lemma edgeInnerE_skewPairVec_ne [Fintype V] [LinearOrder V]
    {e₁ e₂ : {e : Sym2 V // ¬e.IsDiag}} (hne : e₁ ≠ e₂) :
    edgeInnerE (skewPairVec e₁ : EuclideanSpace ℝ (V × V))
      (skewPairVec e₂ : EuclideanSpace ℝ (V × V)) = 0 := by
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have hzero : ∀ i j : V,
      (skewPairVec e₁ : EuclideanSpace ℝ (V × V)) (i, j) *
        (skewPairVec e₂ : EuclideanSpace ℝ (V × V)) (i, j) = 0 := fun i j ↦ by
    by_cases h1 : s(i, j) = e₁.1
    · have h2 : s(i, j) ≠ e₂.1 := fun h ↦ hne (Subtype.ext (h1.symm.trans h))
      rw [skewPairVec_apply_eq_zero_of_ne h2, mul_zero]
    · rw [skewPairVec_apply_eq_zero_of_ne h1, zero_mul]
  have hsum : ∑ i : V, ∑ j : V,
      (skewPairVec e₁ : EuclideanSpace ℝ (V × V)) (i, j) *
        (skewPairVec e₂ : EuclideanSpace ℝ (V × V)) (i, j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero i j
  rw [hsum, mul_zero]

lemma edgeInnerE_skewPairVec_apply_lt [Fintype V] [LinearOrder V]
    (p : skewEdgeSubmodule V) {i j : V} (hij : i < j)
    (he : ¬(s(i, j) : Sym2 V).IsDiag) :
    edgeInnerE (p : EuclideanSpace ℝ (V × V))
      (skewPairVec ⟨s(i, j), he⟩ : EuclideanSpace ℝ (V × V)) =
      (p : EuclideanSpace ℝ (V × V)) (i, j) := by
  have hp := mem_skewEdgeSubmodule_iff.mp p.2
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have ha : ∀ a : V, ∑ b : V,
      (p : EuclideanSpace ℝ (V × V)) (a, b) *
        (skewPairVec ⟨s(i, j), he⟩ : EuclideanSpace ℝ (V × V)) (a, b) =
      (if a = i then (p : EuclideanSpace ℝ (V × V)) (i, j) else 0) +
        (if a = j then -(p : EuclideanSpace ℝ (V × V)) (j, i) else 0) := fun a ↦ by
    simp_rw [skewPairVec_apply]
    by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single j]
      · simp [skewPairFun_mk_of_lt hij, hij.ne]
      · intro b _ hbj; simp [skewPairFun_mk_of_lt hij, hbj, hij.ne]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · by_cases haj : a = j
      · subst haj
        rw [Finset.sum_eq_single i]
        · simp [skewPairFun_mk_of_lt hij, hij.ne']
        · intro b _ hbi; simp [skewPairFun_mk_of_lt hij, hbi, hij.ne']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp only [hai, haj, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [skewPairFun_mk_of_lt hij, hai, haj]
  simp_rw [ha, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hp j i]
  ring

lemma sum_edgeInnerE_smul_skewPairVec [Fintype V] [LinearOrder V]
    (p : skewEdgeSubmodule V) :
    ∑ e : {e : Sym2 V // ¬e.IsDiag},
      edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (skewPairVec e : EuclideanSpace ℝ (V × V)) • skewPairVec e = p := by
  classical
  ext ⟨i, j⟩
  rw [Submodule.coe_sum]
  have hsum_apply : ∀ s : Finset {e : Sym2 V // ¬e.IsDiag},
      (∑ e ∈ s, (edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (skewPairVec e : EuclideanSpace ℝ (V × V)) • (skewPairVec e : EuclideanSpace ℝ (V × V))))
        (i, j) =
      ∑ e ∈ s, edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (skewPairVec e : EuclideanSpace ℝ (V × V)) *
        (skewPairVec e : EuclideanSpace ℝ (V × V)) (i, j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  change (∑ e : {e : Sym2 V // ¬e.IsDiag}, edgeInnerE (p : EuclideanSpace ℝ (V × V))
      (skewPairVec e : EuclideanSpace ℝ (V × V)) •
      (skewPairVec e : EuclideanSpace ℝ (V × V))) (i, j) =
    (p : EuclideanSpace ℝ (V × V)) (i, j)
  rw [hsum_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have he : ¬(s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij.ne
    let e₀ : {e : Sym2 V // ¬e.IsDiag} := ⟨s(i, j), he⟩
    rw [Finset.sum_eq_single e₀]
    · rw [edgeInnerE_skewPairVec_apply_lt p hij he]
      simp [e₀, skewPairFun_mk_of_lt hij]
    · intro e _ hee₀
      have hne : s(i, j) ≠ e.1 := fun h ↦ hee₀ (Subtype.ext h.symm)
      rw [skewPairVec_apply_eq_zero_of_ne hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  · rw [mem_skewEdgeSubmodule_diag_eq_zero p.2 i]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hne : s(i, i) ≠ e.1 := fun h ↦ e.2 (h ▸ Sym2.diag_isDiag i)
    rw [skewPairVec_apply_eq_zero_of_ne hne, mul_zero]
  · have he : ¬(s(j, i) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hji.ne
    let e₀ : {e : Sym2 V // ¬e.IsDiag} := ⟨s(j, i), he⟩
    rw [Finset.sum_eq_single e₀]
    · rw [edgeInnerE_skewPairVec_apply_lt p hji he]
      have hp := mem_skewEdgeSubmodule_iff.mp p.2
      simp [e₀, skewPairFun_mk_of_lt hji, hji.ne', hp j i]
    · intro e _ hee₀
      have hne : s(i, j) ≠ e.1 := fun h ↦
        hee₀ (Subtype.ext (h.symm.trans (Sym2.eq_swap)))
      rw [skewPairVec_apply_eq_zero_of_ne hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ e₀)).elim

/-- Linear independence from `edgeInnerE`-orthonormality on a submodule of
`EuclideanSpace ℝ (V × V)`. -/
theorem linearIndependent_orthonormal_edgeInnerE {ι : Type*} [Finite ι]
    [Fintype V] {K : Submodule ℝ (EuclideanSpace ℝ (V × V))} (v : ι → K)
    (hself : ∀ i, edgeInnerE (v i : EuclideanSpace ℝ (V × V)) (v i : EuclideanSpace ℝ (V × V)) = 1)
    (hne : ∀ {i j}, i ≠ j →
      edgeInnerE (v i : EuclideanSpace ℝ (V × V)) (v j : EuclideanSpace ℝ (V × V)) = 0) :
    LinearIndependent ℝ v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have hc' : (∑ i : ι, c i • (v i : EuclideanSpace ℝ (V × V))) = 0 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
  have hpair := congrArg (fun x ↦ edgeInnerE x (v i₀ : EuclideanSpace ℝ (V × V))) hc'
  have hlhs : edgeInnerE (∑ i : ι, c i • (v i : EuclideanSpace ℝ (V × V)))
      (v i₀ : EuclideanSpace ℝ (V × V)) = c i₀ := by
    simp only [edgeInnerE_def, sum_inner, real_inner_smul_left, Finset.mul_sum]
    rw [Finset.sum_eq_single i₀]
    · have h1 := hself i₀
      rw [edgeInnerE_def] at h1
      calc (1 / 2 : ℝ) * (c i₀ * ⟪(v i₀ : EuclideanSpace ℝ (V × V)),
            (v i₀ : EuclideanSpace ℝ (V × V))⟫_ℝ)
          = c i₀ * ((1 / 2 : ℝ) * ⟪(v i₀ : EuclideanSpace ℝ (V × V)),
              (v i₀ : EuclideanSpace ℝ (V × V))⟫_ℝ) := by ring
        _ = c i₀ := by rw [h1, mul_one]
    · intro i _ hi
      have h0 := hne hi
      rw [edgeInnerE_def] at h0
      calc (1 / 2 : ℝ) * (c i * ⟪(v i : EuclideanSpace ℝ (V × V)),
            (v i₀ : EuclideanSpace ℝ (V × V))⟫_ℝ)
          = c i * ((1 / 2 : ℝ) * ⟪(v i : EuclideanSpace ℝ (V × V)),
              (v i₀ : EuclideanSpace ℝ (V × V))⟫_ℝ) := by ring
        _ = 0 := by rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hrhs : edgeInnerE (0 : EuclideanSpace ℝ (V × V)) (v i₀ : EuclideanSpace ℝ (V × V)) = 0 := by
    simp [edgeInnerE_def]
  linarith

/-- Explicit ordered basis of `skewEdgeSubmodule V` indexed by unordered non-diagonal pairs
`{e : Sym2 V // ¬e.IsDiag}`. -/
noncomputable def skewEdgeBasis [Fintype V] [LinearOrder V] :
    Module.Basis {e : Sym2 V // ¬e.IsDiag} ℝ (skewEdgeSubmodule V) := by
  classical
  exact Module.Basis.mk
    (v := skewPairVec)
    (linearIndependent_orthonormal_edgeInnerE skewPairVec
      edgeInnerE_skewPairVec_self edgeInnerE_skewPairVec_ne)
    (fun p _ ↦ by
      rw [← sum_edgeInnerE_smul_skewPairVec p]
      exact Submodule.sum_mem _ fun e _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))

@[simp] lemma skewEdgeBasis_apply [Fintype V] [LinearOrder V]
    (e : {e : Sym2 V // ¬e.IsDiag}) : skewEdgeBasis e = skewPairVec e := by
  rw [skewEdgeBasis, Module.Basis.coe_mk]

/-- Dimension of the skew-symmetric edge space $\mathbb{G}_A^n$:
$\dim(\mathbb{S}^{V \times V}) = \binom{|V|}{2}$. -/
theorem finrank_skewEdgeSubmodule [Fintype V] :
    Module.finrank ℝ (skewEdgeSubmodule V) = (Fintype.card V).choose 2 := by
  classical
  let ord : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [Module.finrank_eq_card_basis (@skewEdgeBasis V _ ord), Sym2.card_subtype_not_diag]

end SkewPairBasis

/-! ### Pair Basis and Dimensions of `symEdgeSubmodule V` and `zeroDiagEdgeSubmodule V` -/

section SymPairBasis

variable {V : Type*}

/-- The canonical symmetric zero-diagonal edge function supported on an unordered non-diagonal pair
`e = s(a, b)`. -/
@[expose] noncomputable def symPairFun (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) : ℝ := by
  classical exact if s(i, j) = e.1 then 1 else 0

lemma symPairFun_def (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) :
    symPairFun e i j = by classical exact if s(i, j) = e.1 then 1 else 0 := rfl

lemma symPairFun_eq_ite [DecidableEq V] (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) :
    symPairFun e i j = if s(i, j) = e.1 then 1 else 0 := by
  classical
  rw [symPairFun_def]
  simp

lemma isSymEdgeField_symPairFun (e : {e : Sym2 V // ¬e.IsDiag}) :
    IsSymEdgeField (symPairFun e) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp [symPairFun_eq_ite, Sym2.eq_swap]
  · have hne : s(i, i) ≠ e.1 := fun h ↦ e.2 (h ▸ Sym2.diag_isDiag i)
    simp [symPairFun_eq_ite, hne]

/-- The canonical symmetric basis vector in `symEdgeSubmodule V` associated with an unordered
non-diagonal pair `e`. -/
@[expose] noncomputable def symPairVec (e : {e : Sym2 V // ¬e.IsDiag}) : symEdgeSubmodule V :=
  ⟨edgeVec (symPairFun e), edgeVec_mem_symEdgeSubmodule (isSymEdgeField_symPairFun e)⟩

lemma symPairVec_def (e : {e : Sym2 V // ¬e.IsDiag}) :
    symPairVec e =
      ⟨edgeVec (symPairFun e), edgeVec_mem_symEdgeSubmodule (isSymEdgeField_symPairFun e)⟩ :=
  rfl

@[simp, grind =] lemma symPairVec_apply (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V) :
    (symPairVec e : EuclideanSpace ℝ (V × V)) (i, j) = symPairFun e i j := rfl

lemma edgeInnerE_symPairVec_self [Fintype V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    edgeInnerE (symPairVec e : EuclideanSpace ℝ (V × V))
      (symPairVec e : EuclideanSpace ℝ (V × V)) = 1 := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep e.1
  have hne : a ≠ b := fun h ↦ e.2 (by rw [← hab, h]; exact Sym2.diag_isDiag b)
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have hfun : ∀ i j : V,
      (symPairVec e : EuclideanSpace ℝ (V × V)) (i, j) = symPairFun e i j := fun _ _ ↦ rfl
  simp_rw [hfun]
  have heq : ∀ i j : V,
      symPairFun e i j * symPairFun e i j =
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0 := fun i j ↦ by
    rw [symPairFun_eq_ite, ← hab]
    by_cases h1 : s(i, j) = s(a, b)
    · have h1' : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := Sym2.eq_iff.mp h1
      simp [h1, h1']
    · have h1' : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := fun h ↦ h1 (Sym2.eq_iff.mpr h)
      simp [h1, h1']
  have hi : ∀ i : V, ∑ j : V, symPairFun e i j * symPairFun e i j =
      (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) := fun i ↦ by
    simp_rw [heq]
    by_cases hia : i = a
    · subst hia
      rw [Finset.sum_eq_single b]
      · simp [hne]
      · intro j _ hjb; simp [hne, hjb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · by_cases hib : i = b
      · subst hib
        rw [Finset.sum_eq_single a]
        · simp [hne.symm]
        · intro j _ hja; simp [hne.symm, hja]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · simp [hia, hib]
  simp_rw [hi, Finset.sum_add_distrib]
  norm_num

lemma edgeInnerE_symPairVec_ne [Fintype V] {e₁ e₂ : {e : Sym2 V // ¬e.IsDiag}} (hne : e₁ ≠ e₂) :
    edgeInnerE (symPairVec e₁ : EuclideanSpace ℝ (V × V))
      (symPairVec e₂ : EuclideanSpace ℝ (V × V)) = 0 := by
  classical
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have hfun : ∀ (e : {e : Sym2 V // ¬e.IsDiag}) (i j : V),
      (symPairVec e : EuclideanSpace ℝ (V × V)) (i, j) = symPairFun e i j := fun _ _ _ ↦ rfl
  simp_rw [hfun]
  have hzero : ∀ i j : V, symPairFun e₁ i j * symPairFun e₂ i j = 0 := fun i j ↦ by
    rw [symPairFun_eq_ite, symPairFun_eq_ite]
    split_ifs with h1 h2
    · exact (hne (Subtype.ext (h1.symm.trans h2))).elim
    · simp
    · simp
    · simp
  have hsum : ∑ i : V, ∑ j : V, symPairFun e₁ i j * symPairFun e₂ i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero i j
  rw [hsum, mul_zero]

lemma edgeInnerE_symPairVec_apply [Fintype V] (p : symEdgeSubmodule V)
    {i j : V} (hij : i ≠ j) (he : ¬(s(i, j) : Sym2 V).IsDiag) :
    edgeInnerE (p : EuclideanSpace ℝ (V × V))
      (symPairVec ⟨s(i, j), he⟩ : EuclideanSpace ℝ (V × V)) =
      (p : EuclideanSpace ℝ (V × V)) (i, j) := by
  classical
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  have ha : ∀ a : V, ∑ b : V,
      (p : EuclideanSpace ℝ (V × V)) (a, b) *
        (symPairVec ⟨s(i, j), he⟩ : EuclideanSpace ℝ (V × V)) (a, b) =
      (if a = i then (p : EuclideanSpace ℝ (V × V)) (i, j) else 0) +
        (if a = j then (p : EuclideanSpace ℝ (V × V)) (j, i) else 0) := fun a ↦ by
    simp_rw [symPairVec_apply]
    by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single j]
      · simp [symPairFun_eq_ite, hij]
      · intro b _ hbj; simp [symPairFun_eq_ite, hij, hbj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · by_cases haj : a = j
      · subst haj
        rw [Finset.sum_eq_single i]
        · simp [symPairFun_eq_ite, hij.symm, Sym2.eq_swap]
        · intro b _ hbi; simp [symPairFun_eq_ite, hij.symm, hbi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp only [hai, haj, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [symPairFun_eq_ite, hai, haj]
  simp_rw [ha, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [p.2.1 j i]
  ring

lemma sum_edgeInnerE_smul_symPairVec [Fintype V] (p : symEdgeSubmodule V) :
    let : Fintype {e : Sym2 V // ¬e.IsDiag} := by classical exact inferInstance
    ∑ e : {e : Sym2 V // ¬e.IsDiag},
      edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (symPairVec e : EuclideanSpace ℝ (V × V)) • symPairVec e = p := by
  classical
  ext ⟨i, j⟩
  rw [Submodule.coe_sum]
  have hsum_apply : ∀ s : Finset {e : Sym2 V // ¬e.IsDiag},
      (∑ e ∈ s, (edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (symPairVec e : EuclideanSpace ℝ (V × V)) • (symPairVec e : EuclideanSpace ℝ (V × V))))
        (i, j) =
      ∑ e ∈ s, edgeInnerE (p : EuclideanSpace ℝ (V × V))
        (symPairVec e : EuclideanSpace ℝ (V × V)) *
        (symPairVec e : EuclideanSpace ℝ (V × V)) (i, j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  change (∑ e : {e : Sym2 V // ¬e.IsDiag}, edgeInnerE (p : EuclideanSpace ℝ (V × V))
      (symPairVec e : EuclideanSpace ℝ (V × V)) •
      (symPairVec e : EuclideanSpace ℝ (V × V))) (i, j) =
    (p : EuclideanSpace ℝ (V × V)) (i, j)
  rw [hsum_apply]
  by_cases hij : i = j
  · subst hij
    rw [p.2.2 i]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hne : s(i, i) ≠ e.1 := fun h ↦ e.2 (h ▸ Sym2.diag_isDiag i)
    simp [symPairVec_apply, symPairFun_eq_ite, hne]
  · have he : ¬(s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
    let e₀ : {e : Sym2 V // ¬e.IsDiag} := ⟨s(i, j), he⟩
    rw [Finset.sum_eq_single e₀]
    · rw [edgeInnerE_symPairVec_apply p hij he]
      simp [e₀, symPairFun_eq_ite]
    · intro e _ hee₀
      have hne : s(i, j) ≠ e.1 := fun h ↦ hee₀ (Subtype.ext h.symm)
      simp [symPairVec_apply, symPairFun_eq_ite, hne]
    · intro h; exact (h (Finset.mem_univ e₀)).elim

/-- Explicit basis of `symEdgeSubmodule V` indexed by unordered non-diagonal pairs
`{e : Sym2 V // ¬e.IsDiag}`. -/
noncomputable def symEdgeBasis [Fintype V] :
    Module.Basis {e : Sym2 V // ¬e.IsDiag} ℝ (symEdgeSubmodule V) := by
  classical
  refine Module.Basis.mk (v := symPairVec) ?_ fun p _ ↦ ?_
  · exact linearIndependent_orthonormal_edgeInnerE symPairVec
      edgeInnerE_symPairVec_self edgeInnerE_symPairVec_ne
  · rw [← sum_edgeInnerE_smul_symPairVec p]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

@[simp] lemma symEdgeBasis_apply [Fintype V] (e : {e : Sym2 V // ¬e.IsDiag}) :
    symEdgeBasis e = symPairVec e := by
  rw [symEdgeBasis, Module.Basis.coe_mk]

/-- Dimension of the symmetric zero-diagonal edge space $\mathbb{G}_S^n$:
$\dim(\mathbb{G}_S^n) = \binom{|V|}{2}$. -/
theorem finrank_symEdgeSubmodule [Fintype V] :
    Module.finrank ℝ (symEdgeSubmodule V) = (Fintype.card V).choose 2 := by
  classical
  rw [Module.finrank_eq_card_basis (symEdgeBasis (V := V)), Sym2.card_subtype_not_diag]

/-- Dimension of the zero-diagonal edge space $\mathbb{G}^n$:
$\dim(\mathbb{G}^n) = |V| (|V| - 1)$. -/
theorem finrank_zeroDiagEdgeSubmodule [Fintype V] :
    Module.finrank ℝ (zeroDiagEdgeSubmodule V) = Fintype.card V * (Fintype.card V - 1) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (symEdgeSubmodule V) (skewEdgeSubmodule V)
  rw [symEdgeSubmodule_sup_skewEdgeSubmodule, symEdgeSubmodule_inf_skewEdgeSubmodule,
    finrank_bot, add_zero, finrank_symEdgeSubmodule, finrank_skewEdgeSubmodule,
    Nat.choose_two_right] at hsum
  have heven : 2 ∣ Fintype.card V * (Fintype.card V - 1) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (Fintype.card V - 1), by rw [hk]; ring⟩
    · exact ⟨Fintype.card V * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
  omega

end SymPairBasis

end Papers.arxiv_2204_11987
