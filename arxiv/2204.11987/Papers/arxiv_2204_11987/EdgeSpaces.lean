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

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Edge-Field Spaces and Orthogonal Projections for Weighted Complete Graphs

This module defines the Euclidean edge-field carriers $\mathbb{G}^n$ (zero-diagonal edge fields),
$\mathbb{G}_S^n$ (symmetric zero-diagonal edge fields), and $\mathbb{G}_A^n$ (skew-symmetric edge
fields, reusing `WeightedGraph.skewEdgeSubmodule`), together with the symmetric/skew orthogonal
projections `symPartCLM` and `skewPartCLM`.

## Main declarations

- **Edge embedding and `edgeInnerE` orthogonality**: `edgeVec`,
  `mem_skewEdgeSubmodule_diag_eq_zero`, `inner_skewEdge_symm_eq_zero`,
  `edgeInnerE_skewEdge_symm_eq_zero`, `edgeInner_skew_symm_eq_zero`,
  `mem_orthogonal_iff_edgeInnerE`, `starProjection_eq_iff_edgeInnerE`.
- **Symmetric and zero-diagonal submodules**: `IsSymEdgeField`, `zeroDiagEdgeSubmodule`,
  `symEdgeSubmodule`, `symEdgeSubmodule_inf_skewEdgeSubmodule`,
  `symEdgeSubmodule_sup_skewEdgeSubmodule`, `symEdgeSubmodule_le_orthogonal_skewEdgeSubmodule`.
- **Average-cost / excess-cost projections**: `symPartFun`, `skewPartFun`, `symPartCLM`,
  `skewPartCLM`, `coe_symPartCLM_eq_starProjection`, `coe_skewPartCLM_eq_starProjection`,
  `symPartCLM_add_skewPartCLM_of_mem_zeroDiag`.

## Source correspondence

Foundational carriers corresponding to `main.tex`
(`arXiv:2204.11987v1`):
- $\mathbb{G}_A^n$ (Section 2, , ):
  `WeightedGraph.skewEdgeSubmodule V`.
- $\mathbb{G}_S^n$ (Section 3, ): `symEdgeSubmodule V`.
- $\mathbb{G}^n$ and average/excess projections (Section 4): `zeroDiagEdgeSubmodule V`,
  `symPartCLM V`, `skewPartCLM V`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

/-! ### Edge-Vector Embedding and Skew-Symmetric Edge Space -/

section SkewEdge

variable {V : Type*}

/-- Every skew-symmetric edge vector in `skewEdgeSubmodule V` vanishes on the diagonal. -/
theorem mem_skewEdgeSubmodule_diag_eq_zero {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) (i : V) : p (i, i) = 0 :=
  isSkewEdgeField_diag (isSkewEdgeField_curry_of_mem hp) i

/-- Embed a bivariate edge weight function $f : V \to V \to \mathbb{R}$ into
`EuclideanSpace ℝ (V × V)`. -/
@[expose] def edgeVec (f : V → V → ℝ) : EuclideanSpace ℝ (V × V) :=
  WithLp.toLp 2 (fun e : V × V ↦ f e.1 e.2)

lemma edgeVec_def (f : V → V → ℝ) :
    edgeVec f = WithLp.toLp 2 (fun e : V × V ↦ f e.1 e.2) := rfl

@[simp, grind =] lemma edgeVec_apply (f : V → V → ℝ) (i j : V) : edgeVec f (i, j) = f i j := rfl

@[simp] lemma edgeVec_curry (p : EuclideanSpace ℝ (V × V)) :
    edgeVec (fun i j ↦ p (i, j)) = p := by
  ext ⟨i, j⟩; rfl

lemma edgeVec_injective : Function.Injective (@edgeVec V) := fun _ _ h ↦ by
  ext i j; exact congrArg (fun p : EuclideanSpace ℝ (V × V) ↦ p (i, j)) h

@[simp] lemma edgeVec_zero : edgeVec (0 : V → V → ℝ) = 0 := by ext ⟨i, j⟩; rfl

@[simp] lemma edgeVec_add (f g : V → V → ℝ) :
    edgeVec (f + g) = edgeVec f + edgeVec g := by ext ⟨i, j⟩; rfl

@[simp] lemma edgeVec_sub (f g : V → V → ℝ) :
    edgeVec (f - g) = edgeVec f - edgeVec g := by ext ⟨i, j⟩; rfl

@[simp] lemma edgeVec_neg (f : V → V → ℝ) : edgeVec (-f) = -edgeVec f := by ext ⟨i, j⟩; rfl

@[simp] lemma edgeVec_smul (c : ℝ) (f : V → V → ℝ) :
    edgeVec (c • f) = c • edgeVec f := by ext ⟨i, j⟩; rfl

lemma edgeVec_mem_skewEdgeSubmodule_iff {f : V → V → ℝ} :
    edgeVec f ∈ skewEdgeSubmodule V ↔ IsSkewEdgeField f := by
  simp only [mem_skewEdgeSubmodule_iff, isSkewEdgeField_iff, edgeVec_apply]

lemma edgeVec_mem_skewEdgeSubmodule {f : V → V → ℝ} (hf : IsSkewEdgeField f) :
    edgeVec f ∈ skewEdgeSubmodule V :=
  edgeVec_mem_skewEdgeSubmodule_iff.mpr hf

lemma edgeInnerE_edgeVec [Fintype V] (f g : V → V → ℝ) :
    edgeInnerE (edgeVec f) (edgeVec g) = edgeInner f g := by
  rw [edgeInnerE_eq_edgeInner]; rfl

/-- Any skew-symmetric edge vector is $\ell^2$-orthogonal to every symmetric edge vector. -/
theorem inner_skewEdge_symm_eq_zero [Fintype V] {p q : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) (hq : ∀ i j : V, q (i, j) = q (j, i)) :
    ⟪p, q⟫_ℝ = 0 := by
  have hp' : ∀ i j : V, p (i, j) = -p (j, i) := mem_skewEdgeSubmodule_iff.mp hp
  have hsum : ∑ i : V, ∑ j : V, p (i, j) * q (i, j) =
      -∑ i : V, ∑ j : V, p (i, j) * q (i, j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp' i j, hq i j]; ring
  have h0 : ∑ i : V, ∑ j : V, p (i, j) * q (i, j) = 0 := by linarith
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simpa [RCLike.inner_apply, mul_comm] using h0

/-- Any skew-symmetric edge vector has zero `edgeInnerE` pairing with every symmetric edge
vector. -/
theorem edgeInnerE_skewEdge_symm_eq_zero [Fintype V] {p q : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ skewEdgeSubmodule V) (hq : ∀ i j : V, q (i, j) = q (j, i)) :
    edgeInnerE p q = 0 := by
  rw [edgeInnerE_def, inner_skewEdge_symm_eq_zero hp hq, mul_zero]

/-- Any skew-symmetric edge field has zero `edgeInner` pairing with every symmetric edge field. -/
theorem edgeInner_skew_symm_eq_zero [Fintype V] {p q : V → V → ℝ}
    (hp : IsSkewEdgeField p) (hq : ∀ i j : V, q i j = q j i) :
    edgeInner p q = 0 := by
  rw [← edgeInnerE_edgeVec]
  exact edgeInnerE_skewEdge_symm_eq_zero (edgeVec_mem_skewEdgeSubmodule hp) hq

/-- Characterization of orthogonal complements in `EuclideanSpace ℝ (V × V)` via `edgeInnerE`. -/
theorem mem_orthogonal_iff_edgeInnerE [Fintype V]
    (K : Submodule ℝ (EuclideanSpace ℝ (V × V))) (p : EuclideanSpace ℝ (V × V)) :
    p ∈ Kᗮ ↔ ∀ q ∈ K, edgeInnerE p q = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · rw [edgeInnerE_def, real_inner_comm, h q hq, mul_zero]
  · have h0 := h q hq
    rw [edgeInnerE_def, real_inner_comm] at h0
    linarith

/-- Orthogonality of the projection residual with respect to `edgeInnerE`. -/
theorem edgeInnerE_sub_starProjection_eq_zero [Fintype V]
    (K : Submodule ℝ (EuclideanSpace ℝ (V × V)))
    (u : EuclideanSpace ℝ (V × V)) {w : EuclideanSpace ℝ (V × V)} (hw : w ∈ K) :
    edgeInnerE (u - K.starProjection u) w = 0 := by
  rw [edgeInnerE_def, K.starProjection_inner_eq_zero u w hw, mul_zero]

/-- Characterization of the orthogonal projection onto `K` via `edgeInnerE`. -/
theorem eq_starProjection_of_mem_of_edgeInnerE_eq_zero [Fintype V]
    (K : Submodule ℝ (EuclideanSpace ℝ (V × V)))
    {u v : EuclideanSpace ℝ (V × V)} (hv : v ∈ K)
    (hvo : ∀ w ∈ K, edgeInnerE (u - v) w = 0) :
    K.starProjection u = v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw ↦ ?_
  have h0 := hvo w hw
  rw [edgeInnerE_def] at h0
  linarith

/-- Equivalence characterizing `K.starProjection u = v` via membership in `K` and `edgeInnerE`
orthogonality of `u - v`. -/
theorem starProjection_eq_iff_edgeInnerE [Fintype V]
    (K : Submodule ℝ (EuclideanSpace ℝ (V × V)))
    {u v : EuclideanSpace ℝ (V × V)} :
    K.starProjection u = v ↔ v ∈ K ∧ ∀ w ∈ K, edgeInnerE (u - v) w = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hvo⟩ ↦ eq_starProjection_of_mem_of_edgeInnerE_eq_zero K hv hvo⟩
  subst h
  exact ⟨Submodule.starProjection_apply_mem K u, fun w hw ↦
    edgeInnerE_sub_starProjection_eq_zero K u hw⟩

end SkewEdge

/-! ### Symmetric and Zero-Diagonal Edge Fields ($\mathbb{G}_S^n$ and $\mathbb{G}^n$) -/

section SymEdgeFields

variable {V : Type*}

/-- An edge field $p : V \to V \to \mathbb{R}$ is a symmetric zero-diagonal edge field if
$p(i, j) = p(j, i)$ for all $i, j$ and $p(i, i) = 0$ for all $i$. -/
@[expose] def IsSymEdgeField (p : V → V → ℝ) : Prop :=
  (∀ i j, p i j = p j i) ∧ ∀ i, p i i = 0

lemma isSymEdgeField_def (p : V → V → ℝ) :
    IsSymEdgeField p = ((∀ i j, p i j = p j i) ∧ ∀ i, p i i = 0) := rfl

@[simp, grind =] lemma isSymEdgeField_iff (p : V → V → ℝ) :
    IsSymEdgeField p ↔ (∀ i j, p i j = p j i) ∧ ∀ i, p i i = 0 := Iff.rfl

lemma IsSymEdgeField.symm {p : V → V → ℝ} (hp : IsSymEdgeField p) (i j : V) :
    p i j = p j i := hp.1 i j

lemma IsSymEdgeField.diag {p : V → V → ℝ} (hp : IsSymEdgeField p) (i : V) :
    p i i = 0 := hp.2 i

lemma isSymEdgeField_zero : IsSymEdgeField (0 : V → V → ℝ) := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

lemma isSymEdgeField_add {p q : V → V → ℝ} (hp : IsSymEdgeField p) (hq : IsSymEdgeField q) :
    IsSymEdgeField (p + q) :=
  ⟨fun i j ↦ by simp only [Pi.add_apply, hp.symm i j, hq.symm i j],
    fun i ↦ by simp only [Pi.add_apply, hp.diag i, hq.diag i, add_zero]⟩

lemma isSymEdgeField_neg {p : V → V → ℝ} (hp : IsSymEdgeField p) :
    IsSymEdgeField (-p) :=
  ⟨fun i j ↦ by simp only [Pi.neg_apply, hp.symm i j],
    fun i ↦ by simp only [Pi.neg_apply, hp.diag i, neg_zero]⟩

lemma isSymEdgeField_sub {p q : V → V → ℝ} (hp : IsSymEdgeField p) (hq : IsSymEdgeField q) :
    IsSymEdgeField (p - q) :=
  ⟨fun i j ↦ by simp only [Pi.sub_apply, hp.symm i j, hq.symm i j],
    fun i ↦ by simp only [Pi.sub_apply, hp.diag i, hq.diag i, sub_zero]⟩

lemma isSymEdgeField_smul (c : ℝ) {p : V → V → ℝ} (hp : IsSymEdgeField p) :
    IsSymEdgeField (c • p) :=
  ⟨fun i j ↦ by simp only [Pi.smul_apply, smul_eq_mul, hp.symm i j],
    fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul, hp.diag i, mul_zero]⟩

lemma isSymEdgeField_of_isGraphWeight {ω : V → V → ℝ} (hω : IsGraphWeight ω) :
    IsSymEdgeField ω :=
  ⟨hω.symm, hω.diag⟩

/-- The Hilbert subspace $\mathbb{G}^n$ of zero-diagonal edge fields in
`EuclideanSpace ℝ (V × V)`. -/
@[expose] def zeroDiagEdgeSubmodule (V : Type*) : Submodule ℝ (EuclideanSpace ℝ (V × V)) where
  carrier := {p | ∀ i : V, p (i, i) = 0}
  zero_mem' := by simp
  add_mem' hp hq i := by simp only [PiLp.add_apply, hp i, hq i, add_zero]
  smul_mem' c _ hp i := by simp only [PiLp.smul_apply, smul_eq_mul, hp i, mul_zero]

lemma zeroDiagEdgeSubmodule_def :
    (zeroDiagEdgeSubmodule V : Set (EuclideanSpace ℝ (V × V))) = {p | ∀ i : V, p (i, i) = 0} :=
  rfl

@[simp, grind =] lemma mem_zeroDiagEdgeSubmodule_iff {p : EuclideanSpace ℝ (V × V)} :
    p ∈ zeroDiagEdgeSubmodule V ↔ ∀ i : V, p (i, i) = 0 := Iff.rfl

lemma edgeVec_mem_zeroDiagEdgeSubmodule_iff {f : V → V → ℝ} :
    edgeVec f ∈ zeroDiagEdgeSubmodule V ↔ ∀ i : V, f i i = 0 := by
  simp only [mem_zeroDiagEdgeSubmodule_iff, edgeVec_apply]

/-- The Hilbert subspace $\mathbb{G}_S^n$ of symmetric zero-diagonal edge fields in
`EuclideanSpace ℝ (V × V)`. -/
@[expose] def symEdgeSubmodule (V : Type*) : Submodule ℝ (EuclideanSpace ℝ (V × V)) where
  carrier := {p | (∀ i j : V, p (i, j) = p (j, i)) ∧ ∀ i : V, p (i, i) = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' hp hq :=
    ⟨fun i j ↦ by simp only [PiLp.add_apply, hp.1 i j, hq.1 i j],
      fun i ↦ by simp only [PiLp.add_apply, hp.2 i, hq.2 i, add_zero]⟩
  smul_mem' c _ hp :=
    ⟨fun i j ↦ by simp only [PiLp.smul_apply, smul_eq_mul, hp.1 i j],
      fun i ↦ by simp only [PiLp.smul_apply, smul_eq_mul, hp.2 i, mul_zero]⟩

lemma symEdgeSubmodule_def :
    (symEdgeSubmodule V : Set (EuclideanSpace ℝ (V × V))) =
      {p | (∀ i j : V, p (i, j) = p (j, i)) ∧ ∀ i : V, p (i, i) = 0} := rfl

@[simp, grind =] lemma mem_symEdgeSubmodule_iff {p : EuclideanSpace ℝ (V × V)} :
    p ∈ symEdgeSubmodule V ↔ (∀ i j : V, p (i, j) = p (j, i)) ∧ ∀ i : V, p (i, i) = 0 :=
  Iff.rfl

lemma isSymEdgeField_curry_of_mem {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) :
    IsSymEdgeField (fun i j ↦ p (i, j)) := hp

lemma edgeVec_mem_symEdgeSubmodule_iff {f : V → V → ℝ} :
    edgeVec f ∈ symEdgeSubmodule V ↔ IsSymEdgeField f := by
  simp only [mem_symEdgeSubmodule_iff, isSymEdgeField_iff, edgeVec_apply]

lemma edgeVec_mem_symEdgeSubmodule {f : V → V → ℝ} (hf : IsSymEdgeField f) :
    edgeVec f ∈ symEdgeSubmodule V :=
  edgeVec_mem_symEdgeSubmodule_iff.mpr hf

lemma symEdgeSubmodule_le_zeroDiagEdgeSubmodule :
    symEdgeSubmodule V ≤ zeroDiagEdgeSubmodule V := fun _ hp ↦ hp.2

lemma skewEdgeSubmodule_le_zeroDiagEdgeSubmodule :
    skewEdgeSubmodule V ≤ zeroDiagEdgeSubmodule V := fun _ hp ↦
  mem_skewEdgeSubmodule_diag_eq_zero hp

/-- Symmetric (average-cost) part $\frac{1}{2}(w(i, j) + w(j, i))$ of an edge weight $w$. -/
@[expose] noncomputable def symPartFun (w : V → V → ℝ) (i j : V) : ℝ :=
  (1 / 2 : ℝ) * (w i j + w j i)

lemma symPartFun_def (w : V → V → ℝ) (i j : V) :
    symPartFun w i j = (1 / 2 : ℝ) * (w i j + w j i) := rfl

@[simp, grind =] lemma symPartFun_apply (w : V → V → ℝ) (i j : V) :
    symPartFun w i j = (1 / 2 : ℝ) * (w i j + w j i) := rfl

/-- Skew-symmetric (excess-cost) part $\frac{1}{2}(w(i, j) - w(j, i))$ of an edge weight $w$. -/
@[expose] noncomputable def skewPartFun (w : V → V → ℝ) (i j : V) : ℝ :=
  (1 / 2 : ℝ) * (w i j - w j i)

lemma skewPartFun_def (w : V → V → ℝ) (i j : V) :
    skewPartFun w i j = (1 / 2 : ℝ) * (w i j - w j i) := rfl

@[simp, grind =] lemma skewPartFun_apply (w : V → V → ℝ) (i j : V) :
    skewPartFun w i j = (1 / 2 : ℝ) * (w i j - w j i) := rfl

lemma symPartFun_symm (w : V → V → ℝ) (i j : V) : symPartFun w i j = symPartFun w j i := by
  simp only [symPartFun_apply, add_comm]

lemma isSymEdgeField_symPartFun {w : V → V → ℝ} (hw : ∀ i, w i i = 0) :
    IsSymEdgeField (symPartFun w) :=
  ⟨symPartFun_symm w, fun i ↦ by simp [symPartFun_apply, hw i]⟩

lemma isSkewEdgeField_skewPartFun (w : V → V → ℝ) : IsSkewEdgeField (skewPartFun w) :=
  fun i j ↦ by simp only [skewPartFun_apply]; ring

lemma symPartFun_add_skewPartFun (w : V → V → ℝ) : symPartFun w + skewPartFun w = w := by
  ext i j; simp only [Pi.add_apply, symPartFun_apply, skewPartFun_apply]; ring

@[simp] lemma symPartFun_zero : symPartFun (0 : V → V → ℝ) = 0 := by ext i j; simp
@[simp] lemma skewPartFun_zero : skewPartFun (0 : V → V → ℝ) = 0 := by ext i j; simp

lemma symPartFun_add (u v : V → V → ℝ) : symPartFun (u + v) = symPartFun u + symPartFun v := by
  ext i j; simp only [symPartFun_apply, Pi.add_apply]; ring

lemma skewPartFun_add (u v : V → V → ℝ) :
    skewPartFun (u + v) = skewPartFun u + skewPartFun v := by
  ext i j; simp only [skewPartFun_apply, Pi.add_apply]; ring

lemma symPartFun_smul (c : ℝ) (w : V → V → ℝ) : symPartFun (c • w) = c • symPartFun w := by
  ext i j; simp only [symPartFun_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma skewPartFun_smul (c : ℝ) (w : V → V → ℝ) : skewPartFun (c • w) = c • skewPartFun w := by
  ext i j; simp only [skewPartFun_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma symPartFun_of_symm {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    symPartFun w = w := by
  ext i j; simp only [symPartFun_apply, hw j i]; ring

lemma skewPartFun_of_symm {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    skewPartFun w = 0 := by
  ext i j; simp only [skewPartFun_apply, hw j i, sub_self, mul_zero, Pi.zero_apply]

lemma symPartFun_of_isSkew {w : V → V → ℝ} (hw : IsSkewEdgeField w) :
    symPartFun w = 0 := by
  ext i j; simp only [symPartFun_apply, hw j i, add_neg_cancel, mul_zero, Pi.zero_apply]

lemma skewPartFun_of_isSkew {w : V → V → ℝ} (hw : IsSkewEdgeField w) :
    skewPartFun w = w := by
  ext i j; simp only [skewPartFun_apply, hw j i]; ring

/-- Direct-sum intersection: $\mathbb{G}_S^n \cap \mathbb{G}_A^n = \{0\}$. -/
theorem symEdgeSubmodule_inf_skewEdgeSubmodule :
    symEdgeSubmodule V ⊓ skewEdgeSubmodule V = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨hp_sym, hp_skew⟩
  rw [Submodule.mem_bot]
  ext ⟨i, j⟩
  have h1 := hp_sym.1 i j
  have h2 := mem_skewEdgeSubmodule_iff.mp hp_skew i j
  simp only [PiLp.zero_apply]
  linarith

/-- Direct-sum span: $\mathbb{G}_S^n + \mathbb{G}_A^n = \mathbb{G}^n$. -/
theorem symEdgeSubmodule_sup_skewEdgeSubmodule :
    symEdgeSubmodule V ⊔ skewEdgeSubmodule V = zeroDiagEdgeSubmodule V := by
  apply le_antisymm
  · exact sup_le symEdgeSubmodule_le_zeroDiagEdgeSubmodule
      skewEdgeSubmodule_le_zeroDiagEdgeSubmodule
  · intro p hp
    rw [Submodule.mem_sup]
    refine ⟨edgeVec (symPartFun fun i j ↦ p (i, j)),
      edgeVec_mem_symEdgeSubmodule (isSymEdgeField_symPartFun hp),
      edgeVec (skewPartFun fun i j ↦ p (i, j)),
      edgeVec_mem_skewEdgeSubmodule (isSkewEdgeField_skewPartFun _), ?_⟩
    rw [← edgeVec_add, symPartFun_add_skewPartFun, edgeVec_curry]

/-- Orthogonality of $\mathbb{G}_S^n$ and $\mathbb{G}_A^n$ in `EuclideanSpace ℝ (V × V)`. -/
theorem symEdgeSubmodule_le_orthogonal_skewEdgeSubmodule [Fintype V] :
    symEdgeSubmodule V ≤ (skewEdgeSubmodule V)ᗮ := fun _ hp _ hq ↦
  inner_skewEdge_symm_eq_zero hq hp.1

/-- Any skew-symmetric edge field in $\mathbb{G}_A^n$ is orthogonal in
`EuclideanSpace ℝ (V × V)` to $\mathbb{G}_S^n$. -/
theorem skewEdgeSubmodule_le_orthogonal_symEdgeSubmodule [Fintype V] :
    skewEdgeSubmodule V ≤ (symEdgeSubmodule V)ᗮ := fun _ hp _ hq ↦ by
  rw [real_inner_comm]
  exact inner_skewEdge_symm_eq_zero hp hq.1

section Projections

/-- Continuous linear projection from `EuclideanSpace ℝ (V × V)` onto `symEdgeSubmodule V`,
averaging off-diagonal opposite edges and zeroing the diagonal. -/
noncomputable def symPartCLM (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] symEdgeSubmodule V :=
  LinearMap.toContinuousLinearMap
    { toFun p := ⟨edgeVec (fun i j ↦ by
          classical exact if i = j then 0 else symPartFun (fun a b ↦ p (a, b)) i j),
        edgeVec_mem_symEdgeSubmodule ⟨fun i j ↦ by
          classical
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij, symPartFun_apply, add_comm],
          fun i ↦ by classical simp⟩⟩
      map_add' p q := by
        ext ⟨i, j⟩
        classical
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, symPartFun_apply]; ring
      map_smul' c p := by
        ext ⟨i, j⟩
        classical
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, symPartFun_apply]; ring }

lemma symPartCLM_apply [Fintype V] (p : EuclideanSpace ℝ (V × V)) (i j : V) [Decidable (i = j)] :
    (symPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j) =
      if i = j then 0 else symPartFun (fun a b ↦ p (a, b)) i j := by
  classical
  dsimp [symPartCLM]
  split_ifs with hij
  · simp [hij]
  · simp [hij]

lemma symPartCLM_apply_of_mem_zeroDiag [Fintype V] {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) (i j : V) :
    (symPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j) = symPartFun (fun a b ↦ p (a, b)) i j := by
  classical
  rw [symPartCLM_apply]
  split_ifs with hij
  · subst hij; simp [symPartFun_apply, hp i]
  · rfl

/-- `symPartCLM V` coincides with the Hilbert-space orthogonal projection onto
`symEdgeSubmodule V`. -/
theorem coe_symPartCLM_eq_starProjection [Fintype V] (p : EuclideanSpace ℝ (V × V)) :
    (symPartCLM V p : EuclideanSpace ℝ (V × V)) = (symEdgeSubmodule V).starProjection p := by
  classical
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (symPartCLM V p).2 fun w hw ↦ ?_
  have hsum : ∑ i : V, ∑ j : V,
      (p (i, j) - (symPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) =
      -∑ i : V, ∑ j : V,
        (p (i, j) - (symPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hw.2 i]
    · have hji : j ≠ i := Ne.symm hij
      simp only [symPartCLM_apply, symPartFun_apply, hw.1 i j, hij, ↓reduceIte, hji]
      ring
  have h0 : ∑ i : V, ∑ j : V,
      (p (i, j) - (symPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) = 0 := by
    linarith
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simpa [RCLike.inner_apply, mul_comm] using h0

/-- Continuous linear projection from `EuclideanSpace ℝ (V × V)` onto `skewEdgeSubmodule V`. -/
noncomputable def skewPartCLM (V : Type*) [Fintype V] :
    EuclideanSpace ℝ (V × V) →L[ℝ] skewEdgeSubmodule V :=
  LinearMap.toContinuousLinearMap
    { toFun p := ⟨edgeVec (skewPartFun fun a b ↦ p (a, b)),
        edgeVec_mem_skewEdgeSubmodule (isSkewEdgeField_skewPartFun _)⟩
      map_add' p q := by
        ext ⟨i, j⟩; simp [skewPartFun_apply]; ring
      map_smul' c p := by
        ext ⟨i, j⟩; simp [skewPartFun_apply]; ring }

@[simp, grind =] lemma skewPartCLM_apply [Fintype V] (p : EuclideanSpace ℝ (V × V)) (i j : V) :
    (skewPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j) =
      skewPartFun (fun a b ↦ p (a, b)) i j := by
  dsimp [skewPartCLM]

/-- `skewPartCLM V` coincides with the Hilbert-space orthogonal projection onto
`skewEdgeSubmodule V`. -/
theorem coe_skewPartCLM_eq_starProjection [Fintype V] (p : EuclideanSpace ℝ (V × V)) :
    (skewPartCLM V p : EuclideanSpace ℝ (V × V)) = (skewEdgeSubmodule V).starProjection p := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (skewPartCLM V p).2 fun w hw ↦ ?_
  have hw' := mem_skewEdgeSubmodule_iff.mp hw
  have hsum : ∑ i : V, ∑ j : V,
      (p (i, j) - (skewPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) =
      -∑ i : V, ∑ j : V,
        (p (i, j) - (skewPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [skewPartCLM_apply, skewPartFun_apply, hw' i j]
    ring
  have h0 : ∑ i : V, ∑ j : V,
      (p (i, j) - (skewPartCLM V p : EuclideanSpace ℝ (V × V)) (i, j)) * w (i, j) = 0 := by
    linarith
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simpa [RCLike.inner_apply, mul_comm] using h0

/-- For every zero-diagonal edge vector $p \in \mathbb{G}^n$,
`symPartCLM V p + skewPartCLM V p = p`. -/
theorem symPartCLM_add_skewPartCLM_of_mem_zeroDiag [Fintype V] {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) :
    (symPartCLM V p : EuclideanSpace ℝ (V × V)) +
      (skewPartCLM V p : EuclideanSpace ℝ (V × V)) = p := by
  ext ⟨i, j⟩
  simp only [PiLp.add_apply, symPartCLM_apply_of_mem_zeroDiag hp, skewPartCLM_apply,
    symPartFun_apply, skewPartFun_apply]
  ring

end Projections

end SymEdgeFields

end Papers.arxiv_2204_11987
