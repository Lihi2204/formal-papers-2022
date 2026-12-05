module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Basis.RotaBasisConjecture
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generalized Spline Modules, Flow-Up Classes, and Family Determinants

Core definitions and foundational API for generalized spline modules over commutative rings,
flow-up classes and minimal flow-up elements of submodules of $R^n$, matrix representations and
determinants of ordered families, and concrete $3$-cycle examples from Kariane Calta and
Lauren L. Rose, *Determinantal Conditions for Modules of Generalized Splines* (arXiv:2208.13062).

## Main declarations

* `Papers.arxiv_2208_13062.splineModule`, `Papers.arxiv_2208_13062.mem_splineModule_iff`,
  `Papers.arxiv_2208_13062.mem_splineModule_iff_mem_span_singleton`,
  `Papers.arxiv_2208_13062.edgeLabelProd`: generalized spline submodule $R_{(G,A)} \subseteq R^V$
  and the edge-label product.
* `Papers.arxiv_2208_13062.flowUpClass`, `Papers.arxiv_2208_13062.zeroFlowUpClass`,
  `Papers.arxiv_2208_13062.IsFlowUpBasis`, `Papers.arxiv_2208_13062.HasFlowUpBasis`,
  `Papers.arxiv_2208_13062.nestedFlowUpSubmodule`, `Papers.arxiv_2208_13062.leadingTermIdeal`,
  `Papers.arxiv_2208_13062.IsMinimalFlowUp`: flow-up classes, their partition of $M$, flow-up
  bases, leading-term ideals, and minimal flow-up elements.
* `Papers.arxiv_2208_13062.ofFamily`, `Papers.arxiv_2208_13062.familyMatrix`,
  `Papers.arxiv_2208_13062.familyDet`: column-family matrices and their determinants, including
  lower-triangular determinant evaluation.
* `Papers.arxiv_2208_13062.cycleThree`, `Papers.arxiv_2208_13062.cycleThreeLabel`,
  `Papers.arxiv_2208_13062.mem_splineModule_cycleThree_iff`,
  `Papers.arxiv_2208_13062.example2_6_spline_mem_text`,
  `Papers.arxiv_2208_13062.example2_6_spline_mem_figure`: the labeled $3$-cycle $C_3$ and
  Section 2 examples.

## Source correspondence

* Section 2 (Preliminaries):
  - Definition 2.1 (`splineModule`, `mem_splineModule_iff`,
    `mem_splineModule_iff_mem_span_singleton`).
  - Remark 2.2(1)–(2) (`zero_mem_splineModule`, `const_mem_splineModule`, `one_mem_splineModule`,
    and the `Submodule R (V → R)` structure).
  - Definition 2.3 (`flowUpClass`, `zeroFlowUpClass`, `IsFlowUpBasis`, `HasFlowUpBasis`).
  - Remark 2.4(1) (`disjoint_flowUpClass`, `disjoint_flowUpClass_zero`,
    `existsUnique_flowUpClass_of_ne_zero`, `mem_flowUpClass_or_zero`) and Remark 2.4(2)
    (`nestedFlowUpSubmodule`).
  - Example 2.5 (`cycleThree`, `cycleThreeLabel`, `mem_splineModule_cycleThree_iff`).
  - Example 2.6 (`example2_6_spline_mem_text`, `example2_6_spline_mem_figure`).
* Section 3 (Flow-up Class Bases):
  - Definition 3.1 & Lemma 2 (`leadingTermIdeal`, `mem_leadingTermIdeal_iff`,
    `mem_leadingTermIdeal_iff_eq_zero_or_exists_mem_flowUpClass`).
  - Definition 3.2 & subsequent uniqueness remark (`IsMinimalFlowUp`,
    `IsMinimalFlowUp.dvd_of_mem_flowUpClass`, `IsMinimalFlowUp.associated_leadingTerm`).
* Section 4 (Determinants):
  - Definition 4.1 (`ofFamily`, `familyMatrix`, `familyDet`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Generalized spline modules and edge-label products -/

section SplineModule

variable {R V : Type*} [CommRing R]

/-- The $R$-module of generalized splines on a simple graph $G$ with edge labels
$A : G.\mathrm{edgeSet} \to R$. A vertex labeling $f : V \to R$ is a generalized spline if
$A(\{u, v\}) \mid f(u) - f(v)$ for every adjacent pair $u, v \in V$. -/
def splineModule (G : SimpleGraph V) (A : G.edgeSet → R) : Submodule R (V → R) where
  carrier := {f : V → R | ∀ (u v : V) (h : G.Adj u v), A ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ∣ f u - f v}
  add_mem' {f g} hf hg u v h := by
    have hsub : (f + g) u - (f + g) v = (f u - f v) + (g u - g v) := by
      simp only [Pi.add_apply]
      ring
    rw [hsub]
    exact dvd_add (hf u v h) (hg u v h)
  zero_mem' u v _ := by
    simp only [Pi.zero_apply, sub_self, dvd_zero]
  smul_mem' r {f} hf u v h := by
    have hsub : (r • f) u - (r • f) v = r * (f u - f v) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    exact dvd_mul_of_dvd_right (hf u v h) r

/-- Membership in `splineModule` in terms of edge-label divisibility. -/
@[simp]
theorem mem_splineModule_iff {G : SimpleGraph V} {A : G.edgeSet → R} {f : V → R} :
    f ∈ splineModule G A ↔
      ∀ (u v : V) (h : G.Adj u v), A ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ∣ f u - f v :=
  Iff.rfl

/-- Membership in `splineModule` expressed via principal ideals. -/
theorem mem_splineModule_iff_mem_span_singleton {G : SimpleGraph V} {A : G.edgeSet → R}
    {f : V → R} :
    f ∈ splineModule G A ↔
      ∀ (u v : V) (h : G.Adj u v), f u - f v ∈ Ideal.span {A ⟨s(u, v), G.mem_edgeSet.mpr h⟩} := by
  simp only [mem_splineModule_iff, Ideal.mem_span_singleton]

/-- The zero vertex labeling belongs to every generalized spline module. -/
theorem zero_mem_splineModule (G : SimpleGraph V) (A : G.edgeSet → R) :
    (0 : V → R) ∈ splineModule G A :=
  (splineModule G A).zero_mem

/-- Every constant vertex labeling belongs to every generalized spline module. -/
theorem const_mem_splineModule (G : SimpleGraph V) (A : G.edgeSet → R) (r : R) :
    Function.const V r ∈ splineModule G A := by
  intro u v _
  simp only [Function.const_apply, sub_self, dvd_zero]

/-- The constant-one vertex labeling belongs to every generalized spline module. -/
theorem one_mem_splineModule (G : SimpleGraph V) (A : G.edgeSet → R) :
    (fun _ : V ↦ (1 : R)) ∈ splineModule G A :=
  const_mem_splineModule G A 1

end SplineModule

section EdgeLabelProd

/-- The product of all edge labels of a graph $G$ in a commutative monoid $R$, defined via
`finprod` so it requires no decidability or `Fintype` instance on `G.edgeSet`. -/
noncomputable def edgeLabelProd {R V : Type*} [CommMonoid R]
    (G : SimpleGraph V) (A : G.edgeSet → R) : R :=
  ∏ᶠ e : G.edgeSet, A e

/-- Definitional unfolding lemma for `edgeLabelProd`. -/
theorem edgeLabelProd_def {R V : Type*} [CommMonoid R]
    (G : SimpleGraph V) (A : G.edgeSet → R) :
    edgeLabelProd G A = ∏ᶠ e : G.edgeSet, A e :=
  rfl

/-- When `G.edgeSet` has a `Fintype` instance, `edgeLabelProd` equals the finite product over
`G.edgeSet`. -/
theorem edgeLabelProd_eq_prod_of_fintype {R V : Type*} [CommMonoid R]
    (G : SimpleGraph V) (A : G.edgeSet → R) [Fintype G.edgeSet] :
    edgeLabelProd G A = ∏ e : G.edgeSet, A e := by
  rw [edgeLabelProd_def, finprod_eq_prod_of_fintype]

/-- Over an integral domain, the finitely supported product of nonzero edge labels is nonzero. -/
theorem edgeLabelProd_ne_zero {R V : Type*} [CommRing R] [IsDomain R]
    (G : SimpleGraph V) (A : G.edgeSet → R) (hA : ∀ e : G.edgeSet, A e ≠ 0) :
    edgeLabelProd G A ≠ 0 := by
  rw [edgeLabelProd_def]
  exact finprod_ne_zero hA

/-- On a graph with finitely many vertices over a commutative monoid, each edge label divides the
product of all edge labels. -/
theorem edgeLabel_dvd_edgeLabelProd {R V : Type*} [CommMonoid R] [Finite V]
    (G : SimpleGraph V) (A : G.edgeSet → R) (e : G.edgeSet) :
    A e ∣ edgeLabelProd G A := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeLabelProd_def, finprod_eq_prod_of_fintype (f := A)]
  exact Finset.dvd_prod_of_mem A (Finset.mem_univ e)

end EdgeLabelProd

/-! ### 2. Flow-up classes, leading-term ideals, and minimal elements -/

section FlowUp

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The $i$-th non-zero flow-up class $\mathcal{F}_i$ of a submodule $M \subseteq R^n$, consisting
of elements whose first $i$ coordinates vanish and whose $i$-th coordinate is nonzero. -/
def flowUpClass (M : Submodule R (Fin n → R)) (i : Fin n) : Set M :=
  {F : M | (∀ j : Fin n, j < i → (F : Fin n → R) j = 0) ∧ (F : Fin n → R) i ≠ 0}

/-- The zero flow-up class $\mathcal{F}_n = \{0\}$ of a submodule $M \subseteq R^n$. -/
def zeroFlowUpClass (M : Submodule R (Fin n → R)) : Set M :=
  {0}

/-- Membership in `flowUpClass`. -/
@[simp]
theorem mem_flowUpClass_iff {M : Submodule R (Fin n → R)} {i : Fin n} {F : M} :
    F ∈ flowUpClass M i ↔
      (∀ j : Fin n, j < i → (F : Fin n → R) j = 0) ∧ (F : Fin n → R) i ≠ 0 :=
  Iff.rfl

/-- Membership in `zeroFlowUpClass`. -/
@[simp]
theorem mem_zeroFlowUpClass_iff {M : Submodule R (Fin n → R)} {F : M} :
    F ∈ zeroFlowUpClass M ↔ F = 0 :=
  Iff.rfl

/-- Any element belonging to a non-zero flow-up class is nonzero. -/
theorem ne_zero_of_mem_flowUpClass {M : Submodule R (Fin n → R)} {i : Fin n} {F : M}
    (hF : F ∈ flowUpClass M i) : F ≠ 0 := by
  intro h0
  apply hF.2
  simp [h0]

/-- Distinct non-zero flow-up classes of a submodule are disjoint. -/
theorem disjoint_flowUpClass (M : Submodule R (Fin n → R)) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (flowUpClass M i) (flowUpClass M j) := by
  rw [Set.disjoint_left]
  intro F hFi hFj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hFi.2 (hFj.1 i hlt)
  · exact hFj.2 (hFi.1 j hgt)

/-- Every non-zero flow-up class is disjoint from the zero flow-up class. -/
theorem disjoint_flowUpClass_zero (M : Submodule R (Fin n → R)) (i : Fin n) :
    Disjoint (flowUpClass M i) (zeroFlowUpClass M) := by
  rw [Set.disjoint_left]
  intro F hFi hF0
  exact ne_zero_of_mem_flowUpClass hFi hF0

/-- Every nonzero element of $M \subseteq R^n$ belongs to a unique non-zero flow-up class. -/
theorem existsUnique_flowUpClass_of_ne_zero {M : Submodule R (Fin n → R)} {F : M} (hF : F ≠ 0) :
    ∃! i : Fin n, F ∈ flowUpClass M i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, (F : Fin n → R) ⟨k, hk⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF
    ext j
    exact hall j.1 j.2
  let k := Nat.find hex
  have hk_spec : ∃ hk : k < n, (F : Fin n → R) ⟨k, hk⟩ ≠ 0 := Nat.find_spec hex
  obtain ⟨hk, hFk⟩ := hk_spec
  refine ⟨⟨k, hk⟩, ⟨?_, hFk⟩, ?_⟩
  · intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨j.2, hne⟩
  · intro i hi
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_flowUpClass M hne) hi ⟨fun j hj ↦ by
      by_contra hne'
      exact Nat.find_min hex hj ⟨j.2, hne'⟩, hFk⟩

/-- Every element of $M \subseteq R^n$ lies either in some non-zero flow-up class or in the zero
flow-up class. -/
theorem mem_flowUpClass_or_zero (M : Submodule R (Fin n → R)) (F : M) :
    (∃ i : Fin n, F ∈ flowUpClass M i) ∨ F ∈ zeroFlowUpClass M := by
  by_cases hF : F = 0
  · exact Or.inr hF
  · obtain ⟨i, hi, _⟩ := existsUnique_flowUpClass_of_ne_zero hF
    exact Or.inl ⟨i, hi⟩

/-- A family $B : \mathrm{Fin}\,n \to M$ is a flow-up class basis of $M \subseteq R^n$ if $B_i$
lies in the $i$-th flow-up class for each $i$ and $B$ is an $R$-basis family of $M$. -/
def IsFlowUpBasis (M : Submodule R (Fin n → R)) (B : Fin n → M) : Prop :=
  (∀ i : Fin n, B i ∈ flowUpClass M i) ∧ Module.IsBasisFamily R B

/-- A submodule $M \subseteq R^n$ has a flow-up class basis if there exists a family
$B : \mathrm{Fin}\,n \to M$ satisfying `IsFlowUpBasis`. -/
def HasFlowUpBasis (M : Submodule R (Fin n → R)) : Prop :=
  ∃ B : Fin n → M, IsFlowUpBasis M B

/-- Characterization of `IsFlowUpBasis`. -/
theorem isFlowUpBasis_iff {M : Submodule R (Fin n → R)} {B : Fin n → M} :
    IsFlowUpBasis M B ↔ (∀ i : Fin n, B i ∈ flowUpClass M i) ∧ Module.IsBasisFamily R B :=
  Iff.rfl

/-- Characterization of `HasFlowUpBasis`. -/
theorem hasFlowUpBasis_iff {M : Submodule R (Fin n → R)} :
    HasFlowUpBasis M ↔ ∃ B : Fin n → M, IsFlowUpBasis M B :=
  Iff.rfl

/-- The $i$-th element of a flow-up class basis belongs to the $i$-th flow-up class. -/
theorem IsFlowUpBasis.mem_flowUpClass {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) (i : Fin n) : B i ∈ flowUpClass M i :=
  hB.1 i

/-- Every flow-up class basis is a module basis family. -/
theorem IsFlowUpBasis.isBasisFamily {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) : Module.IsBasisFamily R B :=
  hB.2

/-- Bundled `Module.Basis` associated to a flow-up class basis. -/
noncomputable def IsFlowUpBasis.toBasis {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) : Module.Basis (Fin n) R M :=
  hB.2.toBasis

/-- Coercing `IsFlowUpBasis.toBasis` to a function recovers the underlying family. -/
@[simp]
theorem IsFlowUpBasis.coe_toBasis {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) : (hB.toBasis : Fin n → M) = B :=
  hB.2.coe_toBasis

/-- Evaluating `IsFlowUpBasis.toBasis` at $i$ yields $B(i)$. -/
@[simp]
theorem IsFlowUpBasis.toBasis_apply {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) (i : Fin n) : hB.toBasis i = B i :=
  hB.2.toBasis_apply i

/-- A submodule admitting a concrete flow-up class basis satisfies `HasFlowUpBasis`. -/
theorem IsFlowUpBasis.hasFlowUpBasis {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : IsFlowUpBasis M B) : HasFlowUpBasis M :=
  ⟨B, hB⟩

/-- Any submodule of $R^n$ with a flow-up class basis is a free $R$-module. -/
theorem HasFlowUpBasis.moduleFree {M : Submodule R (Fin n → R)} (hM : HasFlowUpBasis M) :
    Module.Free R M := by
  obtain ⟨_, hB⟩ := hM
  exact Module.Free.of_basis hB.toBasis

/-- The $i$-th nested flow-up submodule of $M \subseteq R^n$, consisting of all elements whose
first $i$ coordinates vanish (including $0$). -/
def nestedFlowUpSubmodule (M : Submodule R (Fin n → R)) (i : Fin n) : Submodule R M where
  carrier := {F : M | ∀ j : Fin n, j < i → (F : Fin n → R) j = 0}
  add_mem' {F G} hF hG j hj := by
    simp [hF j hj, hG j hj]
  zero_mem' j _ := by
    simp
  smul_mem' r {F} hF j hj := by
    simp [hF j hj]

/-- Membership in `nestedFlowUpSubmodule`. -/
@[simp]
theorem mem_nestedFlowUpSubmodule_iff {M : Submodule R (Fin n → R)} {i : Fin n} {F : M} :
    F ∈ nestedFlowUpSubmodule M i ↔ ∀ j : Fin n, j < i → (F : Fin n → R) j = 0 :=
  Iff.rfl

/-- The ideal $L(\mathcal{F}_i)$ of $i$-th coordinates of elements of $M \subseteq R^n$ whose
first $i$ coordinates vanish (equivalently, $0$ together with the leading terms of elements of
$\mathcal{F}_i$). -/
def leadingTermIdeal (M : Submodule R (Fin n → R)) (i : Fin n) : Ideal R where
  carrier := {r : R | ∃ F ∈ nestedFlowUpSubmodule M i, (F : Fin n → R) i = r}
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F + G, (nestedFlowUpSubmodule M i).add_mem hF hG, by simp⟩
  zero_mem' := ⟨0, (nestedFlowUpSubmodule M i).zero_mem, by simp⟩
  smul_mem' c := by
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨c • F, (nestedFlowUpSubmodule M i).smul_mem c hF, by simp⟩

/-- Membership in `leadingTermIdeal` via `nestedFlowUpSubmodule`. -/
theorem mem_leadingTermIdeal_iff {M : Submodule R (Fin n → R)} {i : Fin n} {r : R} :
    r ∈ leadingTermIdeal M i ↔ ∃ F ∈ nestedFlowUpSubmodule M i, (F : Fin n → R) i = r :=
  Iff.rfl

/-- An element $r \in R$ lies in the $i$-th leading-term ideal if and only if $r = 0$ or $r$ is
the $i$-th coordinate of an element in the $i$-th flow-up class. -/
theorem mem_leadingTermIdeal_iff_eq_zero_or_exists_mem_flowUpClass
    {M : Submodule R (Fin n → R)} {i : Fin n} {r : R} :
    r ∈ leadingTermIdeal M i ↔ r = 0 ∨ ∃ F ∈ flowUpClass M i, (F : Fin n → R) i = r := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    by_cases h0 : (F : Fin n → R) i = 0
    · exact Or.inl h0
    · exact Or.inr ⟨F, ⟨hF, h0⟩, rfl⟩
  · rintro (rfl | ⟨F, hF, rfl⟩)
    · exact (leadingTermIdeal M i).zero_mem
    · exact ⟨F, hF.1, rfl⟩

/-- The $i$-th coordinate of any element of `flowUpClass` belongs to `leadingTermIdeal`. -/
theorem leadingTerm_mem_leadingTermIdeal {M : Submodule R (Fin n → R)} {i : Fin n} {F : M}
    (hF : F ∈ flowUpClass M i) : (F : Fin n → R) i ∈ leadingTermIdeal M i :=
  ⟨F, hF.1, rfl⟩

/-- An element $B \in M$ is a minimal element of the $i$-th flow-up class $\mathcal{F}_i$ if
$B \in \mathcal{F}_i$ and its leading term generates the leading-term ideal
$L(\mathcal{F}_i)$. -/
def IsMinimalFlowUp (M : Submodule R (Fin n → R)) (i : Fin n) (B : M) : Prop :=
  B ∈ flowUpClass M i ∧ Ideal.span {(B : Fin n → R) i} = leadingTermIdeal M i

/-- Characterization of `IsMinimalFlowUp`. -/
theorem isMinimalFlowUp_iff {M : Submodule R (Fin n → R)} {i : Fin n} {B : M} :
    IsMinimalFlowUp M i B ↔
      B ∈ flowUpClass M i ∧ Ideal.span {(B : Fin n → R) i} = leadingTermIdeal M i :=
  Iff.rfl

/-- Every minimal flow-up element lies in the corresponding flow-up class. -/
theorem IsMinimalFlowUp.mem_flowUpClass {M : Submodule R (Fin n → R)} {i : Fin n} {B : M}
    (hB : IsMinimalFlowUp M i B) : B ∈ flowUpClass M i :=
  hB.1

/-- The leading term of a minimal flow-up element generates the leading-term ideal. -/
theorem IsMinimalFlowUp.span_eq_leadingTermIdeal {M : Submodule R (Fin n → R)} {i : Fin n} {B : M}
    (hB : IsMinimalFlowUp M i B) : Ideal.span {(B : Fin n → R) i} = leadingTermIdeal M i :=
  hB.2

/-- The leading term of a minimal element of $\mathcal{F}_i$ divides the leading term of every
element of $\mathcal{F}_i$. -/
theorem IsMinimalFlowUp.dvd_of_mem_flowUpClass {M : Submodule R (Fin n → R)} {i : Fin n} {B F : M}
    (hB : IsMinimalFlowUp M i B) (hF : F ∈ flowUpClass M i) :
    (B : Fin n → R) i ∣ (F : Fin n → R) i := by
  have hmem : (F : Fin n → R) i ∈ Ideal.span {(B : Fin n → R) i} := by
    rw [hB.span_eq_leadingTermIdeal]
    exact leadingTerm_mem_leadingTermIdeal hF
  exact Ideal.mem_span_singleton.mp hmem

/-- Over an integral domain, any two minimal elements of the same flow-up class have associated
leading terms (unique up to multiplication by a unit). -/
theorem IsMinimalFlowUp.associated_leadingTerm [IsDomain R] {M : Submodule R (Fin n → R)}
    {i : Fin n} {B₁ B₂ : M} (hB₁ : IsMinimalFlowUp M i B₁) (hB₂ : IsMinimalFlowUp M i B₂) :
    Associated ((B₁ : Fin n → R) i) ((B₂ : Fin n → R) i) := by
  rw [← Ideal.span_singleton_eq_span_singleton, hB₁.span_eq_leadingTermIdeal,
    hB₂.span_eq_leadingTermIdeal]

end FlowUp

/-! ### 3. Family matrices and determinants -/

section OfFamily

/-- The $n \times n$ matrix whose $j$-th column is the vector $C_j : \mathrm{Fin}\,n \to R$. -/
def ofFamily {R : Type*} {n : ℕ} (C : Fin n → (Fin n → R)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ C j i

/-- Definitional unfolding lemma for `ofFamily`. -/
theorem ofFamily_def {R : Type*} {n : ℕ} (C : Fin n → (Fin n → R)) :
    ofFamily C = Matrix.of fun i j ↦ C j i :=
  rfl

/-- Entry evaluation of `ofFamily`: entry $(i, j)$ is $C_j(i)$. -/
@[simp]
theorem ofFamily_apply {R : Type*} {n : ℕ} (C : Fin n → (Fin n → R)) (i j : Fin n) :
    ofFamily C i j = C j i :=
  rfl

/-- Multiplying `ofFamily C` on the right by a column vector $x$ produces the linear combination
$\sum_j x_j C_j$. -/
theorem ofFamily_mulVec {R : Type*} [CommSemiring R] {n : ℕ}
    (C : Fin n → (Fin n → R)) (x : Fin n → R) :
    (ofFamily C).mulVec x = ∑ j : Fin n, x j • C j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Right multiplication of `ofFamily B` by a matrix $A$ corresponds to taking the column linear
combinations $k \mapsto \sum_j A_{j,k} B_j$. -/
theorem ofFamily_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (B : Fin n → (Fin n → R)) (A : Matrix (Fin n) (Fin n) R) :
    ofFamily (fun k ↦ ∑ j : Fin n, A j k • B j) = ofFamily B * A := by
  ext i k
  simp [Matrix.mul_apply, mul_comm]

/-- If every column $C_j$ vanishes strictly above the diagonal ($i < j$), then `ofFamily C` is
lower triangular (`Matrix.BlockTriangular OrderDual.toDual`). -/
theorem ofFamily_blockTriangular_toDual {R : Type*} [Zero R] {n : ℕ}
    {C : Fin n → (Fin n → R)} (hC : ∀ i j : Fin n, i < j → C j i = 0) :
    (ofFamily C).BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact hC i j hij

/-- The determinant of a lower-triangular family matrix equals the product of its diagonal entries
$C_i(i)$. -/
theorem det_ofFamily_of_lowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    {C : Fin n → (Fin n → R)} (hC : ∀ i j : Fin n, i < j → C j i = 0) :
    (ofFamily C).det = ∏ i : Fin n, C i i := by
  have htri : (ofFamily C).IsLowerTriangular :=
    ofFamily_blockTriangular_toDual hC
  simpa using Matrix.det_of_isLowerTriangular (ofFamily C) htri

end OfFamily

section FamilyDet

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The $n \times n$ matrix whose columns are the underlying vectors of an ordered family
$C : \mathrm{Fin}\,n \to M$ in a submodule $M \subseteq R^n$. -/
def familyMatrix {M : Submodule R (Fin n → R)} (C : Fin n → M) : Matrix (Fin n) (Fin n) R :=
  ofFamily fun j ↦ (C j : Fin n → R)

/-- The determinant $\det[C_0, \ldots, C_{n-1}]$ of an ordered family $C : \mathrm{Fin}\,n \to M$
in a submodule $M \subseteq R^n$. -/
def familyDet {M : Submodule R (Fin n → R)} (C : Fin n → M) : R :=
  (familyMatrix C).det

/-- Definitional unfolding lemma for `familyMatrix`. -/
theorem familyMatrix_def {M : Submodule R (Fin n → R)} (C : Fin n → M) :
    familyMatrix C = ofFamily fun j ↦ (C j : Fin n → R) :=
  rfl

/-- Entry evaluation of `familyMatrix`. -/
@[simp]
theorem familyMatrix_apply {M : Submodule R (Fin n → R)} (C : Fin n → M) (i j : Fin n) :
    familyMatrix C i j = (C j : Fin n → R) i :=
  rfl

/-- Definitional unfolding lemma for `familyDet`. -/
theorem familyDet_def {M : Submodule R (Fin n → R)} (C : Fin n → M) :
    familyDet C = (familyMatrix C).det :=
  rfl

/-- If each $C_i$ lies in the $i$-th flow-up class of $M$, then the family determinant equals the
product of the leading terms $(C_i)_i$. -/
theorem familyDet_eq_prod_of_mem_flowUpClass {M : Submodule R (Fin n → R)} {C : Fin n → M}
    (hC : ∀ i : Fin n, C i ∈ flowUpClass M i) :
    familyDet C = ∏ i : Fin n, (C i : Fin n → R) i := by
  rw [familyDet_def, familyMatrix_def]
  exact det_ofFamily_of_lowerTriangular fun i j hij ↦ (hC j).1 i hij

/-- Over an integral domain, any family choosing one element from each non-zero flow-up class has
nonzero determinant. -/
theorem familyDet_ne_zero_of_mem_flowUpClass [IsDomain R] {M : Submodule R (Fin n → R)}
    {C : Fin n → M} (hC : ∀ i : Fin n, C i ∈ flowUpClass M i) :
    familyDet C ≠ 0 := by
  rw [familyDet_eq_prod_of_mem_flowUpClass hC, Finset.prod_ne_zero_iff]
  intro i _
  exact (hC i).2

end FamilyDet

/-! ### 4. The 3-cycle graph $C_3$ and Section 2 examples -/

/-- The $3$-cycle graph $C_3$ on $\mathrm{Fin}\,3$, realized as the complete graph $\top$ on
$3$ vertices. -/
def cycleThree : SimpleGraph (Fin 3) :=
  ⊤

/-- Definitional unfolding lemma for `cycleThree`. -/
theorem cycleThree_def : cycleThree = (⊤ : SimpleGraph (Fin 3)) :=
  rfl

/-- Two vertices in $C_3$ are adjacent if and only if they are distinct. -/
@[simp]
theorem cycleThree_adj (u v : Fin 3) : cycleThree.Adj u v ↔ u ≠ v :=
  SimpleGraph.top_adj u v

/-- The $3$-cycle $C_3$ is connected. -/
theorem cycleThree_connected : cycleThree.Connected :=
  ⟨SimpleGraph.preconnected_top⟩

/-- The edge labeling on `cycleThree` assigning $a$ to $\{0, 1\}$, $b$ to $\{1, 2\}$, and $c$ to
$\{2, 0\}$. -/
def cycleThreeLabel {R : Type*} (a b c : R) (e : cycleThree.edgeSet) : R :=
  Sym2.lift ⟨fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then a
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then b
    else c,
    fun u v ↦ by
      fin_cases u <;> fin_cases v <;> simp⟩ e.1

/-- Evaluation of `cycleThreeLabel` on edge $\{0, 1\}$. -/
@[simp]
theorem cycleThreeLabel_01 {R : Type*} (a b c : R) (h : s((0 : Fin 3), 1) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(0, 1), h⟩ = a := by
  simp [cycleThreeLabel]

/-- Evaluation of `cycleThreeLabel` on edge $\{1, 0\}$. -/
@[simp]
theorem cycleThreeLabel_10 {R : Type*} (a b c : R) (h : s((1 : Fin 3), 0) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(1, 0), h⟩ = a := by
  simp [cycleThreeLabel]

/-- Evaluation of `cycleThreeLabel` on edge $\{1, 2\}$. -/
@[simp]
theorem cycleThreeLabel_12 {R : Type*} (a b c : R) (h : s((1 : Fin 3), 2) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(1, 2), h⟩ = b := by
  simp [cycleThreeLabel]

/-- Evaluation of `cycleThreeLabel` on edge $\{2, 1\}$. -/
@[simp]
theorem cycleThreeLabel_21 {R : Type*} (a b c : R) (h : s((2 : Fin 3), 1) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(2, 1), h⟩ = b := by
  simp [cycleThreeLabel]

/-- Evaluation of `cycleThreeLabel` on edge $\{2, 0\}$. -/
@[simp]
theorem cycleThreeLabel_20 {R : Type*} (a b c : R) (h : s((2 : Fin 3), 0) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(2, 0), h⟩ = c := by
  simp [cycleThreeLabel]

/-- Evaluation of `cycleThreeLabel` on edge $\{0, 2\}$. -/
@[simp]
theorem cycleThreeLabel_02 {R : Type*} (a b c : R) (h : s((0 : Fin 3), 2) ∈ cycleThree.edgeSet) :
    cycleThreeLabel a b c ⟨s(0, 2), h⟩ = c := by
  simp [cycleThreeLabel]

private lemma cycleThree_adj_01 : cycleThree.Adj 0 1 := by
  rw [cycleThree_adj]
  decide

private lemma cycleThree_adj_12 : cycleThree.Adj 1 2 := by
  rw [cycleThree_adj]
  decide

private lemma cycleThree_adj_20 : cycleThree.Adj 2 0 := by
  rw [cycleThree_adj]
  decide

private lemma cycleThree_mem_01 : s((0 : Fin 3), 1) ∈ cycleThree.edgeSet :=
  cycleThree_adj_01

private lemma cycleThree_mem_12 : s((1 : Fin 3), 2) ∈ cycleThree.edgeSet :=
  cycleThree_adj_12

private lemma cycleThree_mem_20 : s((2 : Fin 3), 0) ∈ cycleThree.edgeSet :=
  cycleThree_adj_20

private theorem cycleThree_edge_cases (e : cycleThree.edgeSet) :
    e = ⟨s(0, 1), cycleThree_mem_01⟩ ∨
      e = ⟨s(1, 2), cycleThree_mem_12⟩ ∨
      e = ⟨s(2, 0), cycleThree_mem_20⟩ := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (cycleThree_adj u v).mp hs
    fin_cases u <;> fin_cases v
    · exact absurd rfl hne
    · left; exact Subtype.ext rfl
    · right; right; exact Subtype.ext Sym2.eq_swap
    · left; exact Subtype.ext Sym2.eq_swap
    · exact absurd rfl hne
    · right; left; exact Subtype.ext rfl
    · right; right; exact Subtype.ext rfl
    · right; left; exact Subtype.ext Sym2.eq_swap
    · exact absurd rfl hne

/-- Every edge label of `cycleThreeLabel a b c` is nonzero if and only if $a \ne 0$, $b \ne 0$, and
$c \ne 0$. -/
theorem cycleThreeLabel_ne_zero_iff {R : Type*} [Zero R] {a b c : R} :
    (∀ e : cycleThree.edgeSet, cycleThreeLabel a b c e ≠ 0) ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h ⟨s(0, 1), cycleThree_mem_01⟩
    · simpa using h ⟨s(1, 2), cycleThree_mem_12⟩
    · simpa using h ⟨s(2, 0), cycleThree_mem_20⟩
  · rintro ⟨ha, hb, hc⟩ e
    rcases cycleThree_edge_cases e with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using hc

/-- The edge-label product of `cycleThree` with labels $(a, b, c)$ equals $a b c$. -/
theorem edgeLabelProd_cycleThreeLabel {R : Type*} [CommMonoid R] (a b c : R) :
    edgeLabelProd cycleThree (cycleThreeLabel a b c) = a * b * c := by
  let e01 : cycleThree.edgeSet := ⟨s(0, 1), cycleThree_mem_01⟩
  let e12 : cycleThree.edgeSet := ⟨s(1, 2), cycleThree_mem_12⟩
  let e20 : cycleThree.edgeSet := ⟨s(2, 0), cycleThree_mem_20⟩
  have h01_12 : e01 ≠ e12 := fun h ↦ by
    have h' : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
    exact absurd h' (by decide)
  have h01_20 : e01 ≠ e20 := fun h ↦ by
    have h' : s((0 : Fin 3), 1) = s(2, 0) := congrArg Subtype.val h
    exact absurd h' (by decide)
  have h12_20 : e12 ≠ e20 := fun h ↦ by
    have h' : s((1 : Fin 3), 2) = s(2, 0) := congrArg Subtype.val h
    exact absurd h' (by decide)
  let eEquiv : Fin 3 ≃ cycleThree.edgeSet :=
    { toFun := ![e01, e12, e20]
      invFun := fun e ↦
        if e = e01 then 0 else if e = e12 then 1 else 2
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [h01_12.symm]
        · simp [h01_20.symm, h12_20.symm]
      right_inv := fun e ↦ by
        rcases cycleThree_edge_cases e with rfl | rfl | rfl
        · simp [e01]
        · simp [e01, e12, h01_12.symm]
        · simp [e01, e12, e20, h01_20.symm, h12_20.symm] }
  rw [edgeLabelProd_def]
  have hprod : (∏ᶠ e : cycleThree.edgeSet, cycleThreeLabel a b c e) =
      ∏ i : Fin 3, cycleThreeLabel a b c (eEquiv i) := by
    rw [← finprod_comp_equiv eEquiv, finprod_eq_prod_of_fintype]
  rw [hprod, Fin.prod_univ_three]
  simp [eEquiv, e01, e12, e20]

/-- The edge labels $(a, b, c)$ on `cycleThree` are pairwise relatively prime if and only if $a, b$,
$b, c$, and $c, a$ are pairwise relatively prime. -/
theorem pairwise_isRelPrime_cycleThreeLabel_iff {R : Type*} [CommMonoid R] {a b c : R} :
    Pairwise (Function.onFun IsRelPrime (cycleThreeLabel a b c)) ↔
      IsRelPrime a b ∧ IsRelPrime b c ∧ IsRelPrime c a := by
  let e01 : cycleThree.edgeSet := ⟨s(0, 1), cycleThree_mem_01⟩
  let e12 : cycleThree.edgeSet := ⟨s(1, 2), cycleThree_mem_12⟩
  let e20 : cycleThree.edgeSet := ⟨s(2, 0), cycleThree_mem_20⟩
  have h01_12 : e01 ≠ e12 := fun h ↦ by
    have h' : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
    exact absurd h' (by decide)
  have h12_20 : e12 ≠ e20 := fun h ↦ by
    have h' : s((1 : Fin 3), 2) = s(2, 0) := congrArg Subtype.val h
    exact absurd h' (by decide)
  have h20_01 : e20 ≠ e01 := fun h ↦ by
    have h' : s((2 : Fin 3), 0) = s(0, 1) := congrArg Subtype.val h
    exact absurd h' (by decide)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.onFun, e01, e12] using h h01_12
    · simpa [Function.onFun, e12, e20] using h h12_20
    · simpa [Function.onFun, e20, e01] using h h20_01
  · rintro ⟨hab, hbc, hca⟩ e₁ e₂ hne
    rcases cycleThree_edge_cases e₁ with rfl | rfl | rfl <;>
      rcases cycleThree_edge_cases e₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · simpa [Function.onFun] using hab
    · simpa [Function.onFun] using hca.symm
    · simpa [Function.onFun] using hab.symm
    · exact absurd rfl hne
    · simpa [Function.onFun] using hbc
    · simpa [Function.onFun] using hca
    · simpa [Function.onFun] using hbc.symm
    · exact absurd rfl hne

/-- A vertex labeling $f : \mathrm{Fin}\,3 \to R$ is a generalized spline on the labeled $3$-cycle
$(C_3, (a, b, c))$ if and only if $a \mid f(0) - f(1)$, $b \mid f(1) - f(2)$, and
$c \mid f(2) - f(0)$. -/
theorem mem_splineModule_cycleThree_iff {R : Type*} [CommRing R]
    {a b c : R} {f : Fin 3 → R} :
    f ∈ splineModule cycleThree (cycleThreeLabel a b c) ↔
      a ∣ f 0 - f 1 ∧ b ∣ f 1 - f 2 ∧ c ∣ f 2 - f 0 := by
  rw [mem_splineModule_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0 1 cycleThree_adj_01
    · simpa using h 1 2 cycleThree_adj_12
    · simpa using h 2 0 cycleThree_adj_20
  · rintro ⟨h01, h12, h20⟩ u v huv
    have hne : u ≠ v := (cycleThree_adj u v).mp huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl hne
    · simpa using h01
    · have h02 : c ∣ f 0 - f 2 := by
        rw [← neg_sub (f 2) (f 0)]
        exact dvd_neg.mpr h20
      simpa using h02
    · have h10 : a ∣ f 1 - f 0 := by
        rw [← neg_sub (f 0) (f 1)]
        exact dvd_neg.mpr h01
      simpa using h10
    · exact absurd rfl hne
    · simpa using h12
    · simpa using h20
    · have h21 : b ∣ f 2 - f 1 := by
        rw [← neg_sub (f 1) (f 2)]
        exact dvd_neg.mpr h12
      simpa using h21
    · exact absurd rfl hne

/-- The vertex labeling $(3, 15, 5)$ is an integer spline on the $3$-cycle $C_3$ with edge labels
$(4, 5, 1)$. -/
theorem example2_6_spline_mem_text :
    (![3, 15, 5] : Fin 3 → ℤ) ∈ splineModule cycleThree (cycleThreeLabel (4 : ℤ) 5 1) := by
  rw [mem_splineModule_cycleThree_iff]
  norm_num

/-- The vertex labeling $(3, 15, 5)$ is an integer spline on the $3$-cycle $C_3$ with edge labels
$(4, 5, 2)$. -/
theorem example2_6_spline_mem_figure :
    (![3, 15, 5] : Fin 3 → ℤ) ∈ splineModule cycleThree (cycleThreeLabel (4 : ℤ) 5 2) := by
  rw [mem_splineModule_cycleThree_iff]
  norm_num

end Papers.arxiv_2208_13062
