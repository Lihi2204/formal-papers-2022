module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2212_06249.ZetaDefs

/-!
# Refined Product-Lattice Definitions and Multivariate Invariants

This module formalizes the dimension-distribution product lattices and multivariate
invariants of Sections 5–6 (`sec:refined`, `sec:bounds`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06249.ZTuple`
* `Papers.arxiv_2212_06249.nLatCl`, `nLatD`, `nLatR`, `nLat`
* `Papers.arxiv_2212_06249.dimDist`
* `Papers.arxiv_2212_06249.refinedBinomMoment`
* `Papers.arxiv_2212_06249.refinedWeightDist`
* `Papers.arxiv_2212_06249.refinedNormMoment`
* `Papers.arxiv_2212_06249.refinedWeightEnum`
* `Papers.arxiv_2212_06249.refinedZeta`
* `Papers.arxiv_2212_06249.refinedVarphi`
* `Papers.arxiv_2212_06249.refinedZetaPoly`
* `Papers.arxiv_2212_06249.minDelsarteTuple`, `minRavagnaniTuple`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Sections 5–6:
  `not:prodlat`, `def:norbcl`, `thm:zetapolRrefined`, `thm:boundD`, `cor:boundR`.

## Formalization notes

* In `thm:zetapolRrefined` (`L1696`), the upper summation limit for
  $P_{\mathcal{C}, i}^{(\mathrm{R}, j)}$ is stated as $n_1 - \frac{n_1}{n} t_j^{\mathrm{R}} + j + 1$
  rather than the unshifted dual bound $n_1 - \frac{n_1}{n}(t_1^{\mathrm{R}})^\perp + j + 1$ (as
  witnessed by the paper's own Example at `L1738`); `refinedZetaPoly` uses the exact unshifted
  bound.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-- Product integer lattice $\mathfrak{Z}^{\mathrm{cl}} = \mathbb{Z}^r$. -/
abbrev ZTuple (r : ℕ) : Type := Fin r → ℤ

/-- Zero element $\mathfrak{o} = (0, \ldots, 0) \in \mathfrak{Z}^{\mathrm{cl}}$. -/
def zeroTuple (r : ℕ) : ZTuple r := fun _ ↦ 0

@[simp] theorem zeroTuple_apply {r : ℕ} (i : Fin r) : zeroTuple r i = 0 := by rfl

/-- Full dimension tuple $\mathfrak{n} = (n_1, \ldots, n_r) \in \mathfrak{Z}^{\mathrm{cl}}$. -/
def fullTuple {r : ℕ} (dims : Fin r → ℕ) : ZTuple r := fun i ↦ (dims i : ℤ)

@[simp]
theorem fullTuple_apply {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) :
    fullTuple dims i = (dims i : ℤ) := by rfl

/-- Standard basis tuple $\mathfrak{e}^{(i)}$ with $1$ in position $i$ and $0$ elsewhere. -/
def unitTuple {r : ℕ} (i : Fin r) : ZTuple r := Pi.single i 1

@[simp]
theorem unitTuple_self {r : ℕ} (i : Fin r) : unitTuple i i = 1 := by
  simp [unitTuple]

theorem unitTuple_of_ne {r : ℕ} {i j : Fin r} (h : j ≠ i) : unitTuple i j = 0 := by
  simp [unitTuple, h]

/-- Componentwise modulo operation $(\mathfrak{a} \bmod \mathfrak{b})_i = \mathfrak{a}_i \bmod
\mathfrak{b}_i$. -/
def tupleMod {r : ℕ} (a b : ZTuple r) : ZTuple r := fun i ↦ Int.emod (a i) (b i)

@[simp]
theorem tupleMod_apply {r : ℕ} (a b : ZTuple r) (i : Fin r) :
    tupleMod a b i = Int.emod (a i) (b i) := by rfl

/-- Product $\llbracket \mathfrak{a} \rrbracket = \prod_{i=1}^r \mathfrak{a}_i$. -/
def tupleProd {r : ℕ} (a : ZTuple r) : ℤ := ∏ i : Fin r, a i

theorem tupleProd_def {r : ℕ} (a : ZTuple r) : tupleProd a = ∏ i : Fin r, a i := by rfl

/-- Dual dimension tuple $\overline{\mathfrak{a}} = \mathfrak{o}$ if $\mathfrak{a} = \mathfrak{n}$
and $\mathfrak{n} - (\mathfrak{a} \bmod \mathfrak{n})$ otherwise. -/
def dualTuple {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) : ZTuple r :=
  if a = fullTuple dims then zeroTuple r
  else fun i ↦ fullTuple dims i - tupleMod a (fullTuple dims) i

theorem dualTuple_def {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    dualTuple dims a =
      if a = fullTuple dims then zeroTuple r
      else fun i ↦ fullTuple dims i - tupleMod a (fullTuple dims) i := by rfl

/-- Membership in $\mathfrak{Z}_i^{\mathrm{D}}$ (`not:prodlat`). -/
def InZLatDAt {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) (a : ZTuple r) : Prop :=
  (i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card) ∧
    ∀ j : Fin r, j ≠ i → a j = (dims j : ℤ)

@[simp]
theorem inZLatDAt_iff {r : ℕ} {dims : Fin r → ℕ} {i : Fin r} {a : ZTuple r} :
    InZLatDAt dims i a ↔
      (i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card) ∧
        ∀ j : Fin r, j ≠ i → a j = (dims j : ℤ) := by rfl

/-- Membership in $\mathfrak{Z}^{\mathrm{D}} = \bigcup_i \mathfrak{Z}_i^{\mathrm{D}}$. -/
def InZLatD {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) : Prop :=
  ∃ i : Fin r, InZLatDAt dims i a

@[simp]
theorem inZLatD_iff {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} :
    InZLatD dims a ↔ ∃ i : Fin r, InZLatDAt dims i a := by rfl

/-- Membership in $\mathfrak{Z}_i^{\mathrm{R}}$ (`not:prodlat`). -/
def InZLatRAt {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) (a : ZTuple r) : Prop :=
  i ∈ firstDeltaSet dims ∧ ∀ j : Fin r, j ≠ i → a j = (dims j : ℤ)

@[simp]
theorem inZLatRAt_iff {r : ℕ} {dims : Fin r → ℕ} {i : Fin r} {a : ZTuple r} :
    InZLatRAt dims i a ↔ i ∈ firstDeltaSet dims ∧ ∀ j : Fin r, j ≠ i → a j = (dims j : ℤ) := by
  rfl

/-- Membership in $\mathfrak{Z}^{\mathrm{R}} = \bigcup_i \mathfrak{Z}_i^{\mathrm{R}}$. -/
def InZLatR {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) : Prop :=
  ∃ i : Fin r, InZLatRAt dims i a

@[simp]
theorem inZLatR_iff {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} :
    InZLatR dims a ↔ ∃ i : Fin r, InZLatRAt dims i a := by rfl

/-- Membership in $\mathfrak{Z}^{\mathrm{P}}$ for $\mathrm{P} \in \{\mathrm{cl}, \mathrm{D},
\mathrm{R}\}$. -/
def InZLat {r : ℕ} (dims : Fin r → ℕ) : RefinedKind → ZTuple r → Prop
  | .cl, _ => True
  | .D, a => InZLatD dims a
  | .R, a => InZLatR dims a

@[simp] theorem inZLat_cl {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    InZLat dims .cl a ↔ True := by rfl
@[simp] theorem inZLat_D {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    InZLat dims .D a ↔ InZLatD dims a := by rfl
@[simp] theorem inZLat_R {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    InZLat dims .R a ↔ InZLatR dims a := by rfl

/-- Finite box lattice $\mathfrak{N}^{\mathrm{cl}} = [n_1] \times \cdots \times [n_r]$. -/
def nLatCl {r : ℕ} (dims : Fin r → ℕ) : Finset (ZTuple r) :=
  Fintype.piFinset fun i : Fin r ↦ Finset.Icc (1 : ℤ) (dims i : ℤ)

@[simp]
theorem mem_nLatCl_iff {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} :
    a ∈ nLatCl dims ↔ ∀ i : Fin r, 1 ≤ a i ∧ a i ≤ (dims i : ℤ) := by
  simp [nLatCl]

/-- Coordinate slice $\mathfrak{N}_i^{\mathrm{D}} = \mathfrak{Z}_i^{\mathrm{D}} \cap
\mathfrak{N}^{\mathrm{cl}}$. -/
noncomputable def nLatDAt {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) : Finset (ZTuple r) := by
  classical
  exact (nLatCl dims).filter (InZLatDAt dims i)

@[simp]
theorem mem_nLatDAt_iff {r : ℕ} {dims : Fin r → ℕ} {i : Fin r} {a : ZTuple r} :
    a ∈ nLatDAt dims i ↔ a ∈ nLatCl dims ∧ InZLatDAt dims i a := by
  classical
  simp [nLatDAt]

/-- Finite set $\mathfrak{N}^{\mathrm{D}} = \mathfrak{Z}^{\mathrm{D}} \cap
\mathfrak{N}^{\mathrm{cl}}$. -/
noncomputable def nLatD {r : ℕ} (dims : Fin r → ℕ) : Finset (ZTuple r) := by
  classical
  exact (nLatCl dims).filter (InZLatD dims)

@[simp]
theorem mem_nLatD_iff {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} :
    a ∈ nLatD dims ↔ a ∈ nLatCl dims ∧ InZLatD dims a := by
  classical
  simp [nLatD]

/-- Coordinate slice $\mathfrak{N}_i^{\mathrm{R}} = \mathfrak{Z}_i^{\mathrm{R}} \cap
\mathfrak{N}^{\mathrm{cl}}$. -/
noncomputable def nLatRAt {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) : Finset (ZTuple r) := by
  classical
  exact (nLatCl dims).filter (InZLatRAt dims i)

@[simp]
theorem mem_nLatRAt_iff {r : ℕ} {dims : Fin r → ℕ} {i : Fin r} {a : ZTuple r} :
    a ∈ nLatRAt dims i ↔ a ∈ nLatCl dims ∧ InZLatRAt dims i a := by
  classical
  simp [nLatRAt]

/-- Finite set $\mathfrak{N}^{\mathrm{R}} = \mathfrak{Z}^{\mathrm{R}} \cap
\mathfrak{N}^{\mathrm{cl}}$. -/
noncomputable def nLatR {r : ℕ} (dims : Fin r → ℕ) : Finset (ZTuple r) := by
  classical
  exact (nLatCl dims).filter (InZLatR dims)

@[simp]
theorem mem_nLatR_iff {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} :
    a ∈ nLatR dims ↔ a ∈ nLatCl dims ∧ InZLatR dims a := by
  classical
  simp [nLatR]

/-- Finite set $\mathfrak{N}^{\mathrm{P}}$ for $\mathrm{P} \in \{\mathrm{cl}, \mathrm{D},
\mathrm{R}\}$. -/
noncomputable def nLat {r : ℕ} (dims : Fin r → ℕ) : RefinedKind → Finset (ZTuple r)
  | .cl => nLatCl dims
  | .D => nLatD dims
  | .R => nLatR dims

@[simp] theorem nLat_cl {r : ℕ} (dims : Fin r → ℕ) : nLat dims .cl = nLatCl dims := by rfl
@[simp] theorem nLat_D {r : ℕ} (dims : Fin r → ℕ) : nLat dims .D = nLatD dims := by rfl
@[simp] theorem nLat_R {r : ℕ} (dims : Fin r → ℕ) : nLat dims .R = nLatR dims := by rfl

/-- Dimension distribution $\mathrm{dd}(A) \in \mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$
of a subspace $A \le \mathbb{F}$: equal to $\mathfrak{o}$ if $A = \perp$, and otherwise the unique
tuple $(\dim A^{(1)}, \ldots, \dim A^{(r)})$ when $A = \bigotimes_i A^{(i)}$ is a nonzero
closure-type anticode (defaulting to $\mathfrak{o}$ outside $\mathcal{A}^{\mathrm{cl}}$). -/
noncomputable def dimDist {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : TensorCode Fq dims) : ZTuple r := by
  classical
  exact
    if A = ⊥ then zeroTuple r
    else if hcl : ∃ U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq), closureSubspace U = A then
      fun i ↦ (Module.finrank Fq ↥(hcl.choose i) : ℤ)
    else zeroTuple r

theorem exists_closureSubspace_of_ne_bot {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} (hA : A ≠ ⊥)
    (hcl : ∃ U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq), closureSubspace U = A) :
    ∃ U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq),
      closureSubspace U = A ∧ dimDist A = fun i ↦ (Module.finrank Fq ↥(U i) : ℤ) := by
  classical
  refine ⟨hcl.choose, hcl.choose_spec, ?_⟩
  simp [dimDist, hA, hcl]

theorem dimDist_of_not_mem_closureAnticodes {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims}
    (hcl : ¬∃ U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq), closureSubspace U = A) :
    dimDist A = zeroTuple r := by
  classical
  by_cases hA : A = ⊥ <;> simp [dimDist, hA, hcl]

@[simp]
theorem dimDist_bot {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} :
    dimDist (⊥ : TensorCode Fq dims) = zeroTuple r := by
  classical
  simp [dimDist]

/-- Slice $\mathcal{A}_{\mathfrak{a}}^{\mathrm{P}} = \{A \in \mathcal{A}^{\mathrm{P}} :
\mathrm{dd}(A) = \mathfrak{a}\}$. -/
noncomputable def refinedAnticodesOfDist (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) (P : RefinedKind) (a : ZTuple r) : Finset (TensorCode Fq dims) := by
  classical
  exact (anticodeFamily Fq dims P.toAnticodeKind).filter fun A ↦ dimDist A = a

@[simp]
theorem mem_refinedAnticodesOfDist_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {P : RefinedKind} {a : ZTuple r} {A : TensorCode Fq dims} :
    A ∈ refinedAnticodesOfDist Fq dims P a ↔
      A ∈ anticodeFamily Fq dims P.toAnticodeKind ∧ dimDist A = a := by
  classical
  simp [refinedAnticodesOfDist]

/-- Refined $(\mathfrak{a}, j)$-th tensor binomial moment $B_{\mathfrak{a}}^{(\mathrm{P}, j)}
(\mathcal{C})$. -/
noncomputable def refinedBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) : ℚ :=
  ∑ A ∈ refinedAnticodesOfDist Fq dims P a, binomMomentAt C A j

theorem refinedBinomMoment_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) :
    refinedBinomMoment P C j a =
      ∑ A ∈ refinedAnticodesOfDist Fq dims P a, binomMomentAt C A j := by rfl

/-- Refined $(\mathfrak{a}, j)$-th tensor weight distribution entry
$W_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C})$. -/
noncomputable def refinedWeightDist {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) : ℚ :=
  let fam := anticodeFamily Fq dims P.toAnticodeKind
  ∑ A ∈ refinedAnticodesOfDist Fq dims P a, weightDistAt fam C A j

theorem refinedWeightDist_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) :
    refinedWeightDist P C j a =
      ∑ A ∈ refinedAnticodesOfDist Fq dims P a,
        weightDistAt (anticodeFamily Fq dims P.toAnticodeKind) C A j := by rfl

/-- Predicate $\mathcal{Q}_{\mathrm{P}}(\mathfrak{a})$ governing refined normalized binomial
moments (`def:norbcl`). -/
def RefinedZetaPred {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind) (a : ZTuple r) : Prop :=
  match P with
  | .cl => (a ≤ fullTuple dims ∧ a ∈ nLatCl dims) ∨ fullTuple dims < a
  | .D => ∃ m ∈ deltaDimSet dims, (totalDim dims : ℤ) ∣ tupleProd a * (m : ℤ)
  | .R => (totalDim dims : ℤ) ∣ tupleProd a * (firstDim dims : ℤ)

@[simp]
theorem refinedZetaPred_cl {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    RefinedZetaPred dims .cl a ↔
      (a ≤ fullTuple dims ∧ a ∈ nLatCl dims) ∨ fullTuple dims < a := by rfl

@[simp]
theorem refinedZetaPred_D {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    RefinedZetaPred dims .D a ↔
      ∃ m ∈ deltaDimSet dims, (totalDim dims : ℤ) ∣ tupleProd a * (m : ℤ) := by rfl

@[simp]
theorem refinedZetaPred_R {r : ℕ} (dims : Fin r → ℕ) (a : ZTuple r) :
    RefinedZetaPred dims .R a ↔
      (totalDim dims : ℤ) ∣ tupleProd a * (firstDim dims : ℤ) := by rfl

/-- Refined $(\mathfrak{a}, j)$-th normalized tensor binomial moment
$b_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C})$ (`def:norbcl`). -/
noncomputable def refinedNormMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) : ℚ := by
  classical
  let fam := anticodeFamily Fq dims P.toAnticodeKind
  let tj : ℤ := (tensorWeight fam C j : ℤ)
  let s1p : ℤ := (dualTensorWeight fam (dualCode C) 1 : ℤ)
  exact
    if ¬InZLat dims P a then 0
    else if tupleProd a < tj then 0
    else if tupleProd a ≤ (totalDim dims : ℤ) - s1p then
      if a ∈ nLat dims P ∧ RefinedZetaPred dims P a then
        refinedBinomMoment P C j a /
          ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ)
      else 0
    else if RefinedZetaPred dims P a then
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) (j : ℤ)
    else 0

theorem refinedNormMoment_of_not_inZLat {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r} (ha : ¬InZLat dims P a) :
    refinedNormMoment P C j a = 0 := by
  classical
  simp [refinedNormMoment, ha]

theorem refinedNormMoment_of_lt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r}
    (hlt : tupleProd a < (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ)) :
    refinedNormMoment P C j a = 0 := by
  classical
  by_cases ha : InZLat dims P a <;> simp [refinedNormMoment, ha, hlt]

theorem refinedNormMoment_of_le_of_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r} (hZ : InZLat dims P a)
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a)
    (hle : tupleProd a ≤ (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ))
    (hN : a ∈ nLat dims P) (hQ : RefinedZetaPred dims P a) :
    refinedNormMoment P C j a =
      refinedBinomMoment P C j a /
        ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ) := by
  classical
  have hnotlt := not_lt.mpr hge
  simp [refinedNormMoment, hZ, hnotlt, hle, hN, hQ]

theorem refinedNormMoment_of_le_of_not_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r}
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a)
    (hle : tupleProd a ≤ (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ))
    (hnot : ¬(a ∈ nLat dims P ∧ RefinedZetaPred dims P a)) :
    refinedNormMoment P C j a = 0 := by
  classical
  have hnotlt := not_lt.mpr hge
  by_cases hZ : InZLat dims P a <;> simp [refinedNormMoment, hZ, hnotlt, hle, hnot]

theorem refinedNormMoment_of_gt_of_pred {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r} (hZ : InZLat dims P a)
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a)
    (hgt : (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ) <
      tupleProd a)
    (hQ : RefinedZetaPred dims P a) :
    refinedNormMoment P C j a =
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) (j : ℤ) := by
  classical
  have hnotlt := not_lt.mpr hge
  have hnotle := not_le.mpr hgt
  simp [refinedNormMoment, hZ, hnotlt, hnotle, hQ]

theorem refinedNormMoment_of_gt_of_not_pred {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r}
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a)
    (hgt : (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ) <
      tupleProd a)
    (hQ : ¬RefinedZetaPred dims P a) :
    refinedNormMoment P C j a = 0 := by
  classical
  have hnotlt := not_lt.mpr hge
  have hnotle := not_le.mpr hgt
  by_cases hZ : InZLat dims P a <;> simp [refinedNormMoment, hZ, hnotlt, hnotle, hQ]

/-- Multivariate $j$-th refined tensor weight enumerator $\mathcal{W}_{\mathcal{C}}^{(\mathrm{P},
j)}(\boldsymbol{X}, \boldsymbol{Y}) \in \mathbb{Q}[X_1,\ldots,X_r, Y_1,\ldots,Y_r]$ (with
`Sum.inl i` representing $X_i$ and `Sum.inr i` representing $Y_i$). -/
noncomputable def refinedWeightEnum {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r) ℚ :=
  ∑ a ∈ nLat dims P,
    MvPolynomial.C (refinedWeightDist P C j a) *
      ∏ i : Fin r,
        MvPolynomial.X (Sum.inl i) ^ (dims i - (a i).toNat) *
          MvPolynomial.X (Sum.inr i) ^ (a i).toNat

theorem refinedWeightEnum_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) :
    refinedWeightEnum P C j =
      ∑ a ∈ nLat dims P,
        MvPolynomial.C (refinedWeightDist P C j a) *
          ∏ i : Fin r,
            MvPolynomial.X (Sum.inl i) ^ (dims i - (a i).toNat) *
              MvPolynomial.X (Sum.inr i) ^ (a i).toNat := by rfl

/-- Multivariate $j$-th refined tensor zeta formal power series
$Z_{\mathcal{C}}^{(\mathrm{P}, j)}(\boldsymbol{T}) \in \mathbb{Q}\llbracket T_1,\ldots,T_r
\rrbracket$. -/
noncomputable def refinedZeta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) :
    MvPowerSeries (Fin r) ℚ := by
  classical
  exact fun d : Fin r →₀ ℕ ↦
    let a : ZTuple r := fun i ↦ (d i : ℤ)
    if InZLat dims P a ∧ RefinedZetaPred dims P a then
      refinedNormMoment P C j a
    else 0

theorem coeff_refinedZeta_of_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (d : Fin r →₀ ℕ)
    (h : InZLat dims P (fun i ↦ (d i : ℤ)) ∧ RefinedZetaPred dims P (fun i ↦ (d i : ℤ))) :
    MvPowerSeries.coeff d (refinedZeta P C j) = refinedNormMoment P C j (fun i ↦ (d i : ℤ)) := by
  classical
  change (if InZLat dims P (fun i ↦ (d i : ℤ)) ∧ RefinedZetaPred dims P (fun i ↦ (d i : ℤ))
    then refinedNormMoment P C j (fun i ↦ (d i : ℤ)) else 0) = _
  simp [h]

theorem coeff_refinedZeta_of_not_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (d : Fin r →₀ ℕ)
    (h : ¬(InZLat dims P (fun i ↦ (d i : ℤ)) ∧ RefinedZetaPred dims P (fun i ↦ (d i : ℤ)))) :
    MvPowerSeries.coeff d (refinedZeta P C j) = 0 := by
  classical
  change (if InZLat dims P (fun i ↦ (d i : ℤ)) ∧ RefinedZetaPred dims P (fun i ↦ (d i : ℤ))
    then refinedNormMoment P C j (fun i ↦ (d i : ℤ)) else 0) = _
  simp [h]

/-- Multivariate generating polynomial $\varphi_{\mathfrak{a}}^{\mathrm{P}}(\boldsymbol{X},
\boldsymbol{Y}, \boldsymbol{T})$. -/
noncomputable def refinedVarphi (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind)
    (a : Fin r → ℕ) : MvPolynomial (Fin r) (MvPolynomial (Fin r ⊕ Fin r) ℚ) := by
  classical
  exact ∑ b ∈ (nLat dims P).filter (fun b ↦ ∀ i : Fin r, b i ≤ (a i : ℤ)),
    MvPolynomial.C
      (∏ i : Fin r,
        qBernsteinEval (MvPolynomial.C q) (a i) (b i).toNat
          (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) *
      ∏ i : Fin r, MvPolynomial.X i ^ (a i - (b i).toNat)

theorem refinedVarphi_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind)
    (a : Fin r → ℕ) :
    refinedVarphi q dims P a =
      ∑ b ∈ (nLat dims P).filter (fun b ↦ ∀ i : Fin r, b i ≤ (a i : ℤ)),
        MvPolynomial.C
          (∏ i : Fin r,
            qBernsteinEval (MvPolynomial.C q) (a i) (b i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) *
          ∏ i : Fin r, MvPolynomial.X i ^ (a i - (b i).toNat) := by
  classical
  rfl

/-- Element $\mathfrak{a}_i(a) \in \mathbb{Z}^r$ with $a$ in slot $i$ and $n_\ell$ for $\ell \neq
i$. -/
def ravagnaniTupleAt {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) (a : ℤ) : ZTuple r :=
  Function.update (fullTuple dims) i a

@[simp]
theorem ravagnaniTupleAt_self {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) (a : ℤ) :
    ravagnaniTupleAt dims i a i = a := by
  simp [ravagnaniTupleAt]

theorem ravagnaniTupleAt_of_ne {r : ℕ} (dims : Fin r → ℕ) {i ℓ : Fin r} (h : ℓ ≠ i) (a : ℤ) :
    ravagnaniTupleAt dims i a ℓ = (dims ℓ : ℤ) := by
  simp [ravagnaniTupleAt, h]

/-- Coefficient $p_{\mathfrak{a}_i(a)}^{(\mathrm{R}, j)}(\mathcal{C})$ of the $i$-th refined
Ravagnani zeta polynomial. -/
noncomputable def refinedZetaPolyCoeff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) (a : ℤ) : ℚ :=
  let m := ravagnaniStep dims
  let Q : ℚ := (Fintype.card Fq : ℚ) ^ m
  ∑ s ∈ Finset.range (j + 2),
    (qBinom Q (j + 1) s : ℚ) * (-1 : ℚ) ^ s * Q ^ (s.choose 2) *
      refinedNormMoment .R C j (ravagnaniTupleAt dims i (a - (s : ℤ)))

theorem refinedZetaPolyCoeff_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) (a : ℤ) :
    refinedZetaPolyCoeff C j i a =
      ∑ s ∈ Finset.range (j + 2),
        (qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) s : ℚ) *
          (-1 : ℚ) ^ s * ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ (s.choose 2) *
          refinedNormMoment .R C j (ravagnaniTupleAt dims i (a - (s : ℤ))) := by rfl

/-- The $i$-th refined Ravagnani tensor zeta polynomial $P_{\mathcal{C}, i}^{(\mathrm{R}, j)}
(\boldsymbol{T}) \in \mathbb{Q}[\boldsymbol{T}]$ with exact unshifted degree bound
$b = n_1 - \frac{n_1}{n}(t_1^{\mathrm{R}})^\perp + j + 1$. -/
noncomputable def refinedZetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) ℚ :=
  let bBound : ℕ :=
    ((firstDim dims : ℤ) -
      ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) + (j : ℤ) + 1).toNat
  (∑ a ∈ Finset.range (bBound + 1),
    MvPolynomial.C (refinedZetaPolyCoeff C j i (a : ℤ)) * MvPolynomial.X i ^ a) *
    ∏ ℓ ∈ Finset.univ.erase i, MvPolynomial.X ℓ ^ dims ℓ

theorem refinedZetaPoly_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) :
    refinedZetaPoly C j i =
      (∑ a ∈ Finset.range (((firstDim dims : ℤ) -
          ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) +
          (j : ℤ) + 1).toNat + 1),
        MvPolynomial.C (refinedZetaPolyCoeff C j i (a : ℤ)) * MvPolynomial.X i ^ a) *
        ∏ ℓ ∈ Finset.univ.erase i, MvPolynomial.X ℓ ^ dims ℓ := by rfl

/-- Minimal element $\mathfrak{c}^{(j, i)} = \bigwedge \{\mathfrak{a} \in
\mathfrak{N}_i^{\mathrm{D}} : \llbracket \mathfrak{a} \rrbracket \ge
t_j^{\mathrm{D}}(\mathcal{C})\}$ (defaulting to $\mathfrak{n}$ if the slice is empty). -/
noncomputable def minDelsarteTuple {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) : ZTuple r := by
  classical
  let s := (nLatDAt dims i).filter fun a ↦
    (tensorWeight (delsarteAnticodes Fq dims) C j : ℤ) ≤ tupleProd a
  exact if h : s.Nonempty then s.inf' h id else fullTuple dims

theorem minDelsarteTuple_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) :
    minDelsarteTuple C j i =
      let s := (nLatDAt dims i).filter fun a ↦
        (tensorWeight (delsarteAnticodes Fq dims) C j : ℤ) ≤ tupleProd a
      if h : s.Nonempty then s.inf' h id else fullTuple dims := by
  classical
  rfl

/-- Minimal element $\mathfrak{c}^{(j, i)} = \bigwedge \{\mathfrak{a} \in
\mathfrak{N}_i^{\mathrm{R}} : \llbracket \mathfrak{a} \rrbracket \ge
t_j^{\mathrm{R}}(\mathcal{C})\}$ (defaulting to $\mathfrak{n}$ if the slice is empty). -/
noncomputable def minRavagnaniTuple {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) : ZTuple r := by
  classical
  let s := (nLatRAt dims i).filter fun a ↦ (ravagnaniWeight C j : ℤ) ≤ tupleProd a
  exact if h : s.Nonempty then s.inf' h id else fullTuple dims

theorem minRavagnaniTuple_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) :
    minRavagnaniTuple C j i =
      let s := (nLatRAt dims i).filter fun a ↦ (ravagnaniWeight C j : ℤ) ≤ tupleProd a
      if h : s.Nonempty then s.inf' h id else fullTuple dims := by
  classical
  rfl

end Papers.arxiv_2212_06249
