module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2203_15339.Defs

/-!
# Weighted Incidence Matrices and Normality Predicates

Weighted vertex-edge incidence matrices, `{λ_e}`-normality, `λ`-normality, multiplicative Berge
walk ratios, consistent `λ`-normality, root-consistent `λ`-normality, `Finset` characterizations,
and basic structural consequences on degree-one vertices and Berge-acyclic hypergraphs
(`arXiv:2203.15339`, Section 3, proved under standard Lean axioms).

## Main declarations
- **Weighted incidence matrices**: `IsWeightedIncidenceMatrix`,
  `IsWeightedIncidenceMatrix.ne_zero_of_mem`, `IsWeightedIncidenceMatrix.eq_zero_of_notMem`,
  `IsWeightedIncidenceMatrix.mem_of_ne_zero`.
- **Finite sum/product bridges**: `finsum_inc_eq_sum_incEdgesFinset`,
  `finprod_mem_eq_prod_vertFinsetOf`.
- **Normality predicates and walk ratios**: `IsSeqNormalWith`, `IsSeqNormal`,
  `IsLambdaNormalWith`, `IsLambdaNormal`, `walkRatio`, `walkRatio_append`,
  `IsConsistentlyLambdaNormalWith`, `IsConsistentlyLambdaNormal`,
  `IsRootConsistentlyLambdaNormalWith`, `IsRootConsistentlyLambdaNormal`,
  `isSeqNormalWith_iff_finset`, `isLambdaNormalWith_iff_finset`.
- **Structural consequences**: `IsSeqNormalWith.edge_ne_zero`, `IsSeqNormal.edge_ne_zero`,
  `not_isSeqNormal_of_edgeSet_eq_empty`, `not_isLambdaNormal_of_edgeSet_eq_empty`,
  `isConsistentlyLambdaNormalWith_iff_isLambdaNormalWith_of_isAcyclic`,
  `isConsistentlyLambdaNormal_iff_isLambdaNormal_of_isAcyclic`,
  `IsSeqNormalWith.apply_eq_one_of_degree_eq_one`,
  `IsLambdaNormalWith.apply_eq_one_of_degree_eq_one`,
  `IsRootConsistentlyLambdaNormalWith.isConsistentlyLambdaNormalWith`,
  `IsRootConsistentlyLambdaNormal.isConsistentlyLambdaNormal`.

## Source correspondence
`main.tex`, Section 3:
-  (lines 450–467): `IsWeightedIncidenceMatrix`, `IsSeqNormalWith`,
  `IsSeqNormal`, `IsLambdaNormalWith`, `IsLambdaNormal`, `walkRatio`,
  `IsConsistentlyLambdaNormalWith`, `IsConsistentlyLambdaNormal`.
-  (lines 469–471): `IsSeqNormalWith.apply_eq_one_of_degree_eq_one`,
  `IsLambdaNormalWith.apply_eq_one_of_degree_eq_one`.
-  potential interface (lines 479–538): `IsRootConsistentlyLambdaNormalWith`,
  `IsRootConsistentlyLambdaNormal`, `IsRootConsistentlyLambdaNormal.isConsistentlyLambdaNormal`.

## Formalization Notes
None.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section Incidence
variable {V R : Type*} [Zero R]

/-- `B : Matrix V(H) E(H) R` is a *weighted vertex-edge incidence matrix* of `H` if for every
`v : V(H)` and `e : E(H)`, `B v e ≠ 0` if and only if `v.1 ∈ e.1`. -/
def IsWeightedIncidenceMatrix (H : Hypergraph V) (B : Matrix V(H) E(H) R) : Prop :=
  ∀ (v : V(H)) (e : E(H)), B v e ≠ 0 ↔ v.1 ∈ e.1

lemma isWeightedIncidenceMatrix_def (H : Hypergraph V) (B : Matrix V(H) E(H) R) :
    IsWeightedIncidenceMatrix H B ↔ ∀ (v : V(H)) (e : E(H)), B v e ≠ 0 ↔ v.1 ∈ e.1 := Iff.rfl

@[simp, grind =] theorem isWeightedIncidenceMatrix_iff {H : Hypergraph V}
    {B : Matrix V(H) E(H) R} :
    IsWeightedIncidenceMatrix H B ↔ ∀ (v : V(H)) (e : E(H)), B v e ≠ 0 ↔ v.1 ∈ e.1 := Iff.rfl

/-- An entry `B v e` of a weighted incidence matrix is nonzero whenever `v.1 ∈ e.1`. -/
theorem IsWeightedIncidenceMatrix.ne_zero_of_mem {H : Hypergraph V} {B : Matrix V(H) E(H) R}
    (hB : IsWeightedIncidenceMatrix H B) {v : V(H)} {e : E(H)} (hve : v.1 ∈ e.1) : B v e ≠ 0 :=
  (hB v e).mpr hve

/-- An entry `B v e` of a weighted incidence matrix vanishes whenever `v.1 ∉ e.1`. -/
theorem IsWeightedIncidenceMatrix.eq_zero_of_notMem {H : Hypergraph V} {B : Matrix V(H) E(H) R}
    (hB : IsWeightedIncidenceMatrix H B) {v : V(H)} {e : E(H)} (hve : v.1 ∉ e.1) : B v e = 0 :=
  not_ne_iff.mp (mt (hB v e).mp hve)

/-- Nonvanishing of `B v e` in a weighted incidence matrix implies `v.1 ∈ e.1`. -/
theorem IsWeightedIncidenceMatrix.mem_of_ne_zero {H : Hypergraph V} {B : Matrix V(H) E(H) R}
    (hB : IsWeightedIncidenceMatrix H B) {v : V(H)} {e : E(H)} (hne : B v e ≠ 0) : v.1 ∈ e.1 :=
  (hB v e).mp hne

end Incidence

section FinsetBridges
variable {V R : Type*}

/-- Bridge from `∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}` to `Finset.sum` over
`(incEdgesFinset H v.1).attach` when `[Finite V(H)]`. -/
theorem finsum_inc_eq_sum_incEdgesFinset [AddCommMonoid R] (H : Hypergraph V) [Finite V(H)]
    (v : V(H)) (f : E(H) → R) :
    (∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, f e) =
      ∑ e ∈ (incEdgesFinset H v.1).attach, f ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩ := by
  classical
  have hSfin : {e : E(H) | v.1 ∈ e.1}.Finite := by
    let _ : Fintype E(H) := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).fintype
    exact Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin]
  exact Finset.sum_bij
    (fun e he ↦ ⟨e.1, mem_incEdgesFinset.mpr ⟨e.2, hSfin.mem_toFinset.mp he⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩,
      hSfin.mem_toFinset.mpr (mem_incEdgesFinset.mp e.2).2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Bridge from `∏ᶠ v ∈ {v : V(H) | v.1 ∈ U}` to `Finset.prod` over `vertFinsetOf H U` when
`[Finite V(H)]`. -/
theorem finprod_mem_eq_prod_vertFinsetOf [CommMonoid R] (H : Hypergraph V) [Finite V(H)]
    (U : Set V) (g : V(H) → R) :
    (∏ᶠ v ∈ {v : V(H) | v.1 ∈ U}, g v) = ∏ v ∈ vertFinsetOf H U, g v := by
  classical
  have hfin : {v : V(H) | v.1 ∈ U}.Finite := Set.toFinite _
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  exact Finset.prod_congr (by ext v; simp) fun _ _ ↦ rfl

end FinsetBridges

section NormalDefs
variable {V R : Type*} [Field R]

/-- `(H, w)` is *`{λ_e}`-normal with respect to `B`* (`lam : E(H) → R`, `B : Matrix V(H) E(H) R`)
if `lam e ≠ w.vertex v.1` whenever `v.1 ∈ e.1`, `B` is a weighted incidence matrix of `H`, every
incident row sum `(∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e)` equals `1`, and every incident column
product `(∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, B v e)` equals
`∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (lam e - w.vertex v.1))`. -/
def IsSeqNormalWith (H : Hypergraph V) (w : Weighting V R) (lam : E(H) → R)
    (B : Matrix V(H) E(H) R) : Prop :=
  (∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1) ∧
    IsWeightedIncidenceMatrix H B ∧
    (∀ v : V(H), (∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e) = 1) ∧
    (∀ e : E(H), (∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, B v e) =
      ∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (lam e - w.vertex v.1)))

lemma isSeqNormalWith_def (H : Hypergraph V) (w : Weighting V R) (lam : E(H) → R)
    (B : Matrix V(H) E(H) R) :
    IsSeqNormalWith H w lam B ↔
      (∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1) ∧
        IsWeightedIncidenceMatrix H B ∧
        (∀ v : V(H), (∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e) = 1) ∧
        (∀ e : E(H), (∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, B v e) =
          ∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (lam e - w.vertex v.1))) := Iff.rfl

/-- `(H, w)` is *`{λ_e}`-normal* if it is `{λ_e}`-normal with respect to some `B`. -/
def IsSeqNormal (H : Hypergraph V) (w : Weighting V R) (lam : E(H) → R) : Prop :=
  ∃ B : Matrix V(H) E(H) R, IsSeqNormalWith H w lam B

lemma isSeqNormal_def (H : Hypergraph V) (w : Weighting V R) (lam : E(H) → R) :
    IsSeqNormal H w lam ↔ ∃ B : Matrix V(H) E(H) R, IsSeqNormalWith H w lam B := Iff.rfl

/-- `(H, w)` is *`λ`-normal with respect to `B`* (`lam : R`) if it is `{λ_e}`-normal with respect
to `B` for `fun _ ↦ lam`. -/
def IsLambdaNormalWith (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) : Prop := IsSeqNormalWith H w (fun _ ↦ lam) B

lemma isLambdaNormalWith_def (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) :
    IsLambdaNormalWith H w lam B ↔ IsSeqNormalWith H w (fun _ ↦ lam) B := Iff.rfl

/-- `(H, w)` is *`λ`-normal* if it is `λ`-normal with respect to some `B`. -/
def IsLambdaNormal (H : Hypergraph V) (w : Weighting V R) (lam : R) : Prop :=
  ∃ B : Matrix V(H) E(H) R, IsLambdaNormalWith H w lam B

lemma isLambdaNormal_def (H : Hypergraph V) (w : Weighting V R) (lam : R) :
    IsLambdaNormal H w lam ↔ ∃ B : Matrix V(H) E(H) R, IsLambdaNormalWith H w lam B := Iff.rfl

/-- Multiplicative step ratio along a Berge walk `p : H.Walk u v`, multiplying
`(B v₁ e * (lam - w.vertex v₁)) / (B v₀ e * (lam - w.vertex v₀))` across each step `(v₀, e, v₁)`
of `p`. -/
def walkRatio (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) : ∀ {u v : V}, H.Walk u v → R
  | _, _, .nil _ => 1
  | v₀, _, .cons (v := v₁) e he hv₀ hv₁ _ q =>
    ((B ⟨v₁, H.mem_vertexSet_of_mem_edgeSet he hv₁⟩ ⟨e, he⟩ * (lam - w.vertex v₁)) /
      (B ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩ ⟨e, he⟩ * (lam - w.vertex v₀))) *
      walkRatio H w lam B q

lemma walkRatio_def (H : Hypergraph V) (w : Weighting V R) (lam : R) (B : Matrix V(H) E(H) R)
    {u v : V} (p : H.Walk u v) :
    walkRatio H w lam B p = match p with
      | .nil _ => 1
      | .cons (u := v₀) (v := v₁) e he hv₀ hv₁ _ q =>
        ((B ⟨v₁, H.mem_vertexSet_of_mem_edgeSet he hv₁⟩ ⟨e, he⟩ * (lam - w.vertex v₁)) /
          (B ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩ ⟨e, he⟩ * (lam - w.vertex v₀))) *
          walkRatio H w lam B q := by cases p <;> rfl

@[simp, grind =] theorem walkRatio_nil (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) {u : V} (hu : u ∈ V(H)) : walkRatio H w lam B (.nil hu) = 1 := by rfl

@[simp, grind =] theorem walkRatio_cons (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) {v₀ v₁ v₂ : V} (e : Set V) (he : e ∈ E(H)) (hv₀ : v₀ ∈ e)
    (hv₁ : v₁ ∈ e) (hne : v₀ ≠ v₁) (q : H.Walk v₁ v₂) :
    walkRatio H w lam B (.cons e he hv₀ hv₁ hne q) =
      ((B ⟨v₁, H.mem_vertexSet_of_mem_edgeSet he hv₁⟩ ⟨e, he⟩ * (lam - w.vertex v₁)) /
        (B ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩ ⟨e, he⟩ * (lam - w.vertex v₀))) *
        walkRatio H w lam B q := by rfl

/-- `walkRatio` is multiplicative under concatenation of Berge walks. -/
@[simp] theorem walkRatio_append (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) {u v z : V} (p : H.Walk u v) (q : H.Walk v z) :
    walkRatio H w lam B (p.append q) = walkRatio H w lam B p * walkRatio H w lam B q := by
  induction p with | nil _ => simp | cons _ _ _ _ _ _ ih => simp [ih, mul_assoc]

/-- `(H, w)` is *consistently `λ`-normal with respect to `B`* if it is `λ`-normal with respect to
`B` and `walkRatio H w lam B c = 1` for every Berge cycle `c` of `H`. -/
def IsConsistentlyLambdaNormalWith (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) : Prop :=
  IsLambdaNormalWith H w lam B ∧ ∀ ⦃u : V⦄ (c : H.Walk u u), c.IsCycle → walkRatio H w lam B c = 1

lemma isConsistentlyLambdaNormalWith_def (H : Hypergraph V) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) :
    IsConsistentlyLambdaNormalWith H w lam B ↔ IsLambdaNormalWith H w lam B ∧
      ∀ ⦃u : V⦄ (c : H.Walk u u), c.IsCycle → walkRatio H w lam B c = 1 := Iff.rfl

/-- `(H, w)` is *consistently `λ`-normal* if it is consistently `λ`-normal with respect to some
`B`. -/
def IsConsistentlyLambdaNormal (H : Hypergraph V) (w : Weighting V R) (lam : R) : Prop :=
  ∃ B : Matrix V(H) E(H) R, IsConsistentlyLambdaNormalWith H w lam B

lemma isConsistentlyLambdaNormal_def (H : Hypergraph V) (w : Weighting V R) (lam : R) :
    IsConsistentlyLambdaNormal H w lam ↔
      ∃ B : Matrix V(H) E(H) R, IsConsistentlyLambdaNormalWith H w lam B := Iff.rfl

/-- `(H, w)` is *root-consistently `λ`-normal of order `k` with respect to `B`* if `(H, w)` is
`λ`-normal with respect to `B` and admits a nowhere-zero vertex potential `y : V(H) → R` satisfying
`w.edge e.1 * (∏ᶠ u ∈ {u : V(H) | u.1 ∈ e.1}, y u) = B v e * (lam - w.vertex v.1) * y v ^ k`
for every `e : E(H)` and `v : V(H)` with `v.1 ∈ e.1`. -/
def IsRootConsistentlyLambdaNormalWith (H : Hypergraph V) (k : ℕ) (w : Weighting V R) (lam : R)
    (B : Matrix V(H) E(H) R) : Prop :=
  IsLambdaNormalWith H w lam B ∧ ∃ y : V(H) → R, (∀ v : V(H), y v ≠ 0) ∧
    ∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 →
      w.edge e.1 * (∏ᶠ u ∈ {u : V(H) | u.1 ∈ e.1}, y u) = B v e * (lam - w.vertex v.1) * y v ^ k

lemma isRootConsistentlyLambdaNormalWith_def (H : Hypergraph V) (k : ℕ) (w : Weighting V R)
    (lam : R) (B : Matrix V(H) E(H) R) :
    IsRootConsistentlyLambdaNormalWith H k w lam B ↔
      IsLambdaNormalWith H w lam B ∧ ∃ y : V(H) → R, (∀ v : V(H), y v ≠ 0) ∧
        ∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 →
          w.edge e.1 * (∏ᶠ u ∈ {u : V(H) | u.1 ∈ e.1}, y u) =
            B v e * (lam - w.vertex v.1) * y v ^ k := Iff.rfl

/-- `(H, w)` is *root-consistently `λ`-normal of order `k`* if it is root-consistently `λ`-normal
of order `k` with respect to some `B`. -/
def IsRootConsistentlyLambdaNormal (H : Hypergraph V) (k : ℕ) (w : Weighting V R)
    (lam : R) : Prop :=
  ∃ B : Matrix V(H) E(H) R, IsRootConsistentlyLambdaNormalWith H k w lam B

lemma isRootConsistentlyLambdaNormal_def (H : Hypergraph V) (k : ℕ) (w : Weighting V R) (lam : R) :
    IsRootConsistentlyLambdaNormal H k w lam ↔
      ∃ B : Matrix V(H) E(H) R, IsRootConsistentlyLambdaNormalWith H k w lam B := Iff.rfl

end NormalDefs

section NormalProps
variable {V R : Type*} [Field R] {H : Hypergraph V} {w : Weighting V R}

@[simp, grind =] theorem isSeqNormalWith_iff {lam : E(H) → R} {B : Matrix V(H) E(H) R} :
    IsSeqNormalWith H w lam B ↔
      (∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1) ∧
        IsWeightedIncidenceMatrix H B ∧
        (∀ v : V(H), (∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e) = 1) ∧
        (∀ e : E(H), (∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, B v e) =
          ∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (lam e - w.vertex v.1))) := Iff.rfl

/-- Vertex-weight avoidance `lam e ≠ w.vertex v.1` for `v.1 ∈ e.1` under `IsSeqNormalWith`. -/
theorem IsSeqNormalWith.lam_ne_vertex {lam : E(H) → R} {B : Matrix V(H) E(H) R}
    (hB : IsSeqNormalWith H w lam B) {e : E(H)} {v : V(H)} (hve : v.1 ∈ e.1) :
    lam e ≠ w.vertex v.1 := hB.1 e v hve

/-- Underlying weighted incidence matrix property of `IsSeqNormalWith`. -/
theorem IsSeqNormalWith.isWeightedIncidenceMatrix {lam : E(H) → R} {B : Matrix V(H) E(H) R}
    (hB : IsSeqNormalWith H w lam B) : IsWeightedIncidenceMatrix H B := hB.2.1

/-- Incident row-sum normalization `(∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e) = 1`. -/
theorem IsSeqNormalWith.finsum_row_eq_one {lam : E(H) → R} {B : Matrix V(H) E(H) R}
    (hB : IsSeqNormalWith H w lam B) (v : V(H)) :
    (∑ᶠ e ∈ {e : E(H) | v.1 ∈ e.1}, B v e) = 1 := hB.2.2.1 v

/-- Incident column-product identity under `IsSeqNormalWith`. -/
theorem IsSeqNormalWith.finprod_col_eq {lam : E(H) → R} {B : Matrix V(H) E(H) R}
    (hB : IsSeqNormalWith H w lam B) (e : E(H)) :
    (∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, B v e) =
      ∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (lam e - w.vertex v.1)) := hB.2.2.2 e

@[simp, grind =] theorem isSeqNormal_iff {lam : E(H) → R} :
    IsSeqNormal H w lam ↔ ∃ B : Matrix V(H) E(H) R, IsSeqNormalWith H w lam B := Iff.rfl

@[simp, grind =] theorem isLambdaNormalWith_iff {lam : R} {B : Matrix V(H) E(H) R} :
    IsLambdaNormalWith H w lam B ↔ IsSeqNormalWith H w (fun _ ↦ lam) B := Iff.rfl

/-- Viewing `IsLambdaNormalWith` as `IsSeqNormalWith` for the constant family `fun _ ↦ lam`. -/
theorem IsLambdaNormalWith.isSeqNormalWith {lam : R} {B : Matrix V(H) E(H) R}
    (hB : IsLambdaNormalWith H w lam B) : IsSeqNormalWith H w (fun _ ↦ lam) B := hB

@[simp, grind =] theorem isLambdaNormal_iff {lam : R} :
    IsLambdaNormal H w lam ↔ ∃ B : Matrix V(H) E(H) R, IsLambdaNormalWith H w lam B := Iff.rfl

/-- Viewing `IsLambdaNormal` as `IsSeqNormal` for the constant family `fun _ ↦ lam`. -/
theorem IsLambdaNormal.isSeqNormal {lam : R} (h : IsLambdaNormal H w lam) :
    IsSeqNormal H w (fun _ ↦ lam) := h

@[simp, grind =] theorem isConsistentlyLambdaNormalWith_iff {lam : R} {B : Matrix V(H) E(H) R} :
    IsConsistentlyLambdaNormalWith H w lam B ↔ IsLambdaNormalWith H w lam B ∧
      ∀ ⦃u : V⦄ (c : H.Walk u u), c.IsCycle → walkRatio H w lam B c = 1 := Iff.rfl

/-- Underlying `λ`-normality of `IsConsistentlyLambdaNormalWith`. -/
theorem IsConsistentlyLambdaNormalWith.isLambdaNormalWith {lam : R} {B : Matrix V(H) E(H) R}
    (hB : IsConsistentlyLambdaNormalWith H w lam B) : IsLambdaNormalWith H w lam B := hB.1

/-- Cycle-product normalization `walkRatio H w lam B c = 1` on Berge cycles `c`. -/
theorem IsConsistentlyLambdaNormalWith.walkRatio_eq_one {lam : R} {B : Matrix V(H) E(H) R}
    (hB : IsConsistentlyLambdaNormalWith H w lam B) {u : V} {c : H.Walk u u} (hc : c.IsCycle) :
    walkRatio H w lam B c = 1 := hB.2 c hc

@[simp, grind =] theorem isConsistentlyLambdaNormal_iff {lam : R} :
    IsConsistentlyLambdaNormal H w lam ↔
      ∃ B : Matrix V(H) E(H) R, IsConsistentlyLambdaNormalWith H w lam B := Iff.rfl

/-- Underlying `λ`-normality of `IsConsistentlyLambdaNormal`. -/
theorem IsConsistentlyLambdaNormal.isLambdaNormal {lam : R}
    (h : IsConsistentlyLambdaNormal H w lam) : IsLambdaNormal H w lam :=
  let ⟨B, hB⟩ := h; ⟨B, hB.1⟩

@[simp, grind =] theorem isRootConsistentlyLambdaNormalWith_iff {k : ℕ} {lam : R}
    {B : Matrix V(H) E(H) R} :
    IsRootConsistentlyLambdaNormalWith H k w lam B ↔
      IsLambdaNormalWith H w lam B ∧ ∃ y : V(H) → R, (∀ v : V(H), y v ≠ 0) ∧
        ∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 →
          w.edge e.1 * (∏ᶠ u ∈ {u : V(H) | u.1 ∈ e.1}, y u) =
            B v e * (lam - w.vertex v.1) * y v ^ k := Iff.rfl

/-- Underlying `λ`-normality of `IsRootConsistentlyLambdaNormalWith`. -/
theorem IsRootConsistentlyLambdaNormalWith.isLambdaNormalWith {k : ℕ} {lam : R}
    {B : Matrix V(H) E(H) R} (hB : IsRootConsistentlyLambdaNormalWith H k w lam B) :
    IsLambdaNormalWith H w lam B := hB.1

@[simp, grind =] theorem isRootConsistentlyLambdaNormal_iff {k : ℕ} {lam : R} :
    IsRootConsistentlyLambdaNormal H k w lam ↔
      ∃ B : Matrix V(H) E(H) R, IsRootConsistentlyLambdaNormalWith H k w lam B := Iff.rfl

/-- `Finset` characterization of `IsSeqNormalWith` when `[Finite V(H)]`. -/
theorem isSeqNormalWith_iff_finset [Finite V(H)] {lam : E(H) → R} {B : Matrix V(H) E(H) R} :
    IsSeqNormalWith H w lam B ↔
      (∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1) ∧
        IsWeightedIncidenceMatrix H B ∧
        (∀ v : V(H),
          (∑ e ∈ (incEdgesFinset H v.1).attach, B v ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩) = 1) ∧
        (∀ e : E(H), (∏ v ∈ vertFinsetOf H e.1, B v e) =
          ∏ v ∈ vertFinsetOf H e.1, (w.edge e.1 / (lam e - w.vertex v.1))) := by
  rw [isSeqNormalWith_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun v ↦ by rw [finsum_inc_eq_sum_incEdgesFinset H v (B v)])
    (forall_congr' fun e ↦ by
      rw [finprod_mem_eq_prod_vertFinsetOf H e.1, finprod_mem_eq_prod_vertFinsetOf H e.1])

/-- `Finset` characterization of `IsLambdaNormalWith` when `[Finite V(H)]`. -/
theorem isLambdaNormalWith_iff_finset [Finite V(H)] {lam : R} {B : Matrix V(H) E(H) R} :
    IsLambdaNormalWith H w lam B ↔
      (∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 → lam ≠ w.vertex v.1) ∧
        IsWeightedIncidenceMatrix H B ∧
        (∀ v : V(H),
          (∑ e ∈ (incEdgesFinset H v.1).attach, B v ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩) = 1) ∧
        (∀ e : E(H), (∏ v ∈ vertFinsetOf H e.1, B v e) =
          ∏ v ∈ vertFinsetOf H e.1, (w.edge e.1 / (lam - w.vertex v.1))) :=
  isSeqNormalWith_iff_finset

/-- On a `k`-uniform hypergraph (`1 ≤ k`), `{λ_e}`-normality with respect to `B` forces nonzero
hyperedge weights. -/
theorem IsSeqNormalWith.edge_ne_zero {k : ℕ} (hk : 1 ≤ k) (hu : H.IsUniform k)
    {lam : E(H) → R} {B : Matrix V(H) E(H) R} (hB : IsSeqNormalWith H w lam B) {e : Set V}
    (he : e ∈ E(H)) : w.edge e ≠ 0 := by
  classical
  let e' : E(H) := ⟨e, he⟩
  have hfin : {v : V(H) | v.1 ∈ e}.Finite :=
    (hu.finite_of_mem he).preimage Subtype.val_injective.injOn
  obtain ⟨v₀, hv₀⟩ := (hu.hasNonemptyEdges hk) e he
  let v' : V(H) := ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩
  have hprod_eq := hB.finprod_col_eq e'
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin,
    finprod_mem_eq_finite_toFinset_prod _ hfin] at hprod_eq
  have hlhs_nz : (∏ v ∈ hfin.toFinset, B v e') ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    hB.isWeightedIncidenceMatrix.ne_zero_of_mem (hfin.mem_toFinset.mp hv)
  intro hw0; have hv'_mem : v' ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv₀
  exact hlhs_nz (hprod_eq.trans (Finset.prod_eq_zero hv'_mem (div_eq_zero_iff.mpr (Or.inl hw0))))

/-- On a `k`-uniform hypergraph (`1 ≤ k`), `{λ_e}`-normality forces nonzero hyperedge weights. -/
theorem IsSeqNormal.edge_ne_zero {k : ℕ} (hk : 1 ≤ k) (hu : H.IsUniform k) {lam : E(H) → R}
    (h : IsSeqNormal H w lam) {e : Set V} (he : e ∈ E(H)) : w.edge e ≠ 0 :=
  let ⟨_, hB⟩ := h; hB.edge_ne_zero hk hu he

/-- No hypergraph with a nonempty vertex set and an empty hyperedge set is `{λ_e}`-normal. -/
theorem not_isSeqNormal_of_edgeSet_eq_empty (hne : V(H).Nonempty) (hemp : E(H) = ∅)
    (w : Weighting V R) (lam : E(H) → R) : ¬ IsSeqNormal H w lam := by
  rintro ⟨B, _, _, hrow, _⟩; obtain ⟨v₀, hv₀⟩ := hne
  have hemp' : {e : E(H) | v₀ ∈ e.1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
    have hmem : e.1 ∈ (∅ : Set (Set V)) := hemp ▸ e.2; exact hmem
  have h01 := hrow ⟨v₀, hv₀⟩
  change (∑ᶠ e ∈ {e : E(H) | v₀ ∈ e.1}, B ⟨v₀, hv₀⟩ e) = 1 at h01
  rw [hemp', finsum_mem_empty] at h01; exact zero_ne_one h01

/-- No hypergraph with a nonempty vertex set and an empty hyperedge set is `λ`-normal. -/
theorem not_isLambdaNormal_of_edgeSet_eq_empty (hne : V(H).Nonempty) (hemp : E(H) = ∅)
    (w : Weighting V R) (lam : R) : ¬ IsLambdaNormal H w lam :=
  not_isSeqNormal_of_edgeSet_eq_empty hne hemp w (fun _ ↦ lam)

/-- On a Berge-acyclic hypergraph, consistent `λ`-normality with respect to `B` coincides with
`λ`-normality with respect to `B`. -/
theorem isConsistentlyLambdaNormalWith_iff_isLambdaNormalWith_of_isAcyclic (hA : H.IsAcyclic)
    (w : Weighting V R) (lam : R) (B : Matrix V(H) E(H) R) :
    IsConsistentlyLambdaNormalWith H w lam B ↔ IsLambdaNormalWith H w lam B :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ c hc ↦ (hA c hc).elim⟩⟩

/-- On a Berge-acyclic hypergraph, consistent `λ`-normality coincides with `λ`-normality. -/
theorem isConsistentlyLambdaNormal_iff_isLambdaNormal_of_isAcyclic (hA : H.IsAcyclic)
    (w : Weighting V R) (lam : R) :
    IsConsistentlyLambdaNormal H w lam ↔ IsLambdaNormal H w lam :=
  exists_congr (isConsistentlyLambdaNormalWith_iff_isLambdaNormalWith_of_isAcyclic hA w lam)

/-- If `(H, w)` is `{λ_e}`-normal with respect to `B` and `v : V(H)` has degree `1` in `H`, then
`B v e = 1` for the incident hyperedge `e : E(H)` containing `v`. -/
theorem IsSeqNormalWith.apply_eq_one_of_degree_eq_one {lam : E(H) → R} {B : Matrix V(H) E(H) R}
    (hB : IsSeqNormalWith H w lam B) {v : V(H)} {e : E(H)} (hve : v.1 ∈ e.1)
    (hdeg : H.degree v.1 = 1) : B v e = 1 := by
  rw [degree_def, Set.ncard_eq_one] at hdeg; obtain ⟨f, hf⟩ := hdeg
  have hef : e.1 = f := Set.mem_singleton_iff.mp (hf ▸ mem_incEdges_iff.mpr ⟨e.2, hve⟩)
  have hset : {e' : E(H) | v.1 ∈ e'.1} = {e} := by
    ext e'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hv' ↦ Subtype.ext ((Set.mem_singleton_iff.mp
      (hf ▸ mem_incEdges_iff.mpr ⟨e'.2, hv'⟩)).trans hef.symm), fun h ↦ h ▸ hve⟩
  have hrow := hB.finsum_row_eq_one v; rwa [hset, finsum_mem_singleton] at hrow

/-- If `(H, w)` is `λ`-normal with respect to `B` and `v : V(H)` has degree `1` in `H`, then
`B v e = 1` for the incident hyperedge `e : E(H)` containing `v`. -/
theorem IsLambdaNormalWith.apply_eq_one_of_degree_eq_one {lam : R} {B : Matrix V(H) E(H) R}
    (hB : IsLambdaNormalWith H w lam B) {v : V(H)} {e : E(H)} (hve : v.1 ∈ e.1)
    (hdeg : H.degree v.1 = 1) : B v e = 1 :=
  hB.isSeqNormalWith.apply_eq_one_of_degree_eq_one hve hdeg

private lemma walkRatio_eq_pow_div_of_potential {k : ℕ} {lam : R} {B : Matrix V(H) E(H) R}
    (hB : IsLambdaNormalWith H w lam B) {y : V(H) → R} (hy_nz : ∀ v : V(H), y v ≠ 0)
    (hy_eq : ∀ (e : E(H)) (v : V(H)), v.1 ∈ e.1 →
      w.edge e.1 * (∏ᶠ u ∈ {u : V(H) | u.1 ∈ e.1}, y u) = B v e * (lam - w.vertex v.1) * y v ^ k)
    {u v : V} (p : H.Walk u v) :
    walkRatio H w lam B p = y ⟨u, p.start_mem⟩ ^ k / y ⟨v, p.end_mem⟩ ^ k := by
  induction p with
  | nil hu => simp [div_self (pow_ne_zero k (hy_nz ⟨_, hu⟩))]
  | @cons v₀ v₁ _ e he hv₀ hv₁ _ q ih =>
    let u₀ : V(H) := ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀⟩
    let u₁ : V(H) := ⟨v₁, H.mem_vertexSet_of_mem_edgeSet he hv₁⟩
    let e' : E(H) := ⟨e, he⟩
    have hden0 : B u₀ e' * (lam - w.vertex v₀) ≠ 0 :=
      mul_ne_zero (hB.isSeqNormalWith.isWeightedIncidenceMatrix.ne_zero_of_mem (v := u₀) (e := e')
        hv₀) (sub_ne_zero.mpr (hB.isSeqNormalWith.lam_ne_vertex (e := e') (v := u₀) hv₀))
    have hy1_nz : y u₁ ^ k ≠ 0 := pow_ne_zero k (hy_nz u₁)
    have hstep : (B u₁ e' * (lam - w.vertex v₁)) / (B u₀ e' * (lam - w.vertex v₀)) =
        y u₀ ^ k / y u₁ ^ k := by
      rw [div_eq_div_iff hden0 hy1_nz]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hy_eq e' u₁ hv₁).symm.trans (hy_eq e' u₀ hv₀)
    have hu₁_eq : (⟨v₁, q.start_mem⟩ : V(H)) = u₁ := rfl
    rw [walkRatio_cons, hstep, ih, hu₁_eq, div_mul_div_cancel₀ hy1_nz]

/-- Root-consistent `λ`-normality with respect to `B` implies consistent `λ`-normality with respect
to `B`. -/
theorem IsRootConsistentlyLambdaNormalWith.isConsistentlyLambdaNormalWith {k : ℕ} {lam : R}
    {B : Matrix V(H) E(H) R} (h : IsRootConsistentlyLambdaNormalWith H k w lam B) :
    IsConsistentlyLambdaNormalWith H w lam B := by
  obtain ⟨hB, y, hy_nz, hy_eq⟩ := h; refine ⟨hB, fun u c _ ↦ ?_⟩
  rw [walkRatio_eq_pow_div_of_potential hB hy_nz hy_eq c]
  have heq : (⟨u, c.start_mem⟩ : V(H)) = ⟨u, c.end_mem⟩ := rfl
  rw [heq, div_self (pow_ne_zero k (hy_nz _))]

/-- Root-consistent `λ`-normality implies consistent `λ`-normality. -/
theorem IsRootConsistentlyLambdaNormal.isConsistentlyLambdaNormal {k : ℕ} {lam : R}
    (h : IsRootConsistentlyLambdaNormal H k w lam) : IsConsistentlyLambdaNormal H w lam :=
  let ⟨B, hB⟩ := h; ⟨B, hB.isConsistentlyLambdaNormalWith⟩

end NormalProps

end Papers.arxiv_2203_15339
