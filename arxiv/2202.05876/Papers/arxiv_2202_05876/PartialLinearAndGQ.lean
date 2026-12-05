module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Greferath, Cornelia Roessing, "Group
   testing via residuation and partial geometries", arXiv:2202.05876 (v1),
   https://arxiv.org/abs/2202.05876. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import Papers.arxiv_2202_05876.GroupTesting

/-!
# Partial Linear Spaces, Generalized Quadrangles, and Group Testing Schemes

Formalizes Section 4 ("Partial linear spaces"), Figure 2 (`\label{FigGQ}`), and Section 5(f) of
Greferath–Rössing (`arXiv:2202.05876v1`):

1. Incidence structures `(P, L)` (`Configuration.incidenceMatrix BoolSemifield P L`), `Fin`-indexed
   incidence matrices `finIncidenceMatrix` and `finIncidenceMatrixOfEquiv`, and subset-block
   structures `(P, B)` with `B : Set (Finset P)`.
2. Partial linear spaces `IsPartialLinearSpace P L s t` of order `(s, t)` and point–line duality
   `(t, s)` (`IsPartialLinearSpace.dual`).
3. Generalized quadrangles `IsGeneralizedQuadrangleConfig P L s t` (`GQ(s, t)`), bridges to
   `BlockIncidence.IsGeneralizedQuadrangle`, duality `(t, s)`, and Remark 4.4 point/line counts
   `Nat.card P = (s + 1) * (s * t + 1)` and `Nat.card L = (t + 1) * (s * t + 1)` (with the tacit
   nonemptiness hypothesis made explicit).
4. Theorem 4.5 (`IsPartialLinearSpace.exists_mem_of_subset_biUnion`,
   `IsPartialLinearSpace.exists_eq_of_subset_iUnion`) and the dual/transpose matrix properties:
   the point-by-line incidence matrix `M` satisfies `t--Dis` and `t--Rev` (hence `s--Dis` and
   `s--Rev` when `s ≤ t`), while its transpose `Mᵀ` satisfies `s--Dis` and `s--Rev`.
5. Repaired Corollaries 4.6 & 4.7 and concrete `W(2) = GQ(2, 2)` instantiation (Figure 2), giving a
   `(15, 15, 2)`-group testing scheme.
6. Explicit refutations for `t < s`: general disproof of `s--Dis` and `s--Rev` for `M` whenever
   `t < s`, and a concrete `(3 × 3)`-grid `GQ(2, 1)` counterexample (`n = 9, k = 6, s = 2, t = 1`)
   showing that `M` fails `2--Dis`, `2--Rev`, `2`-separability, and admits no `(9, 6, 2)`-decoder.

## Main declarations

- `Papers.arxiv_2202_05876.finIncidenceMatrix`,
  `Papers.arxiv_2202_05876.finIncidenceMatrixOfEquiv`: `Fin`-indexed Boolean incidence matrices.
- `Papers.arxiv_2202_05876.IsPartialLinearSpace`,
  `Papers.arxiv_2202_05876.IsGeneralizedQuadrangleConfig`: partial linear spaces and generalized
  quadrangles of order `(s, t)`.
- `Papers.arxiv_2202_05876.IsPartialLinearSpace.exists_mem_of_subset_biUnion`,
  `Papers.arxiv_2202_05876.IsPartialLinearSpace.isDDis_incidenceMatrix`,
  `Papers.arxiv_2202_05876.IsPartialLinearSpace.isDDis_transpose_incidenceMatrix`: covering
  theorem and `t--Dis` / `s--Dis` properties of `M` and `Mᵀ`.
- `Papers.arxiv_2202_05876.IsGeneralizedQuadrangleConfig.card_points_eq`,
  `Papers.arxiv_2202_05876.IsGeneralizedQuadrangleConfig.card_lines_eq`,
  `Papers.arxiv_2202_05876.IsGeneralizedQuadrangleConfig.decodingScheme`,
  `Papers.arxiv_2202_05876.IsGeneralizedQuadrangleConfig.transposeDecodingScheme`: generalized
  quadrangle cardinalities and group testing schemes.
- `Papers.arxiv_2202_05876.symplecticW2DecodingScheme`: concrete `(15, 15, 2)`-scheme from
  `W(2) = GQ(2, 2)`.
- `Papers.arxiv_2202_05876.IsPartialLinearSpace.not_isDDis_incidenceMatrix_of_lt`,
  `Papers.arxiv_2202_05876.not_exists_decoder_gridThreeOne`: refutations of Corollaries 4.6–4.7
  and Section 5(f) for `t < s`.

## Source correspondence

- `gref-roessing.tex` (`arXiv:2202.05876v1`, Sections 4–5):
  - Definition 4.1 (`\label{incidencematrix}`): `Configuration.incidenceMatrix`,
    `finIncidenceMatrix`, `finIncidenceMatrixOfEquiv`, `subsetIncidenceMatrix`.
  - Definition 4.2 (lines 306–319): `IsPartialLinearSpace`, `IsPartialLinearSpace.dual`.
  - Definition 4.3 (lines 325–327): `IsGeneralizedQuadrangleConfig`,
    `IsGeneralizedQuadrangleConfig.dual`.
  - Figure 2 (`\label{FigGQ}`): `symplecticW2IncidenceMatrix`, `symplecticW2DecodingScheme`.
  - Remark 4.4 (lines 344–346): `IsGeneralizedQuadrangleConfig.card_points_eq`,
    `IsGeneralizedQuadrangleConfig.card_lines_eq`.
  - Theorem 4.5 (lines 356–360): `IsPartialLinearSpace.exists_mem_of_subset_biUnion`,
    `IsPartialLinearSpace.exists_eq_of_subset_iUnion`.
  - Corollary 4.6 & Section 5(f) (lines 369–371, 393; see `README.md#formalization-notes`): repaired
    in
    `IsPartialLinearSpace.isDDis_incidenceMatrix`, `IsPartialLinearSpace.isDRev_incidenceMatrix`,
    `IsPartialLinearSpace.isDDis_transpose_incidenceMatrix`,
    `IsPartialLinearSpace.isDRev_transpose_incidenceMatrix`; refuted for `t < s` in
    `IsPartialLinearSpace.not_isDDis_incidenceMatrix_of_lt`.
  - Corollary 4.7 (lines 375–377; see `README.md#formalization-notes`): repaired in
    `IsGeneralizedQuadrangleConfig.decodingScheme`,
    `IsGeneralizedQuadrangleConfig.decodingScheme_of_le`,
    `IsGeneralizedQuadrangleConfig.transposeDecodingScheme`; refuted for `GQ(2, 1)` in
    `not_exists_decoder_gridThreeOne`.

## Formalization notes

- Corollary 4.6, Corollary 4.7, and Section 5 item (f) assert `s--Dis` / `s--Rev` and `(n, k, s)`
  group testing for the point-by-line `v × b` incidence matrix `M` of Definition 4.1. In fact, `M`
  satisfies `t--Dis` / `t--Rev` (giving `(n, k, t)`-schemes, recovering `(n, k, s)` when `s ≤ t`),
  while its `b × v` transpose `Mᵀ` satisfies `s--Dis` / `s--Rev` (giving `(k, n, s)`-schemes).
  Every nonempty partial linear space with `t < s` fails `IsDDis M s` and `IsDRev M s`, and the
  `(3 × 3)`-grid `GQ(2, 1)` (`n = 9, k = 6, s = 2, t = 1`) fails `2`-separability and admits no
  `(9, 6, 2)`-decoder for `M`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_05876

/-! ### Incidence Matrices and Subset-Block Incidence Structures -/

section IncidenceMatrices

/-- `Fin`-indexed Boolean incidence matrix of `(P, L)` via explicit bijections `P ≃ Fin n` and
`L ≃ Fin k`. -/
noncomputable def finIncidenceMatrixOfEquiv {P L : Type*} [Membership P L] {n k : ℕ}
    (eP : P ≃ Fin n) (eL : L ≃ Fin k) : Matrix (Fin n) (Fin k) BoolSemifield :=
  Matrix.reindex eP eL (Configuration.incidenceMatrix BoolSemifield P L)

/-- Definitional unfolding of `finIncidenceMatrixOfEquiv`. -/
theorem finIncidenceMatrixOfEquiv_def {P L : Type*} [Membership P L] {n k : ℕ}
    (eP : P ≃ Fin n) (eL : L ≃ Fin k) :
    finIncidenceMatrixOfEquiv eP eL =
      Matrix.reindex eP eL (Configuration.incidenceMatrix BoolSemifield P L) := rfl

/-- Entry characterization of `finIncidenceMatrixOfEquiv`: entry `(i, j)` is `1` iff
`eP.symm i ∈ eL.symm j`. -/
@[simp, grind =]
theorem finIncidenceMatrixOfEquiv_eq_one_iff {P L : Type*} [Membership P L] {n k : ℕ}
    (eP : P ≃ Fin n) (eL : L ≃ Fin k) (i : Fin n) (j : Fin k) :
    finIncidenceMatrixOfEquiv eP eL i j = 1 ↔ eP.symm i ∈ eL.symm j := by
  simp [finIncidenceMatrixOfEquiv_def]

/-- `Fin`-indexed Boolean incidence matrix of a finite incidence structure `(P, L)` using
`Fintype.equivFin`. -/
noncomputable def finIncidenceMatrix (P L : Type*) [Membership P L] [Fintype P] [Fintype L] :
    Matrix (Fin (Fintype.card P)) (Fin (Fintype.card L)) BoolSemifield :=
  finIncidenceMatrixOfEquiv (Fintype.equivFin P) (Fintype.equivFin L)

/-- Definitional unfolding of `finIncidenceMatrix`. -/
theorem finIncidenceMatrix_def (P L : Type*) [Membership P L] [Fintype P] [Fintype L] :
    finIncidenceMatrix P L = finIncidenceMatrixOfEquiv (Fintype.equivFin P) (Fintype.equivFin L) :=
  rfl

/-- Natural point-block incidence on a subset family `B : Set (Finset P)`. -/
scoped instance instMembershipSubsetBlock (P : Type*) (B : Set (Finset P)) :
    Membership P {c : Finset P // c ∈ B} :=
  ⟨fun c p ↦ p ∈ c.1⟩

/-- Membership in a subset block `{c : Finset P // c ∈ B}` reduces to `Finset` membership. -/
@[simp, grind =]
theorem mem_subsetBlock_iff {P : Type*} {B : Set (Finset P)} {p : P}
    {c : {c : Finset P // c ∈ B}} : p ∈ c ↔ p ∈ c.1 := Iff.rfl

/-- Boolean incidence matrix of a subset-block incidence structure `(P, B)` with
`B : Set (Finset P)`. -/
noncomputable def subsetIncidenceMatrix (P : Type*) (B : Set (Finset P)) :
    Matrix P {c : Finset P // c ∈ B} BoolSemifield :=
  Configuration.incidenceMatrix BoolSemifield P {c : Finset P // c ∈ B}

/-- Definitional unfolding of `subsetIncidenceMatrix`. -/
theorem subsetIncidenceMatrix_def (P : Type*) (B : Set (Finset P)) :
    subsetIncidenceMatrix P B =
      Configuration.incidenceMatrix BoolSemifield P {c : Finset P // c ∈ B} := rfl

/-- Entry `(p, c)` of `subsetIncidenceMatrix P B` is `1` iff `p ∈ c.1`. -/
@[simp, grind =]
theorem subsetIncidenceMatrix_eq_one_iff {P : Type*} {B : Set (Finset P)}
    (p : P) (c : {c : Finset P // c ∈ B}) :
    subsetIncidenceMatrix P B p c = 1 ↔ p ∈ c.1 := by
  simp [subsetIncidenceMatrix]

end IncidenceMatrices

/-! ### Partial Linear Spaces and Generalized Quadrangles -/

/-- A finite **partial linear space** of order `(s, t)`: every line has `s + 1` points, every
point lies on `t + 1` lines, and two distinct points lie on at most one common line. -/
class IsPartialLinearSpace (P L : Type*) [Membership P L] (s t : ℕ) : Prop extends
    Configuration.PartialLinear P L,
    Configuration.IsTactical P L (t + 1) (s + 1) where
  /-- The point set is finite. -/
  finite_points : Finite P := by infer_instance
  /-- The line set is finite. -/
  finite_lines : Finite L := by infer_instance

namespace IsPartialLinearSpace

/-- Characterization of `IsPartialLinearSpace P L s t`. -/
theorem iff_axioms (P L : Type*) [Membership P L] (s t : ℕ) :
    IsPartialLinearSpace P L s t ↔
      Configuration.PartialLinear P L ∧ Configuration.IsTactical P L (t + 1) (s + 1) ∧
        Finite P ∧ Finite L :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.toIsTactical, h.finite_points, h.finite_lines⟩,
    fun ⟨hp, ht, hfp, hfl⟩ ↦
      { eq_or_eq := hp.eq_or_eq
        finite_linesThrough := ht.finite_linesThrough
        lineCount_eq := ht.lineCount_eq
        finite_pointsOn := ht.finite_pointsOn
        pointCount_eq := ht.pointCount_eq
        finite_points := hfp
        finite_lines := hfl }⟩

/-- Every line in a partial linear space of order `(s, t)` has `s + 1` points. -/
theorem pointCount_eq_succ {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] (l : L) :
    Configuration.pointCount P l = s + 1 :=
  Configuration.IsLineRegular.pointCount_eq (P := P) l

/-- Every point in a partial linear space of order `(s, t)` lies on `t + 1` lines. -/
theorem lineCount_eq_succ {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] (p : P) :
    Configuration.lineCount L p = t + 1 :=
  Configuration.IsPointRegular.lineCount_eq (L := L) p

/-- Two distinct lines in a partial linear space meet in at most one point. -/
theorem blockInterCount_le_one {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    Configuration.blockInterCount P l₁ l₂ ≤ 1 := by
  classical
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  have hsub := Configuration.PartialLinear.subsingleton_pointsOn (P := P) hne
  rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card,
    Fintype.card_le_one_iff_subsingleton]
  exact hsub

/-- Two distinct points in a partial linear space lie on at most one common line. -/
theorem pairLineCount_le_one {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    Configuration.pairLineCount L p₁ p₂ ≤ 1 := by
  classical
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype L
  have hsub := Configuration.PartialLinear.subsingleton_linesThrough (L := L) hne
  rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
    Fintype.card_le_one_iff_subsingleton]
  exact hsub

/-- Point–line duality: the dual of a partial linear space of order `(s, t)` is a partial linear
space of order `(t, s)`. -/
instance dual {P L : Type*} [Membership P L] {s t : ℕ} [IsPartialLinearSpace P L s t] :
    IsPartialLinearSpace (Configuration.Dual L) (Configuration.Dual P) t s where
  finite_points :=
    have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
    inferInstance
  finite_lines :=
    have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
    inferInstance

/-- In a partial linear space of order `(s, t)`, `P` is nonempty iff `L` is nonempty. -/
theorem nonempty_points_iff_nonempty_lines {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] : Nonempty P ↔ Nonempty L := by
  classical
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  constructor
  · rintro ⟨p⟩
    have hc : 0 < Fintype.card {l : L // p ∈ l} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount, lineCount_eq_succ s t]
      omega
    obtain ⟨⟨l, _⟩⟩ := Fintype.card_pos_iff.mp hc
    exact ⟨l⟩
  · rintro ⟨l⟩
    have hc : 0 < Fintype.card {p : P // p ∈ l} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, pointCount_eq_succ s t]
      omega
    obtain ⟨⟨p, _⟩⟩ := Fintype.card_pos_iff.mp hc
    exact ⟨p⟩

end IsPartialLinearSpace

/-- A finite **generalized quadrangle** `GQ(s, t)` modeled as a partial linear space of order
`(s, t)` in which every non-incident `(p, l)` has a unique point `q ∈ l` collinear with `p`. -/
class IsGeneralizedQuadrangleConfig (P L : Type*) [Membership P L] (s t : ℕ) : Prop extends
    IsPartialLinearSpace P L s t where
  /-- Unique collinear point on `l` for every non-incident point-line pair `(p, l)`. -/
  existsUnique_collinear_on_line :
    ∀ (p : P) (l : L), p ∉ l → ∃! q : P, q ∈ l ∧ ∃ l' : L, p ∈ l' ∧ q ∈ l'

namespace IsGeneralizedQuadrangleConfig

/-- Point–line duality for generalized quadrangles: the dual of `GQ(s, t)` is `GQ(t, s)`. -/
instance dual {P L : Type*} [Membership P L] {s t : ℕ}
    [hQ : IsGeneralizedQuadrangleConfig P L s t] :
    IsGeneralizedQuadrangleConfig (Configuration.Dual L) (Configuration.Dual P) t s where
  existsUnique_collinear_on_line l₀ p₀ hnot := by
    let l : L := Configuration.Dual.ofDual l₀
    let p : P := Configuration.Dual.ofDual p₀
    have hp_not : p ∉ l := fun h ↦ hnot (Configuration.Dual.ofDual_mem.mp h)
    obtain ⟨q, ⟨hql, l', hpl', hql'⟩, hq_uniq⟩ := hQ.existsUnique_collinear_on_line p l hp_not
    have hpq : p ≠ q := fun h ↦ hp_not (h ▸ hql)
    refine ⟨Configuration.Dual.toDual l', ⟨?_, Configuration.Dual.toDual q, ?_, ?_⟩, ?_⟩
    · rw [← Configuration.Dual.toDual_ofDual p₀, Configuration.Dual.mem_toDual]
      exact hpl'
    · rw [← Configuration.Dual.toDual_ofDual l₀, Configuration.Dual.mem_toDual]
      exact hql
    · rw [Configuration.Dual.mem_toDual]
      exact hql'
    · rintro m₀ ⟨hpm, q₀, hqm, hql₀⟩
      have hpm' : p ∈ Configuration.Dual.ofDual m₀ := Configuration.Dual.ofDual_mem.mpr hpm
      have hqm' : Configuration.Dual.ofDual q₀ ∈ l := Configuration.Dual.ofDual_mem.mpr hqm
      have hql₀' : Configuration.Dual.ofDual q₀ ∈ Configuration.Dual.ofDual m₀ :=
        Configuration.Dual.ofDual_mem.mpr hql₀
      have hq_eq : Configuration.Dual.ofDual q₀ = q :=
        hq_uniq (Configuration.Dual.ofDual q₀)
          ⟨hqm', Configuration.Dual.ofDual m₀, hpm', hql₀'⟩
      have hqm'' : q ∈ Configuration.Dual.ofDual m₀ := hq_eq ▸ hql₀'
      have hm_eq : Configuration.Dual.ofDual m₀ = l' :=
        Configuration.PartialLinear.eq_of_ne_point hpq hpm' hqm'' hpl' hql'
      exact Configuration.Dual.ofDual.injective hm_eq

/-- Finset of points incident with a line `l` in a finite incidence structure. -/
noncomputable def lineFinset (P : Type*) {L : Type*} [Membership P L] [Fintype P] (l : L) :
    Finset P :=
  by classical exact Finset.univ.filter (· ∈ l)

@[simp, grind =]
theorem mem_lineFinset {P L : Type*} [Membership P L] [Fintype P] {p : P} {l : L} :
    p ∈ lineFinset P l ↔ p ∈ l := by
  classical
  simp [lineFinset]

/-- Every nonempty `IsGeneralizedQuadrangleConfig P L s t` yields a PaperLib
`IsGeneralizedQuadrangle` instance on `lineFinset P : L → Finset P`. -/
theorem isGeneralizedQuadrangle_lineFinset {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [Nonempty L] (s t : ℕ) [hQ : IsGeneralizedQuadrangleConfig P L s t] :
    IsGeneralizedQuadrangle (lineFinset P : L → Finset P) s t := by
  classical
  refine ⟨⟨Classical.arbitrary L, Finset.mem_univ _⟩, fun l ↦ ?_, fun p ↦ ?_,
    fun l₁ l₂ hne x hx y hy ↦ ?_, fun p l hp ↦ ?_⟩
  · have hpc := IsPartialLinearSpace.pointCount_eq_succ (P := P) (L := L) s t l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
    convert hpc using 2
    ext x
    simp
  · have hlc := IsPartialLinearSpace.lineCount_eq_succ (P := P) (L := L) s t p
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hlc
    rw [BlockIncidence.card_pointPencil_eq_sum_ite, Finset.sum_boole]
    rw [← hlc]
    norm_cast
    congr 1
    ext l
    simp
  · exact Configuration.PartialLinear.eq_of_ne_line hne
      (mem_lineFinset.mp hx.1) (mem_lineFinset.mp hy.1)
      (mem_lineFinset.mp hx.2) (mem_lineFinset.mp hy.2)
  · simpa only [mem_lineFinset, BlockIncidence.collinear_iff] using
      hQ.existsUnique_collinear_on_line p l (mt mem_lineFinset.mpr hp)

/-- Exact point count of a nonempty generalized quadrangle `GQ(s, t)`:
`Nat.card P = (s + 1) * (s * t + 1)`. -/
theorem card_points_eq {P : Type*} (L : Type*) [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Nat.card P = (s + 1) * (s * t + 1) := by
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have : IsGeneralizedQuadrangle (lineFinset P : L → Finset P) s t :=
    isGeneralizedQuadrangle_lineFinset s t
  exact IsGeneralizedQuadrangle.natCard_points_eq (blocks := (lineFinset P : L → Finset P))
    (s := s) (t := t)

/-- `Fintype.card` version of `IsGeneralizedQuadrangleConfig.card_points_eq`. -/
theorem fintypeCard_points_eq {P : Type*} (L : Type*) [Membership P L] [Fintype P] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Fintype.card P = (s + 1) * (s * t + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_points_eq L s t

/-- Exact line count of a nonempty generalized quadrangle `GQ(s, t)`:
`Nat.card L = (t + 1) * (s * t + 1)`. -/
theorem card_lines_eq (P : Type*) {L : Type*} [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Nat.card L = (t + 1) * (s * t + 1) := by
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have : IsGeneralizedQuadrangle (lineFinset P : L → Finset P) s t :=
    isGeneralizedQuadrangle_lineFinset s t
  rw [Nat.card_eq_fintype_card]
  exact IsGeneralizedQuadrangle.card_lines_eq (blocks := (lineFinset P : L → Finset P))
    (s := s) (t := t)

/-- `Fintype.card` version of `IsGeneralizedQuadrangleConfig.card_lines_eq`. -/
theorem fintypeCard_lines_eq (P : Type*) {L : Type*} [Membership P L] [Fintype L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Fintype.card L = (t + 1) * (s * t + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_lines_eq P s t

/-- Bridge from PaperLib's `IsGeneralizedQuadrangle blocks s t` to
`IsGeneralizedQuadrangleConfig P (BlockIncidence.Line blocks) s t`. -/
instance of_isGeneralizedQuadrangle {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}
    [hQ : IsGeneralizedQuadrangle blocks s t] :
    IsGeneralizedQuadrangleConfig P (BlockIncidence.Line blocks) s t where
  eq_or_eq :=
    (IsGeneralizedQuadrangle.partialLinear_of_isGeneralizedQuadrangle
      (blocks := blocks) (s := s) (t := t)).eq_or_eq
  finite_linesThrough :=
    (IsGeneralizedQuadrangle.isTactical (blocks := blocks) (s := s) (t := t)).finite_linesThrough
  lineCount_eq :=
    (IsGeneralizedQuadrangle.isTactical (blocks := blocks) (s := s) (t := t)).lineCount_eq
  finite_pointsOn :=
    (IsGeneralizedQuadrangle.isTactical (blocks := blocks) (s := s) (t := t)).finite_pointsOn
  pointCount_eq :=
    (IsGeneralizedQuadrangle.isTactical (blocks := blocks) (s := s) (t := t)).pointCount_eq
  finite_points :=
    IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  finite_lines := inferInstance
  existsUnique_collinear_on_line p l hp := by
    obtain ⟨q, ⟨hql, m, hpm, hqm⟩, huniq⟩ := hQ.existsUnique_collinear_on_line p l.index hp
    refine ⟨q, ⟨hql, ⟨m⟩, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦
      huniq q' ⟨hq'l, m'.index, hpm', hq'm'⟩⟩

end IsGeneralizedQuadrangleConfig

/-! ### Covering Theorem and Disjunctness of Incidence Matrices -/

namespace IsPartialLinearSpace

/-- In a partial linear space of order `(s, t)`, if a line `l` is covered by the union of a
collection `T : Finset L` of at most `s` lines, then `l ∈ T`. -/
theorem exists_mem_of_subset_biUnion {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] {T : Finset L} (hT : T.card ≤ s) {l : L}
    (hsub : ∀ p : P, p ∈ l → ∃ l' ∈ T, p ∈ l') : l ∈ T := by
  classical
  by_contra hlT
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  let S : Finset P := Finset.univ.filter (· ∈ l)
  have hS_card : S.card = s + 1 := by
    have hpc := pointCount_eq_succ (P := P) (L := L) s t l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
    exact hpc
  have hS_sub : S ⊆ T.biUnion (fun l' ↦ S ∩ Finset.univ.filter (· ∈ l')) := by
    intro p hp
    have hpl : p ∈ l := (Finset.mem_filter.mp hp).2
    obtain ⟨l', hl'T, hpl'⟩ := hsub p hpl
    exact Finset.mem_biUnion.mpr ⟨l', hl'T, Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr
      ⟨Finset.mem_univ p, hpl'⟩⟩⟩
  have hle_sum : S.card ≤ ∑ l' ∈ T, (S ∩ Finset.univ.filter (· ∈ l')).card :=
    (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
  have hterm : ∀ l' ∈ T, (S ∩ Finset.univ.filter (· ∈ l')).card ≤ 1 := by
    intro l' hl'T
    have hne : l ≠ l' := fun h ↦ hlT (h ▸ hl'T)
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
    exact Configuration.PartialLinear.eq_of_ne_line hne hp₁.1.2 hp₂.1.2 hp₁.2.2 hp₂.2.2
  have hsum_le : ∑ l' ∈ T, (S ∩ Finset.univ.filter (· ∈ l')).card ≤ T.card := by
    calc ∑ l' ∈ T, (S ∩ Finset.univ.filter (· ∈ l')).card
        ≤ ∑ _l' ∈ T, 1 := Finset.sum_le_sum hterm
      _ = T.card := by simp
  omega

/-- Sequence formulation of the line-covering theorem: in a partial linear space of order `(s, t)`,
if a line `l` is covered by `m ≤ s` lines `ls 0, ..., ls (m - 1)`, then `l = ls j` for some `j`. -/
theorem exists_eq_of_subset_iUnion {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] {m : ℕ} (hm : m ≤ s) {l : L} {ls : Fin m → L}
    (hsub : ∀ p : P, p ∈ l → ∃ j : Fin m, p ∈ ls j) : ∃ j : Fin m, l = ls j := by
  classical
  let T : Finset L := Finset.univ.image ls
  have hTcard : T.card ≤ s := by
    refine Finset.card_image_le.trans ?_
    simpa using hm
  have hlT : l ∈ T := exists_mem_of_subset_biUnion s t hTcard fun p hp ↦ by
    obtain ⟨j, hj⟩ := hsub p hp
    exact ⟨ls j, Finset.mem_image_of_mem ls (Finset.mem_univ j), hj⟩
  rcases Finset.mem_image.mp hlT with ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

/-- Dual covering theorem for the transpose incidence matrix: in a partial linear space of order
`(s, t)`, `(Configuration.incidenceMatrix BoolSemifield P L)ᵀ` is `s`-disjunct (`IsDDis _ s`). -/
theorem isDDis_transpose_incidenceMatrix {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] :
    IsDDis (Configuration.incidenceMatrix BoolSemifield P L)ᵀ s := by
  intro T hT l hl hle
  apply hl
  refine exists_mem_of_subset_biUnion (P := P) (L := L) s t hT fun p hp ↦ ?_
  have hrow_p : ((Configuration.incidenceMatrix BoolSemifield P L)ᵀ.row l) p = 1 := by
    simp [Matrix.row, hp]
  have hsum_p : (∑ l' ∈ T, (Configuration.incidenceMatrix BoolSemifield P L)ᵀ.row l') p = 1 :=
    le_antisymm (boolSemifield_le_one _) (hrow_p ▸ hle p)
  rw [Finset.sum_apply, boolSemifield_sum_eq_sup] at hsum_p
  by_contra hnone
  push Not at hnone
  let f : L → BoolSemifield := fun l' ↦
    (Configuration.incidenceMatrix BoolSemifield P L)ᵀ.row l' p
  have hsup0 : T.sup f = 0 := by
    refine le_antisymm (Finset.sup_le fun l' hl' ↦ ?_) zero_le
    have h0 : f l' = 0 := by
      simp [f, Matrix.row, hnone l' hl']
    rw [h0]
  change T.sup f = 1 at hsum_p
  rw [hsup0] at hsum_p
  exact zero_ne_one hsum_p

/-- In a partial linear space of order `(s, t)`, the transpose incidence matrix satisfies `s--Rev`.
-/
theorem isDRev_transpose_incidenceMatrix {P L : Type*} [Membership P L] [Fintype L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] :
    IsDRev (Configuration.incidenceMatrix BoolSemifield P L)ᵀ s :=
  (isDDis_transpose_incidenceMatrix s t).isDRev

/-- Repaired disjunctness theorem: in a partial linear space of order `(s, t)`, the point-by-line
incidence matrix `Configuration.incidenceMatrix BoolSemifield P L` is `t`-disjunct (`IsDDis _ t`).
-/
theorem isDDis_incidenceMatrix {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] :
    IsDDis (Configuration.incidenceMatrix BoolSemifield P L) t := by
  have hdual : IsDDis (Configuration.incidenceMatrix BoolSemifield
      (Configuration.Dual L) (Configuration.Dual P))ᵀ t :=
    isDDis_transpose_incidenceMatrix (P := Configuration.Dual L) (L := Configuration.Dual P) t s
  have heq : (Configuration.incidenceMatrix BoolSemifield
      (Configuration.Dual L) (Configuration.Dual P))ᵀ =
      (Configuration.incidenceMatrix BoolSemifield P L).submatrix
        Configuration.Dual.ofDual Configuration.Dual.ofDual := by
    ext p l
    simp
  rw [heq, isDDis_submatrix_iff] at hdual
  exact hdual

/-- Repaired reversibility theorem: in a partial linear space of order `(s, t)`, the point-by-line
incidence matrix satisfies `t--Rev`. -/
theorem isDRev_incidenceMatrix {P L : Type*} [Membership P L] [Fintype P] (s t : ℕ)
    [IsPartialLinearSpace P L s t] :
    IsDRev (Configuration.incidenceMatrix BoolSemifield P L) t :=
  (isDDis_incidenceMatrix s t).isDRev

/-- When `s ≤ t`, the point-by-line incidence matrix of a partial linear space of order `(s, t)`
satisfies `s--Dis`. -/
theorem isDDis_incidenceMatrix_of_le {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] (hst : s ≤ t) :
    IsDDis (Configuration.incidenceMatrix BoolSemifield P L) s :=
  (isDDis_incidenceMatrix (P := P) (L := L) s t).mono hst

/-- When `s ≤ t`, the point-by-line incidence matrix of a partial linear space of order `(s, t)`
satisfies `s--Rev`. -/
theorem isDRev_incidenceMatrix_of_le {P L : Type*} [Membership P L] [Fintype P] (s t : ℕ)
    [IsPartialLinearSpace P L s t] (hst : s ≤ t) :
    IsDRev (Configuration.incidenceMatrix BoolSemifield P L) s :=
  (isDRev_incidenceMatrix (P := P) (L := L) s t).mono hst

/-- `Fin`-indexed version of `isDDis_incidenceMatrix`. -/
theorem isDDis_finIncidenceMatrixOfEquiv {P L : Type*} [Membership P L] (s t : ℕ) {n k : ℕ}
    [IsPartialLinearSpace P L s t] (eP : P ≃ Fin n) (eL : L ≃ Fin k) :
    IsDDis (finIncidenceMatrixOfEquiv eP eL) t := by
  rw [finIncidenceMatrixOfEquiv_def, isDDis_reindex_iff]
  exact isDDis_incidenceMatrix (P := P) (L := L) s t

/-- `Fin`-indexed version of `isDRev_incidenceMatrix`. -/
theorem isDRev_finIncidenceMatrixOfEquiv {P L : Type*} [Membership P L] (s t : ℕ) {n k : ℕ}
    [IsPartialLinearSpace P L s t] (eP : P ≃ Fin n) (eL : L ≃ Fin k) :
    IsDRev (finIncidenceMatrixOfEquiv eP eL) t :=
  (isDDis_finIncidenceMatrixOfEquiv s t eP eL).isDRev

/-- `Fin`-indexed version of `isDDis_transpose_incidenceMatrix`. -/
theorem isDDis_transpose_finIncidenceMatrixOfEquiv {P L : Type*} [Membership P L] (s t : ℕ)
    {n k : ℕ} [IsPartialLinearSpace P L s t] (eP : P ≃ Fin n) (eL : L ≃ Fin k) :
    IsDDis (finIncidenceMatrixOfEquiv eP eL)ᵀ s := by
  have heq : (finIncidenceMatrixOfEquiv eP eL)ᵀ =
      Matrix.reindex eL eP (Configuration.incidenceMatrix BoolSemifield P L)ᵀ := by
    ext j i
    simp [finIncidenceMatrixOfEquiv_def]
  rw [heq, isDDis_reindex_iff]
  exact isDDis_transpose_incidenceMatrix (P := P) (L := L) s t

/-- `Fin`-indexed version of `isDRev_transpose_incidenceMatrix`. -/
theorem isDRev_transpose_finIncidenceMatrixOfEquiv {P L : Type*} [Membership P L] (s t : ℕ)
    {n k : ℕ} [IsPartialLinearSpace P L s t] (eP : P ≃ Fin n) (eL : L ≃ Fin k) :
    IsDRev (finIncidenceMatrixOfEquiv eP eL)ᵀ s :=
  (isDDis_transpose_finIncidenceMatrixOfEquiv s t eP eL).isDRev

/-- `Fin`-indexed version of `isDDis_incidenceMatrix` using `Fintype.equivFin`. -/
theorem isDDis_finIncidenceMatrix {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (s t : ℕ) [IsPartialLinearSpace P L s t] :
    IsDDis (finIncidenceMatrix P L) t :=
  isDDis_finIncidenceMatrixOfEquiv s t (Fintype.equivFin P) (Fintype.equivFin L)

/-- `Fin`-indexed version of `isDRev_incidenceMatrix` using `Fintype.equivFin`. -/
theorem isDRev_finIncidenceMatrix {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (s t : ℕ) [IsPartialLinearSpace P L s t] :
    IsDRev (finIncidenceMatrix P L) t :=
  (isDDis_finIncidenceMatrix s t).isDRev

/-- `Fin`-indexed version of `isDDis_transpose_incidenceMatrix` using `Fintype.equivFin`. -/
theorem isDDis_transpose_finIncidenceMatrix {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (s t : ℕ) [IsPartialLinearSpace P L s t] :
    IsDDis (finIncidenceMatrix P L)ᵀ s :=
  isDDis_transpose_finIncidenceMatrixOfEquiv s t (Fintype.equivFin P) (Fintype.equivFin L)

/-- `Fin`-indexed version of `isDRev_transpose_incidenceMatrix` using `Fintype.equivFin`. -/
theorem isDRev_transpose_finIncidenceMatrix {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (s t : ℕ) [IsPartialLinearSpace P L s t] :
    IsDRev (finIncidenceMatrix P L)ᵀ s :=
  (isDDis_transpose_finIncidenceMatrix s t).isDRev

/-- Subset-block version of `isDDis_incidenceMatrix`. -/
theorem isDDis_subsetIncidenceMatrix {P : Type*} {B : Set (Finset P)} (s t : ℕ)
    [IsPartialLinearSpace P {c : Finset P // c ∈ B} s t] :
    IsDDis (subsetIncidenceMatrix P B) t :=
  isDDis_incidenceMatrix (P := P) (L := {c : Finset P // c ∈ B}) s t

/-- Subset-block version of `isDRev_incidenceMatrix`. -/
theorem isDRev_subsetIncidenceMatrix {P : Type*} [Fintype P] {B : Set (Finset P)} (s t : ℕ)
    [IsPartialLinearSpace P {c : Finset P // c ∈ B} s t] :
    IsDRev (subsetIncidenceMatrix P B) t :=
  (isDDis_subsetIncidenceMatrix s t).isDRev

/-- Subset-block version of `isDDis_transpose_incidenceMatrix`. -/
theorem isDDis_transpose_subsetIncidenceMatrix {P : Type*} {B : Set (Finset P)} (s t : ℕ)
    [IsPartialLinearSpace P {c : Finset P // c ∈ B} s t] :
    IsDDis (subsetIncidenceMatrix P B)ᵀ s :=
  isDDis_transpose_incidenceMatrix (P := P) (L := {c : Finset P // c ∈ B}) s t

/-- Subset-block version of `isDRev_transpose_incidenceMatrix`. -/
theorem isDRev_transpose_subsetIncidenceMatrix {P : Type*} {B : Set (Finset P)}
    [Fintype {c : Finset P // c ∈ B}] (s t : ℕ)
    [IsPartialLinearSpace P {c : Finset P // c ∈ B} s t] :
    IsDRev (subsetIncidenceMatrix P B)ᵀ s :=
  (isDDis_transpose_subsetIncidenceMatrix s t).isDRev

end IsPartialLinearSpace

/-! ### Group Testing Schemes From Generalized Quadrangles -/

namespace IsGeneralizedQuadrangleConfig

/-- Repaired generalized quadrangle group testing scheme: the point-by-line incidence matrix
`finIncidenceMatrixOfEquiv eP eL` of a nonempty `GQ(s, t)` yields an
`((s + 1) * (s * t + 1), (t + 1) * (s * t + 1), t)`-group testing scheme with residual decoder. -/
noncomputable def decodingScheme {P L : Type*} [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t]
    (eP : P ≃ Fin ((s + 1) * (s * t + 1))) (eL : L ≃ Fin ((t + 1) * (s * t + 1))) :
    DecodingGroupTestingScheme ((s + 1) * (s * t + 1)) ((t + 1) * (s * t + 1)) t :=
  DecodingGroupTestingScheme.ofDDis (finIncidenceMatrixOfEquiv eP eL)
    (IsPartialLinearSpace.isDDis_finIncidenceMatrixOfEquiv s t eP eL)

/-- When `s ≤ t` (in particular for `s = t`), `finIncidenceMatrixOfEquiv eP eL` yields an
`((s + 1) * (s * t + 1), (t + 1) * (s * t + 1), s)`-group testing scheme. -/
noncomputable def decodingScheme_of_le {P L : Type*} [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] (hst : s ≤ t)
    (eP : P ≃ Fin ((s + 1) * (s * t + 1))) (eL : L ≃ Fin ((t + 1) * (s * t + 1))) :
    DecodingGroupTestingScheme ((s + 1) * (s * t + 1)) ((t + 1) * (s * t + 1)) s :=
  DecodingGroupTestingScheme.ofDDis (finIncidenceMatrixOfEquiv eP eL)
    ((IsPartialLinearSpace.isDDis_finIncidenceMatrixOfEquiv s t eP eL).mono hst)

/-- Dual / transpose generalized quadrangle group testing scheme: the line-by-point matrix
`(finIncidenceMatrixOfEquiv eP eL)ᵀ` of `GQ(s, t)` yields a
`((t + 1) * (s * t + 1), (s + 1) * (s * t + 1), s)`-group testing scheme. -/
noncomputable def transposeDecodingScheme {P L : Type*} [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t]
    (eP : P ≃ Fin ((s + 1) * (s * t + 1))) (eL : L ≃ Fin ((t + 1) * (s * t + 1))) :
    DecodingGroupTestingScheme ((t + 1) * (s * t + 1)) ((s + 1) * (s * t + 1)) s :=
  DecodingGroupTestingScheme.ofDDis (finIncidenceMatrixOfEquiv eP eL)ᵀ
    (IsPartialLinearSpace.isDDis_transpose_finIncidenceMatrixOfEquiv s t eP eL)

/-- Parameter-only existence theorem for the repaired generalized quadrangle scheme
`((s + 1) * (s * t + 1), (t + 1) * (s * t + 1), t)`. -/
theorem exists_decodingScheme (P L : Type*) [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Nonempty (DecodingGroupTestingScheme ((s + 1) * (s * t + 1)) ((t + 1) * (s * t + 1)) t) := by
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let eP : P ≃ Fin ((s + 1) * (s * t + 1)) :=
    (Fintype.equivFin P).trans (finCongr (fintypeCard_points_eq L s t))
  let eL : L ≃ Fin ((t + 1) * (s * t + 1)) :=
    (Fintype.equivFin L).trans (finCongr (fintypeCard_lines_eq P s t))
  exact ⟨decodingScheme s t eP eL⟩

/-- Parameter-only existence theorem for the transpose generalized quadrangle scheme
`((t + 1) * (s * t + 1), (s + 1) * (s * t + 1), s)`. -/
theorem exists_transposeDecodingScheme (P L : Type*) [Membership P L] (s t : ℕ)
    [IsGeneralizedQuadrangleConfig P L s t] [Nonempty L] :
    Nonempty (DecodingGroupTestingScheme ((t + 1) * (s * t + 1)) ((s + 1) * (s * t + 1)) s) := by
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  let eP : P ≃ Fin ((s + 1) * (s * t + 1)) :=
    (Fintype.equivFin P).trans (finCongr (fintypeCard_points_eq L s t))
  let eL : L ≃ Fin ((t + 1) * (s * t + 1)) :=
    (Fintype.equivFin L).trans (finCongr (fintypeCard_lines_eq P s t))
  exact ⟨transposeDecodingScheme s t eP eL⟩

end IsGeneralizedQuadrangleConfig

/-! ### Figure 2: Symplectic Generalized Quadrangle `W(2) = GQ(2, 2)` -/

/-- `15 × 15` Boolean incidence matrix of the symplectic generalized quadrangle `W(2) = GQ(2, 2)`
(`BlockIncidence.symplecticW2Lines`). -/
noncomputable def symplecticW2IncidenceMatrix : Matrix (Fin 15) (Fin 15) BoolSemifield :=
  finIncidenceMatrixOfEquiv (Equiv.refl (Fin 15))
    (BlockIncidence.Line.equiv BlockIncidence.symplecticW2Lines)

/-- Entry `(i, j)` of `symplecticW2IncidenceMatrix` is `1` iff `i ∈ symplecticW2Lines j`. -/
@[simp, grind =]
theorem symplecticW2IncidenceMatrix_eq_one_iff (i j : Fin 15) :
    symplecticW2IncidenceMatrix i j = 1 ↔ i ∈ BlockIncidence.symplecticW2Lines j := by
  simp [symplecticW2IncidenceMatrix]

/-- `symplecticW2IncidenceMatrix` is `2`-disjunct (`IsDDis _ 2`). -/
theorem isDDis_symplecticW2IncidenceMatrix : IsDDis symplecticW2IncidenceMatrix 2 :=
  IsPartialLinearSpace.isDDis_finIncidenceMatrixOfEquiv 2 2
    (Equiv.refl (Fin 15)) (BlockIncidence.Line.equiv BlockIncidence.symplecticW2Lines)

/-- `symplecticW2IncidenceMatrix` satisfies `2--Rev`. -/
theorem isDRev_symplecticW2IncidenceMatrix : IsDRev symplecticW2IncidenceMatrix 2 :=
  isDDis_symplecticW2IncidenceMatrix.isDRev

/-- Concrete `(15, 15, 2)`-group testing scheme constructed from `W(2) = GQ(2, 2)`. -/
noncomputable def symplecticW2DecodingScheme : DecodingGroupTestingScheme 15 15 2 :=
  IsGeneralizedQuadrangleConfig.decodingScheme 2 2
    (Equiv.refl (Fin 15)) (BlockIncidence.Line.equiv BlockIncidence.symplecticW2Lines)

/-! ### General Refutations and the `(3 × 3)`-Grid `GQ(2, 1)` Counterexample -/

namespace IsPartialLinearSpace

/-- Sharpness bound for partial linear spaces with `0 < s`: the point-by-line incidence matrix
of any nonempty partial linear space `(P, L)` of order `(s, t)` with `0 < s` fails
`(t + 1)`-disjunctness (`IsDDis _ (t + 1)`). -/
theorem not_isDDis_incidenceMatrix_succ {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] [Nonempty P] (hs : 0 < s) :
    ¬ IsDDis (Configuration.incidenceMatrix BoolSemifield P L) (t + 1) := by
  classical
  intro hdis
  have : Finite P := IsPartialLinearSpace.finite_points (P := P) (L := L) (s := s) (t := t)
  have : Finite L := IsPartialLinearSpace.finite_lines (P := P) (L := L) (s := s) (t := t)
  cases nonempty_fintype P
  cases nonempty_fintype L
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let TL : Finset L := Finset.univ.filter (fun l ↦ p₀ ∈ l)
  have hTL_card : TL.card = t + 1 := by
    have hlc := lineCount_eq_succ (P := P) (L := L) s t p₀
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hlc
    exact hlc
  have hother : ∀ l : L, ∃ q : P, q ≠ p₀ ∧ q ∈ l := fun l ↦ by
    have hpc := pointCount_eq_succ (P := P) (L := L) s t l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
    have hcard : 1 < (Finset.univ.filter (fun q : P ↦ q ∈ l)).card := by
      change (Finset.univ.filter (fun q : P ↦ q ∈ l)).card = s + 1 at hpc
      omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter] at hq₁ hq₂
    rcases eq_or_ne q₁ p₀ with rfl | hq₁_ne
    · exact ⟨q₂, hne.symm, hq₂.2⟩
    · exact ⟨q₁, hq₁_ne, hq₁.2⟩
  choose q hq using hother
  let T : Finset P := TL.image q
  have hTcard : T.card ≤ t + 1 := by
    refine Finset.card_image_le.trans ?_
    omega
  have hp₀T : p₀ ∉ T := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨l, _, hql⟩
    exact (hq l).1 hql
  apply hdis T hTcard p₀ hp₀T
  intro l
  by_cases hpl : p₀ ∈ l
  · have hlTL : l ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩
    have hqlT : q l ∈ T := Finset.mem_image_of_mem q hlTL
    have hrow1 : (Configuration.incidenceMatrix BoolSemifield P L).row (q l) l = 1 := by
      simp [Matrix.row, (hq l).2]
    have hle_sum : (1 : BoolSemifield) ≤
        (∑ x ∈ T, (Configuration.incidenceMatrix BoolSemifield P L).row x) l := by
      rw [← hrow1]
      exact le_sum_of_mem hqlT l
    have hrow_p₀ : (Configuration.incidenceMatrix BoolSemifield P L).row p₀ l = 1 := by
      simp [Matrix.row, hpl]
    rw [hrow_p₀]
    exact hle_sum
  · have hrow_p₀ : (Configuration.incidenceMatrix BoolSemifield P L).row p₀ l = 0 := by
      simp [Matrix.row, hpl]
    rw [hrow_p₀]
    exact zero_le

/-- General refutation for `t < s`: the point-by-line incidence matrix of any nonempty partial
linear space `(P, L)` of order `(s, t)` with `t < s` fails `s`-disjunctness (`IsDDis _ s`). -/
theorem not_isDDis_incidenceMatrix_of_lt {P L : Type*} [Membership P L] (s t : ℕ)
    [IsPartialLinearSpace P L s t] [Nonempty P] (hts : t < s) :
    ¬ IsDDis (Configuration.incidenceMatrix BoolSemifield P L) s :=
  fun hdis ↦ not_isDDis_incidenceMatrix_succ s t (by omega) (hdis.mono (by omega))

/-- General refutation for `t < s`: the point-by-line incidence matrix of any nonempty partial
linear space `(P, L)` of order `(s, t)` with `t < s` fails `s--Rev`. -/
theorem not_isDRev_incidenceMatrix_of_lt {P L : Type*} [Membership P L] [Fintype P] (s t : ℕ)
    [IsPartialLinearSpace P L s t] [Nonempty P] (hts : t < s) :
    ¬ IsDRev (Configuration.incidenceMatrix BoolSemifield P L) s := by
  rw [isDRev_iff_isDDis]
  exact not_isDDis_incidenceMatrix_of_lt s t hts

end IsPartialLinearSpace

/-- Sharpness for `W(2) = GQ(2, 2)`: `symplecticW2IncidenceMatrix` fails `3--Dis` and `3--Rev`. -/
theorem not_isDDis_symplecticW2IncidenceMatrix_three :
    ¬ IsDDis symplecticW2IncidenceMatrix 3 ∧ ¬ IsDRev symplecticW2IncidenceMatrix 3 := by
  have hnotDis : ¬ IsDDis symplecticW2IncidenceMatrix 3 := by
    rw [symplecticW2IncidenceMatrix, finIncidenceMatrixOfEquiv_def, isDDis_reindex_iff]
    exact IsPartialLinearSpace.not_isDDis_incidenceMatrix_succ
      (P := Fin 15) (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines) 2 2 (by omega)
  exact ⟨hnotDis, fun hrev ↦ hnotDis hrev.isDDis⟩

/-- Concrete `(3 × 3)`-grid line family on `Fin 3 × Fin 3`: `(true, i)` is horizontal row `i` and
`(false, j)` is vertical column `j`. -/
def gridThreeOneLines (l : Bool × Fin 3) : Finset (Fin 3 × Fin 3) :=
  if l.1 then Finset.univ.filter (·.1 = l.2) else Finset.univ.filter (·.2 = l.2)

@[simp, grind =]
theorem gridThreeOneLines_true (i : Fin 3) :
    gridThreeOneLines (true, i) = Finset.univ.filter (·.1 = i) := rfl

@[simp, grind =]
theorem gridThreeOneLines_false (j : Fin 3) :
    gridThreeOneLines (false, j) = Finset.univ.filter (·.2 = j) := rfl

/-- The `(3 × 3)`-grid `gridThreeOneLines` is injective on line indices. -/
theorem gridThreeOneLines_injective : Function.Injective gridThreeOneLines := by
  intro l₁ l₂ h
  rcases l₁ with ⟨b₁, i₁⟩
  rcases l₂ with ⟨b₂, i₂⟩
  cases b₁ <;> cases b₂
  · have hmem : ((0 : Fin 3), i₁) ∈ gridThreeOneLines (false, i₁) := by simp
    rw [h] at hmem
    simp only [gridThreeOneLines_false, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]
  · have h0 : ((0 : Fin 3), i₁) ∈ gridThreeOneLines (false, i₁) := by simp
    have h1 : ((1 : Fin 3), i₁) ∈ gridThreeOneLines (false, i₁) := by simp
    rw [h] at h0 h1
    simp only [gridThreeOneLines_true, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  · have h0 : (i₁, (0 : Fin 3)) ∈ gridThreeOneLines (true, i₁) := by simp
    have h1 : (i₁, (1 : Fin 3)) ∈ gridThreeOneLines (true, i₁) := by simp
    rw [h] at h0 h1
    simp only [gridThreeOneLines_false, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  · have hmem : (i₁, (0 : Fin 3)) ∈ gridThreeOneLines (true, i₁) := by simp
    rw [h] at hmem
    simp only [gridThreeOneLines_true, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]

/-- The `(3 × 3)`-grid realizes a genuine generalized quadrangle `GQ(2, 1)`. -/
instance instIsGeneralizedQuadrangleGridThreeOne :
    IsGeneralizedQuadrangle gridThreeOneLines 2 1 where
  lines_nonempty := ⟨(true, 0), Finset.mem_univ _⟩
  card_lines := by decide
  card_pointPencil x := by rw [BlockIncidence.card_pointPencil_eq_sum_ite]; revert x; decide
  inter_lines_subsingleton := by
    intro l₁ l₂ hne x hx y hy
    revert l₁ l₂ x y hne hx hy
    decide
  existsUnique_collinear_on_line x l hx :=
    ⟨if l.1 then (l.2, x.2) else (x.1, l.2),
      by simp only [BlockIncidence.collinear_iff] at *; revert x l hx; decide,
      fun y hy ↦ by simp only [BlockIncidence.collinear_iff] at *; revert x l y hx hy; decide⟩

/-- The subset family `B ⊆ 2^(Fin 3 × Fin 3)` consisting of the 6 grid lines of `GQ(2, 1)`. -/
def gridThreeOneBlocks : Set (Finset (Fin 3 × Fin 3)) :=
  Set.range gridThreeOneLines

/-- Equivalence identifying `BlockIncidence.Line gridThreeOneLines` with `{c // c ∈
gridThreeOneBlocks}` and preserving incidence. -/
noncomputable def gridThreeOneLineEquivBlocks :
    BlockIncidence.Line gridThreeOneLines ≃
      {c : Finset (Fin 3 × Fin 3) // c ∈ gridThreeOneBlocks} where
  toFun l := ⟨gridThreeOneLines l.index, l.index, rfl⟩
  invFun c := ⟨Classical.choose c.2⟩
  left_inv l := by
    apply BlockIncidence.Line.ext
    exact gridThreeOneLines_injective (Classical.choose_spec (⟨l.index, rfl⟩ :
      gridThreeOneLines l.index ∈ gridThreeOneBlocks))
  right_inv c := Subtype.ext (Classical.choose_spec c.2)

/-- `gridThreeOneLineEquivBlocks` preserves point–line incidence. -/
theorem mem_gridThreeOneLineEquivBlocks (p : Fin 3 × Fin 3)
    (l : BlockIncidence.Line gridThreeOneLines) :
    p ∈ gridThreeOneLineEquivBlocks l ↔ p ∈ l := Iff.rfl

/-- Canonical point bijection `Fin 3 × Fin 3 ≃ Fin 9`. -/
def gridThreeOnePointEquiv : (Fin 3 × Fin 3) ≃ Fin 9 :=
  finProdFinEquiv

/-- Canonical line bijection `BlockIncidence.Line gridThreeOneLines ≃ Fin 6`. -/
def gridThreeOneLineEquiv : BlockIncidence.Line gridThreeOneLines ≃ Fin 6 :=
  (BlockIncidence.Line.equiv gridThreeOneLines).trans
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 3))).trans finProdFinEquiv)

/-- The `9 × 6` incidence matrix of the `(3 × 3)`-grid `GQ(2, 1)`. -/
noncomputable def gridThreeOneMatrix : Matrix (Fin 9) (Fin 6) BoolSemifield :=
  finIncidenceMatrixOfEquiv gridThreeOnePointEquiv gridThreeOneLineEquiv

/-- Repaired positive scheme on `GQ(2, 1)`: `gridThreeOneMatrix` yields a valid `(9, 6, 1)`-group
testing scheme (`d = t = 1`). -/
noncomputable def gridThreeOneDecodingScheme_one : DecodingGroupTestingScheme 9 6 1 :=
  IsGeneralizedQuadrangleConfig.decodingScheme 2 1
    gridThreeOnePointEquiv gridThreeOneLineEquiv

/-- Repaired transpose scheme on `GQ(2, 1)`: `gridThreeOneMatrixᵀ` yields a valid
`(6, 9, 2)`-group testing scheme (`d = s = 2`). -/
noncomputable def gridThreeOneTransposeDecodingScheme_two : DecodingGroupTestingScheme 6 9 2 :=
  IsGeneralizedQuadrangleConfig.transposeDecodingScheme 2 1
    gridThreeOnePointEquiv gridThreeOneLineEquiv

/-- `gridThreeOneMatrix` fails `2--Dis`, `2--Rev`, and `2`-separability (the weight-2 vectors
`e_(0,0) + e_(1,1)` and `e_(0,1) + e_(1,0)` share the same syndrome). -/
theorem gridThreeOneMatrix_fails_two_properties :
    ¬ IsDDis gridThreeOneMatrix 2 ∧
      ¬ IsDRev gridThreeOneMatrix 2 ∧
      ¬ IsDSeparable gridThreeOneMatrix 2 := by
  have hnotDis : ¬ IsDDis gridThreeOneMatrix 2 := by
    rw [gridThreeOneMatrix, finIncidenceMatrixOfEquiv_def, isDDis_reindex_iff]
    exact IsPartialLinearSpace.not_isDDis_incidenceMatrix_of_lt
      (P := Fin 3 × Fin 3) (L := BlockIncidence.Line gridThreeOneLines) 2 1 (by omega)
  have hnotRev : ¬ IsDRev gridThreeOneMatrix 2 := by
    rw [isDRev_iff_isDDis]
    exact hnotDis
  have hnotSep_cfg :
      ¬ IsDSeparable (Configuration.incidenceMatrix BoolSemifield (Fin 3 × Fin 3)
          (BlockIncidence.Line gridThreeOneLines)) 2 := by
    intro hsep
    let x : Fin 3 × Fin 3 → BoolSemifield :=
      Pi.single ((0 : Fin 3), (0 : Fin 3)) 1 + Pi.single ((1 : Fin 3), (1 : Fin 3)) 1
    let y : Fin 3 × Fin 3 → BoolSemifield :=
      Pi.single ((0 : Fin 3), (1 : Fin 3)) 1 + Pi.single ((1 : Fin 3), (0 : Fin 3)) 1
    have hx : x ∈ hammingBall (0 : Fin 3 × Fin 3 → BoolSemifield) 2 := by
      rw [mem_hammingBall_zero_iff]
      refine (hammingNorm_add_le _ _).trans ?_
      rw [hammingNorm_single, hammingNorm_single]
    have hy : y ∈ hammingBall (0 : Fin 3 × Fin 3 → BoolSemifield) 2 := by
      rw [mem_hammingBall_zero_iff]
      refine (hammingNorm_add_le _ _).trans ?_
      rw [hammingNorm_single, hammingNorm_single]
    have hvec :
        x ᵥ* Configuration.incidenceMatrix BoolSemifield (Fin 3 × Fin 3)
            (BlockIncidence.Line gridThreeOneLines) =
          y ᵥ* Configuration.incidenceMatrix BoolSemifield (Fin 3 × Fin 3)
            (BlockIncidence.Line gridThreeOneLines) := by
      funext l
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, Fin.sum_univ_three, Configuration.incidenceMatrix_apply]
      rcases l with ⟨⟨b, i⟩⟩
      cases b <;> fin_cases i <;>
        simp [x, y, BlockIncidence.Line.mem_iff, gridThreeOneLines]
    have hxy := hsep hx hy hvec
    have h00 := congrFun hxy ((0 : Fin 3), (0 : Fin 3))
    simp [x, y] at h00
  have hnotSep : ¬ IsDSeparable gridThreeOneMatrix 2 := by
    rwa [gridThreeOneMatrix, finIncidenceMatrixOfEquiv_def, isDSeparable_reindex_iff]
  exact ⟨hnotDis, hnotRev, hnotSep⟩

/-- Refutation of the `(n, k, s)` generalized quadrangle group testing claim when `t < s`:
the `9 × 6` incidence matrix `gridThreeOneMatrix` of `GQ(2, 1)` admits no `2`-decoder
`g : (Fin 6 → BoolSemifield) → (Fin 9 → BoolSemifield)` whatsoever. -/
theorem not_exists_decoder_gridThreeOne :
    ¬ ∃ g : (Fin 6 → BoolSemifield) → (Fin 9 → BoolSemifield),
      IsDecoder (GroupTestingScheme.ofMatrix gridThreeOneMatrix) g 2 := by
  rintro ⟨g, hg⟩
  have hsep : IsDSeparable gridThreeOneMatrix 2 := by
    simpa using hg.isDSeparable (GroupTestingScheme.ofMatrix gridThreeOneMatrix)
  exact gridThreeOneMatrix_fails_two_properties.2.2 hsep

/-- No `(9, 6, 2)`-`DecodingGroupTestingScheme` has testing matrix `gridThreeOneMatrix`. -/
theorem not_exists_decodingScheme_gridThreeOne :
    ¬ ∃ S : DecodingGroupTestingScheme 9 6 2,
      S.scheme = GroupTestingScheme.ofMatrix gridThreeOneMatrix := by
  rintro ⟨S, hS⟩
  apply not_exists_decoder_gridThreeOne
  refine ⟨S.decoder, ?_⟩
  rw [← hS]
  exact S.isDecoder

/-- Reindexing relation between `subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks` and the
`Configuration.incidenceMatrix` of `gridThreeOneLines`. -/
theorem subsetIncidenceMatrix_gridThreeOneBlocks_eq :
    subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks =
      Matrix.reindex (Equiv.refl (Fin 3 × Fin 3)) gridThreeOneLineEquivBlocks
        (Configuration.incidenceMatrix BoolSemifield (Fin 3 × Fin 3)
          (BlockIncidence.Line gridThreeOneLines)) := by
  classical
  refine Matrix.ext fun p c ↦ ?_
  rw [subsetIncidenceMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Configuration.incidenceMatrix_apply, Configuration.incidenceMatrix_apply]
  have hmem : p ∈ c ↔ p ∈ gridThreeOneLineEquivBlocks.symm c := by
    have h := mem_gridThreeOneLineEquivBlocks p (gridThreeOneLineEquivBlocks.symm c)
    simpa only [Equiv.apply_symm_apply] using h
  simp [hmem]

/-- The literal subset-block incidence matrix `subsetIncidenceMatrix (Fin 3 × Fin 3)
gridThreeOneBlocks` of `GQ(2, 1)` fails `2--Dis`, `2--Rev`, and `2`-separability. -/
theorem gridThreeOneBlocks_fails_two_properties :
    ¬ IsDDis (subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks) 2 ∧
      ¬ IsDRev (subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks) 2 ∧
      ¬ IsDSeparable (subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks) 2 := by
  have hmat := gridThreeOneMatrix_fails_two_properties
  rw [gridThreeOneMatrix, finIncidenceMatrixOfEquiv_def, isDDis_reindex_iff,
    isDRev_reindex_iff, isDSeparable_reindex_iff] at hmat
  rwa [subsetIncidenceMatrix_gridThreeOneBlocks_eq, isDDis_reindex_iff,
    isDRev_reindex_iff, isDSeparable_reindex_iff]

end Papers.arxiv_2202_05876
