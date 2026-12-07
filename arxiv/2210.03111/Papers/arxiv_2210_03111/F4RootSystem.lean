module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.DeformedBC
public import Papers.arxiv_2210_03111.EuclideanTrigCharacterization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Exceptional Root System $F_4$, Positive Half $F_4^+$, and Commutativity Equations (Section 5)

This module formalizes the exceptional root system $F_4$, its positive half $F_4^+$, its Euclidean
trigonometric $\vee$-system structure, and the sharp commutativity characterization ($r = -2q$ or
$r = -4q$, `main.tex:1283-1290, 1394, 2401-2403`) of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v1`), under standard
Lean axioms:

1. Half-integer lattice parameterization (`IntQuad`, `f4TupleVec`, `f4PosConfig`, `f4Config`,
   `f4Multiplicity q r`), Weyl reflections (`f4ReflectCoeff`, `f4ReflectQuad`), and simple-root
   reflection invariance of $F_4^+ \setminus \{\beta\}$.
2. Proof that $(F_4, c)$ is a Euclidean trigonometric $\vee$-system for every $(q, r)$ in
   $\mathbb{C}^2$ (`isEuclideanTrigVSystem_f4Config`, cf. **Proposition 2.6**) lying in the
   full-rank lattice $\frac{1}{2}\mathbb{Z}^4$ (`belongsToFullRankLattice_f4Config`).
3. Proof via **Theorem 2.5** (`satisfiesCommutativityOn_f4Pos_iff`) that the trigonometric
   prepotential for $(F_4^+, c)$ satisfies the commutativity equations on `TrigAnalyticDomain` if
   and only if $r = -2q$ or $r = -4q$.

## Main declarations

- `Papers.«arxiv-2210.03111».f4PosConfig`, `Papers.«arxiv-2210.03111».f4Config`,
  `Papers.«arxiv-2210.03111».f4Multiplicity`
- `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_f4Config`: $(F_4, c)$ is a Euclidean
  trigonometric $\vee$-system (`main.tex:451`)
- `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_f4Pos`,
  `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_f4Pos_iff`: commutativity characterization
  $r = -2q \vee r = -4q$ for $F_4^+$ (`main.tex:1394, 2401-2403`)
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators Matrix

noncomputable section

/-! ### Half-Integer Lattice Representation of $F_4^+$ and $F_4$ -/

section F4RootSystem

/-- Half-integer coordinate tuple type $\mathbb{Z}^4$ representing $\frac{1}{2}(a, b, c, d) \in
\mathbb{C}^4$. -/
abbrev IntQuad := ℤ × ℤ × ℤ × ℤ

/-- Embedding $(a, b, c, d) \mapsto \frac{1}{2}(a, b, c, d) \in \mathbb{C}^4$. -/
@[expose]
def f4TupleVec (t : IntQuad) : Fin 4 → ℂ :=
  ![(t.1 : ℂ) / 2, (t.2.1 : ℂ) / 2, (t.2.2.1 : ℂ) / 2, (t.2.2.2 : ℂ) / 2]

theorem f4TupleVec_def (t : IntQuad) :
    f4TupleVec t = ![(t.1 : ℂ) / 2, (t.2.1 : ℂ) / 2, (t.2.2.1 : ℂ) / 2, (t.2.2.2 : ℂ) / 2] := rfl

theorem f4TupleVec_injective : Function.Injective f4TupleVec := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  have h0 : (a₁ : ℂ) = a₂ := by
    have e := congrFun h 0; dsimp [f4TupleVec] at e; linear_combination 2 * e
  have h1 : (b₁ : ℂ) = b₂ := by
    have e := congrFun h 1; dsimp [f4TupleVec] at e; linear_combination 2 * e
  have h2 : (c₁ : ℂ) = c₂ := by
    have e := congrFun h 2; dsimp [f4TupleVec] at e; linear_combination 2 * e
  have h3 : (d₁ : ℂ) = d₂ := by
    have e := congrFun h 3; dsimp [f4TupleVec] at e; linear_combination 2 * e
  exact Prod.ext (Int.cast_inj.mp h0) (Prod.ext (Int.cast_inj.mp h1)
    (Prod.ext (Int.cast_inj.mp h2) (Int.cast_inj.mp h3)))

/-- Negation on `IntQuad`. -/
@[expose]
def quadNeg (t : IntQuad) : IntQuad :=
  (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2)

theorem quadNeg_def (t : IntQuad) :
    quadNeg t = (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2) := rfl

/-- Addition on `IntQuad`. -/
@[expose]
def quadAdd (u v : IntQuad) : IntQuad :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

/-- Subtraction on `IntQuad`. -/
@[expose]
def quadSub (u v : IntQuad) : IntQuad :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

theorem quadSub_def (u v : IntQuad) :
    quadSub u v = (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2) := rfl

/-- Integer scalar multiplication on `IntQuad`. -/
@[expose]
def quadZsmul (m : ℤ) (t : IntQuad) : IntQuad :=
  (m * t.1, m * t.2.1, m * t.2.2.1, m * t.2.2.2)

theorem quadZsmul_def (m : ℤ) (t : IntQuad) :
    quadZsmul m t = (m * t.1, m * t.2.1, m * t.2.2.1, m * t.2.2.2) := rfl

/-- Scaled integer dot product $4 \cdot (\frac{1}{2} u, \frac{1}{2} v)$ on `IntQuad`. -/
@[expose]
def quadDot (u v : IntQuad) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

theorem quadDot_def (u v : IntQuad) :
    quadDot u v = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 := rfl

/-- Coordinate accessor on `IntQuad`. -/
@[expose]
def quadCoord (t : IntQuad) : Fin 4 → ℤ
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2

/-- $2 \times 2$ minor on `IntQuad`. -/
@[expose]
def quadDet2 (u v : IntQuad) (i j : Fin 4) : ℤ :=
  quadCoord u i * quadCoord v j - quadCoord u j * quadCoord v i

theorem f4TupleVec_coord (t : IntQuad) (i : Fin 4) :
    f4TupleVec t i = (quadCoord t i : ℂ) / 2 := by
  fin_cases i <;> rfl

theorem f4TupleVec_neg (t : IntQuad) :
    f4TupleVec (quadNeg t) = -f4TupleVec t := by
  ext i; fin_cases i <;> (dsimp [f4TupleVec, quadNeg]; push_cast; ring)

theorem f4TupleVec_add (u v : IntQuad) :
    f4TupleVec (quadAdd u v) = f4TupleVec u + f4TupleVec v := by
  ext i; fin_cases i <;> (dsimp [f4TupleVec, quadAdd]; push_cast; ring)

theorem f4TupleVec_sub (u v : IntQuad) :
    f4TupleVec (quadSub u v) = f4TupleVec u - f4TupleVec v := by
  ext i; fin_cases i <;> (dsimp [f4TupleVec, quadSub]; push_cast; ring)

theorem f4TupleVec_zsmul (m : ℤ) (t : IntQuad) :
    f4TupleVec (quadZsmul m t) = m • f4TupleVec t := by
  ext i
  fin_cases i <;> (
    dsimp [f4TupleVec, quadZsmul]
    simp only [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
    push_cast; ring)

theorem f4TupleVec_sub_zsmul (u v : IntQuad) (m : ℤ) :
    f4TupleVec (quadSub u (quadZsmul m v)) = f4TupleVec u - m • f4TupleVec v := by
  rw [f4TupleVec_sub, f4TupleVec_zsmul]

theorem stdComplexBilin_f4TupleVec (u v : IntQuad) :
    stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) = (quadDot u v : ℂ) / 4 := by
  rw [stdComplexBilin_apply, Fin.sum_univ_four]
  dsimp [f4TupleVec, quadDot]; push_cast; ring

theorem stdComplexBilin_f4TupleVec_stdBasis (w : IntQuad) (k : Fin 4) :
    stdComplexBilin 4 (f4TupleVec w) (stdBasisVec k) = (quadCoord w k : ℂ) / 2 := by
  simp [stdComplexBilin_apply, stdBasisVec_apply, f4TupleVec_coord]

private lemma wedgeForm_f4TupleVec_stdBasis (u v : IntQuad) (i j : Fin 4) :
    wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
      (stdBasisVec i) (stdBasisVec j) = (quadDet2 u v i j : ℂ) / 4 := by
  rw [wedgeForm_apply, stdComplexBilin_f4TupleVec_stdBasis, stdComplexBilin_f4TupleVec_stdBasis,
    stdComplexBilin_f4TupleVec_stdBasis, stdComplexBilin_f4TupleVec_stdBasis]
  dsimp [quadDet2]
  push_cast; ring

/-- Integer tuples of the 12 positive short roots of $F_4^+$:
$e_i$ ($1 \le i \le 4$) and $\frac{1}{2}(e_1 \pm e_2 \pm e_3 \pm e_4)$ (`main.tex:1285`). -/
@[expose]
def f4ShortPosList : List IntQuad :=
  [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
   (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
   (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1)]

theorem f4ShortPosList_def :
    f4ShortPosList =
      [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
       (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1)] := rfl

/-- Integer tuples of the 12 positive long roots of $F_4^+$:
$e_i \pm e_j$ ($1 \le i < j \le 4$) (`main.tex:1285`). -/
@[expose]
def f4LongPosList : List IntQuad :=
  [(2, 2, 0, 0), (2, -2, 0, 0), (2, 0, 2, 0), (2, 0, -2, 0),
   (2, 0, 0, 2), (2, 0, 0, -2), (0, 2, 2, 0), (0, 2, -2, 0),
   (0, 2, 0, 2), (0, 2, 0, -2), (0, 0, 2, 2), (0, 0, 2, -2)]

theorem f4LongPosList_def :
    f4LongPosList =
      [(2, 2, 0, 0), (2, -2, 0, 0), (2, 0, 2, 0), (2, 0, -2, 0),
       (2, 0, 0, 2), (2, 0, 0, -2), (0, 2, 2, 0), (0, 2, -2, 0),
       (0, 2, 0, 2), (0, 2, 0, -2), (0, 0, 2, 2), (0, 0, 2, -2)] := rfl

/-- Integer tuples of all 24 positive roots of $F_4^+$. -/
@[expose]
def f4PosList : List IntQuad :=
  f4ShortPosList ++ f4LongPosList

theorem f4PosList_def : f4PosList = f4ShortPosList ++ f4LongPosList := rfl

/-- Integer tuples of all 48 roots of $F_4 = F_4^+ \sqcup (-F_4^+)$. -/
@[expose]
def f4FullList : List IntQuad :=
  f4PosList ++ f4PosList.map quadNeg

/-- Positive half $F_4^+ \subset \mathbb{C}^4$ of the root system $F_4$
(`\eqref{F4.half positive}`, `main.tex:1285`). -/
@[expose]
def f4PosConfig : Finset (Fin 4 → ℂ) :=
  by classical exact (f4PosList.map f4TupleVec).toFinset

/-- Full 48-root system $F_4 = F_4^+ \cup (-F_4^+) \subset \mathbb{C}^4$. -/
@[expose]
def f4Config : Finset (Fin 4 → ℂ) :=
  by classical exact (f4FullList.map f4TupleVec).toFinset

/-- Integer tuples of all 24 short roots of $F_4$. -/
@[expose]
def f4ShortFullList : List IntQuad :=
  f4ShortPosList ++ f4ShortPosList.map quadNeg

/-- Integer tuples of all 24 long roots of $F_4$. -/
@[expose]
def f4LongFullList : List IntQuad :=
  f4LongPosList ++ f4LongPosList.map quadNeg

/-- Multiplicity function on $F_4$ and $F_4^+$ assigning $r$ to short roots ($\|\alpha\|^2 = 1$)
and $q$ to long roots ($\|\alpha\|^2 = 2$) (`main.tex:1288`). -/
@[expose]
def f4Multiplicity (q r : ℂ) (α : Fin 4 → ℂ) : ℂ :=
  by classical exact
    (if α ∈ (f4ShortFullList.map f4TupleVec).toFinset then r else 0) +
    (if α ∈ (f4LongFullList.map f4TupleVec).toFinset then q else 0)

theorem f4Multiplicity_def (q r : ℂ) (α : Fin 4 → ℂ) :
    f4Multiplicity q r α = (by classical exact
      (if α ∈ (f4ShortFullList.map f4TupleVec).toFinset then r else 0) +
      (if α ∈ (f4LongFullList.map f4TupleVec).toFinset then q else 0)) := rfl

theorem f4PosList_nodup : f4PosList.Nodup := by decide
theorem f4FullList_nodup : f4FullList.Nodup := by decide
theorem f4ShortPosList_nodup : f4ShortPosList.Nodup := by decide
theorem f4LongPosList_nodup : f4LongPosList.Nodup := by decide

private lemma f4ShortLong_disjoint :
    ∀ t ∈ f4ShortFullList, t ∉ f4LongFullList := by decide

private lemma f4FullList_nonzero :
    ∀ t ∈ f4FullList, t ≠ (0, 0, 0, 0) := by decide

private lemma f4PosList_pairwise_noncollinear :
    ∀ u ∈ f4PosList, ∀ v ∈ f4PosList, u ≠ v →
      ∃ i j : Fin 4, quadDet2 u v i j ≠ 0 := by decide

theorem mem_f4PosConfig_iff {α : Fin 4 → ℂ} :
    α ∈ f4PosConfig ↔ ∃ t ∈ f4PosList, f4TupleVec t = α := by
  classical
  dsimp [f4PosConfig]
  simp only [List.mem_toFinset, List.mem_map]

theorem mem_f4Config_iff {α : Fin 4 → ℂ} :
    α ∈ f4Config ↔ ∃ t ∈ f4FullList, f4TupleVec t = α := by
  classical
  dsimp [f4Config]
  simp only [List.mem_toFinset, List.mem_map]

/-- Pointwise multiplicity values of `f4Multiplicity q r` on short and long roots. -/
theorem f4Multiplicity_short {q r : ℂ} {t : IntQuad} (ht : t ∈ f4ShortFullList) :
    f4Multiplicity q r (f4TupleVec t) = r := by
  classical
  dsimp [f4Multiplicity]
  have hm1 : f4TupleVec t ∈ (f4ShortFullList.map f4TupleVec).toFinset := by
    rw [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩
  have hm2 : f4TupleVec t ∉ (f4LongFullList.map f4TupleVec).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rintro ⟨s, hs, heq⟩
    exact f4ShortLong_disjoint t ht (f4TupleVec_injective heq ▸ hs)
  simp [hm1, hm2]

theorem f4Multiplicity_long {q r : ℂ} {t : IntQuad} (ht : t ∈ f4LongFullList) :
    f4Multiplicity q r (f4TupleVec t) = q := by
  classical
  dsimp [f4Multiplicity]
  have hm2 : f4TupleVec t ∈ (f4LongFullList.map f4TupleVec).toFinset := by
    rw [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩
  have hm1 : f4TupleVec t ∉ (f4ShortFullList.map f4TupleVec).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rintro ⟨s, hs, heq⟩
    exact f4ShortLong_disjoint s hs (f4TupleVec_injective heq ▸ ht)
  simp [hm1, hm2]

private lemma f4FullList_short_or_long_neg_bool :
    f4FullList.all (fun t ↦
      (decide (t ∈ f4ShortFullList) && decide (quadNeg t ∈ f4ShortFullList)) ||
      (decide (t ∈ f4LongFullList) && decide (quadNeg t ∈ f4LongFullList))) = true := by
  decide

theorem f4Multiplicity_neg (q r : ℂ) {t : IntQuad} (ht : t ∈ f4FullList) :
    f4Multiplicity q r (-f4TupleVec t) = f4Multiplicity q r (f4TupleVec t) := by
  rw [← f4TupleVec_neg]
  have hb := List.all_eq_true.mp f4FullList_short_or_long_neg_bool t ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [f4Multiplicity_short h2, f4Multiplicity_short h1]
  · rw [f4Multiplicity_long h2, f4Multiplicity_long h1]

theorem sum_f4PosConfig {M : Type*} [AddCommMonoid M] (g : (Fin 4 → ℂ) → M) :
    ∑ α ∈ f4PosConfig, g α = (f4PosList.map fun t ↦ g (f4TupleVec t)).sum := by
  classical
  have hdef : f4PosConfig = (f4PosList.map f4TupleVec).toFinset := by
    dsimp [f4PosConfig]
  rw [hdef, List.sum_toFinset _ (f4PosList_nodup.map f4TupleVec_injective), List.map_map]
  rfl

theorem sum_f4Config {M : Type*} [AddCommMonoid M] (g : (Fin 4 → ℂ) → M) :
    ∑ α ∈ f4Config, g α = (f4FullList.map fun t ↦ g (f4TupleVec t)).sum := by
  classical
  have hdef : f4Config = (f4FullList.map f4TupleVec).toFinset := by
    dsimp [f4Config]
  rw [hdef, List.sum_toFinset _ (f4FullList_nodup.map f4TupleVec_injective), List.map_map]
  rfl

theorem sum_f4Config_eq_sum_f4PosConfig {M : Type*} [AddCommMonoid M]
    (g : (Fin 4 → ℂ) → M) :
    ∑ α ∈ f4Config, g α = ∑ α ∈ f4PosConfig, (g α + g (-α)) := by
  rw [sum_f4Config, sum_f4PosConfig]
  dsimp only [f4FullList]
  rw [List.map_append, List.sum_append, List.map_map, List.sum_map_add]
  congr 2
  exact List.map_congr_left fun t _ ↦ by rw [Function.comp_apply, f4TupleVec_neg]

/-- Every vector in $F_4$ (and hence in $F_4^+$) is nonzero. -/
theorem ne_zero_of_mem_f4Config : ∀ α ∈ f4Config, α ≠ 0 := by
  intro α hα h0
  rcases mem_f4Config_iff.mp hα with ⟨t, ht, rfl⟩
  have hz : f4TupleVec (0, 0, 0, 0) = 0 := by
    ext i; fin_cases i <;> simp [f4TupleVec]
  exact f4FullList_nonzero t ht (f4TupleVec_injective (h0.trans hz.symm))

theorem f4PosConfig_subset_f4Config : f4PosConfig ⊆ f4Config := by
  intro α hα
  rcases mem_f4PosConfig_iff.mp hα with ⟨t, ht, rfl⟩
  exact mem_f4Config_iff.mpr ⟨t, List.mem_append_left _ ht, rfl⟩

theorem ne_zero_of_mem_f4PosConfig : ∀ α ∈ f4PosConfig, α ≠ 0 :=
  fun α hα ↦ ne_zero_of_mem_f4Config α (f4PosConfig_subset_f4Config hα)

/-- Distinct roots in $F_4^+$ are non-collinear, so `collinearSet f4PosConfig α = {α}` for every
$\alpha \in F_4^+$. -/
theorem collinearSet_f4PosConfig_eq_singleton {α : Fin 4 → ℂ} (hα : α ∈ f4PosConfig) :
    collinearSet f4PosConfig α = {α} := by
  classical
  rcases mem_f4PosConfig_iff.mp hα with ⟨t, ht, rfl⟩
  ext γ
  rw [mem_collinearSet, Finset.mem_singleton]
  refine ⟨fun ⟨hγ, hcol⟩ ↦ ?_, fun h ↦ ⟨h.symm ▸ hα, h.symm ▸ IsCollinear.refl _⟩⟩
  rcases mem_f4PosConfig_iff.mp hγ with ⟨s, hs, rfl⟩
  by_contra hne
  have hts : s ≠ t := fun h ↦ hne (h ▸ rfl)
  obtain ⟨i, j, hdet⟩ := f4PosList_pairwise_noncollinear s hs t ht hts
  rcases (isCollinear_iff _ _).mp hcol with ⟨k, _, hkeq⟩
  have hwf0 : wedgeForm (stdComplexBilin 4) (f4TupleVec s) (f4TupleVec t)
      (stdBasisVec i) (stdBasisVec j) = 0 := by
    simp only [hkeq, wedgeForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [wedgeForm_f4TupleVec_stdBasis] at hwf0
  have hcast0 : (quadDet2 s t i j : ℂ) = 0 := by linear_combination 4 * hwf0
  exact hdet (Int.cast_eq_zero.mp hcast0)

end F4RootSystem

/-! ### Weyl Reflections, Euclidean Trigonometric V-System, and Commutativity for $F_4^+$ -/

section F4Commutativity

/-- Crystallographic reflection integer coefficient $\frac{2(a, b)}{(a, a)}$ on `IntQuad`. -/
@[expose]
def f4ReflectCoeff (a b : IntQuad) : ℤ :=
  (2 * quadDot a b) / quadDot a a

/-- Weyl reflection $s_a(b) = b - \frac{2(a, b)}{(a, a)} a$ on `IntQuad`. -/
@[expose]
def f4ReflectQuad (a b : IntQuad) : IntQuad :=
  quadSub b (quadZsmul (f4ReflectCoeff a b) a)

theorem f4ReflectQuad_def (a b : IntQuad) :
    f4ReflectQuad a b = quadSub b (quadZsmul (f4ReflectCoeff a b) a) := rfl

theorem f4ReflectCoeff_spec :
    ∀ a ∈ f4FullList, ∀ b ∈ f4FullList,
      2 * quadDot a b = f4ReflectCoeff a b * quadDot a a := by
  decide

theorem quadDot_self_pos :
    ∀ a ∈ f4FullList, 0 < quadDot a a := by
  decide

private lemma f4ReflectQuad_props_bool :
    f4FullList.all (fun a ↦ f4FullList.all (fun b ↦
      decide (f4ReflectQuad a b ∈ f4FullList) &&
      decide (f4ReflectQuad a (f4ReflectQuad a b) = b) &&
      decide (quadDot a (f4ReflectQuad a b) = -quadDot a b) &&
      ((decide (b ∈ f4ShortFullList) && decide (f4ReflectQuad a b ∈ f4ShortFullList)) ||
       (decide (b ∈ f4LongFullList) && decide (f4ReflectQuad a b ∈ f4LongFullList))))) = true := by
  decide

theorem f4ReflectQuad_props :
    ∀ a ∈ f4FullList, ∀ b ∈ f4FullList,
      f4ReflectQuad a b ∈ f4FullList ∧
      f4ReflectQuad a (f4ReflectQuad a b) = b ∧
      quadDot a (f4ReflectQuad a b) = -quadDot a b ∧
      ((b ∈ f4ShortFullList ∧ f4ReflectQuad a b ∈ f4ShortFullList) ∨
        (b ∈ f4LongFullList ∧ f4ReflectQuad a b ∈ f4LongFullList)) := by
  intro a ha b hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp f4ReflectQuad_props_bool a ha) b hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Integer tuples of the four simple roots $\alpha_1, \alpha_2, \alpha_3, \alpha_4$ of $F_4^+$
(`main.tex:1292-1293`). -/
@[expose]
def f4SimpleQuadList : List IntQuad :=
  [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]

/-- Every simple-root reflection permutes $F_4^+ \setminus \{\beta\}$. -/
theorem f4ReflectQuad_mem_f4PosList_of_simple :
    ∀ b ∈ f4SimpleQuadList, ∀ t ∈ f4PosList, t ≠ b →
      f4ReflectQuad b t ∈ f4PosList := by
  decide

/-- For all $(q, r) \in \mathbb{C}^2$, the full 48-root configuration $(F_4, c)$ is a Euclidean
trigonometric $\vee$-system (`Proposition 2.6`, `main.tex:451`). -/
theorem isEuclideanTrigVSystem_f4Config (q r : ℂ) :
    IsEuclideanTrigVSystem (stdComplexBilin 4) f4Config (f4Multiplicity q r) := by
  classical
  rw [isEuclideanTrigVSystem_iff]
  refine ⟨ne_zero_of_mem_f4Config, fun α hα β hβ _ ↦ ?_⟩
  rcases mem_f4Config_iff.mp hα with ⟨a, ha, rfl⟩
  let s : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun γ ↦
    γ - (2 * stdComplexBilin 4 (f4TupleVec a) γ /
      stdComplexBilin 4 (f4TupleVec a) (f4TupleVec a)) • f4TupleVec a
  have hs_tuple : ∀ t ∈ f4FullList, s (f4TupleVec t) = f4TupleVec (f4ReflectQuad a t) := by
    intro t ht
    have hdiv := f4ReflectCoeff_spec a ha t ht
    have hrat : 2 * stdComplexBilin 4 (f4TupleVec a) (f4TupleVec t) /
        stdComplexBilin 4 (f4TupleVec a) (f4TupleVec a) = (f4ReflectCoeff a t : ℂ) := by
      rw [stdComplexBilin_f4TupleVec, stdComplexBilin_f4TupleVec]
      have hpos : (quadDot a a : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (quadDot_self_pos a ha).ne'
      have hdiv_c : (2 : ℂ) * (quadDot a t : ℂ) =
          (f4ReflectCoeff a t : ℂ) * (quadDot a a : ℂ) := by exact_mod_cast hdiv
      field_simp [hpos]
      linear_combination hdiv_c
    dsimp only [s, f4ReflectQuad]
    rw [hrat, f4TupleVec_sub_zsmul, Int.cast_smul_eq_zsmul]
  have hs_inv : ∀ γ ∈ f4Config, s (s γ) = γ := by
    intro γ hγ
    rcases mem_f4Config_iff.mp hγ with ⟨t, ht, rfl⟩
    have hp := f4ReflectQuad_props a ha t ht
    rw [hs_tuple t ht, hs_tuple _ hp.1, hp.2.1]
  have hs_mem_str : ∀ γ ∈ alphaString f4Config (f4TupleVec a) β,
      s γ ∈ alphaString f4Config (f4TupleVec a) β := by
    intro γ hγ
    rw [mem_alphaString] at hγ ⊢
    rcases mem_f4Config_iff.mp hγ.1 with ⟨t, ht, rfl⟩
    have hp := f4ReflectQuad_props a ha t ht
    rw [hs_tuple t ht]
    refine ⟨mem_f4Config_iff.mpr ⟨_, hp.1, rfl⟩, ?_, ?_⟩
    · intro hcol
      rcases (isCollinear_iff _ _).mp hcol with ⟨k, _, hkeq⟩
      apply hγ.2.1
      let m := f4ReflectCoeff a t
      have hγ_eq : f4TupleVec t = (k + (m : ℂ)) • f4TupleVec a := by
        have hsub := f4TupleVec_sub_zsmul t a m
        change f4TupleVec (f4ReflectQuad a t) = f4TupleVec t - m • f4TupleVec a at hsub
        ext i
        have hi := congrFun hsub i
        rw [hkeq, ← Int.cast_smul_eq_zsmul ℂ] at hi
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination -hi
      have hkm_ne : k + (m : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hγ_eq
        exact ne_zero_of_mem_f4Config _ hγ.1 hγ_eq
      exact (isCollinear_iff _ _).mpr ⟨k + (m : ℂ), hkm_ne, hγ_eq⟩
    · have hrel : InSameAlphaString (f4TupleVec a)
          (f4TupleVec (f4ReflectQuad a t)) (f4TupleVec t) := by
        rw [inSameAlphaString_iff]
        refine ⟨-f4ReflectCoeff a t, Or.inr ?_⟩
        have hsub := f4TupleVec_sub_zsmul t a (f4ReflectCoeff a t)
        change f4TupleVec (f4ReflectQuad a t) = _ at hsub
        rw [hsub, neg_zsmul]
        abel
      exact hrel.trans hγ.2.2
  let term : (Fin 4 → ℂ) → ⋀[ℂ]^2 (Fin 4 → ℂ) := fun γ ↦
    f4Multiplicity q r γ • stdComplexBilin 4 (f4TupleVec a) γ • wedge2 (f4TupleVec a) γ
  have hterm_s : ∀ γ ∈ alphaString f4Config (f4TupleVec a) β, term (s γ) = -term γ := by
    intro γ hγ
    rcases mem_f4Config_iff.mp (mem_alphaString.mp hγ).1 with ⟨t, ht, rfl⟩
    have hp := f4ReflectQuad_props a ha t ht
    rw [hs_tuple t ht]
    have hmult : f4Multiplicity q r (f4TupleVec (f4ReflectQuad a t)) =
        f4Multiplicity q r (f4TupleVec t) := by
      rcases hp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [f4Multiplicity_short h2, f4Multiplicity_short h1]
      · rw [f4Multiplicity_long h2, f4Multiplicity_long h1]
    have hdot : stdComplexBilin 4 (f4TupleVec a) (f4TupleVec (f4ReflectQuad a t)) =
        -stdComplexBilin 4 (f4TupleVec a) (f4TupleVec t) := by
      rw [stdComplexBilin_f4TupleVec, stdComplexBilin_f4TupleVec, hp.2.2.1]
      push_cast; ring
    have hwed : wedge2 (f4TupleVec a) (f4TupleVec (f4ReflectQuad a t)) =
        wedge2 (f4TupleVec a) (f4TupleVec t) := by
      have hsub := f4TupleVec_sub_zsmul t a (f4ReflectCoeff a t)
      change f4TupleVec (f4ReflectQuad a t) = _ at hsub
      rw [hsub, sub_eq_add_neg, wedge2_add_right, wedge2_neg_right, wedge2_zsmul_right,
        wedge2_self, smul_zero, neg_zero, add_zero]
    dsimp only [term]
    rw [hmult, hdot, hwed, neg_smul, smul_neg]
  let S_str := alphaString f4Config (f4TupleVec a) β
  have hbij : ∑ γ ∈ S_str, term (s γ) = ∑ γ ∈ S_str, term γ :=
    Finset.sum_bij (fun γ _ ↦ s γ) hs_mem_str
      (fun γ₁ h₁ γ₂ h₂ heq ↦ by
        rw [← hs_inv γ₁ (mem_alphaString.mp h₁).1, heq, hs_inv γ₂ (mem_alphaString.mp h₂).1])
      (fun γ hγ ↦ ⟨s γ, hs_mem_str γ hγ, hs_inv γ (mem_alphaString.mp hγ).1⟩)
      (fun _ _ ↦ rfl)
  have hneg_sum : ∑ γ ∈ S_str, term γ = -(∑ γ ∈ S_str, term γ) := by
    conv_lhs => rw [← hbij, Finset.sum_congr rfl hterm_s, Finset.sum_neg_distrib]
  have htwo : (2 : ℂ) • (∑ γ ∈ S_str, term γ) = 0 := by
    rw [two_smul]
    conv_lhs => arg 2; rw [hneg_sum]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- $F_4$ lies in the full-rank lattice $\frac{1}{2} \mathbb{Z}^4 \subset \mathbb{C}^4$. -/
theorem belongsToFullRankLattice_f4Config : BelongsToFullRankLattice f4Config := by
  rw [belongsToFullRankLattice_iff]
  let scaleHalf : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v j ↦ v j / 2
      map_add' := fun u v ↦ by ext j; simp only [Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun v j ↦ 2 * v j
      left_inv := fun v ↦ by ext j; ring
      right_inv := fun v ↦ by ext j; ring }
  let e_idx : Fin 4 ≃ Fin (Module.finrank ℂ (Fin 4 → ℂ)) :=
    finCongr (Module.finrank_fin_fun ℂ).symm
  let b : Module.Basis (Fin (Module.finrank ℂ (Fin 4 → ℂ))) ℂ (Fin 4 → ℂ) :=
    ((Pi.basisFun ℂ (Fin 4)).map scaleHalf).reindex e_idx
  have hb_eval : ∀ k m : Fin 4,
      b (e_idx k) m = (if m = k then (1 : ℂ) else 0) / 2 := fun k m ↦ by
    dsimp [b, scaleHalf]
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply,
      eq_comm]
  refine ⟨b, fun α hα i ↦ ?_⟩
  rcases mem_f4Config_iff.mp hα with ⟨t, _, rfl⟩
  have ht_sum : f4TupleVec t = ∑ k : Fin 4, (quadCoord t k : ℂ) • b (e_idx k) := by
    ext m
    rw [Finset.sum_apply, Fin.sum_univ_four]
    fin_cases m <;> (simp [hb_eval, f4TupleVec_coord]; ring)
  rw [ht_sum, map_sum, Fin.sum_univ_four]
  refine ⟨∑ k : Fin 4, if e_idx k = i then quadCoord t k else 0, ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Finsupp.add_apply, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_add, Int.cast_ite, Int.cast_zero]

private lemma f4PosList_dot_orient_pos :
    ∀ t ∈ f4PosList, 0 < quadDot t (32, 16, 8, 4) := by decide

private lemma f4PosList_ne_neg :
    ∀ s ∈ f4PosList, ∀ t ∈ f4PosList, quadNeg s ≠ t := by decide

/-- $(F_4^+, f4Multiplicity\ q\ r)$ is a positive half-system of
$(F_4, f4Multiplicity\ (q/2)\ (r/2))$. -/
theorem isPositiveHalfSystem_f4PosConfig (q r : ℂ) :
    IsPositiveHalfSystem (stdComplexBilin 4) f4Config
      (f4Multiplicity (q / 2) (r / 2)) f4PosConfig (f4Multiplicity q r) := by
  classical
  rw [isPositiveHalfSystem_iff]
  let u₀ := f4TupleVec (32, 16, 8, 4)
  have hpos_re : ∀ t ∈ f4PosList, 0 < (stdComplexBilin 4 (f4TupleVec t) u₀).re := fun t ht ↦ by
    rw [stdComplexBilin_f4TupleVec]
    have hp : (0 : ℝ) < (quadDot t (32, 16, 8, 4) : ℝ) := by
      exact_mod_cast f4PosList_dot_orient_pos t ht
    have hre : ((quadDot t (32, 16, 8, 4) : ℂ) / 4).re =
        (quadDot t (32, 16, 8, 4) : ℝ) / 4 := by
      rw [div_eq_mul_inv, show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]; linarith
  have hneg_re : ∀ t ∈ f4PosList,
      (stdComplexBilin 4 (f4TupleVec (quadNeg t)) u₀).re < 0 := fun t ht ↦ by
    rw [f4TupleVec_neg, map_neg, LinearMap.neg_apply, Complex.neg_re]
    linarith [hpos_re t ht]
  have hu₀_ne : ∀ α ∈ f4Config, (stdComplexBilin 4 α u₀).re ≠ 0 := by
    intro α hα
    rcases mem_f4Config_iff.mp hα with ⟨s, hs, rfl⟩
    rcases List.mem_append.mp hs with hs_pos | hs_neg
    · exact (hpos_re s hs_pos).ne'
    · rcases List.mem_map.mp hs_neg with ⟨t, ht, rfl⟩
      exact (hneg_re t ht).ne
  have horient_pos : ∀ t ∈ f4PosList,
      orientSign (stdComplexBilin 4) u₀ (f4TupleVec t) = f4TupleVec t :=
    fun t ht ↦ orientSign_pos (hpos_re t ht)
  have horient_neg : ∀ t ∈ f4PosList,
      orientSign (stdComplexBilin 4) u₀ (-f4TupleVec t) = f4TupleVec t := fun t ht ↦ by
    have hn : ¬0 < (stdComplexBilin 4 (-f4TupleVec t) u₀).re := by
      rw [map_neg, LinearMap.neg_apply, Complex.neg_re]; linarith [hpos_re t ht]
    rw [orientSign_not_pos hn, neg_neg]
  refine ⟨u₀, hu₀_ne, ?_, ?_⟩
  · ext γ
    simp only [Finset.mem_image]
    constructor
    · intro hγ
      rcases mem_f4PosConfig_iff.mp hγ with ⟨t, ht, rfl⟩
      exact ⟨f4TupleVec t, f4PosConfig_subset_f4Config hγ, horient_pos t ht⟩
    · rintro ⟨α, hα, rfl⟩
      rcases mem_f4Config_iff.mp hα with ⟨s, hs, rfl⟩
      rcases List.mem_append.mp hs with hs_pos | hs_neg
      · rw [horient_pos s hs_pos]
        exact mem_f4PosConfig_iff.mpr ⟨s, hs_pos, rfl⟩
      · rcases List.mem_map.mp hs_neg with ⟨t, ht, rfl⟩
        rw [f4TupleVec_neg, horient_neg t ht]
        exact mem_f4PosConfig_iff.mpr ⟨t, ht, rfl⟩
  · intro γ hγ
    rcases mem_f4PosConfig_iff.mp hγ with ⟨t, ht, rfl⟩
    have hfilt_eq : f4Config.filter
        (fun α ↦ orientSign (stdComplexBilin 4) u₀ α = f4TupleVec t) =
        {f4TupleVec t, -f4TupleVec t} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hα, hor⟩
        rcases mem_f4Config_iff.mp hα with ⟨s, hs, rfl⟩
        rcases List.mem_append.mp hs with hs_pos | hs_neg
        · rw [horient_pos s hs_pos] at hor; exact Or.inl hor
        · rcases List.mem_map.mp hs_neg with ⟨t', ht', rfl⟩
          rw [f4TupleVec_neg, horient_neg t' ht'] at hor
          exact Or.inr (by rw [f4TupleVec_neg, hor])
      · rintro (rfl | rfl)
        · exact ⟨f4PosConfig_subset_f4Config hγ, horient_pos t ht⟩
        · refine ⟨mem_f4Config_iff.mpr ⟨quadNeg t,
            List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), f4TupleVec_neg t⟩,
            horient_neg t ht⟩
    have hne_pair : f4TupleVec t ≠ -f4TupleVec t := fun h ↦ by
      rw [← f4TupleVec_neg] at h
      exact f4PosList_ne_neg t ht t ht (f4TupleVec_injective h.symm)
    have hsum_val : (∑ α ∈ f4Config.filter
        (fun α ↦ orientSign (stdComplexBilin 4) u₀ α = f4TupleVec t),
        f4Multiplicity (q / 2) (r / 2) α) =
        f4Multiplicity (q / 2) (r / 2) (f4TupleVec t) +
          f4Multiplicity (q / 2) (r / 2) (-f4TupleVec t) := by
      rw [hfilt_eq, Finset.sum_pair hne_pair]
    have hsum_rhs : f4Multiplicity q r (f4TupleVec t) =
        f4Multiplicity (q / 2) (r / 2) (f4TupleVec t) +
          f4Multiplicity (q / 2) (r / 2) (-f4TupleVec t) := by
      rw [f4Multiplicity_neg (q / 2) (r / 2) (List.mem_append_left _ ht)]
      have hcase : t ∈ f4ShortFullList ∨ t ∈ f4LongFullList := by
        rcases List.mem_append.mp ht with hs | hl
        · exact Or.inl (List.mem_append_left _ hs)
        · exact Or.inr (List.mem_append_left _ hl)
      rcases hcase with hs | hl
      · rw [f4Multiplicity_short hs, f4Multiplicity_short hs]; ring
      · rw [f4Multiplicity_long hl, f4Multiplicity_long hl]; ring
    rw [hsum_rhs]
    symm
    convert hsum_val using 2
    ext; simp

/-- Regularity domains of $F_4$ and $F_4^+$ coincide (`sin(-z) = -sin z`). -/
theorem trigRegDomain_f4Config_eq :
    TrigRegDomain (stdComplexBilin 4) f4Config =
      TrigRegDomain (stdComplexBilin 4) f4PosConfig := by
  ext x
  simp only [mem_trigRegDomain]
  refine ⟨fun h α hα ↦ h α (f4PosConfig_subset_f4Config hα), fun h α hα ↦ ?_⟩
  rcases mem_f4Config_iff.mp hα with ⟨s, hs, rfl⟩
  rcases List.mem_append.mp hs with hs_pos | hs_neg
  · exact h _ (mem_f4PosConfig_iff.mpr ⟨s, hs_pos, rfl⟩)
  · rcases List.mem_map.mp hs_neg with ⟨t, ht, rfl⟩
    rw [f4TupleVec_neg, map_neg, LinearMap.neg_apply, Complex.sin_neg, neg_ne_zero]
    exact h _ (mem_f4PosConfig_iff.mpr ⟨t, ht, rfl⟩)

/-- Equality of `cotangentBivectorSum` between `(f4Config, f4Multiplicity (q/2) (r/2))` and
`(f4PosConfig, f4Multiplicity q r)`. -/
theorem cotangentBivectorSum_f4Config_eq (q r : ℂ) (x a b : Fin 4 → ℂ) :
    cotangentBivectorSum f4Config (f4Multiplicity (q / 2) (r / 2)) x a b =
      cotangentBivectorSum f4PosConfig (f4Multiplicity q r) x a b := by
  have hcot_neg : ∀ z : ℂ, Complex.cot (-z) = -Complex.cot z := fun z ↦ by
    simp [Complex.cot_eq_cos_div_sin, div_neg]
  have hc_half : ∀ α ∈ f4PosConfig,
      f4Multiplicity (q / 2) (r / 2) α = f4Multiplicity q r α / 2 := by
    intro α hα
    rcases mem_f4PosConfig_iff.mp hα with ⟨t, ht, rfl⟩
    rcases List.mem_append.mp ht with hs | hl
    · rw [f4Multiplicity_short (List.mem_append_left _ hs),
        f4Multiplicity_short (List.mem_append_left _ hs)]
    · rw [f4Multiplicity_long (List.mem_append_left _ hl),
        f4Multiplicity_long (List.mem_append_left _ hl)]
  rw [cotangentBivectorSum_apply, cotangentBivectorSum_apply, sum_f4Config_eq_sum_f4PosConfig]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [sum_f4Config_eq_sum_f4PosConfig, sum_f4Config_eq_sum_f4PosConfig, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hαF : α ∈ f4Config := f4PosConfig_subset_f4Config hα
  have hβF : β ∈ f4Config := f4PosConfig_subset_f4Config hβ
  rcases mem_f4Config_iff.mp hαF with ⟨ta, hta, rfl⟩
  rcases mem_f4Config_iff.mp hβF with ⟨tb, htb, rfl⟩
  rw [f4Multiplicity_neg _ _ hta, f4Multiplicity_neg _ _ htb, hc_half _ hα, hc_half _ hβ]
  simp only [wedgeForm_apply, map_neg, LinearMap.neg_apply, hcot_neg,
    wedge2_neg_left, wedge2_neg_right, smul_neg, neg_neg]
  module

/-- Integer bivector pairing sum on `IntQuad` lists. -/
def f4IntSum (L₁ L₂ : List IntQuad) (i j p s : Fin 4) : ℤ :=
  (L₁.map fun u ↦ (L₂.map fun v ↦ quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum).sum

private lemma list_sum_map_neg (L : List IntQuad) (g : IntQuad → ℤ) :
    (L.map fun x ↦ -g x).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_intCast (L : List IntQuad) (g : IntQuad → ℤ) :
    (L.map fun x ↦ (g x : ℂ)).sum = ((L.map g).sum : ℂ) := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]

private lemma f4IntSum_self_left (L₁ L₂ : List IntQuad) (i p s : Fin 4) :
    f4IntSum L₁ L₂ i i p s = 0 := by
  dsimp [f4IntSum, quadDet2]
  simp [sub_self]

private lemma f4IntSum_self_right (L₁ L₂ : List IntQuad) (i j p : Fin 4) :
    f4IntSum L₁ L₂ i j p p = 0 := by
  dsimp [f4IntSum, quadDet2]
  simp [sub_self]

private lemma f4IntSum_swap_left (L₁ L₂ : List IntQuad) (i j p s : Fin 4) :
    f4IntSum L₁ L₂ j i p s = -f4IntSum L₁ L₂ i j p s := by
  dsimp [f4IntSum]
  rw [← list_sum_map_neg]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  rw [← list_sum_map_neg]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  dsimp [quadDet2]; ring

private lemma f4IntSum_swap_right (L₁ L₂ : List IntQuad) (i j p s : Fin 4) :
    f4IntSum L₁ L₂ i j s p = -f4IntSum L₁ L₂ i j p s := by
  dsimp [f4IntSum]
  rw [← list_sum_map_neg]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  rw [← list_sum_map_neg]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  dsimp [quadDet2]; ring

private lemma f4IntSum_LL_lt :
    ∀ i j p s : Fin 4, i < j → p < s →
      f4IntSum f4LongPosList f4LongPosList i j p s =
        8 * f4IntSum f4ShortPosList f4ShortPosList i j p s := by decide

private lemma f4IntSum_LS_SL_lt :
    ∀ i j p s : Fin 4, i < j → p < s →
      f4IntSum f4LongPosList f4ShortPosList i j p s +
          f4IntSum f4ShortPosList f4LongPosList i j p s =
        6 * f4IntSum f4ShortPosList f4ShortPosList i j p s := by decide

private lemma reduce_antisymm_pair {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ}
    (hF_diag1 : ∀ i p s, F i i p s = 0) (hG_diag1 : ∀ i p s, G i i p s = 0)
    (hF_diag2 : ∀ i j p, F i j p p = 0) (hG_diag2 : ∀ i j p, G i j p p = 0)
    (hF_sw1 : ∀ i j p s, F j i p s = -F i j p s) (hG_sw1 : ∀ i j p s, G j i p s = -G i j p s)
    (hF_sw2 : ∀ i j p s, F i j s p = -F i j p s) (hG_sw2 : ∀ i j p s, G i j s p = -G i j p s)
    (hlt : ∀ i j p s, i < j → p < s → F i j p s = G i j p s)
    (i j p s : Fin 4) : F i j p s = G i j p s := by
  have h1 : ∀ a b : Fin 4, a < b → F a b p s = G a b p s := fun a b hab ↦ by
    rcases lt_trichotomy p s with hps | rfl | hsp
    · exact hlt a b p s hab hps
    · rw [hF_diag2, hG_diag2]
    · rw [hF_sw2 a b s p, hG_sw2 a b s p, hlt a b s p hab hsp]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h1 i j hij
  · rw [hF_diag1, hG_diag1]
  · rw [hF_sw1 j i p s, hG_sw1 j i p s, h1 j i hji]

private lemma f4IntSum_LL_eq_eight_SS (i j p s : Fin 4) :
    f4IntSum f4LongPosList f4LongPosList i j p s =
      8 * f4IntSum f4ShortPosList f4ShortPosList i j p s :=
  reduce_antisymm_pair
    (f4IntSum_self_left _ _) (fun a c d ↦ by rw [f4IntSum_self_left, mul_zero])
    (f4IntSum_self_right _ _) (fun a b c ↦ by rw [f4IntSum_self_right, mul_zero])
    (f4IntSum_swap_left _ _) (fun a b c d ↦ by rw [f4IntSum_swap_left, mul_neg])
    (f4IntSum_swap_right _ _) (fun a b c d ↦ by rw [f4IntSum_swap_right, mul_neg])
    f4IntSum_LL_lt i j p s

private lemma f4IntSum_LS_plus_SL_eq_six_SS (i j p s : Fin 4) :
    f4IntSum f4LongPosList f4ShortPosList i j p s +
        f4IntSum f4ShortPosList f4LongPosList i j p s =
      6 * f4IntSum f4ShortPosList f4ShortPosList i j p s :=
  reduce_antisymm_pair
    (fun a c d ↦ by rw [f4IntSum_self_left, f4IntSum_self_left, add_zero])
    (fun a c d ↦ by rw [f4IntSum_self_left, mul_zero])
    (fun a b c ↦ by rw [f4IntSum_self_right, f4IntSum_self_right, add_zero])
    (fun a b c ↦ by rw [f4IntSum_self_right, mul_zero])
    (fun a b c d ↦ by
      rw [f4IntSum_swap_left f4LongPosList f4ShortPosList a b c d,
        f4IntSum_swap_left f4ShortPosList f4LongPosList a b c d]; ring)
    (fun a b c d ↦ by rw [f4IntSum_swap_left, mul_neg])
    (fun a b c d ↦ by
      rw [f4IntSum_swap_right f4LongPosList f4ShortPosList a b c d,
        f4IntSum_swap_right f4ShortPosList f4LongPosList a b c d]; ring)
    (fun a b c d ↦ by rw [f4IntSum_swap_right, mul_neg])
    f4IntSum_LS_SL_lt i j p s

private lemma f4IntSum_SS_0101_ne_zero :
    f4IntSum f4ShortPosList f4ShortPosList 0 1 0 1 ≠ 0 := by decide

/-- Basis evaluation of `positiveHalfBivectorSum` for $(F_4^+, f4Multiplicity\ q\ r)$:
every component factors universally as $\frac{1}{64} S_{ij,ps} (r + 2q)(r + 4q)$. -/
theorem positiveHalfBivectorSum_f4Pos_basis_eval (q r : ℂ) (i j p s : Fin 4) :
    wedgeEvalLinear (stdComplexBilin 4) (stdBasisVec p) (stdBasisVec s)
        (positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig (f4Multiplicity q r)
          (stdBasisVec i) (stdBasisVec j)) =
      ((f4IntSum f4ShortPosList f4ShortPosList i j p s : ℂ) / 64) *
        (r + 2 * q) * (r + 4 * q) := by
  let φ := wedgeEvalLinear (stdComplexBilin 4) (stdBasisVec p) (stdBasisVec s)
  change φ (positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig (f4Multiplicity q r)
      (stdBasisVec i) (stdBasisVec j)) = _
  rw [positiveHalfBivectorSum_apply, map_sum, sum_f4PosConfig]
  have hinner : ∀ u : IntQuad,
      φ (∑ β ∈ f4PosConfig,
        (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
          stdComplexBilin 4 (f4TupleVec u) β *
          wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
          wedge2 (f4TupleVec u) β) =
      f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) *
        (r * ((f4ShortPosList.map fun v ↦
            quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ) +
          q * ((f4LongPosList.map fun v ↦
            quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ)) := fun u ↦ by
    rw [map_sum, sum_f4PosConfig]
    dsimp only [f4PosList]
    rw [List.map_append, List.sum_append]
    have hterm_v : ∀ v : IntQuad,
        φ ((f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r (f4TupleVec v) *
          stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) *
          wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
            (stdBasisVec i) (stdBasisVec j)) • wedge2 (f4TupleVec u) (f4TupleVec v)) =
        f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) *
          (f4Multiplicity q r (f4TupleVec v) *
            ((quadDot u v * quadDet2 u v i j * quadDet2 u v p s : ℤ) : ℂ)) := fun v ↦ by
      dsimp only [φ]
      rw [map_smul, smul_eq_mul, wedgeEvalLinear_wedge2, stdComplexBilin_f4TupleVec,
        wedgeForm_f4TupleVec_stdBasis, wedgeForm_f4TupleVec_stdBasis]
      push_cast; ring
    have hs_map : (f4ShortPosList.map fun v ↦
        φ ((f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r (f4TupleVec v) *
          stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) *
          wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
            (stdBasisVec i) (stdBasisVec j)) • wedge2 (f4TupleVec u) (f4TupleVec v))).sum =
        f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) *
          (r * ((f4ShortPosList.map fun v ↦
            quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ)) := by
      have heq : (f4ShortPosList.map fun v ↦
          φ ((f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r (f4TupleVec v) *
            stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) *
            wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
              (stdBasisVec i) (stdBasisVec j)) • wedge2 (f4TupleVec u) (f4TupleVec v))) =
          f4ShortPosList.map fun v ↦
            (f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) * r) *
              ((quadDot u v * quadDet2 u v i j * quadDet2 u v p s : ℤ) : ℂ) :=
        List.map_congr_left fun v hv ↦ by
          rw [hterm_v v, f4Multiplicity_short (List.mem_append_left _ hv)]; ring
      rw [heq, List.sum_map_mul_left, list_sum_map_intCast]
      ring
    have hl_map : (f4LongPosList.map fun v ↦
        φ ((f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r (f4TupleVec v) *
          stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) *
          wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
            (stdBasisVec i) (stdBasisVec j)) • wedge2 (f4TupleVec u) (f4TupleVec v))).sum =
        f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) *
          (q * ((f4LongPosList.map fun v ↦
            quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ)) := by
      have heq : (f4LongPosList.map fun v ↦
          φ ((f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r (f4TupleVec v) *
            stdComplexBilin 4 (f4TupleVec u) (f4TupleVec v) *
            wedgeForm (stdComplexBilin 4) (f4TupleVec u) (f4TupleVec v)
              (stdBasisVec i) (stdBasisVec j)) • wedge2 (f4TupleVec u) (f4TupleVec v))) =
          f4LongPosList.map fun v ↦
            (f4Multiplicity q r (f4TupleVec u) * (1 / 64 : ℂ) * q) *
              ((quadDot u v * quadDet2 u v i j * quadDet2 u v p s : ℤ) : ℂ) :=
        List.map_congr_left fun v hv ↦ by
          rw [hterm_v v, f4Multiplicity_long (List.mem_append_left _ hv)]; ring
      rw [heq, List.sum_map_mul_left, list_sum_map_intCast]
      ring
    rw [hs_map, hl_map]; ring
  have hmap_u : (f4PosList.map fun u ↦
      φ (∑ β ∈ f4PosConfig,
        (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
          stdComplexBilin 4 (f4TupleVec u) β *
          wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
          wedge2 (f4TupleVec u) β)).sum =
      (1 / 64 : ℂ) *
        (r ^ 2 * (f4IntSum f4ShortPosList f4ShortPosList i j p s : ℂ) +
          q * r * ((f4IntSum f4ShortPosList f4LongPosList i j p s : ℂ) +
            (f4IntSum f4LongPosList f4ShortPosList i j p s : ℂ)) +
          q ^ 2 * (f4IntSum f4LongPosList f4LongPosList i j p s : ℂ)) := by
    dsimp only [f4PosList, f4IntSum]
    rw [List.map_append, List.sum_append]
    have hs_u : (f4ShortPosList.map fun u ↦
        φ (∑ β ∈ f4PosConfig,
          (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
            stdComplexBilin 4 (f4TupleVec u) β *
            wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
            wedge2 (f4TupleVec u) β)).sum =
        (1 / 64 : ℂ) * r ^ 2 *
          ((f4ShortPosList.map fun u ↦
            (f4ShortPosList.map fun v ↦
              quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum).sum : ℂ) +
        (1 / 64 : ℂ) * (q * r) *
          ((f4ShortPosList.map fun u ↦
            (f4LongPosList.map fun v ↦
              quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum).sum : ℂ) := by
      have heq : (f4ShortPosList.map fun u ↦
          φ (∑ β ∈ f4PosConfig,
            (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
              stdComplexBilin 4 (f4TupleVec u) β *
              wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
              wedge2 (f4TupleVec u) β)) =
          f4ShortPosList.map fun u ↦
            ((1 / 64 : ℂ) * r ^ 2) *
              ((f4ShortPosList.map fun v ↦
                quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ) +
            ((1 / 64 : ℂ) * (q * r)) *
              ((f4LongPosList.map fun v ↦
                quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ) :=
        List.map_congr_left fun u hu ↦ by
          rw [hinner u, f4Multiplicity_short (List.mem_append_left _ hu)]; ring
      rw [heq, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
        list_sum_map_intCast, list_sum_map_intCast]
    have hl_u : (f4LongPosList.map fun u ↦
        φ (∑ β ∈ f4PosConfig,
          (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
            stdComplexBilin 4 (f4TupleVec u) β *
            wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
            wedge2 (f4TupleVec u) β)).sum =
        (1 / 64 : ℂ) * (q * r) *
          ((f4LongPosList.map fun u ↦
            (f4ShortPosList.map fun v ↦
              quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum).sum : ℂ) +
        (1 / 64 : ℂ) * q ^ 2 *
          ((f4LongPosList.map fun u ↦
            (f4LongPosList.map fun v ↦
              quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum).sum : ℂ) := by
      have heq : (f4LongPosList.map fun u ↦
          φ (∑ β ∈ f4PosConfig,
            (f4Multiplicity q r (f4TupleVec u) * f4Multiplicity q r β *
              stdComplexBilin 4 (f4TupleVec u) β *
              wedgeForm (stdComplexBilin 4) (f4TupleVec u) β (stdBasisVec i) (stdBasisVec j)) •
              wedge2 (f4TupleVec u) β)) =
          f4LongPosList.map fun u ↦
            ((1 / 64 : ℂ) * (q * r)) *
              ((f4ShortPosList.map fun v ↦
                quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ) +
            ((1 / 64 : ℂ) * q ^ 2) *
              ((f4LongPosList.map fun v ↦
                quadDot u v * quadDet2 u v i j * quadDet2 u v p s).sum : ℂ) :=
        List.map_congr_left fun u hu ↦ by
          rw [hinner u, f4Multiplicity_long (List.mem_append_left _ hu)]; ring
      rw [heq, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
        list_sum_map_intCast, list_sum_map_intCast]
    rw [hs_u, hl_u]; ring
  rw [hmap_u]
  have hLL : (f4IntSum f4LongPosList f4LongPosList i j p s : ℂ) =
      8 * (f4IntSum f4ShortPosList f4ShortPosList i j p s : ℂ) := by
    exact_mod_cast f4IntSum_LL_eq_eight_SS i j p s
  have hLS : (f4IntSum f4ShortPosList f4LongPosList i j p s : ℂ) +
      (f4IntSum f4LongPosList f4ShortPosList i j p s : ℂ) =
      6 * (f4IntSum f4ShortPosList f4ShortPosList i j p s : ℂ) := by
    rw [add_comm]
    exact_mod_cast f4IntSum_LS_plus_SL_eq_six_SS i j p s
  rw [hLL, hLS]; ring

/-- Characterization of `positiveHalfBivectorSum = 0` for $(F_4^+, f4Multiplicity\ q\ r)$:
it vanishes identically if and only if $r = -2q$ or $r = -4q$. -/
theorem positiveHalfBivectorSum_f4Pos_eq_zero_iff (q r : ℂ) :
    (∀ a b : Fin 4 → ℂ,
      positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig (f4Multiplicity q r) a b = 0) ↔
      r = -2 * q ∨ r = -4 * q := by
  constructor
  · intro h
    have heval := positiveHalfBivectorSum_f4Pos_basis_eval q r 0 1 0 1
    rw [h (stdBasisVec 0) (stdBasisVec 1), map_zero] at heval
    have hc_ne : ((f4IntSum f4ShortPosList f4ShortPosList 0 1 0 1 : ℂ) / 64) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr f4IntSum_SS_0101_ne_zero) (by norm_num)
    have hprod : (r + 2 * q) * (r + 4 * q) = 0 := by
      have h1 := mul_eq_zero.mp heval.symm
      rcases h1 with h12 | h3
      · exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp h12).resolve_left hc_ne))
      · exact mul_eq_zero.mpr (Or.inr h3)
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h2)
  · intro hqr a b
    have hfac : (r + 2 * q) * (r + 4 * q) = 0 := by
      rcases hqr with rfl | rfl <;> ring
    refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p s ↦ ?_
    let φ := wedgeEvalLinear (stdComplexBilin 4) (stdBasisVec p) (stdBasisVec s)
    change φ (positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig
      (f4Multiplicity q r) a b) = 0
    have ha_sum : a = ∑ i : Fin 4, a i • stdBasisVec i := by
      ext m; simp [stdBasisVec_apply]
    have hb_sum : b = ∑ j : Fin 4, b j • stdBasisVec j := by
      ext m; simp [stdBasisVec_apply]
    have hbilin : φ (positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig
        (f4Multiplicity q r) a b) =
        ∑ i : Fin 4, ∑ j : Fin 4, a i * b j *
          φ (positiveHalfBivectorSum (stdComplexBilin 4) f4PosConfig (f4Multiplicity q r)
            (stdBasisVec i) (stdBasisVec j)) := by
      conv_lhs => rw [ha_sum, hb_sum]
      simp only [positiveHalfBivectorSum_apply, map_sum, map_smul, smul_eq_mul, wedgeForm_apply]
      rw [Finset.sum_comm]
      have hswap : ∀ α ∈ f4PosConfig,
          (∑ β ∈ f4PosConfig, f4Multiplicity q r α * f4Multiplicity q r β *
            stdComplexBilin 4 α β *
            ((∑ x : Fin 4, a x * stdComplexBilin 4 α (stdBasisVec x)) *
              (∑ x : Fin 4, b x * stdComplexBilin 4 β (stdBasisVec x)) -
              (∑ x : Fin 4, b x * stdComplexBilin 4 α (stdBasisVec x)) *
                (∑ x : Fin 4, a x * stdComplexBilin 4 β (stdBasisVec x))) *
            φ (wedge2 α β)) =
          ∑ i : Fin 4, ∑ j : Fin 4, a i * b j *
            (∑ β ∈ f4PosConfig, f4Multiplicity q r α * f4Multiplicity q r β *
              stdComplexBilin 4 α β *
              (stdComplexBilin 4 α (stdBasisVec i) * stdComplexBilin 4 β (stdBasisVec j) -
                stdComplexBilin 4 α (stdBasisVec j) * stdComplexBilin 4 β (stdBasisVec i)) *
              φ (wedge2 α β)) := fun α _ ↦ by
        have hβ_exp : ∀ β : Fin 4 → ℂ,
            f4Multiplicity q r α * f4Multiplicity q r β * stdComplexBilin 4 α β *
              ((∑ i : Fin 4, a i * stdComplexBilin 4 α (stdBasisVec i)) *
                (∑ j : Fin 4, b j * stdComplexBilin 4 β (stdBasisVec j)) -
                (∑ j : Fin 4, b j * stdComplexBilin 4 α (stdBasisVec j)) *
                  (∑ i : Fin 4, a i * stdComplexBilin 4 β (stdBasisVec i))) *
              φ (wedge2 α β) =
            ∑ i : Fin 4, ∑ j : Fin 4, a i * b j *
              (f4Multiplicity q r α * f4Multiplicity q r β * stdComplexBilin 4 α β *
                (stdComplexBilin 4 α (stdBasisVec i) * stdComplexBilin 4 β (stdBasisVec j) -
                  stdComplexBilin 4 α (stdBasisVec j) * stdComplexBilin 4 β (stdBasisVec i)) *
                φ (wedge2 α β)) := fun β ↦ by
          have p1 : (∑ i : Fin 4, a i * stdComplexBilin 4 α (stdBasisVec i)) *
              (∑ j : Fin 4, b j * stdComplexBilin 4 β (stdBasisVec j)) =
              ∑ i : Fin 4, ∑ j : Fin 4,
                a i * b j * (stdComplexBilin 4 α (stdBasisVec i) *
                  stdComplexBilin 4 β (stdBasisVec j)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          have p2 : (∑ j : Fin 4, b j * stdComplexBilin 4 α (stdBasisVec j)) *
              (∑ i : Fin 4, a i * stdComplexBilin 4 β (stdBasisVec i)) =
              ∑ i : Fin 4, ∑ j : Fin 4,
                a i * b j * (stdComplexBilin 4 α (stdBasisVec j) *
                  stdComplexBilin 4 β (stdBasisVec i)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [p1, p2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hβ_exp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      rw [← Finset.sum_comm, Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hbilin]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [φ]
    rw [positiveHalfBivectorSum_f4Pos_basis_eval, mul_assoc (_ / 64), hfac, mul_zero, mul_zero]

/-- **Commutativity Characterization for $F_4^+$** (`main.tex:1394, 2401-2403`): the trigonometric
prepotential for $(F_4^+, f4Multiplicity\ q\ r)$ satisfies the commutativity equations on
`TrigAnalyticDomain` if and only if $r = -2q$ or $r = -4q$. -/
theorem satisfiesCommutativityOn_f4Pos_iff (q r : ℂ) :
    SatisfiesCommutativityOn
        (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
        (TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig) ↔
      r = -2 * q ∨ r = -4 * q := by
  constructor
  · intro hcomm
    have hcot := cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn
      ne_zero_of_mem_f4PosConfig hcomm
    have hcot_full : ∀ x ∈ TrigRegDomain (stdComplexBilin 4) f4Config, ∀ a b : Fin 4 → ℂ,
        cotangentBivectorSum f4Config (f4Multiplicity (q / 2) (r / 2)) x a b = 0 := by
      intro x hx a b
      rw [cotangentBivectorSum_f4Config_eq]
      exact hcot x (trigRegDomain_f4Config_eq ▸ hx) a b
    have hpos0 := positiveHalfBivectorSum_eq_zero_of_cotangentBivectorSum
      (isPositiveHalfSystem_f4PosConfig q r) hcot_full
    exact (positiveHalfBivectorSum_f4Pos_eq_zero_iff q r).mp hpos0
  · intro hqr
    have hpos0 := (positiveHalfBivectorSum_f4Pos_eq_zero_iff q r).mpr hqr
    have hcomm_full := satisfiesCommutativityOn_of_isEuclideanTrigVSystem
      (isEuclideanTrigVSystem_f4Config (q / 2) (r / 2))
      belongsToFullRankLattice_f4Config
      (isPositiveHalfSystem_f4PosConfig q r) hpos0
    have hcot_full := cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn
      ne_zero_of_mem_f4Config hcomm_full
    refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
    refine (satisfiesCommutativityAt_coordTrigPrepotential_iff _ _ hx).mpr fun a b ↦ ?_
    rw [← cotangentBivectorSum_f4Config_eq]
    have hx_reg : x ∈ TrigRegDomain (stdComplexBilin 4) f4Config := by
      rw [trigRegDomain_f4Config_eq]
      exact trigAnalyticDomain_subset_trigRegDomain _ _ hx
    exact hcot_full x hx_reg a b

theorem satisfiesCommutativityOn_f4Pos {q r : ℂ} (hqr : r = -2 * q ∨ r = -4 * q) :
    SatisfiesCommutativityOn
      (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
      (TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig) :=
  (satisfiesCommutativityOn_f4Pos_iff q r).mpr hqr

end F4Commutativity

end

end Papers.arxiv_2210_03111
