module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00204.ProjectivePlanesAndSinger
public import Papers.arxiv_2201_00204.SingerProjectivePlane

import Mathlib.FieldTheory.Finite.Basic

/-!
# Projective Quadrics, Arasu's Construction, and Line Intersection Multiplicities

This module formalizes the combinatorial quadric theory of Section IV.C ("Background from
projective geometry: Quadrics", lines 698–764) of Millar, Kulhandjian, A. Alaca, S. Alaca,
D'Amours, and Yanikomeroglu, *Low-Density Spreading Design Based on an Algebraic Scheme for NOMA
Systems* (`arXiv:2201.00204v1`); the bridge to genuine ternary quadratic forms on
$\mathbb{P}(\mathbb{F}_q^3)$ lives in `Papers.arxiv_2201_00204.ProjectiveConicBridge`:

- `IsProjectiveOval`, `quadricIncidenceVec`, `lineQuadricInterSize`, and `lineQuadricMultiplicity`:
  non-degenerate projective quadrics (ovals) of size $q + 1$ meeting every line in at most $2$
  points, their $\{0, 1\}$-incidence vectors $\mathbf{g}_Q$, and line intersection multiplicities.
- `theorem_intersectthm_multiplicities`: **Theorem IV.3** (, lines 761–763),
  proving that the lines of a projective plane of order $q$ intersect any non-degenerate quadric
  $Q$ in sets of sizes $0, 1, 2$ with exact multiplicities $A = (q^2 - q) / 2$, $B = q + 1$, and
  $C = (q^2 + q) / 2$.
- `arasuInv`, `arasuQuadricSet`, `quadricIncidenceVec_arasuQuadricSet_mul`, and
  `arasu_quadric_isProjectiveOval`: **Theorem IV.2** (Arasu et al., lines 711–712), proving that
  rescaling Singer's trace difference set by $r \in (\mathbb{Z}/(q^2+q+1)\mathbb{Z})^\times$ with
  $r^{-1} = q + 1$ ($q$ even) or $r^{-1} = 2$ ($q$ odd) yields a projective oval in the Singer
  incidence matrix.
- `fanoQuadricSet` ($q = 2, r = 5$) and `i13QuadricSet` ($q = 3, r = 7$): explicit verification of
  the quadric incidence vectors $\mathbf{g}_Q$ on lines 715 and 732 and their intersection
  multiplicities $(A, B, C) = (1, 3, 3)$ and $(3, 4, 6)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_00204.IsProjectiveOval`
- `Papers.arxiv_2201_00204.quadricIncidenceVec`
- `Papers.arxiv_2201_00204.lineQuadricInterSize`
- `Papers.arxiv_2201_00204.lineQuadricMultiplicity`
- `Papers.arxiv_2201_00204.theorem_intersectthm_multiplicities`
- `Papers.arxiv_2201_00204.arasuInv`
- `Papers.arxiv_2201_00204.arasuQuadricSet`
- `Papers.arxiv_2201_00204.quadricIncidenceVec_arasuQuadricSet_mul`
- `Papers.arxiv_2201_00204.arasu_quadric_isProjectiveOval`
- `Papers.arxiv_2201_00204.fanoQuadricSet`, `Papers.arxiv_2201_00204.i13QuadricSet`

## Source correspondence

- `LDS_Algebraic_Letters.tex`:
  - Section IV.C, Theorem IV.2 (lines 708–732): `quadricIncidenceVec`, `arasuInv`,
    `arasuQuadricSet`, `quadricIncidenceVec_arasuQuadricSet_mul`,
    `arasu_quadric_isProjectiveOval`, `fanoQuadricSet`, `fanoQuadricVec_table`,
    `isProjectiveOval_fanoQuadricSet`, `i13QuadricSet`, `i13QuadricVec_table`,
    `isProjectiveOval_i13QuadricSet`.
  - Section IV.C, Theorem IV.3  (lines 761–763): `IsProjectiveOval`,
    `lineQuadricInterSize`, `lineQuadricMultiplicity`, `lineQuadricInterSize_mem_zero_one_two`,
    `lineQuadricMultiplicity_zero`, `lineQuadricMultiplicity_one`, `lineQuadricMultiplicity_two`,
    `theorem_intersectthm_multiplicities`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_00204

open Finset

/-! ### Section IV.C: Non-Degenerate Quadrics, Theorem IV.2 (Arasu et al.), and Theorem IV.3 -/

/-- A point subset `Q : Finset (ZMod n)` in a finite projective plane of order `q` with incidence
matrix `B` is a *non-degenerate projective quadric* (projective oval) if `B` is a projective plane
incidence matrix of order `q`, `#Q = q + 1`, and every line (column `j`) intersects `Q` in at most
`2` points (Section IV.C, lines 706–763). -/
def IsProjectiveOval {n : ℕ} [NeZero n] (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) : Prop :=
  IsProjectivePlaneIncidenceMatrix q B ∧ #Q = q + 1 ∧ ∀ j : ZMod n, (∑ i ∈ Q, B i j) ≤ 2

/-- Propositional unfolding of `IsProjectiveOval`. -/
lemma isProjectiveOval_def {n : ℕ} [NeZero n] (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) :
    IsProjectiveOval q B Q =
      (IsProjectivePlaneIncidenceMatrix q B ∧ #Q = q + 1 ∧ ∀ j : ZMod n, (∑ i ∈ Q, B i j) ≤ 2) :=
  rfl

/-- Characterization of `IsProjectiveOval`. -/
@[simp, grind =]
lemma isProjectiveOval_iff {n : ℕ} [NeZero n] {q : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} :
    IsProjectiveOval q B Q ↔
      IsProjectivePlaneIncidenceMatrix q B ∧ #Q = q + 1 ∧ ∀ j : ZMod n, (∑ i ∈ Q, B i j) ≤ 2 :=
  Iff.rfl

/-- The `{0, 1}`-incidence vector $\mathbf{g}_Q$ of a point set `Q : Finset (ZMod n)`, with `i`-th
entry equal to `1` if `i ∈ Q` and `0` otherwise (Section IV.C, line 708). -/
def quadricIncidenceVec {n : ℕ} (Q : Finset (ZMod n)) (i : ZMod n) : ℕ :=
  if i ∈ Q then 1 else 0

/-- Definitional unfolding of `quadricIncidenceVec`. -/
lemma quadricIncidenceVec_def {n : ℕ} (Q : Finset (ZMod n)) (i : ZMod n) :
    quadricIncidenceVec Q i = if i ∈ Q then 1 else 0 := rfl

/-- Evaluation of `quadricIncidenceVec Q i`. -/
@[simp, grind =]
lemma quadricIncidenceVec_apply {n : ℕ} (Q : Finset (ZMod n)) (i : ZMod n) :
    quadricIncidenceVec Q i = if i ∈ Q then 1 else 0 := rfl

/-- The size of the intersection between line `j` and point set `Q` under incidence matrix `B`
(Theorem IV.3, line 761). -/
def lineQuadricInterSize {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (j : ZMod n) : ℕ :=
  ∑ i ∈ Q, B i j

/-- Definitional unfolding of `lineQuadricInterSize`. -/
lemma lineQuadricInterSize_def {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (j : ZMod n) :
    lineQuadricInterSize B Q j = ∑ i ∈ Q, B i j := rfl

/-- `lineQuadricInterSize B Q j` equals the inner product of column `j` of `B` with the quadric
incidence vector `quadricIncidenceVec Q`. -/
lemma lineQuadricInterSize_eq_sum_mul_quadricIncidenceVec {n : ℕ} [NeZero n]
    (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) (j : ZMod n) :
    lineQuadricInterSize B Q j = ∑ i : ZMod n, B i j * quadricIncidenceVec Q i := by
  simp only [lineQuadricInterSize, quadricIncidenceVec_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- The multiplicity of lines `j : ZMod n` intersecting `Q` in a set of size `m`
(Theorem IV.3, line 761). -/
def lineQuadricMultiplicity {n : ℕ} [NeZero n] (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (m : ℕ) : ℕ :=
  #(univ.filter (fun j : ZMod n ↦ lineQuadricInterSize B Q j = m))

/-- Definitional unfolding of `lineQuadricMultiplicity`. -/
lemma lineQuadricMultiplicity_def {n : ℕ} [NeZero n] (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (m : ℕ) :
    lineQuadricMultiplicity B Q m =
      #(univ.filter (fun j : ZMod n ↦ lineQuadricInterSize B Q j = m)) := rfl

/-- Every line `j` intersects a projective oval `Q` in `0`, `1`, or `2` points
(Theorem IV.3, line 761). -/
theorem lineQuadricInterSize_mem_zero_one_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) (j : ZMod n) :
    lineQuadricInterSize B Q j ∈ ({0, 1, 2} : Finset ℕ) := by
  have hle : lineQuadricInterSize B Q j ≤ 2 := hQ.2.2 j
  simp only [mem_insert, mem_singleton]
  omega

private lemma sum_lineQuadricMultiplicity_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) :
    lineQuadricMultiplicity B Q 0 + lineQuadricMultiplicity B Q 1 +
        lineQuadricMultiplicity B Q 2 = q ^ 2 + q + 1 ∧
      lineQuadricMultiplicity B Q 1 + 2 * lineQuadricMultiplicity B Q 2 =
        q ^ 2 + 2 * q + 1 ∧
      lineQuadricMultiplicity B Q 1 + 4 * lineQuadricMultiplicity B Q 2 =
        2 * q ^ 2 + 3 * q + 1 := by
  rcases hQ with ⟨hB, hQ_card, hQ_le⟩
  rcases isProjectivePlaneIncidenceMatrix_iff.mp hB with ⟨hn, h01, _, hrow, _, hrow_inter, _⟩
  set s := lineQuadricInterSize B Q
  have hM : ∀ m : ℕ, lineQuadricMultiplicity B Q m = ∑ j : ZMod n, if s j = m then 1 else 0 := by
    intro m
    simp [lineQuadricMultiplicity, s, sum_boole]
  have hs_cases : ∀ j : ZMod n, s j = 0 ∨ s j = 1 ∨ s j = 2 := fun j ↦ by
    have : s j ≤ 2 := hQ_le j
    omega
  have hsum_tot : lineQuadricMultiplicity B Q 0 + lineQuadricMultiplicity B Q 1 +
      lineQuadricMultiplicity B Q 2 = q ^ 2 + q + 1 := by
    rw [hM 0, hM 1, hM 2, ← sum_add_distrib, ← sum_add_distrib]
    have hpt : ∀ j : ZMod n,
        (if s j = 0 then 1 else 0) + (if s j = 1 then 1 else 0) +
          (if s j = 2 then 1 else 0) = 1 := fun j ↦ by
      rcases hs_cases j with h | h | h <;> simp [h]
    rw [sum_congr rfl (fun j _ ↦ hpt j), sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one, hn]
  have hsum_s : (∑ j : ZMod n, s j) = q ^ 2 + 2 * q + 1 := by
    dsimp [s, lineQuadricInterSize]
    rw [sum_comm]
    calc ∑ x ∈ Q, ∑ y : ZMod n, B x y = ∑ _x ∈ Q, (q + 1) :=
          sum_congr rfl (fun i _ ↦ hrow i)
      _ = (q + 1) * (q + 1) := by rw [sum_const, hQ_card, smul_eq_mul]
      _ = q ^ 2 + 2 * q + 1 := by ring
  have hsum_1 : lineQuadricMultiplicity B Q 1 + 2 * lineQuadricMultiplicity B Q 2 =
      q ^ 2 + 2 * q + 1 := by
    rw [hM 1, hM 2, mul_sum, ← sum_add_distrib, ← hsum_s]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rcases hs_cases j with h | h | h <;> simp [h]
  have hB_sq : ∀ i j : ZMod n, B i j * B i j = B i j := fun i j ↦ by
    rcases h01 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum_sq : (∑ j : ZMod n, s j * s j) = 2 * q ^ 2 + 3 * q + 1 := by
    have hprod : ∀ j : ZMod n, s j * s j = ∑ i₁ ∈ Q, ∑ i₂ ∈ Q, B i₁ j * B i₂ j := fun j ↦ by
      dsimp [s, lineQuadricInterSize]
      rw [sum_mul]
      refine sum_congr rfl (fun i₁ _ ↦ ?_)
      rw [mul_sum]
    simp_rw [hprod]
    rw [sum_comm]
    have hinner : ∀ i₁ ∈ Q, (∑ x : ZMod n, ∑ i₂ ∈ Q, B i₁ x * B i₂ x) = 2 * q + 1 := by
      intro i₁ hi₁
      rw [sum_comm, ← add_sum_erase Q _ hi₁]
      have hdiag : (∑ x : ZMod n, B i₁ x * B i₁ x) = q + 1 := by
        simp_rw [hB_sq]; exact hrow i₁
      have hoff : (∑ i₂ ∈ Q.erase i₁, ∑ x : ZMod n, B i₁ x * B i₂ x) = q := by
        calc ∑ i₂ ∈ Q.erase i₁, ∑ x : ZMod n, B i₁ x * B i₂ x
            = ∑ _i₂ ∈ Q.erase i₁, 1 :=
              sum_congr rfl (fun i₂ hi₂ ↦ hrow_inter i₁ i₂ (mem_erase.mp hi₂).1.symm)
          _ = q := by
              rw [sum_const, smul_eq_mul, mul_one]
              have h1 := card_erase_add_one hi₁
              omega
      rw [hdiag, hoff]
      omega
    calc ∑ x ∈ Q, ∑ y : ZMod n, ∑ i₂ ∈ Q, B x y * B i₂ y
        = (q + 1) * (2 * q + 1) := by rw [sum_congr rfl hinner, sum_const, hQ_card, smul_eq_mul]
      _ = 2 * q ^ 2 + 3 * q + 1 := by ring
  have hsum_2 : lineQuadricMultiplicity B Q 1 + 4 * lineQuadricMultiplicity B Q 2 =
      2 * q ^ 2 + 3 * q + 1 := by
    rw [hM 1, hM 2, mul_sum, ← sum_add_distrib, ← hsum_sq]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rcases hs_cases j with h | h | h <;> simp [h]
  exact ⟨hsum_tot, hsum_1, hsum_2⟩

/-- The number of external (0-secant) lines to a non-degenerate quadric `Q` in a projective plane
of order `q` is $A = (q^2 - q) / 2$ (Theorem IV.3, line 762). -/
theorem lineQuadricMultiplicity_zero {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) :
    lineQuadricMultiplicity B Q 0 = (q ^ 2 - q) / 2 := by
  rcases sum_lineQuadricMultiplicity_eq hQ with ⟨h0, h1, h2⟩
  have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  omega

/-- The number of tangent (1-secant) lines to a non-degenerate quadric `Q` in a projective plane of
order `q` is $B = q + 1$ (Theorem IV.3, line 762). -/
theorem lineQuadricMultiplicity_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) :
    lineQuadricMultiplicity B Q 1 = q + 1 := by
  rcases sum_lineQuadricMultiplicity_eq hQ with ⟨_, h1, h2⟩
  omega

/-- The number of secant (2-point) lines to a non-degenerate quadric `Q` in a projective plane of
order `q` is $C = (q^2 + q) / 2$ (Theorem IV.3, line 762). -/
theorem lineQuadricMultiplicity_two {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) :
    lineQuadricMultiplicity B Q 2 = (q ^ 2 + q) / 2 := by
  rcases sum_lineQuadricMultiplicity_eq hQ with ⟨_, h1, h2⟩
  omega

/-- **Theorem IV.3 (, lines 761–763)**: in a projective plane of order `q`,
the lines intersect any non-degenerate quadric `Q` in sets of sizes `0`, `1`, and `2` with
multiplicities $A = (q^2 - q) / 2$, $B = q + 1$, and $C = (q^2 + q) / 2$, respectively. -/
theorem theorem_intersectthm_multiplicities {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (hQ : IsProjectiveOval q B Q) :
    (∀ j : ZMod n, lineQuadricInterSize B Q j ∈ ({0, 1, 2} : Finset ℕ)) ∧
      lineQuadricMultiplicity B Q 0 = (q ^ 2 - q) / 2 ∧
      lineQuadricMultiplicity B Q 1 = q + 1 ∧
      lineQuadricMultiplicity B Q 2 = (q ^ 2 + q) / 2 :=
  ⟨lineQuadricInterSize_mem_zero_one_two hQ,
   lineQuadricMultiplicity_zero hQ,
   lineQuadricMultiplicity_one hQ,
   lineQuadricMultiplicity_two hQ⟩

/-! #### Theorem IV.2 (Arasu et al.) and $q = 2, 3$ Quadric Incidence Vectors $\mathbf{g}_Q$ -/

/-- The inverse multiplier $r^{-1} \in \mathbb{Z}/(q^2 + q + 1)\mathbb{Z}$ from Theorem IV.2
(lines 711–712): $r^{-1} = q + 1$ when $q$ is even and $r^{-1} = 2$ when $q$ is odd. -/
def arasuInv (q : ℕ) : ZMod (q ^ 2 + q + 1) :=
  if Even q then (q + 1 : ZMod (q ^ 2 + q + 1)) else 2

/-- Definitional unfolding of `arasuInv`. -/
lemma arasuInv_def (q : ℕ) :
    arasuInv q = if Even q then (q + 1 : ZMod (q ^ 2 + q + 1)) else 2 := rfl

/-- When `q` is even, `arasuInv q = q + 1`. -/
@[simp, grind =]
lemma arasuInv_of_even {q : ℕ} (hq : Even q) :
    arasuInv q = (q + 1 : ZMod (q ^ 2 + q + 1)) := by
  simp [arasuInv, hq]

/-- When `q` is odd (`¬ Even q`), `arasuInv q = 2`. -/
@[simp, grind =]
lemma arasuInv_of_not_even {q : ℕ} (hq : ¬ Even q) :
    arasuInv q = (2 : ZMod (q ^ 2 + q + 1)) := by
  simp [arasuInv, hq]

/-- The Arasu quadric point set $Q = r \cdot D = \{r \cdot i \pmod{q^2 + q + 1} \mid i \in D\}$
constructed from the first-column set `D` (Theorem IV.2, lines 711–712). -/
def arasuQuadricSet {n : ℕ} (r : ZMod n) (D : Finset (ZMod n)) : Finset (ZMod n) :=
  D.image (fun i ↦ r * i)

/-- Definitional unfolding of `arasuQuadricSet`. -/
lemma arasuQuadricSet_def {n : ℕ} (r : ZMod n) (D : Finset (ZMod n)) :
    arasuQuadricSet r D = D.image (fun i ↦ r * i) := rfl

/-- When `r * s = 1` in `ZMod n`, multiplication by `r` on `ZMod n` is injective. -/
lemma mul_right_injective_of_mul_eq_one {n : ℕ} {r s : ZMod n} (hrs : r * s = 1) :
    Function.Injective (fun i : ZMod n ↦ r * i) := by
  intro i₁ i₂ h
  dsimp only at h
  calc i₁ = (r * s) * i₁ := by rw [hrs, one_mul]
    _ = s * (r * i₁) := by ring
    _ = s * (r * i₂) := by rw [h]
    _ = (r * s) * i₂ := by ring
    _ = i₂ := by rw [hrs, one_mul]

/-- When `r * s = 1` in `ZMod n`, `x ∈ arasuQuadricSet r D ↔ s * x ∈ D`. -/
lemma mem_arasuQuadricSet_iff {n : ℕ} {r s : ZMod n} (hrs : r * s = 1)
    {D : Finset (ZMod n)} {x : ZMod n} :
    x ∈ arasuQuadricSet r D ↔ s * x ∈ D := by
  rw [arasuQuadricSet, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hsi : s * (r * i) = i := by
      calc s * (r * i) = (r * s) * i := by ring
        _ = i := by rw [hrs, one_mul]
    rwa [hsi]
  · intro hsx
    refine ⟨s * x, hsx, ?_⟩
    calc r * (s * x) = (r * s) * x := by ring
      _ = x := by rw [hrs, one_mul]

/-- When `r * s = 1` in `ZMod n`, `#(arasuQuadricSet r D) = #D`. -/
theorem card_arasuQuadricSet {n : ℕ} {r s : ZMod n} (hrs : r * s = 1) (D : Finset (ZMod n)) :
    #(arasuQuadricSet r D) = #D :=
  card_image_of_injective D (mul_right_injective_of_mul_eq_one hrs)

/-- **Theorem IV.2 incidence-vector rule (lines 711–712)**: when `r * s = 1` in `ZMod n`, the
`(r * i)`-th entry of `quadricIncidenceVec (arasuQuadricSet r D)` equals the `i`-th entry of the
first column of `circulantIncidenceMatrix D`. -/
theorem quadricIncidenceVec_arasuQuadricSet_mul {n : ℕ} {r s : ZMod n} (hrs : r * s = 1)
    (D : Finset (ZMod n)) (i : ZMod n) :
    quadricIncidenceVec (arasuQuadricSet r D) (r * i) =
      circulantIncidenceMatrix D i 0 := by
  have hmem : r * i ∈ arasuQuadricSet r D ↔ i ∈ D := by
    rw [mem_arasuQuadricSet_iff hrs]
    have hsi : s * (r * i) = i := by
      calc s * (r * i) = (r * s) * i := by ring
        _ = i := by rw [hrs, one_mul]
    rw [hsi]
  simp [quadricIncidenceVec, circulantIncidenceMatrix_apply, hmem]

section ArasuQuadricProof

/-- Power `(g ^ i.val) ^ s` lies in `traceKernel E q` iff `s * i ∈ singerTraceSet q g`. -/
lemma pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet
    {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q : ℕ} (hq : 1 < q) {g : Eˣ} (hord : orderOf g = (q - 1) * (q ^ 2 + q + 1))
    (s : ℕ) (i : ZMod (q ^ 2 + q + 1)) :
    ((g ^ i.val : Eˣ) : E) ^ s ∈ traceKernel E q ↔
      (s : ZMod (q ^ 2 + q + 1)) * i ∈ singerTraceSet q g := by
  let m := q ^ 2 + q + 1
  let a := (s * i.val) / m
  have hcast : (s : ZMod m) * i = ((s * i.val : ℕ) : ZMod m) := by simp
  have hval : ((s : ZMod m) * i).val = (s * i.val) % m := by
    rw [hcast, ZMod.val_natCast]
  have hdiv : s * i.val = a * m + ((s : ZMod m) * i).val := by
    rw [hval, mul_comm a m]
    exact (Nat.div_add_mod (s * i.val) m).symm
  have hpow : ((g ^ i.val : Eˣ) : E) ^ s =
      ((g ^ (a * m) : Eˣ) : E) * ((g ^ ((s : ZMod m) * i).val : Eˣ) : E) := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm i.val s, hdiv, pow_add, Units.val_mul]
  have hcK : ((g ^ (a * m) : Eˣ) : E) ∈ traceSubfield E q :=
    (pow_mem_traceSubfield_iff_dvd hq hord (a * m)).mpr (dvd_mul_left m a)
  rw [hpow, mul_mem_traceKernel_iff_of_mem_traceSubfield hcK (Units.ne_zero _),
    mem_traceKernel, mem_singerTraceSet]

private lemma eq_mul_of_forall_mul_mem_traceKernel
    {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Eˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard_m : Fintype.card E = (p ^ k - 1) * m + 1)
    (hcard : Fintype.card E = (p ^ k) ^ 3)
    {W : Finset E} (hW_card : #W = (p ^ k) ^ 2) {v₁ v₂ : E} (hv₁ : v₁ ≠ 0)
    (h1 : ∀ w ∈ W, v₁ * w ∈ traceKernel E (p ^ k))
    (h2 : ∀ w ∈ W, v₂ * w ∈ traceKernel E (p ^ k)) :
    ∃ c ∈ traceSubfield E (p ^ k), v₂ = c * v₁ := by
  set H := traceKernel E (p ^ k)
  have hsub : W.image (v₁ * ·) ⊆ H := by
    rintro y hy
    rcases mem_image.mp hy with ⟨w, hw, rfl⟩
    exact h1 w hw
  have hH_card : #H = (p ^ k) ^ 2 := card_traceKernel p k hq (by nlinarith) hord hcard_m hcard
  have himg : W.image (v₁ * ·) = H :=
    eq_of_subset_of_card_le hsub
      (by rw [card_image_of_injective W (mul_right_injective₀ hv₁), hW_card, hH_card])
  have hall : ∀ h ∈ H, (v₂ * v₁⁻¹) * h ∈ H := by
    intro h hh
    rw [← himg, mem_image] at hh
    rcases hh with ⟨w, hw, rfl⟩
    have heq : (v₂ * v₁⁻¹) * (v₁ * w) = v₂ * w := by
      calc (v₂ * v₁⁻¹) * (v₁ * w) = v₂ * (v₁⁻¹ * (v₁ * w)) := by ring
        _ = v₂ * w := by rw [inv_mul_cancel_left₀ hv₁]
    rw [heq]
    exact h2 w hw
  have hcK := mem_traceSubfield_of_forall_mul_mem_traceKernel p k hq hm hord hcard_m hcard hall
  exact ⟨v₂ * v₁⁻¹, hcK, (inv_mul_cancel_right₀ hv₁ v₂).symm⟩

private lemma not_three_in_arasuQuadric_inter
    {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k : ℕ} (hk : 0 < k) {α : Eˣ}
    (hord : orderOf α = (p ^ k - 1) * ((p ^ k) ^ 2 + p ^ k + 1))
    (hcard : Fintype.card E = (p ^ k) ^ 3)
    {r : ZMod ((p ^ k) ^ 2 + p ^ k + 1)} (hr : r * arasuInv (p ^ k) = 1)
    (j i₁ i₂ i₃ : ZMod ((p ^ k) ^ 2 + p ^ k + 1))
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hi₁Q : i₁ ∈ arasuQuadricSet r (singerTraceSet (p ^ k) α))
    (hi₂Q : i₂ ∈ arasuQuadricSet r (singerTraceSet (p ^ k) α))
    (hi₃Q : i₃ ∈ arasuQuadricSet r (singerTraceSet (p ^ k) α))
    (hi₁D : i₁ - j ∈ singerTraceSet (p ^ k) α)
    (hi₂D : i₂ - j ∈ singerTraceSet (p ^ k) α)
    (hi₃D : i₃ - j ∈ singerTraceSet (p ^ k) α) : False := by
  let K := traceSubfield E (p ^ k)
  let H := traceKernel E (p ^ k)
  have hq : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne'
  have hm_gt1 : 1 < (p ^ k) ^ 2 + p ^ k + 1 := by nlinarith
  have hcard_m : Fintype.card E = (p ^ k - 1) * ((p ^ k) ^ 2 + p ^ k + 1) + 1 := by
    rw [hcard]
    have hq' : 1 < p ^ k := hq
    revert hq'
    generalize p ^ k = q
    intro hq'
    zify [hq'.le]; ring
  let u₁ : E := ((α ^ i₁.val : Eˣ) : E)
  let u₂ : E := ((α ^ i₂.val : Eˣ) : E)
  let u₃ : E := ((α ^ i₃.val : Eˣ) : E)
  let z : E := ((α ^ (-j).val : Eˣ) : E)
  have hu₁0 : u₁ ≠ 0 := Units.ne_zero _
  have hu₂_ne : ∀ c ∈ K, u₂ ≠ c * u₁ := fun _ ↦ orbit_pow_ne_mul_of_ne hq hord hcard_m h12
  have hu₃_ne1 : ∀ c ∈ K, u₃ ≠ c * u₁ := fun _ ↦ orbit_pow_ne_mul_of_ne hq hord hcard_m h13
  have hu₃_ne2 : ∀ c ∈ K, u₃ ≠ c * u₂ := fun _ ↦ orbit_pow_ne_mul_of_ne hq hord hcard_m h23
  have hzu₁ : z * u₁ ∈ H := by
    rw [mul_pow_mem_traceKernel_iff hq hord (-j) i₁, ← sub_eq_add_neg]; exact hi₁D
  have hzu₂ : z * u₂ ∈ H := by
    rw [mul_pow_mem_traceKernel_iff hq hord (-j) i₂, ← sub_eq_add_neg]; exact hi₂D
  have hzu₃ : z * u₃ ∈ H := by
    rw [mul_pow_mem_traceKernel_iff hq hord (-j) i₃, ← sub_eq_add_neg]; exact hi₃D
  set W := (K ×ˢ K).image (fun w : E × E ↦ w.1 * u₁ + w.2 * u₂)
  have hinj_W := injOn_linearComb_traceSubfield p k hu₁0 hu₂_ne
  have hW_card : #W = (p ^ k) ^ 2 := by
    rw [card_image_of_injOn hinj_W, card_product, card_traceSubfield hq hord hcard_m, sq]
  have hW_sub : W.image (z * ·) ⊆ H := by
    rintro y hy
    rcases mem_image.mp hy with ⟨w, hw, rfl⟩
    rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
    rw [mem_product] at hc
    have heq : z * (c₁ * u₁ + c₂ * u₂) = c₁ * (z * u₁) + c₂ * (z * u₂) := by ring
    rw [heq]
    exact add_mem_traceKernel p k
      (mul_mem_traceKernel_of_mem_traceSubfield hc.1 hzu₁)
      (mul_mem_traceKernel_of_mem_traceSubfield hc.2 hzu₂)
  have hH_card : #H = (p ^ k) ^ 2 := card_traceKernel p k hq hm_gt1 hord hcard_m hcard
  have hW_img : W.image (z * ·) = H :=
    eq_of_subset_of_card_le hW_sub
      (by
        rw [card_image_of_injective W (mul_right_injective₀ (Units.ne_zero _)),
          hW_card, hH_card])
  have hu₃_W : u₃ ∈ W := by
    have hmem : z * u₃ ∈ W.image (z * ·) := hW_img.symm ▸ hzu₃
    rcases mem_image.mp hmem with ⟨w, hw, hwz⟩
    exact (mul_right_injective₀ (Units.ne_zero _) hwz) ▸ hw
  rcases mem_image.mp hu₃_W with ⟨⟨a, b⟩, hab, hu₃_eq⟩
  rw [mem_product] at hab
  rcases hab with ⟨haK, hbK⟩
  dsimp at hu₃_eq
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hu₃_eq
    exact hu₃_ne2 b hbK hu₃_eq.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at hu₃_eq
    exact hu₃_ne1 a haK hu₃_eq.symm
  by_cases heven : Even (p ^ k)
  · have hp2 : p = 2 := by
      have heven_p : Even p := (Nat.even_pow' hk.ne').mp heven
      exact (Fact.out : p.Prime).even_iff.mp heven_p
    have hchar2 : ∀ x : E, x + x = 0 := by
      intro x
      have h20 : (2 : E) = 0 := by
        rw [← Nat.cast_two, CharP.cast_eq_zero_iff E p 2, hp2]
      calc x + x = (2 : E) * x := (two_mul x).symm
        _ = 0 := by rw [h20, zero_mul]
    have hInv : arasuInv (p ^ k) = ((p ^ k + 1 : ℕ) : ZMod ((p ^ k) ^ 2 + p ^ k + 1)) := by
      rw [arasuInv_of_even heven]; push_cast; rfl
    have hu₁_s : u₁ ^ (p ^ k + 1) ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord (p ^ k + 1) i₁, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₁Q
    have hu₂_s : u₂ ^ (p ^ k + 1) ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord (p ^ k + 1) i₂, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₂Q
    have hu₃_s : u₃ ^ (p ^ k + 1) ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord (p ^ k + 1) i₃, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₃Q
    have hexpand : ∀ c₁ ∈ K, ∀ c₂ ∈ K,
        (c₁ * u₁ + c₂ * u₂) ^ (p ^ k + 1) =
          c₁ ^ 2 * u₁ ^ (p ^ k + 1) + c₂ ^ 2 * u₂ ^ (p ^ k + 1) +
            (c₁ * c₂) * (u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k)) := by
      intro c₁ hc₁ c₂ hc₂
      have hc₁q : c₁ ^ (p ^ k) = c₁ := mem_traceSubfield.mp hc₁
      have hc₂q : c₂ ^ (p ^ k) = c₂ := mem_traceSubfield.mp hc₂
      calc (c₁ * u₁ + c₂ * u₂) ^ (p ^ k + 1)
          = (c₁ * u₁ + c₂ * u₂) ^ (p ^ k) * (c₁ * u₁ + c₂ * u₂) := by rw [pow_succ]
        _ = (c₁ ^ (p ^ k) * u₁ ^ (p ^ k) + c₂ ^ (p ^ k) * u₂ ^ (p ^ k)) *
              (c₁ * u₁ + c₂ * u₂) := by
              rw [add_pow_char_pow, mul_pow, mul_pow]
        _ = (c₁ * u₁ ^ (p ^ k) + c₂ * u₂ ^ (p ^ k)) * (c₁ * u₁ + c₂ * u₂) := by rw [hc₁q, hc₂q]
        _ = c₁ ^ 2 * u₁ ^ (p ^ k + 1) + c₂ ^ 2 * u₂ ^ (p ^ k + 1) +
              (c₁ * c₂) * (u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k)) := by
              simp only [pow_succ]; ring
    have hcross_ab : (a * b) * (u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k)) ∈ H := by
      have ha2K : a ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield haK haK
      have hb2K : b ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield hbK hbK
      have hsum : a ^ 2 * u₁ ^ (p ^ k + 1) + b ^ 2 * u₂ ^ (p ^ k + 1) ∈ H :=
        add_mem_traceKernel p k
          (mul_mem_traceKernel_of_mem_traceSubfield ha2K hu₁_s)
          (mul_mem_traceKernel_of_mem_traceSubfield hb2K hu₂_s)
      have hdiff := sub_mem_traceKernel p k (hu₃_eq ▸ hu₃_s) hsum
      have heq : (a * u₁ + b * u₂) ^ (p ^ k + 1) -
            (a ^ 2 * u₁ ^ (p ^ k + 1) + b ^ 2 * u₂ ^ (p ^ k + 1)) =
          (a * b) * (u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k)) := by
        rw [hexpand a haK b hbK]; ring
      rwa [heq] at hdiff
    have hcross : u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k) ∈ H :=
      (mul_mem_traceKernel_iff_of_mem_traceSubfield
        (mul_mem_traceSubfield haK hbK) (mul_ne_zero ha0 hb0)).mp hcross_ab
    have hW_pow : ∀ w ∈ W, w ^ (p ^ k + 1) ∈ H := by
      rintro w hw
      rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
      rw [mem_product] at hc
      rw [hexpand c₁ hc.1 c₂ hc.2]
      have hc₁2K : c₁ ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield hc.1 hc.1
      have hc₂2K : c₂ ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield hc.2 hc.2
      exact add_mem_traceKernel p k
        (add_mem_traceKernel p k
          (mul_mem_traceKernel_of_mem_traceSubfield hc₁2K hu₁_s)
          (mul_mem_traceKernel_of_mem_traceSubfield hc₂2K hu₂_s))
        (mul_mem_traceKernel_of_mem_traceSubfield (mul_mem_traceSubfield hc.1 hc.2) hcross)
    have hWK_zero : ∀ w ∈ W, w ∈ K → w = 0 := by
      intro w hw hwK
      have hwq : w ^ (p ^ k) = w := mem_traceSubfield.mp hwK
      have hw_pow : w ^ (p ^ k + 1) = w ^ 2 := by rw [pow_succ, hwq, sq]
      have hw2_K : w ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield hwK hwK
      have hw2_H : w ^ 2 ∈ H := hw_pow ▸ hW_pow w hw
      have htr : galoisTrace (p ^ k) (w ^ 2) = w ^ 2 := by
        have h1 : (w ^ 2) ^ (p ^ k) = w ^ 2 := mem_traceSubfield.mp hw2_K
        have h2 : (w ^ 2) ^ ((p ^ k) ^ 2) = w ^ 2 := by rw [sq (p ^ k), pow_mul, h1, h1]
        rw [galoisTrace_def, h1, h2, hchar2 (w ^ 2), zero_add]
      have h0 : w ^ 2 = 0 := by
        rw [← htr]
        exact mem_traceKernel.mp hw2_H
      exact sq_eq_zero_iff.mp h0
    let f : E → E := fun x ↦ x ^ (p ^ k) + x ^ ((p ^ k) ^ 2)
    have hf_zero_iff : ∀ x : E, f x = 0 ↔ x ∈ K := by
      intro x
      dsimp [f]
      rw [mem_traceSubfield]
      constructor
      · intro hfx
        have h1 : x ^ ((p ^ k) ^ 2) = x ^ (p ^ k) := by
          calc x ^ ((p ^ k) ^ 2) = (x ^ (p ^ k) + x ^ (p ^ k)) + x ^ ((p ^ k) ^ 2) := by
                rw [hchar2, zero_add]
            _ = x ^ (p ^ k) + (x ^ (p ^ k) + x ^ ((p ^ k) ^ 2)) := by ring
            _ = x ^ (p ^ k) := by rw [hfx, add_zero]
        have hx_q3 : x ^ ((p ^ k) ^ 3) = x := hcard ▸ FiniteField.pow_card x
        have h2 : (x ^ ((p ^ k) ^ 2)) ^ (p ^ k) = x := by
          have hq3 : (p ^ k) ^ 2 * p ^ k = (p ^ k) ^ 3 := by ring
          rw [← pow_mul, hq3, hx_q3]
        have h3 : (x ^ (p ^ k)) ^ (p ^ k) = x ^ ((p ^ k) ^ 2) := by rw [← pow_mul, ← sq]
        calc x ^ (p ^ k) = (x ^ (p ^ k)) ^ (p ^ k) := by rw [h3, h1]
          _ = (x ^ ((p ^ k) ^ 2)) ^ (p ^ k) := by rw [h1]
          _ = x := h2
      · intro hxq
        have hxq2 : x ^ ((p ^ k) ^ 2) = x := by rw [sq, pow_mul, hxq, hxq]
        rw [hxq, hxq2]
        exact hchar2 x
    have hf_mem_H : ∀ x y : E, f x * y ∈ H ↔ x ^ (p ^ k) * y + x * y ^ (p ^ k) ∈ H := by
      intro x y
      have hy_q3 : y ^ ((p ^ k) ^ 3) = y := hcard ▸ FiniteField.pow_card y
      have hpow_eq : (x * y ^ (p ^ k)) ^ ((p ^ k) ^ 2) = x ^ ((p ^ k) ^ 2) * y := by
        rw [mul_pow, ← pow_mul y (p ^ k) ((p ^ k) ^ 2)]
        have hq3 : p ^ k * (p ^ k) ^ 2 = (p ^ k) ^ 3 := by ring
        rw [hq3, hy_q3]
      have hxy_q3 : (x * y ^ (p ^ k)) ^ ((p ^ k) ^ 3) = x * y ^ (p ^ k) :=
        hcard ▸ FiniteField.pow_card (x * y ^ (p ^ k))
      have hxy_q4 : ((x * y ^ (p ^ k)) ^ (p ^ k)) ^ ((p ^ k) ^ 3) = (x * y ^ (p ^ k)) ^ (p ^ k) :=
        hcard ▸ FiniteField.pow_card ((x * y ^ (p ^ k)) ^ (p ^ k))
      have htr_eq : galoisTrace (p ^ k) (x ^ ((p ^ k) ^ 2) * y) =
          galoisTrace (p ^ k) (x * y ^ (p ^ k)) := by
        rw [← hpow_eq, sq, pow_mul, galoisTrace_pow_q hxy_q4, galoisTrace_pow_q hxy_q3]
      dsimp [f]
      rw [mem_traceKernel, mem_traceKernel, add_mul, galoisTrace_add p k, galoisTrace_add p k,
        htr_eq]
    have hfu₁_u₁ : f u₁ * u₁ ∈ H := by
      rw [hf_mem_H, mul_comm u₁ (u₁ ^ (p ^ k)), hchar2 (u₁ ^ (p ^ k) * u₁)]
      exact zero_mem_traceKernel (by omega)
    have hfu₁_u₂ : f u₁ * u₂ ∈ H := (hf_mem_H u₁ u₂).mpr hcross
    have hfu₂_u₁ : f u₂ * u₁ ∈ H := by
      have heq : u₂ ^ (p ^ k) * u₁ + u₂ * u₁ ^ (p ^ k) =
          u₁ ^ (p ^ k) * u₂ + u₁ * u₂ ^ (p ^ k) := by ring
      rw [hf_mem_H, heq]
      exact hcross
    have hfu₂_u₂ : f u₂ * u₂ ∈ H := by
      rw [hf_mem_H, mul_comm u₂ (u₂ ^ (p ^ k)), hchar2 (u₂ ^ (p ^ k) * u₂)]
      exact zero_mem_traceKernel (by omega)
    have hfu₁_W : ∀ w ∈ W, f u₁ * w ∈ H := by
      rintro w hw
      rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
      rw [mem_product] at hc
      have heq : f u₁ * (c₁ * u₁ + c₂ * u₂) = c₁ * (f u₁ * u₁) + c₂ * (f u₁ * u₂) := by ring
      rw [heq]
      exact add_mem_traceKernel p k
        (mul_mem_traceKernel_of_mem_traceSubfield hc.1 hfu₁_u₁)
        (mul_mem_traceKernel_of_mem_traceSubfield hc.2 hfu₁_u₂)
    have hfu₂_W : ∀ w ∈ W, f u₂ * w ∈ H := by
      rintro w hw
      rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
      rw [mem_product] at hc
      have heq : f u₂ * (c₁ * u₁ + c₂ * u₂) = c₁ * (f u₂ * u₁) + c₂ * (f u₂ * u₂) := by ring
      rw [heq]
      exact add_mem_traceKernel p k
        (mul_mem_traceKernel_of_mem_traceSubfield hc.1 hfu₂_u₁)
        (mul_mem_traceKernel_of_mem_traceSubfield hc.2 hfu₂_u₂)
    have hu₁_W : u₁ ∈ W :=
      mem_image.mpr
        ⟨(1, 0), mem_product.mpr ⟨one_mem_traceSubfield, zero_mem_traceSubfield (by omega)⟩,
          by ring⟩
    have hfu₁0 : f u₁ ≠ 0 := fun h0 ↦ hu₁0 (hWK_zero u₁ hu₁_W ((hf_zero_iff u₁).mp h0))
    rcases eq_mul_of_forall_mul_mem_traceKernel p k hq rfl hord hcard_m hcard hW_card
      hfu₁0 hfu₁_W hfu₂_W with ⟨c, hcK, hfc⟩
    have hdiff_W : (-c) * u₁ + 1 * u₂ ∈ W :=
      mem_image.mpr
        ⟨(-c, 1), mem_product.mpr ⟨neg_mem_traceSubfield p k hcK, one_mem_traceSubfield⟩, rfl⟩
    have hsq : (p ^ k) ^ 2 = p ^ (k * 2) := (pow_mul p k 2).symm
    have hf_diff : f ((-c) * u₁ + 1 * u₂) = 0 := by
      have hneg_c : (-c) ^ (p ^ k) = -c := mem_traceSubfield.mp (neg_mem_traceSubfield p k hcK)
      have hneg_c2 : (-c) ^ ((p ^ k) ^ 2) = -c := by rw [sq, pow_mul, hneg_c, hneg_c]
      dsimp [f] at hfc ⊢
      rw [one_mul, hsq, add_pow_char_pow, add_pow_char_pow, ← hsq,
        mul_pow, mul_pow, hneg_c, hneg_c2]
      calc -c * u₁ ^ (p ^ k) + u₂ ^ (p ^ k) + (-c * u₁ ^ ((p ^ k) ^ 2) + u₂ ^ ((p ^ k) ^ 2))
          = (u₂ ^ (p ^ k) + u₂ ^ ((p ^ k) ^ 2)) -
              c * (u₁ ^ (p ^ k) + u₁ ^ ((p ^ k) ^ 2)) := by ring
        _ = 0 := by rw [hfc, sub_self]
    have h0 := hWK_zero ((-c) * u₁ + 1 * u₂) hdiff_W ((hf_zero_iff _).mp hf_diff)
    have hu₂_eq : u₂ = c * u₁ := by linear_combination h0
    exact hu₂_ne c hcK hu₂_eq
  · have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact heven ((Nat.even_pow' hk.ne').mpr even_two)
    have h20 : (2 : E) ≠ 0 := by
      rw [← Nat.cast_two, ne_eq, CharP.cast_eq_zero_iff E p 2]
      intro hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | hp2
      · exact (Fact.out : p.Prime).ne_one hp1
      · exact hp_ne2 hp2
    have h2K : (2 : E) ∈ K := by
      have h2_eq : (2 : E) = 1 + 1 := one_add_one_eq_two.symm
      rw [h2_eq]
      exact add_mem_traceSubfield p k one_mem_traceSubfield one_mem_traceSubfield
    have hInv : arasuInv (p ^ k) = ((2 : ℕ) : ZMod ((p ^ k) ^ 2 + p ^ k + 1)) := by
      rw [arasuInv_of_not_even heven, Nat.cast_two]
    have hu₁_s : u₁ ^ 2 ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord 2 i₁, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₁Q
    have hu₂_s : u₂ ^ 2 ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord 2 i₂, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₂Q
    have hu₃_s : u₃ ^ 2 ∈ H := by
      rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet hq hord 2 i₃, ← hInv]
      exact (mem_arasuQuadricSet_iff hr).mp hi₃Q
    have hcross_2ab : (2 * a * b) * (u₁ * u₂) ∈ H := by
      have ha2K : a ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield haK haK
      have hb2K : b ^ 2 ∈ K := by rw [sq]; exact mul_mem_traceSubfield hbK hbK
      have hsum : a ^ 2 * u₁ ^ 2 + b ^ 2 * u₂ ^ 2 ∈ H :=
        add_mem_traceKernel p k
          (mul_mem_traceKernel_of_mem_traceSubfield ha2K hu₁_s)
          (mul_mem_traceKernel_of_mem_traceSubfield hb2K hu₂_s)
      have hdiff := sub_mem_traceKernel p k (hu₃_eq ▸ hu₃_s) hsum
      have heq : (a * u₁ + b * u₂) ^ 2 - (a ^ 2 * u₁ ^ 2 + b ^ 2 * u₂ ^ 2) =
          (2 * a * b) * (u₁ * u₂) := by ring
      rwa [heq] at hdiff
    have hu₁u₂ : u₁ * u₂ ∈ H :=
      (mul_mem_traceKernel_iff_of_mem_traceSubfield
        (mul_mem_traceSubfield (mul_mem_traceSubfield h2K haK) hbK)
        (mul_ne_zero (mul_ne_zero h20 ha0) hb0)).mp hcross_2ab
    have hu₁_W : ∀ w ∈ W, u₁ * w ∈ H := by
      rintro w hw
      rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
      rw [mem_product] at hc
      have heq : u₁ * (c₁ * u₁ + c₂ * u₂) = c₁ * u₁ ^ 2 + c₂ * (u₁ * u₂) := by ring
      rw [heq]
      exact add_mem_traceKernel p k
        (mul_mem_traceKernel_of_mem_traceSubfield hc.1 hu₁_s)
        (mul_mem_traceKernel_of_mem_traceSubfield hc.2 hu₁u₂)
    have hu₂_W : ∀ w ∈ W, u₂ * w ∈ H := by
      rintro w hw
      rcases mem_image.mp hw with ⟨⟨c₁, c₂⟩, hc, rfl⟩
      rw [mem_product] at hc
      have heq : u₂ * (c₁ * u₁ + c₂ * u₂) = c₁ * (u₁ * u₂) + c₂ * u₂ ^ 2 := by ring
      rw [heq]
      exact add_mem_traceKernel p k
        (mul_mem_traceKernel_of_mem_traceSubfield hc.1 hu₁u₂)
        (mul_mem_traceKernel_of_mem_traceSubfield hc.2 hu₂_s)
    rcases eq_mul_of_forall_mul_mem_traceKernel p k hq rfl hord hcard_m hcard hW_card
      hu₁0 hu₁_W hu₂_W with ⟨c, hcK, hu₂_eq⟩
    exact hu₂_ne c hcK hu₂_eq

/-- **Theorem IV.2 (Arasu et al., lines 711–712)**: for any prime power `q = p ^ k` (`p` prime,
`0 < k`), finite field `E` of cardinality `q ^ 3` in characteristic `p`, primitive generator
`α : Eˣ` of order `(q - 1) * (q ^ 2 + q + 1)`, and `r : ZMod (q ^ 2 + q + 1)` satisfying
`r * arasuInv q = 1` (i.e. $r^{-1} = q + 1$ when $q$ is even and $r^{-1} = 2$ when $q$ is odd),
the point set `arasuQuadricSet r (singerTraceSet q α)` is a non-degenerate projective quadric
(oval) in the projective plane defined by `singerTraceIncidenceMatrix q α`. -/
theorem arasu_quadric_isProjectiveOval {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (p : ℕ) [Fact p.Prime] [CharP E p] {k q : ℕ} (hk : 0 < k) (hq_eq : q = p ^ k) {α : Eˣ}
    (hord : orderOf α = (q - 1) * (q ^ 2 + q + 1))
    (hcard : Fintype.card E = q ^ 3)
    {r : ZMod (q ^ 2 + q + 1)} (hr : r * arasuInv q = 1) :
    IsProjectiveOval q (singerTraceIncidenceMatrix q α)
      (arasuQuadricSet r (singerTraceSet q α)) := by
  subst hq_eq
  set D := singerTraceSet (p ^ k) α
  set Q := arasuQuadricSet r D
  refine ⟨(singer_theorem_circulant_incidenceMatrix p hk rfl hord hcard).2.1, ?_, ?_⟩
  · rw [card_arasuQuadricSet hr, card_singerTraceSet p hk rfl hord hcard]
  · intro j
    have hsum : (∑ i ∈ Q, singerTraceIncidenceMatrix (p ^ k) α i j) =
        #(Q.filter (fun i ↦ i - j ∈ D)) := by
      rw [singerTraceIncidenceMatrix_def]
      simp only [circulantIncidenceMatrix_apply, sum_boole, Nat.cast_id]
      rfl
    rw [hsum]
    by_contra! hgt
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hscard
    have hi₁ : i₁ ∈ Q.filter (fun i ↦ i - j ∈ D) := hs (by simp)
    have hi₂ : i₂ ∈ Q.filter (fun i ↦ i - j ∈ D) := hs (by simp)
    have hi₃ : i₃ ∈ Q.filter (fun i ↦ i - j ∈ D) := hs (by simp)
    rw [mem_filter] at hi₁ hi₂ hi₃
    exact not_three_in_arasuQuadric_inter p hk hord hcard hr j i₁ i₂ i₃ h12 h13 h23
      hi₁.1 hi₂.1 hi₃.1 hi₁.2 hi₂.2 hi₃.2

end ArasuQuadricProof

/-! #### Concrete Quadric Incidence Vectors $\mathbf{g}_Q$ for $q = 2$ (Fano) and $q = 3$
($\mathbf{I}_{13}$) -/

/-- For $q = 2$, $r^{-1} = \mathrm{arasuInv}\ 2 = 2 + 1 = 3$ and $r = 3^{-1} = 5 \in
\mathrm{ZMod}\ 7$ (Section IV.C, line 715). -/
theorem arasu_fano_multiplier_inv : (5 : ZMod 7) * arasuInv 2 = 1 := by decide

/-- The non-degenerate quadric point set $Q = 5 \cdot \{1, 2, 4\} = \{3, 5, 6\} \subseteq
\mathrm{ZMod}\ 7$ in the Fano plane $P(\mathbb{F}_2^3)$ (Section IV.C, line 715). -/
def fanoQuadricSet : Finset (ZMod 7) :=
  arasuQuadricSet 5 fanoFirstColSet

/-- Definitional unfolding of `fanoQuadricSet`. -/
lemma fanoQuadricSet_def : fanoQuadricSet = arasuQuadricSet 5 fanoFirstColSet := rfl

/-- Explicit evaluation `fanoQuadricSet = {3, 5, 6}`. -/
theorem fanoQuadricSet_eq : fanoQuadricSet = ({3, 5, 6} : Finset (ZMod 7)) := by decide

/-- The quadric incidence vector $\mathbf{g}_Q$ for $q = 2$ is `[0, 0, 0, 1, 0, 1, 1]^T`, matching
line 715 verbatim. -/
theorem fanoQuadricVec_table :
    List.ofFn (fun i : Fin 7 ↦ quadricIncidenceVec fanoQuadricSet (i.val : ZMod 7)) =
      [0, 0, 0, 1, 0, 1, 1] := by decide

/-- `fanoQuadricSet` is a non-degenerate projective quadric (oval) in the Fano plane of order
$q = 2$. -/
theorem isProjectiveOval_fanoQuadricSet :
    IsProjectiveOval 2 fanoIncidenceMatrix fanoQuadricSet := by
  refine ⟨isProjectivePlaneIncidenceMatrix_fanoIncidenceMatrix, by decide, ?_⟩
  decide

/-- For $q = 2$, the lines of the Fano plane intersect `fanoQuadricSet` in sizes $0, 1, 2$ with
multiplicities $A = 1, B = 3, C = 3$ (Theorem IV.3 specialized to $q = 2$). -/
theorem fanoQuadricSet_multiplicities :
    lineQuadricMultiplicity fanoIncidenceMatrix fanoQuadricSet 0 = 1 ∧
      lineQuadricMultiplicity fanoIncidenceMatrix fanoQuadricSet 1 = 3 ∧
      lineQuadricMultiplicity fanoIncidenceMatrix fanoQuadricSet 2 = 3 := by decide

/-- For $q = 3$, $r^{-1} = \mathrm{arasuInv}\ 3 = 2$ and $r = 2^{-1} = 7 \in \mathrm{ZMod}\ 13$
(Section IV.C, line 732). -/
theorem arasu_i13_multiplier_inv : (7 : ZMod 13) * arasuInv 3 = 1 := by decide

/-- The non-degenerate quadric point set
$Q = 7 \cdot \{0, 1, 3, 9\} = \{0, 7, 8, 11\} \subseteq \mathrm{ZMod}\ 13$ in $P(\mathbb{F}_3^3)$
(Section IV.C, line 732). -/
def i13QuadricSet : Finset (ZMod 13) :=
  arasuQuadricSet 7 i13FirstColSet

/-- Definitional unfolding of `i13QuadricSet`. -/
lemma i13QuadricSet_def : i13QuadricSet = arasuQuadricSet 7 i13FirstColSet := rfl

/-- Explicit evaluation `i13QuadricSet = {0, 7, 8, 11}`. -/
theorem i13QuadricSet_eq : i13QuadricSet = ({0, 7, 8, 11} : Finset (ZMod 13)) := by decide

/-- The quadric incidence vector $\mathbf{g}_Q$ for $q = 3$ is
`[1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0]^T`, matching line 732 verbatim. -/
theorem i13QuadricVec_table :
    List.ofFn (fun i : Fin 13 ↦ quadricIncidenceVec i13QuadricSet (i.val : ZMod 13)) =
      [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0] := by decide

/-- `i13QuadricSet` is a non-degenerate projective quadric (oval) in $P(\mathbb{F}_3^3)$ of order
$q = 3$ (derived from Theorem IV.2 applied to `F27` and `f27AlphaUnit`). -/
theorem isProjectiveOval_i13QuadricSet :
    IsProjectiveOval 3 i13IncidenceMatrix i13QuadricSet := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← singerTraceIncidenceMatrix_f27_eq_i13IncidenceMatrix, i13QuadricSet_def,
    ← singerTraceSet_f27_eq_i13FirstColSet]
  exact arasu_quadric_isProjectiveOval 3 Nat.zero_lt_one (pow_one 3).symm
    orderOf_f27AlphaUnit card_f27 arasu_i13_multiplier_inv

/-- For $q = 3$, the lines of $P(\mathbb{F}_3^3)$ intersect `i13QuadricSet` in sizes $0, 1, 2$ with
multiplicities $A = 3, B = 4, C = 6$ (Theorem IV.3 specialized to $q = 3$). -/
theorem i13QuadricSet_multiplicities :
    lineQuadricMultiplicity i13IncidenceMatrix i13QuadricSet 0 = 3 ∧
      lineQuadricMultiplicity i13IncidenceMatrix i13QuadricSet 1 = 4 ∧
      lineQuadricMultiplicity i13IncidenceMatrix i13QuadricSet 2 = 6 := by
  have h := theorem_intersectthm_multiplicities isProjectiveOval_i13QuadricSet
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end Papers.arxiv_2201_00204
