module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11308.MainResults

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Section 2 Case Equations, Syllable-Count Bound, and Concrete Group Quandle Benchmarks

This module formalizes the explicit algebraic identities for Cases 2.2, 3.1, 3.2, 4.1, and 4.2 in
Section 2 of Markhinina--Nasybullov (`arXiv:2204.11308v1`), proves the reduced $c$-syllable
subadditivity upper bound and the negative Case 4.2 non-quandle
theorems, and records concrete non-abelian (`Equiv.Perm (Fin 4)`) and abelian (`ZMod 5`) right- and
left-quandle (`Quandle.RightQuandle`, `Quandle.RightShelf.Left`, `Quandle.RightQuandle.AddCore`)
and Yang--Baxter benchmarks, formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2204_11308.case22_left1`, `Papers.arxiv_2204_11308.case22_right1`,
  `Papers.arxiv_2204_11308.case221_right_distrib`, `Papers.arxiv_2204_11308.case222_left2`,
  `Papers.arxiv_2204_11308.case222_right2`, `Papers.arxiv_2204_11308.case222_not_isQuandleOp`:
  Case 2.2 ($w = z^s$) algebraic evaluations and failure of right self-distributivity when
  $\varepsilon = -1$.
- `Papers.arxiv_2204_11308.case31_left3`, `Papers.arxiv_2204_11308.case31_right3`,
  `Papers.arxiv_2204_11308.case311_equality2_iff`,
  `Papers.arxiv_2204_11308.case312_equality22_iff`,
  `Papers.arxiv_2204_11308.case3121_eq_iff`,
  `Papers.arxiv_2204_11308.case32_left33`, `Papers.arxiv_2204_11308.case32_right33`,
  `Papers.arxiv_2204_11308.case321_longerthing_iff`,
  `Papers.arxiv_2204_11308.case322_anotherlong_iff`: Case 3.1 and Case 3.2 equations.
- `Papers.arxiv_2204_11308.case41_left7`, `Papers.arxiv_2204_11308.case41_right7`,
  `Papers.arxiv_2204_11308.case411_q2_eq_one_iff`,
  `Papers.arxiv_2204_11308.case412_q2_eq_one_iff`,
  `Papers.arxiv_2204_11308.case42_generalbigguy`,
  `Papers.arxiv_2204_11308.case42_leftpartevaluation`,
  `Papers.arxiv_2204_11308.case42_rightpartevaluation`,
  `Papers.arxiv_2204_11308.zSyllableCount_case42_left_le`,
  `Papers.arxiv_2204_11308.case42_not_right_distrib_freeGroup`,
  `Papers.arxiv_2204_11308.case42_not_isQuandleOp`: Case 4.1 and Case 4.2 equations, the
  $c$-syllable upper bound $|(a *_{W, c} b) *_{W, c} d|_c \le |W(a, b, c)|_c + 4$, and the
  negative Case 4.2 non-quandle theorems for $w = z^{s_1} y^q z^{s_2}$ ($s_1, q, s_2 \ne 0$).
- `Papers.arxiv_2204_11308.takasaki_zmod5_example`,
  `Papers.arxiv_2204_11308.repaired_families_perm_fin4_benchmark`,
  `Papers.arxiv_2204_11308.case222_perm_fin4_counterexample`: concrete `Quandle.RightQuandle`,
  `Quandle.RightShelf.Left`, `Quandle.RightQuandle.AddCore`, YBE, and negative `(q3)` benchmarks on
  `ZMod 5` and `Equiv.Perm (Fin 4)`.

## Source correspondence

`main.tex`:
- Section 1, Takasaki and group quandles (line 65): `takasaki_zmod5_example`.
- Section 2, Case 2.2 (, , , ,
  lines 144--169): `case22_left1`, `case22_right1`, `case221_right_distrib`, `case222_left2`,
  `case222_right2`, `case222_not_isQuandleOp`, `case222_perm_fin4_counterexample`.
- Section 2, Case 3 (, , ,
  , , , ,
  , lines 173--229): `case31_left3` through `case322_anotherlong_iff`.
- Section 2, Case 4 (, , , ,
  , , ,
  , , ,
  , lines 233--325): `case41_left7` through
  `case42_not_isQuandleOp`.
- Section 2, Case 5 dual witness (`w = (z y)^2`): `repaired_families_perm_fin4_benchmark`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_11308

/-! ### Section 1: Case 2.2 ($w = z^s$) Algebraic Identities (--) -/

private theorem verbalOp₁_case22 {G : Type*} [Group G] (ε s : ℤ) (c a b : G) :
    verbalOp₁ (generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)) c a b =
      b * c ^ (-s) * b ^ (-ε) * a ^ ε * c ^ s := by
  simp only [verbalOp₁_generalWord, verbalOp₀_zpow, verbalOp₀_of_one, zpow_neg, mul_assoc]

/-- Left-hand evaluation for Case 2.2 (`main.tex` , line 149). -/
theorem case22_left1 {G : Type*} [Group G] (ε s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d * c ^ (-s) * d ^ (-ε) * (b * c ^ (-s) * b ^ (-ε) * a ^ ε * c ^ s) ^ ε * c ^ s := by
  simp only [verbalOp₁_case22]

/-- Right-hand evaluation for Case 2.2 (`main.tex` , line 153). -/
theorem case22_right1 {G : Type*} [Group G] (ε s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      (d * c ^ (-s) * d ^ (-ε) * b ^ ε * c ^ s) * c ^ (-s) *
        (d * c ^ (-s) * d ^ (-ε) * b ^ ε * c ^ s) ^ (-ε) *
        (d * c ^ (-s) * d ^ (-ε) * a ^ ε * c ^ s) ^ ε * c ^ s := by
  simp only [verbalOp₁_case22]

/-- Case 2.2.1 (`main.tex`, lines 156--160): when $\varepsilon = 1$, both sides of right
self-distributivity reduce identically to $d c^{-s} d^{-1} b c^{-s} b^{-1} a c^{2s}$. -/
theorem case221_right_distrib {G : Type*} [Group G] (s : ℤ) (c a b d : G) :
    let W := generalWord 1 ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d * c ^ (-s) * d⁻¹ * b * c ^ (-s) * b⁻¹ * a * c ^ (2 * s) ∧
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      d * c ^ (-s) * d⁻¹ * b * c ^ (-s) * b⁻¹ * a * c ^ (2 * s) := by
  refine ⟨?_, ?_⟩
  · simp only [verbalOp₁_case22, zpow_neg, zpow_one, two_mul, zpow_add]; group
  · simp only [verbalOp₁_case22, zpow_neg, zpow_one, two_mul, zpow_add]; group

/-- Case 2.2.2 left-hand expansion at $\varepsilon = -1$ (`main.tex` , line 163). -/
theorem case222_left2 {G : Type*} [Group G] (s : ℤ) (c a b d : G) :
    let W := generalWord (-1) ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d * c ^ (-s) * d * c ^ (-s) * a * b⁻¹ * c ^ s * b⁻¹ * c ^ s := by
  simp only [verbalOp₁_case22, neg_neg, zpow_one, zpow_neg]
  group

/-- Case 2.2.2 right-hand expansion at $\varepsilon = -1$ (`main.tex` ,
line 165). -/
theorem case222_right2 {G : Type*} [Group G] (s : ℤ) (c a b d : G) :
    let W := generalWord (-1) ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      d * c ^ (-s) * d * b⁻¹ * d * c ^ (-s) * d * b⁻¹ * a * d⁻¹ * c ^ s * d⁻¹ * c ^ s := by
  simp only [verbalOp₁_case22, neg_neg, zpow_one, zpow_neg]
  group

/-- Case 2.2.2 negative result (`main.tex`, lines 167--169): for every nonzero $s \in \mathbb{Z}$,
the word $W = y z^{-s} y x^{-1} z^s$ never produces a universal quandle. -/
theorem case222_not_isQuandleOp.{u} {s : ℤ} (hs : s ≠ 0) :
    ¬ ∀ (G : Type u) [Group G] (c : G),
      IsQuandleOp (verbalOp₁ (generalWord (-1) ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)) c) := by
  intro h
  let xProj : FreeGroup (Fin 3) →* Multiplicative ℤ :=
    FreeGroup.lift ![Multiplicative.ofAdd 1, 1, 1]
  have hxX : xProj (genX 1) = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
  have hxY : xProj (genY 1) = 1 := FreeGroup.lift_apply_of
  have hxZ : xProj genZ = 1 := FreeGroup.lift_apply_of
  have hxL : xProj (generalWord (-1) ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s)) =
      Multiplicative.ofAdd (-1) := by
    simp [generalWord_def, hxY, hxX]
  rcases theorem2_repaired_forward.{u} _ h with
    h1 | ⟨t, h2⟩ | ⟨t, h3⟩ | ⟨t, k, _, h4⟩ | ⟨t, k, _, h5⟩ | ⟨t, h6⟩
  · let b : FreeGroup (Fin 2) := FreeGroup.of 0
    let c : FreeGroup (Fin 2) := FreeGroup.of 1
    have hev := congrArg (fun W ↦ verbalOp₁ W c 1 b) h1
    rw [verbalOp₁_case22, verbalOp₁_def] at hev
    simp only [map_mul, map_inv, genY_def, genX_def, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, zpow_one, one_zpow, mul_one,
      inv_one] at hev
    have hcomm : c ^ s * b = b * c ^ s := calc
      c ^ s * b = c ^ s * (b⁻¹ * (b * b)) := by group
      _ = c ^ s * (b⁻¹ * (b * c ^ (-s) * b * c ^ s)) := by rw [← hev]
      _ = b * c ^ s := by group
    let ι : Unit → Fin 2 := fun _ ↦ 0
    have hL : c ^ s * b = altProd ι 1 1 [(s, FreeGroup.of ())] := by
      simp [altProd_cons, altProd_nil, c, b, ι]
    have hR : b * c ^ s = altProd ι 1 (FreeGroup.of ()) [(s, 1)] := by
      simp [altProd_cons, altProd_nil, c, b, ι]
    rw [hL, hR] at hcomm
    exact FreeGroup.one_ne_of () ((altProd_eq_iff (fun _ _ _ ↦ rfl) (fun _ ↦ by decide)
      (isAltNormal_singleton hs _) (isAltNormal_singleton hs _)).mp hcomm).1
  · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h2
    simp [hxL, hxY, hxX] at hx
  · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h3
    simp [hxL, hxY, hxZ, hxX] at hx
  · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h4
    simp [hxL, hxY, hxZ, hxX] at hx
  · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h5
    simp [hxL, hxY, hxZ, hxX] at hx
  · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h6
    simp [hxL, hxY, hxZ, hxX] at hx

/-! ### Section 2: Case 3.1 and Case 3.2 Equations (--) -/

private theorem verbalOp₁_case31 {G : Type*} [Group G] (ε q s : ℤ) (c a b : G) :
    verbalOp₁ (generalWord ε ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q * FreeGroup.of 1 ^ s))
      c a b = b * c ^ (-s) * b ^ (-q - ε) * a ^ ε * b ^ q * c ^ s := by
  simp only [verbalOp₁_generalWord, verbalOp₀_def, map_mul, map_zpow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_rev, zpow_neg, zpow_sub]
  group

/-- Left-hand evaluation for Case 3.1 (`main.tex` , line 178). -/
theorem case31_left3 {G : Type*} [Group G] (ε q s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q * FreeGroup.of 1 ^ s)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d * c ^ (-s) * d ^ (-q - ε) *
        (b * c ^ (-s) * b ^ (-q - ε) * a ^ ε * b ^ q * c ^ s) ^ ε * d ^ q * c ^ s := by
  simp only [verbalOp₁_case31]

/-- Right-hand evaluation for Case 3.1 (`main.tex` , line 183). -/
theorem case31_right3 {G : Type*} [Group G] (ε q s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q * FreeGroup.of 1 ^ s)
    let A := d * c ^ (-s) * d ^ (-q - ε) * a ^ ε * d ^ q * c ^ s
    let B := d * c ^ (-s) * d ^ (-q - ε) * b ^ ε * d ^ q * c ^ s
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      B * c ^ (-s) * B ^ (-q - ε) * A ^ ε * B ^ q * c ^ s := by
  simp only [verbalOp₁_case31]

/-- Reduced equivalence for Case 3.1.1 (`main.tex` , line 186). -/
theorem case311_equality2_iff {G : Type*} [Group G] (q s : ℤ) (c a b d : G) :
    let W := generalWord 1 ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q * FreeGroup.of 1 ^ s)
    let A := d * c ^ (-s) * d ^ (-q - 1) * a * d ^ q * c ^ s
    let B := d * c ^ (-s) * d ^ (-q - 1) * b * d ^ q * c ^ s
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      c ^ (-s) * b ^ (-q - 1) * a * b ^ q * c ^ s * d ^ q =
        d ^ q * B ^ (-q - 1) * A * B ^ q := by
  dsimp only
  rw [case31_left3 1 q s c a b d, case31_right3 1 q s c a b d]
  simp only [zpow_one]
  set A := d * c ^ (-s) * d ^ (-q - 1) * a * d ^ q * c ^ s
  set B := d * c ^ (-s) * d ^ (-q - 1) * b * d ^ q * c ^ s
  have hB : B * c ^ (-s) = d * c ^ (-s) * d ^ (-q - 1) * b * d ^ q := by simp only [B]; group
  constructor
  · intro h
    calc c ^ (-s) * b ^ (-q - 1) * a * b ^ q * c ^ s * d ^ q
        = (d * c ^ (-s) * d ^ (-q - 1) * b)⁻¹ *
            (d * c ^ (-s) * d ^ (-q - 1) *
              (b * c ^ (-s) * b ^ (-q - 1) * a * b ^ q * c ^ s) * d ^ q * c ^ s) *
            (c ^ s)⁻¹ := by group
      _ = (d * c ^ (-s) * d ^ (-q - 1) * b)⁻¹ *
            (B * c ^ (-s) * B ^ (-q - 1) * A * B ^ q * c ^ s) * (c ^ s)⁻¹ := by rw [h]
      _ = d ^ q * B ^ (-q - 1) * A * B ^ q := by rw [hB]; group
  · intro h
    calc d * c ^ (-s) * d ^ (-q - 1) *
            (b * c ^ (-s) * b ^ (-q - 1) * a * b ^ q * c ^ s) * d ^ q * c ^ s
        = (d * c ^ (-s) * d ^ (-q - 1) * b) *
            (c ^ (-s) * b ^ (-q - 1) * a * b ^ q * c ^ s * d ^ q) * c ^ s := by group
      _ = (d * c ^ (-s) * d ^ (-q - 1) * b) * (d ^ q * B ^ (-q - 1) * A * B ^ q) * c ^ s := by
            rw [h]
      _ = B * c ^ (-s) * B ^ (-q - 1) * A * B ^ q * c ^ s := by rw [hB]; group

/-- Reduced equivalence for Case 3.1.2 (`main.tex` , lines 192--194). -/
theorem case312_equality22_iff {G : Type*} [Group G] (q s : ℤ) (c a b d : G) :
    let W := generalWord (-1) ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q * FreeGroup.of 1 ^ s)
    let B := d * c ^ (-s) * d ^ (-q + 1) * b⁻¹ * d ^ q * c ^ s
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      c ^ (-s) * b ^ (-q) * a * b ^ (q - 1) * c ^ s * b⁻¹ * d ^ q =
        b⁻¹ * d ^ q * B ^ (-q + 1) * c ^ (-s) * d ^ (-q) * a * d ^ (q - 1) * c ^ s * d⁻¹ *
          B ^ q := by
  dsimp only
  rw [case31_left3 (-1) q s c a b d, case31_right3 (-1) q s c a b d]
  set A := d * c ^ (-s) * d ^ (-q - (-1)) * a ^ (-1 : ℤ) * d ^ q * c ^ s
  set B := d * c ^ (-s) * d ^ (-q + 1) * b⁻¹ * d ^ q * c ^ s
  have hB_eq : d * c ^ (-s) * d ^ (-q - (-1)) * b ^ (-1 : ℤ) * d ^ q * c ^ s = B := by
    simp only [B, sub_neg_eq_add, zpow_neg_one]
  have hLHS :
      d * c ^ (-s) * d ^ (-q - (-1)) *
          (b * c ^ (-s) * b ^ (-q - (-1)) * a ^ (-1 : ℤ) * b ^ q * c ^ s) ^ (-1 : ℤ) * d ^ q *
          c ^ s =
        d * c ^ (-s) * d ^ (-q + 1) *
          (c ^ (-s) * b ^ (-q) * a * b ^ (q - 1) * c ^ s * b⁻¹ * d ^ q) * c ^ s := by
    simp only [mul_inv_rev, inv_inv, zpow_neg, zpow_sub, zpow_add, zpow_one, sub_neg_eq_add]
    group
  have hRHS :
      B * c ^ (-s) * B ^ (-q - (-1)) * A ^ (-1 : ℤ) * B ^ q * c ^ s =
        d * c ^ (-s) * d ^ (-q + 1) *
          (b⁻¹ * d ^ q * B ^ (-q + 1) * c ^ (-s) * d ^ (-q) * a * d ^ (q - 1) * c ^ s * d⁻¹ *
            B ^ q) * c ^ s := by
    have hBc : B * c ^ (-s) = d * c ^ (-s) * d ^ (-q + 1) * b⁻¹ * d ^ q := by simp only [B]; group
    have hAinv : A⁻¹ = c ^ (-s) * d ^ (-q) * a * d ^ (q - 1) * c ^ s * d⁻¹ := by
      simp only [A, mul_inv_rev, inv_inv, zpow_neg, zpow_sub, zpow_add, zpow_one, sub_neg_eq_add]
      group
    rw [show -q - (-1 : ℤ) = -q + 1 by omega, zpow_neg_one, hBc, hAinv]
    group
  rw [hB_eq, hLHS, hRHS]
  constructor
  · intro h
    calc c ^ (-s) * b ^ (-q) * a * b ^ (q - 1) * c ^ s * b⁻¹ * d ^ q
        = (d * c ^ (-s) * d ^ (-q + 1))⁻¹ *
            (d * c ^ (-s) * d ^ (-q + 1) *
              (c ^ (-s) * b ^ (-q) * a * b ^ (q - 1) * c ^ s * b⁻¹ * d ^ q) * c ^ s) *
            (c ^ s)⁻¹ := by group
      _ = (d * c ^ (-s) * d ^ (-q + 1))⁻¹ *
            (d * c ^ (-s) * d ^ (-q + 1) *
              (b⁻¹ * d ^ q * B ^ (-q + 1) * c ^ (-s) * d ^ (-q) * a * d ^ (q - 1) * c ^ s * d⁻¹ *
                B ^ q) * c ^ s) * (c ^ s)⁻¹ := by rw [h]
      _ = b⁻¹ * d ^ q * B ^ (-q + 1) * c ^ (-s) * d ^ (-q) * a * d ^ (q - 1) * c ^ s * d⁻¹ *
            B ^ q := by group
  · intro h; rw [h]

/-- Specialization of Case 3.1.2 at $q = 1$ (`main.tex` Case 3.1.2.1, lines 196--200):
$c^{-s} b^{-1} a c^s b^{-1} d = b^{-1} d c^{-s} d^{-1} a b^{-1} d c^s$. -/
theorem case3121_eq_iff {G : Type*} [Group G] (s : ℤ) (c a b d : G) :
    let W := generalWord (-1)
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ (1 : ℤ) * FreeGroup.of 1 ^ s)
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      c ^ (-s) * b⁻¹ * a * c ^ s * b⁻¹ * d =
        b⁻¹ * d * c ^ (-s) * d⁻¹ * a * b⁻¹ * d * c ^ s := by
  dsimp only
  have hiff := case312_equality22_iff 1 s c a b d
  dsimp only at hiff
  rw [hiff]
  have hL : c ^ (-s) * b ^ (-1 : ℤ) * a * b ^ (1 - 1 : ℤ) * c ^ s * b⁻¹ * d ^ (1 : ℤ) =
      c ^ (-s) * b⁻¹ * a * c ^ s * b⁻¹ * d := by
    simp only [sub_self, zpow_zero, mul_one, zpow_one, zpow_neg_one]
  have hR : b⁻¹ * d ^ (1 : ℤ) *
        (d * c ^ (-s) * d ^ (-1 + 1 : ℤ) * b⁻¹ * d ^ (1 : ℤ) * c ^ s) ^ (-1 + 1 : ℤ) *
        c ^ (-s) * d ^ (-1 : ℤ) * a * d ^ (1 - 1 : ℤ) * c ^ s * d⁻¹ *
        (d * c ^ (-s) * d ^ (-1 + 1 : ℤ) * b⁻¹ * d ^ (1 : ℤ) * c ^ s) ^ (1 : ℤ) =
      b⁻¹ * d * c ^ (-s) * d⁻¹ * a * b⁻¹ * d * c ^ s := by
    simp only [neg_add_cancel, sub_self, zpow_zero, mul_one, zpow_one, zpow_neg_one]
    group
  rw [hL, hR]

private theorem verbalOp₁_case32 {G : Type*} [Group G] (ε q s : ℤ) (c a b : G) :
    verbalOp₁ (generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s * FreeGroup.of 0 ^ q))
      c a b = b ^ (1 - q) * c ^ (-s) * b ^ (-ε) * a ^ ε * c ^ s * b ^ q := by
  simp only [verbalOp₁_generalWord, verbalOp₀_def, map_mul, map_zpow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_rev, zpow_neg, zpow_sub, zpow_one]
  group

/-- Left-hand evaluation for Case 3.2 (`main.tex` , line 210). -/
theorem case32_left33 {G : Type*} [Group G] (ε q s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s * FreeGroup.of 0 ^ q)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d ^ (1 - q) * c ^ (-s) * d ^ (-ε) *
        (b ^ (1 - q) * c ^ (-s) * b ^ (-ε) * a ^ ε * c ^ s * b ^ q) ^ ε * c ^ s * d ^ q := by
  simp only [verbalOp₁_case32]

/-- Right-hand evaluation for Case 3.2 (`main.tex` , line 215). -/
theorem case32_right33 {G : Type*} [Group G] (ε q s : ℤ) (c a b d : G) :
    let W := generalWord ε ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s * FreeGroup.of 0 ^ q)
    let A := d ^ (1 - q) * c ^ (-s) * d ^ (-ε) * a ^ ε * c ^ s * d ^ q
    let B := d ^ (1 - q) * c ^ (-s) * d ^ (-ε) * b ^ ε * c ^ s * d ^ q
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      B ^ (1 - q) * c ^ (-s) * B ^ (-ε) * A ^ ε * c ^ s * B ^ q := by
  simp only [verbalOp₁_case32]

/-- Reduced equivalence for Case 3.2.1 (`main.tex` , lines 218--220, with
the typographical $d^-$ exponent completed to $d^{-1}$). -/
theorem case321_longerthing_iff {G : Type*} [Group G] (q s : ℤ) (c a b d : G) :
    let W := generalWord 1 ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s * FreeGroup.of 0 ^ q)
    let B := d ^ (1 - q) * c ^ (-s) * d⁻¹ * b * c ^ s * d ^ q
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      d ^ (1 - q) * c ^ (-s) * d⁻¹ * b ^ (1 - q) * c ^ (-s) * b⁻¹ * a * c ^ s * b ^ q * c ^ s *
        d ^ q =
        B ^ (1 - q) * c ^ (-s) * d ^ (-q) * c ^ (-s) * b⁻¹ * a * c ^ s * d ^ q * c ^ s *
          B ^ q := by
  dsimp only
  rw [case32_left33 1 q s c a b d, case32_right33 1 q s c a b d]
  simp only [zpow_one, zpow_neg_one]
  set A := d ^ (1 - q) * c ^ (-s) * d⁻¹ * a * c ^ s * d ^ q
  set B := d ^ (1 - q) * c ^ (-s) * d⁻¹ * b * c ^ s * d ^ q
  have hmid :
      B ^ (1 - q) * c ^ (-s) * B⁻¹ * A * c ^ s * B ^ q =
        B ^ (1 - q) * c ^ (-s) * d ^ (-q) * c ^ (-s) * b⁻¹ * a * c ^ s * d ^ q * c ^ s *
          B ^ q := by
    have hBA : B⁻¹ * A = d ^ (-q) * c ^ (-s) * b⁻¹ * a * c ^ s * d ^ q := by
      simp only [A, B, zpow_neg]; group
    calc B ^ (1 - q) * c ^ (-s) * B⁻¹ * A * c ^ s * B ^ q
        = B ^ (1 - q) * c ^ (-s) * (B⁻¹ * A) * c ^ s * B ^ q := by group
      _ = B ^ (1 - q) * c ^ (-s) * d ^ (-q) * c ^ (-s) * b⁻¹ * a * c ^ s * d ^ q * c ^ s *
            B ^ q := by rw [hBA]; group
  rw [hmid]; simp only [mul_assoc]

/-- Reduced equivalence for Case 3.2.2 (`main.tex` , lines 225--228). -/
theorem case322_anotherlong_iff {G : Type*} [Group G] (q s : ℤ) (c a b d : G) :
    let W := generalWord (-1) ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s * FreeGroup.of 0 ^ q)
    let B := d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * c ^ s * d ^ q
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      d ^ (1 - q) * c ^ (-s) * d * b ^ (-q) * c ^ (-s) * a * b⁻¹ * c ^ s * b ^ (q - 1) *
        c ^ s * d ^ q =
        B ^ (1 - q) * c ^ (-s) * d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * a * d⁻¹ * c ^ s *
          d ^ (q - 1) * c ^ s * B ^ q := by
  dsimp only
  rw [case32_left33 (-1) q s c a b d, case32_right33 (-1) q s c a b d]
  set A := d ^ (1 - q) * c ^ (-s) * d ^ (-(-1 : ℤ)) * a ^ (-1 : ℤ) * c ^ s * d ^ q
  set B := d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * c ^ s * d ^ q
  have hB_eq : d ^ (1 - q) * c ^ (-s) * d ^ (-(-1 : ℤ)) * b ^ (-1 : ℤ) * c ^ s * d ^ q = B := by
    simp only [B, neg_neg, zpow_one, zpow_neg_one]
  rw [hB_eq]
  have hLHS :
      d ^ (1 - q) * c ^ (-s) * d ^ (-(-1 : ℤ)) *
          (b ^ (1 - q) * c ^ (-s) * b ^ (-(-1 : ℤ)) * a ^ (-1 : ℤ) * c ^ s * b ^ q) ^ (-1 : ℤ) *
          c ^ s * d ^ q =
        d ^ (1 - q) * c ^ (-s) * d * b ^ (-q) * c ^ (-s) * a * b⁻¹ * c ^ s *
          b ^ (q - 1) * c ^ s * d ^ q := by
    simp only [neg_neg, zpow_one, mul_inv_rev, inv_inv, zpow_neg, zpow_sub]
    group
  have hRHS :
      B ^ (1 - q) * c ^ (-s) * B ^ (-(-1 : ℤ)) * A ^ (-1 : ℤ) * c ^ s * B ^ q =
        B ^ (1 - q) * c ^ (-s) * d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * a * d⁻¹ * c ^ s *
          d ^ (q - 1) * c ^ s * B ^ q := by
    have hB1A : B * A⁻¹ = d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * a * d⁻¹ * c ^ s * d ^ (q - 1) := by
      simp only [A, B, neg_neg, zpow_one, mul_inv_rev, inv_inv, zpow_neg, zpow_sub]
      group
    calc B ^ (1 - q) * c ^ (-s) * B ^ (-(-1 : ℤ)) * A ^ (-1 : ℤ) * c ^ s * B ^ q
        = B ^ (1 - q) * c ^ (-s) * (B * A⁻¹) * c ^ s * B ^ q := by
            simp only [neg_neg, zpow_one, zpow_neg_one, mul_assoc]
      _ = B ^ (1 - q) * c ^ (-s) * d ^ (1 - q) * c ^ (-s) * d * b⁻¹ * a * d⁻¹ * c ^ s *
            d ^ (q - 1) * c ^ s * B ^ q := by rw [hB1A]; group
  rw [hLHS, hRHS]

/-! ### Section 3: Case 4 Equations and $c$-Syllable Upper Bound -/

private theorem verbalOp₁_case41 {G : Type*} [Group G] (ε q₁ s q₂ : ℤ) (c a b : G) :
    verbalOp₁ (generalWord ε
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q₁ * FreeGroup.of 1 ^ s * FreeGroup.of 0 ^ q₂))
      c a b = b ^ (1 - q₂) * c ^ (-s) * b ^ (-ε - q₁) * a ^ ε * b ^ q₁ * c ^ s * b ^ q₂ := by
  simp only [verbalOp₁_generalWord, verbalOp₀_def, map_mul, map_zpow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_rev, zpow_neg, zpow_sub, zpow_one]
  group

/-- Left-hand evaluation for Case 4.1 (`main.tex` , line 240). -/
theorem case41_left7 {G : Type*} [Group G] (ε q₁ s q₂ : ℤ) (c a b d : G) :
    let W := generalWord ε
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q₁ * FreeGroup.of 1 ^ s * FreeGroup.of 0 ^ q₂)
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d ^ (1 - q₂) * c ^ (-s) * d ^ (-ε - q₁) *
        (b ^ (1 - q₂) * c ^ (-s) * b ^ (-ε - q₁) * a ^ ε * b ^ q₁ * c ^ s * b ^ q₂) ^ ε *
        d ^ q₁ * c ^ s * d ^ q₂ := by
  simp only [verbalOp₁_case41]

/-- Right-hand evaluation for Case 4.1 (`main.tex` , line 247). -/
theorem case41_right7 {G : Type*} [Group G] (ε q₁ s q₂ : ℤ) (c a b d : G) :
    let W := generalWord ε
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q₁ * FreeGroup.of 1 ^ s * FreeGroup.of 0 ^ q₂)
    let A := d ^ (1 - q₂) * c ^ (-s) * d ^ (-ε - q₁) * a ^ ε * d ^ q₁ * c ^ s * d ^ q₂
    let B := d ^ (1 - q₂) * c ^ (-s) * d ^ (-ε - q₁) * b ^ ε * d ^ q₁ * c ^ s * d ^ q₂
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      B ^ (1 - q₂) * c ^ (-s) * B ^ (-ε - q₁) * A ^ ε * B ^ q₁ * c ^ s * B ^ q₂ := by
  simp only [verbalOp₁_case41]

/-- Case 4.1.1 specialization at $q_2 = 1$ (`main.tex`  and ,
lines 254--260). -/
theorem case411_q2_eq_one_iff {G : Type*} [Group G] (q₁ s : ℤ) (c a b d : G) :
    let W := generalWord 1
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q₁ * FreeGroup.of 1 ^ s * FreeGroup.of 0 ^ (1 : ℤ))
    let B := c ^ (-s) * d ^ (-1 - q₁) * b * d ^ q₁ * c ^ s * d
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      d ^ (-1 - q₁) * c ^ (-s) * b ^ (-1 - q₁) * a * b ^ q₁ * c ^ s =
        B ^ (-1 - q₁) * c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d * B ^ q₁ *
          d ^ (-1 - q₁) := by
  dsimp only
  rw [case41_left7 1 q₁ s 1 c a b d, case41_right7 1 q₁ s 1 c a b d]
  simp only [sub_self, zpow_zero, one_mul, zpow_one]
  set A := c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d
  set B := c ^ (-s) * d ^ (-1 - q₁) * b * d ^ q₁ * c ^ s * d
  have hLHS :
      c ^ (-s) * d ^ (-1 - q₁) * (c ^ (-s) * b ^ (-1 - q₁) * a * b ^ q₁ * c ^ s * b) *
          d ^ q₁ * c ^ s * d =
        c ^ (-s) * (d ^ (-1 - q₁) * c ^ (-s) * b ^ (-1 - q₁) * a * b ^ q₁ * c ^ s) *
          (b * d ^ q₁ * c ^ s * d) := by group
  have hRHS :
      c ^ (-s) * B ^ (-1 - q₁) * A * B ^ q₁ * c ^ s * B =
        c ^ (-s) * (B ^ (-1 - q₁) * c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d *
          B ^ q₁ * d ^ (-1 - q₁)) * (b * d ^ q₁ * c ^ s * d) := by
    have hBc : c ^ s * B = d ^ (-1 - q₁) * (b * d ^ q₁ * c ^ s * d) := by simp only [B]; group
    calc c ^ (-s) * B ^ (-1 - q₁) * A * B ^ q₁ * c ^ s * B
        = c ^ (-s) * B ^ (-1 - q₁) * A * B ^ q₁ * (c ^ s * B) := by group
      _ = c ^ (-s) * (B ^ (-1 - q₁) * c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d *
            B ^ q₁ * d ^ (-1 - q₁)) * (b * d ^ q₁ * c ^ s * d) := by rw [hBc]; simp only [A]; group
  rw [hLHS, hRHS]
  constructor
  · intro h
    calc d ^ (-1 - q₁) * c ^ (-s) * b ^ (-1 - q₁) * a * b ^ q₁ * c ^ s
        = (c ^ (-s))⁻¹ * (c ^ (-s) *
            (d ^ (-1 - q₁) * c ^ (-s) * b ^ (-1 - q₁) * a * b ^ q₁ * c ^ s) *
            (b * d ^ q₁ * c ^ s * d)) * (b * d ^ q₁ * c ^ s * d)⁻¹ := by group
      _ = (c ^ (-s))⁻¹ * (c ^ (-s) *
            (B ^ (-1 - q₁) * c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d * B ^ q₁ *
              d ^ (-1 - q₁)) * (b * d ^ q₁ * c ^ s * d)) * (b * d ^ q₁ * c ^ s * d)⁻¹ := by rw [h]
      _ = B ^ (-1 - q₁) * c ^ (-s) * d ^ (-1 - q₁) * a * d ^ q₁ * c ^ s * d * B ^ q₁ *
            d ^ (-1 - q₁) := by group
  · intro h; rw [h]

/-- Case 4.1.2 specialization at $q_2 = 1$ (`main.tex`  and ,
lines 270--276). -/
theorem case412_q2_eq_one_iff {G : Type*} [Group G] (q₁ s : ℤ) (c a b d : G) :
    let W := generalWord (-1)
      ((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ q₁ * FreeGroup.of 1 ^ s * FreeGroup.of 0 ^ (1 : ℤ))
    let B := c ^ (-s) * d ^ (1 - q₁) * b⁻¹ * d ^ q₁ * c ^ s * d
    (verbalOp₁ W c (verbalOp₁ W c a b) d =
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)) ↔
      d ^ (1 - q₁) * b⁻¹ * c ^ (-s) * b ^ (-q₁) * a * b ^ (q₁ - 1) * c ^ s =
        B ^ (1 - q₁) * d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s * B ^ q₁ *
          d ^ (1 - q₁) * b⁻¹ := by
  dsimp only
  rw [case41_left7 (-1) q₁ s 1 c a b d, case41_right7 (-1) q₁ s 1 c a b d]
  simp only [sub_self, zpow_zero, one_mul, zpow_one, neg_neg]
  set A := c ^ (-s) * d ^ (1 - q₁) * a ^ (-1 : ℤ) * d ^ q₁ * c ^ s * d
  set B := c ^ (-s) * d ^ (1 - q₁) * b⁻¹ * d ^ q₁ * c ^ s * d
  have hB_eq : c ^ (-s) * d ^ (1 - q₁) * b ^ (-1 : ℤ) * d ^ q₁ * c ^ s * d = B := by
    simp only [B, zpow_neg_one]
  rw [hB_eq]
  have hLHS :
      c ^ (-s) * d ^ (1 - q₁) *
          (c ^ (-s) * b ^ (1 - q₁) * a ^ (-1 : ℤ) * b ^ q₁ * c ^ s * b) ^ (-1 : ℤ) *
          d ^ q₁ * c ^ s * d =
        c ^ (-s) * (d ^ (1 - q₁) * b⁻¹ * c ^ (-s) * b ^ (-q₁) * a * b ^ (q₁ - 1) * c ^ s) *
          (d ^ q₁ * c ^ s * d) := by
    simp only [mul_inv_rev, inv_inv, zpow_neg, zpow_sub, zpow_one]
    group
  have hRHS :
      c ^ (-s) * B ^ (1 - q₁) * A ^ (-1 : ℤ) * B ^ q₁ * c ^ s * B =
        c ^ (-s) * (B ^ (1 - q₁) * d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s *
          B ^ q₁ * d ^ (1 - q₁) * b⁻¹) * (d ^ q₁ * c ^ s * d) := by
    have hAinv : A⁻¹ = d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s := by
      simp only [A, mul_inv_rev, inv_inv, zpow_neg, zpow_sub, zpow_one]
      group
    have hBc : c ^ s * B = d ^ (1 - q₁) * b⁻¹ * (d ^ q₁ * c ^ s * d) := by simp only [B]; group
    calc c ^ (-s) * B ^ (1 - q₁) * A ^ (-1 : ℤ) * B ^ q₁ * c ^ s * B
        = c ^ (-s) * B ^ (1 - q₁) * A⁻¹ * B ^ q₁ * (c ^ s * B) := by
            simp only [zpow_neg_one, mul_assoc]
      _ = c ^ (-s) * (B ^ (1 - q₁) * d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s *
            B ^ q₁ * d ^ (1 - q₁) * b⁻¹) * (d ^ q₁ * c ^ s * d) := by
          rw [hAinv, hBc]; group
  rw [hLHS, hRHS]
  constructor
  · intro h
    calc d ^ (1 - q₁) * b⁻¹ * c ^ (-s) * b ^ (-q₁) * a * b ^ (q₁ - 1) * c ^ s
        = (c ^ (-s))⁻¹ * (c ^ (-s) *
            (d ^ (1 - q₁) * b⁻¹ * c ^ (-s) * b ^ (-q₁) * a * b ^ (q₁ - 1) * c ^ s) *
            (d ^ q₁ * c ^ s * d)) * (d ^ q₁ * c ^ s * d)⁻¹ := by group
      _ = (c ^ (-s))⁻¹ * (c ^ (-s) *
            (B ^ (1 - q₁) * d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s * B ^ q₁ *
              d ^ (1 - q₁) * b⁻¹) * (d ^ q₁ * c ^ s * d)) * (d ^ q₁ * c ^ s * d)⁻¹ := by rw [h]
      _ = B ^ (1 - q₁) * d⁻¹ * c ^ (-s) * d ^ (-q₁) * a * d ^ (q₁ - 1) * c ^ s * B ^ q₁ *
            d ^ (1 - q₁) * b⁻¹ := by group
  · intro h; rw [h]

/-- Normal-form expansion for Case 4.2 (`main.tex` , line 282). -/
theorem case42_generalbigguy (ε s₁ q s₂ : ℤ) :
    generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂) =
      genY 1 * genZ ^ (-s₂) * (genY 1) ^ (-q) * genZ ^ (-s₁) * (genY 1) ^ (-ε) * genX 1 ^ ε *
        genZ ^ s₁ * (genY 1) ^ q * genZ ^ s₂ := by
  rw [generalWord_def, map_mul, map_mul, map_zpow, map_zpow, map_zpow, yzEmbed_of_zero,
    yzEmbed_one_of_one]
  group

private theorem verbalOp₁_case42 {G : Type*} [Group G] (ε s₁ q s₂ : ℤ) (c a b : G) :
    verbalOp₁ (generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂))
      c a b =
      b * c ^ (-s₂) * b ^ (-q) * c ^ (-s₁) * b ^ (-ε) * a ^ ε * c ^ s₁ * b ^ q * c ^ s₂ := by
  rw [case42_generalbigguy, verbalOp₁_def]
  simp only [map_mul, map_zpow, genX_def, genY_def, genZ_def, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (![a, b, c] : Fin 3 → G) 2 = c from rfl,
    mul_assoc]

/-- Left-hand evaluation for Case 4.2 (`main.tex`  and
, lines 288, 296). -/
theorem case42_leftpartevaluation {G : Type*} [Group G] (ε s₁ q s₂ : ℤ) (c a b d : G) :
    let W := generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
    let A₁ := verbalOp₁ W c a b
    verbalOp₁ W c (verbalOp₁ W c a b) d =
      d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁) * d ^ (-ε) * A₁ ^ ε * c ^ s₁ * d ^ q * c ^ s₂ := by
  simp only [verbalOp₁_case42]

/-- Right-hand evaluation for Case 4.2 (`main.tex`  and
, lines 290, 305). -/
theorem case42_rightpartevaluation {G : Type*} [Group G] (ε s₁ q s₂ : ℤ) (c a b d : G) :
    let W := generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
    let A₂ := verbalOp₁ W c a d
    let B := verbalOp₁ W c b d
    verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) =
      B * c ^ (-s₂) * B ^ (-q) * c ^ (-s₁) * B ^ (-ε) * A₂ ^ ε * c ^ s₁ * B ^ q * c ^ s₂ := by
  simp only [verbalOp₁_case42]

private def countTrueRunsAux : Bool → List Bool → ℕ
  | _, [] => 0
  | false, false :: xs => countTrueRunsAux false xs
  | false, true :: xs => 1 + countTrueRunsAux true xs
  | true, false :: xs => countTrueRunsAux false xs
  | true, true :: xs => countTrueRunsAux true xs

private theorem countTrueRuns_eq_aux (xs : List Bool) :
    countTrueRuns xs = countTrueRunsAux false xs ∧
      countTrueRuns (true :: xs) = 1 + countTrueRunsAux true xs := by
  induction xs with
  | nil => simp [countTrueRunsAux]
  | cons x tl ih =>
    cases x <;> simp [countTrueRunsAux, ih.1, ih.2]

private theorem countTrueRunsAux_true_le_false (xs : List Bool) :
    countTrueRunsAux true xs ≤ countTrueRunsAux false xs := by
  cases xs with
  | nil => simp [countTrueRunsAux]
  | cons x tl => cases x <;> simp [countTrueRunsAux]

private theorem countTrueRunsAux_false_le_succ_true (xs : List Bool) :
    countTrueRunsAux false xs ≤ 1 + countTrueRunsAux true xs := by
  cases xs with
  | nil => simp [countTrueRunsAux]
  | cons x tl => cases x <;> simp [countTrueRunsAux]

private theorem countTrueRunsAux_sublist_le {xs ys : List Bool} (h : List.Sublist xs ys) :
    ∀ b : Bool, countTrueRunsAux b xs ≤ countTrueRunsAux b ys := by
  induction h with
  | slnil => intro b; exact le_rfl
  | cons a _ ih =>
    intro b; cases a <;> cases b <;> simp only [countTrueRunsAux]
    · exact ih false
    · exact (countTrueRunsAux_true_le_false _).trans (ih false)
    · exact (countTrueRunsAux_false_le_succ_true _).trans (Nat.add_le_add_left (ih true) 1)
    · exact ih true
  | cons_cons a _ ih =>
    intro b; cases a <;> cases b <;> simp only [countTrueRunsAux]
    · exact ih false
    · exact ih false
    · exact Nat.add_le_add_left (ih true) 1
    · exact ih true

private theorem countTrueRuns_sublist_le {xs ys : List Bool} (h : List.Sublist xs ys) :
    countTrueRuns xs ≤ countTrueRuns ys := by
  rw [(countTrueRuns_eq_aux xs).1, (countTrueRuns_eq_aux ys).1]
  exact countTrueRunsAux_sublist_le h false

private theorem countTrueRunsAux_append_le (xs ys : List Bool) (b : Bool) :
    countTrueRunsAux b (xs ++ ys) ≤ countTrueRunsAux b xs + countTrueRunsAux false ys := by
  induction xs generalizing b with
  | nil =>
    cases b <;> simp only [List.nil_append, countTrueRunsAux, Nat.zero_add]
    · exact le_rfl
    · exact countTrueRunsAux_true_le_false ys
  | cons x tl ih =>
    cases x <;> cases b <;> simp only [List.cons_append, countTrueRunsAux]
    · exact ih false
    · exact ih false
    · have := ih true; omega
    · exact ih true

private theorem countTrueRuns_append_le (xs ys : List Bool) :
    countTrueRuns (xs ++ ys) ≤ countTrueRuns xs + countTrueRuns ys := by
  rw [(countTrueRuns_eq_aux _).1, (countTrueRuns_eq_aux xs).1, (countTrueRuns_eq_aux ys).1]
  exact countTrueRunsAux_append_le xs ys false

private theorem countTrueRuns_replicate_false (k : ℕ) :
    countTrueRuns (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simpa [List.replicate_succ] using ih

private theorem countTrueRuns_replicate_true_le_one (k : ℕ) :
    countTrueRuns (List.replicate k true) ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m' ih =>
      simpa [List.replicate_succ] using ih

private theorem countTrueRuns_append_false (xs : List Bool) :
    countTrueRuns (xs ++ [false]) = countTrueRuns xs := by
  induction n : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => simp
    | false :: tl =>
      simp only [List.cons_append, countTrueRuns_false]
      exact ih tl.length (by subst n; simp) tl rfl
    | [true] => simp
    | true :: false :: tl =>
      simp only [List.cons_append, countTrueRuns_true_false]
      rw [ih tl.length (by subst n; simp) tl rfl]
    | true :: true :: tl =>
      simp only [List.cons_append, countTrueRuns_true_true]
      rw [← List.cons_append]
      exact ih (tl.length + 1) (by subst n; simp) (true :: tl) rfl

private theorem countTrueRuns_cons_true (xs : List Bool) :
    countTrueRuns (true :: xs) =
      countTrueRuns xs + if xs.head? == some true then 0 else 1 := by
  cases xs with
  | nil => simp
  | cons a tl => cases a <;> simp [Nat.add_comm]

private theorem countTrueRuns_append_true (xs : List Bool) :
    countTrueRuns (xs ++ [true]) =
      countTrueRuns xs + if xs.getLast? == some true then 0 else 1 := by
  induction n : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => simp
    | false :: tl =>
      simp only [List.cons_append, countTrueRuns_false]
      rw [ih tl.length (by subst n; simp) tl rfl]
      cases tl <;> simp
    | [true] => simp
    | true :: false :: tl =>
      simp only [List.cons_append, countTrueRuns_true_false]
      rw [ih tl.length (by subst n; simp) tl rfl]
      cases tl <;> simp [Nat.add_assoc]
    | true :: true :: tl =>
      simp only [List.cons_append, countTrueRuns_true_true]
      rw [← List.cons_append, ih (tl.length + 1) (by subst n; simp) (true :: tl) rfl,
        List.getLast?_cons_cons]

private theorem countTrueRuns_reverse (xs : List Bool) :
    countTrueRuns xs.reverse = countTrueRuns xs := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.reverse_cons]
    cases a
    · simp [countTrueRuns_append_false, ih]
    · rw [countTrueRuns_append_true, countTrueRuns_cons_true, List.getLast?_reverse, ih]

private theorem zSyllableCount_mul_le (x y : FreeGroup (Fin 4)) :
    zSyllableCount (x * y) ≤ zSyllableCount x + zSyllableCount y := by
  rw [zSyllableCount_def, zSyllableCount_def, zSyllableCount_def]
  refine (countTrueRuns_sublist_le ((FreeGroup.toWord_mul_sublist x y).map _)).trans ?_
  rw [List.map_append]; exact countTrueRuns_append_le _ _

private theorem zSyllableCount_zpow_of_ne_two {i : Fin 4} (hi : i ≠ 2) (e : ℤ) :
    zSyllableCount ((FreeGroup.of i : FreeGroup (Fin 4)) ^ e) = 0 := by
  rw [zSyllableCount_def, FreeGroup.toWord_of_zpow, List.map_replicate, decide_eq_false hi]
  exact countTrueRuns_replicate_false _

private theorem zSyllableCount_zpow_of_two_le_one (e : ℤ) :
    zSyllableCount ((FreeGroup.of 2 : FreeGroup (Fin 4)) ^ e) ≤ 1 := by
  rw [zSyllableCount_def, FreeGroup.toWord_of_zpow, List.map_replicate, decide_eq_true rfl]
  exact countTrueRuns_replicate_true_le_one _

private theorem zSyllableCount_inv (x : FreeGroup (Fin 4)) :
    zSyllableCount x⁻¹ = zSyllableCount x := by
  rw [zSyllableCount_def, zSyllableCount_def, FreeGroup.toWord_inv, FreeGroup.invRev,
    List.map_reverse, List.map_map]
  exact countTrueRuns_reverse (x.toWord.map fun l ↦ decide (l.1 = 2))

private theorem zSyllableCount_of_three_eq :
    zSyllableCount (FreeGroup.of (3 : Fin 4)) = 0 := by
  simpa only [zpow_one] using zSyllableCount_zpow_of_ne_two (i := 3) (by decide) 1

/-- Case 4.2 $c$-syllable upper bound (`main.tex`, lines 298--301): for $W$ in Case 4.2 and free
generators $a, b, c, d \in F(a, b, c, d) = \mathrm{FreeGroup}(\mathrm{Fin}\,4)$,
$|(a *_{W, c} b) *_{W, c} d|_c \le |W(a, b, c)|_c + 4$. -/
theorem zSyllableCount_case42_left_le (ε s₁ q s₂ : ℤ) (hε : ε = 1 ∨ ε = -1) :
    let W := generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
    let a : FreeGroup (Fin 4) := FreeGroup.of 0
    let b : FreeGroup (Fin 4) := FreeGroup.of 1
    let c : FreeGroup (Fin 4) := FreeGroup.of 2
    let d : FreeGroup (Fin 4) := FreeGroup.of 3
    zSyllableCount (verbalOp₁ W c (verbalOp₁ W c a b) d) ≤
      zSyllableCount (verbalOp₁ W c a b) + 4 := by
  dsimp only
  have hEq := case42_leftpartevaluation ε s₁ q s₂
    (FreeGroup.of 2 : FreeGroup (Fin 4)) (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 3)
  dsimp only at hEq
  rw [hEq]
  set W := generalWord ε
    ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
  set c : FreeGroup (Fin 4) := FreeGroup.of 2
  set d : FreeGroup (Fin 4) := FreeGroup.of 3
  set A₁ := verbalOp₁ W c (FreeGroup.of 0) (FreeGroup.of 1)
  have hA : zSyllableCount (A₁ ^ ε) = zSyllableCount A₁ := by
    rcases hε with rfl | rfl
    · simp only [zpow_one]
    · simp only [zpow_neg_one, zSyllableCount_inv]
  have h1 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁) * d ^ (-ε) * A₁ ^ ε * c ^ s₁ * d ^ q) (c ^ s₂)
  have h2 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁) * d ^ (-ε) * A₁ ^ ε * c ^ s₁) (d ^ q)
  have h3 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁) * d ^ (-ε) * A₁ ^ ε) (c ^ s₁)
  have h4 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁) * d ^ (-ε)) (A₁ ^ ε)
  have h5 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q) * c ^ (-s₁)) (d ^ (-ε))
  have h6 := zSyllableCount_mul_le
    (d * c ^ (-s₂) * d ^ (-q)) (c ^ (-s₁))
  have h7 := zSyllableCount_mul_le (d * c ^ (-s₂)) (d ^ (-q))
  have h8 := zSyllableCount_mul_le d (c ^ (-s₂))
  have hd0 : zSyllableCount d = 0 := zSyllableCount_of_three_eq
  have hdq0 : zSyllableCount (d ^ (-q)) = 0 := zSyllableCount_zpow_of_ne_two (by decide) (-q)
  have hde0 : zSyllableCount (d ^ (-ε)) = 0 := zSyllableCount_zpow_of_ne_two (by decide) (-ε)
  have hdqp0 : zSyllableCount (d ^ q) = 0 := zSyllableCount_zpow_of_ne_two (by decide) q
  have hc1 : zSyllableCount (c ^ (-s₂)) ≤ 1 := zSyllableCount_zpow_of_two_le_one (-s₂)
  have hc2 : zSyllableCount (c ^ (-s₁)) ≤ 1 := zSyllableCount_zpow_of_two_le_one (-s₁)
  have hc3 : zSyllableCount (c ^ s₁) ≤ 1 := zSyllableCount_zpow_of_two_le_one s₁
  have hc4 : zSyllableCount (c ^ s₂) ≤ 1 := zSyllableCount_zpow_of_two_le_one s₂
  omega

private theorem conj_inv_pow_ex {G : Type*} [Group G] (y x : G) (m : ℕ) :
    y * (x ^ m)⁻¹ * y⁻¹ = (y * x⁻¹ * y⁻¹) ^ m := by
  induction m with
  | zero => group
  | succ m ih => rw [pow_succ', mul_inv_rev, pow_succ, ← ih]; group

private theorem generalWord_inv_y_mul_param_pow_ex {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ) :
    generalWord 1 (((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ k) = shiftedConjWord u k := by
  rw [generalWord_def, shiftedConjWord_def, map_pow, map_mul, map_inv, yzEmbed_of_zero,
    yzEmbed_paramToYZ, zpow_neg, zpow_one, zpow_one, conj_inv_pow_ex,
    show genY n * ((genY n)⁻¹ * paramEmbed n u)⁻¹ * (genY n)⁻¹ =
      genY n * (paramEmbed n u)⁻¹ by group]
  simp [zpow_natCast, mul_assoc]

private theorem generalWord_param_mul_y_pow_ex {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ) :
    generalWord 1 ((paramToYZ n u * FreeGroup.of 0) ^ k) =
      ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k := by
  rw [generalWord_def, map_pow, map_mul, yzEmbed_of_zero, yzEmbed_paramToYZ, zpow_neg, zpow_one,
    zpow_one, conj_inv_pow_ex,
    show genY n * (paramEmbed n u * genY n)⁻¹ * (genY n)⁻¹ =
      (paramEmbed n u)⁻¹ * (genY n)⁻¹ by group]

private theorem of_zero_zpow_ne_one {s : ℤ} (hs : s ≠ 0) :
    (FreeGroup.of (0 : Fin 1)) ^ s ≠ 1 := by
  intro h
  have hp := congrArg (Multiplicative.toAdd ∘ FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ)]) h
  simp only [Function.comp_apply, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, map_one, toAdd_one] at hp
  exact hs hp

private theorem case42_w_eq_altProd (s₁ q s₂ : ℤ) :
    (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂ =
      altProd Fin.succ 0 (FreeGroup.of 0 ^ s₁) [(q, FreeGroup.of 0 ^ s₂)] := by
  simp [altProd_cons, altProd_nil]

private theorem ne_inv_y_mul_param_pow {s₁ q s₂ : ℤ} (hs₁ : s₁ ≠ 0) (hq : q ≠ 0)
    (u : FreeGroup (Fin 1)) (k : ℕ) :
    (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂ ≠
      ((FreeGroup.of 0)⁻¹ * paramToYZ 1 u) ^ k := by
  intro heq
  rw [case42_w_eq_altProd] at heq
  by_cases hu : u = 1
  · subst hu
    simp only [map_one, mul_one] at heq
    by_cases hk : k = 0
    · subst hk
      simp only [pow_zero] at heq
      have h1 : (1 : FreeGroup (Fin 2)) = altProd Fin.succ 0 1 [] := by simp
      rw [h1] at heq
      exact of_zero_zpow_ne_one hs₁
        ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
          (isAltNormal_singleton hq _) isAltNormal_nil).mp heq).1
    · have hne : -(k : ℤ) ≠ 0 := by omega
      have hz : ((FreeGroup.of (0 : Fin 2))⁻¹) ^ k =
          altProd Fin.succ 0 1 [(-(k : ℤ), 1)] := by
        rw [altProd_cons, altProd_nil, map_one, one_mul, mul_one, zpow_neg, zpow_natCast, inv_pow]
      rw [hz] at heq
      exact of_zero_zpow_ne_one hs₁
        ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
          (isAltNormal_singleton hq _) (isAltNormal_singleton hne _)).mp heq).1
  · have hs_norm : IsAltNormal (List.replicate k (-1, u)) :=
      ⟨fun p hp ↦ by simp [List.eq_of_mem_replicate hp],
        fun p hp ↦ by rw [List.eq_of_mem_replicate (List.mem_of_mem_dropLast hp)]; exact hu⟩
    have hprod : ((FreeGroup.of (0 : Fin 2))⁻¹ * paramToYZ 1 u) ^ k =
        altProd Fin.succ 0 1 (List.replicate k (-1, u)) := by
      simp [altProd_def, paramToYZ_def, List.map_replicate]
    rw [hprod] at heq
    exact of_zero_zpow_ne_one hs₁
      ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
        (isAltNormal_singleton hq _) hs_norm).mp heq).1

/-- Case 4.2 free-group non-distributivity (`main.tex`, lines 318--324): for nonzero integers
$s_1, q, s_2$ and $\varepsilon \in \{1, -1\}$, the word $W_{\varepsilon, w}$ with
$w = z^{s_1} y^q z^{s_2}$ fails right self-distributivity `(q3)` on the free generators
$a, b, c, d \in \mathrm{FreeGroup}(\mathrm{Fin}\,4)$. -/
theorem case42_not_right_distrib_freeGroup (ε s₁ q s₂ : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hs₁ : s₁ ≠ 0) (hq : q ≠ 0) (hs₂ : s₂ ≠ 0) :
    let W := generalWord ε
      ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
    let a : FreeGroup (Fin 4) := FreeGroup.of 0
    let b : FreeGroup (Fin 4) := FreeGroup.of 1
    let c : FreeGroup (Fin 4) := FreeGroup.of 2
    let d : FreeGroup (Fin 4) := FreeGroup.of 3
    verbalOp₁ W c (verbalOp₁ W c a b) d ≠
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) := by
  dsimp only
  set w : FreeGroup (Fin 2) :=
    (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂
  intro heq
  have hq3 : ∀ x y z : FreeGroup (Fin 3 ⊕ Fin 1),
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x y) z =
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x z)
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) y z) := by
    intro x y z
    let φ : FreeGroup (Fin 4) →* FreeGroup (Fin 3 ⊕ Fin 1) :=
      FreeGroup.lift ![x, y, FreeGroup.of (Sum.inr 0), z]
    have hφ := congrArg φ heq
    have hc_eq : (fun i : Fin 1 ↦ (FreeGroup.of (Sum.inr i) : FreeGroup (Fin 3 ⊕ Fin 1))) =
        ![FreeGroup.of (Sum.inr 0)] := funext fun i ↦ by fin_cases i; rfl
    rw [hc_eq, verbalOpN_one_eq_verbalOp₁]
    simpa only [φ, map_verbalOp₁, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (![x, y, FreeGroup.of (Sum.inr 0), z] :
        Fin 4 → FreeGroup (Fin 3 ⊕ Fin 1)) 2 = FreeGroup.of (Sum.inr 0) from rfl,
      show (![x, y, FreeGroup.of (Sum.inr 0), z] :
        Fin 4 → FreeGroup (Fin 3 ⊕ Fin 1)) 3 = z from rfl] using hφ
  have hclass := generalWord_right_distrib_classification ε w hε hq3
  rcases hε with rfl | rfl
  · rcases hclass with h1 | ⟨s, h2⟩ | ⟨u, k, _, h3⟩ | ⟨u, h4⟩ | ⟨u, h5⟩ | ⟨u, k, _, h6⟩
    · exact generalWord_one_ne_coreWord w h1
    · have hw : w = FreeGroup.of 0 ^ s := generalWord_one_injective 1 <| by
        rw [h2, generalWord_of_zero_zpow, conjPowerWord_def]; group
      dsimp only [w] at hw
      rw [case42_w_eq_altProd] at hw
      by_cases hs : s = 0
      · subst hs
        have h1 : (FreeGroup.of (0 : Fin 2)) ^ (0 : ℤ) = altProd Fin.succ 0 1 [] := by simp
        rw [h1] at hw
        exact of_zero_zpow_ne_one hs₁
          ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
            (isAltNormal_singleton hq _) isAltNormal_nil).mp hw).1
      · have hz : (FreeGroup.of (0 : Fin 2)) ^ s = altProd Fin.succ 0 1 [(s, 1)] := by simp
        rw [hz] at hw
        exact of_zero_zpow_ne_one hs₁
          ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
            (isAltNormal_singleton hq _) (isAltNormal_singleton hs _)).mp hw).1
    · have hw : w = ((FreeGroup.of 0)⁻¹ * paramToYZ 1 u) ^ k :=
        generalWord_one_injective 1 (h3.trans (generalWord_inv_y_mul_param_pow_ex u k).symm)
      exact ne_inv_y_mul_param_pow hs₁ hq u k hw
    · have hw : w = (FreeGroup.of 0)⁻¹ * paramToYZ 1 u * FreeGroup.of 0 :=
        generalWord_one_injective 1 <| by
          rw [h4, generalWord_def, rightParamWord_def, map_mul, map_mul, map_inv, yzEmbed_of_zero,
            yzEmbed_paramToYZ]; group
      dsimp only [w] at hw
      rw [case42_w_eq_altProd] at hw
      by_cases hu : u = 1
      · subst hu
        simp only [map_one, mul_one, inv_mul_cancel] at hw
        have h1 : (1 : FreeGroup (Fin 2)) = altProd Fin.succ 0 1 [] := by simp
        rw [h1] at hw
        exact of_zero_zpow_ne_one hs₁
          ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
            (isAltNormal_singleton hq _) isAltNormal_nil).mp hw).1
      · have hr : (FreeGroup.of (0 : Fin 2))⁻¹ * paramToYZ 1 u * FreeGroup.of 0 =
            altProd Fin.succ 0 1 [(-1, u), (1, 1)] := by
          simp [altProd_cons, altProd_nil, paramToYZ_def, mul_assoc]
        have hr_norm : IsAltNormal [(-1, u), (1, 1)] :=
          ⟨fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> simp,
            fun p hp ↦ by
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.mem_singleton] at hp
              rw [hp]; exact hu⟩
        rw [hr] at hw
        exact of_zero_zpow_ne_one hs₁
          ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
            (isAltNormal_singleton hq _) hr_norm).mp hw).1
    · have hw : w = paramToYZ 1 u := generalWord_one_injective 1 <| by
        rw [h5, generalWord_def, leftParamWord_def, yzEmbed_paramToYZ]; group
      have hl : paramToYZ 1 u = altProd Fin.succ 0 u [] := by simp [paramToYZ_def]
      dsimp only [w] at hw
      rw [case42_w_eq_altProd, hl] at hw
      have hlist := ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero
        (isAltNormal_singleton hq _) isAltNormal_nil).mp hw).2
      simp at hlist
    · have hw : w = (paramToYZ 1 u * FreeGroup.of 0) ^ k :=
        generalWord_one_injective 1 (h6.trans (generalWord_param_mul_y_pow_ex u k).symm)
      have hwinv :
          (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ (-s₂) * FreeGroup.of 0 ^ (-q) *
              FreeGroup.of 1 ^ (-s₁) =
            ((FreeGroup.of 0)⁻¹ * paramToYZ 1 u⁻¹) ^ k := by
        calc (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ (-s₂) * FreeGroup.of 0 ^ (-q) *
                FreeGroup.of 1 ^ (-s₁)
            = w⁻¹ := by simp [w, zpow_neg]; group
          _ = ((paramToYZ 1 u * FreeGroup.of 0) ^ k)⁻¹ := by rw [hw]
          _ = ((FreeGroup.of 0)⁻¹ * paramToYZ 1 u⁻¹) ^ k := by
              rw [← inv_pow, mul_inv_rev, map_inv]
      exact ne_inv_y_mul_param_pow (neg_ne_zero.mpr hs₂) (neg_ne_zero.mpr hq) u⁻¹ k hwinv
  · let xProj : FreeGroup (Fin 3) →* Multiplicative ℤ :=
      FreeGroup.lift ![Multiplicative.ofAdd 1, 1, 1]
    have hxX : xProj (genX 1) = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
    have hxY : xProj (genY 1) = 1 := FreeGroup.lift_apply_of
    have hxZ : xProj genZ = 1 := FreeGroup.lift_apply_of
    have hxYZ : ∀ u : FreeGroup (Fin 2), xProj (yzEmbed 1 u) = 1 := fun u ↦
      DFunLike.congr_fun
        (by ext i; fin_cases i <;> simp [xProj, yzEmbed_def] :
          xProj.comp (yzEmbed 1) = 1) u
    have hxPar : ∀ u : FreeGroup (Fin 1), xProj (paramEmbed 1 u) = 1 := fun u ↦
      DFunLike.congr_fun
        (by ext i; fin_cases i; simp [xProj, paramEmbed_def] :
          xProj.comp (paramEmbed 1) = 1) u
    have hxL : xProj (generalWord (-1) w) = Multiplicative.ofAdd (-1) := by
      simp [generalWord_def, hxY, hxX, hxYZ]
    rcases hclass with h1 | ⟨s, h2⟩ | ⟨u, k, _, h3⟩ | ⟨u, h4⟩ | ⟨u, h5⟩ | ⟨u, k, _, h6⟩
    · let φYZ : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
        FreeGroup.lift ![1, FreeGroup.of 0, FreeGroup.of 1]
      have hφX : φYZ (genX 1) = 1 := FreeGroup.lift_apply_of
      have hφY : φYZ (genY 1) = FreeGroup.of 0 := FreeGroup.lift_apply_of
      have hφZ : φYZ genZ = FreeGroup.of 1 := FreeGroup.lift_apply_of
      have hφ := congrArg φYZ h1
      have hLHS : φYZ (generalWord (-1) w) =
          altProd Fin.succ 0 1
            [(1, FreeGroup.of 0 ^ (-s₂)), (-q, FreeGroup.of 0 ^ (-s₁)),
              (1, FreeGroup.of 0 ^ s₁), (q, FreeGroup.of 0 ^ s₂)] := by
        dsimp only [w]
        rw [case42_generalbigguy]
        simp only [map_mul, map_zpow, hφX, hφY, hφZ, neg_neg, zpow_one, one_zpow, mul_one]
        simp [altProd_cons, altProd_nil, mul_assoc]
      have hRHS : φYZ (coreWord 1) = altProd Fin.succ 0 1 [(2, 1)] := by
        rw [coreWord_def]
        simp only [map_mul, map_inv, hφX, hφY, inv_one, mul_one]
        simp [altProd_cons, altProd_nil, sq]
      have hL_norm : IsAltNormal
          [(1, FreeGroup.of (0 : Fin 1) ^ (-s₂)), (-q, FreeGroup.of 0 ^ (-s₁)),
            (1, FreeGroup.of 0 ^ s₁), (q, FreeGroup.of 0 ^ s₂)] := by
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp [hq]
        · intro p hp
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact of_zero_zpow_ne_one (neg_ne_zero.mpr hs₂)
          · exact of_zero_zpow_ne_one (neg_ne_zero.mpr hs₁)
          · exact of_zero_zpow_ne_one hs₁
      rw [hLHS, hRHS] at hφ
      have hlen := congrArg List.length
        ((altProd_eq_iff (Fin.succ_injective _) Fin.succ_ne_zero hL_norm
          (isAltNormal_singleton (by decide) _)).mp hφ).2
      simp at hlen
    · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h2
      simp [hxL, conjPowerWord_def, hxY, hxX] at hx
    · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h3
      simp [hxL, shiftedConjWord_def, hxY, hxX, hxPar] at hx
    · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h4
      simp [hxL, rightParamWord_def, hxY, hxX, hxPar] at hx
    · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h5
      simp [hxL, leftParamWord_def, hxY, hxX, hxPar] at hx
    · have hx := congrArg (Multiplicative.toAdd ∘ xProj) h6
      simp [hxL, hxY, hxX, hxPar] at hx

/-- Case 4.2 negative classification conclusion (`main.tex`, lines 318--324): for nonzero integers
$s_1, q, s_2$ and $\varepsilon \in \{1, -1\}$, the word $W_{\varepsilon, w}$ with
$w = z^{s_1} y^q z^{s_2}$ never induces a universal one-parameter verbal quandle across all
groups in universe `u`. -/
theorem case42_not_isQuandleOp.{u} (ε s₁ q s₂ : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hs₁ : s₁ ≠ 0) (hq : q ≠ 0) (hs₂ : s₂ ≠ 0) :
    ¬ ∀ (G : Type u) [Group G] (c : G),
      IsQuandleOp (verbalOp₁ (generalWord ε
        ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂))
        c) := by
  intro h
  set W := generalWord ε
    ((FreeGroup.of 1 : FreeGroup (Fin 2)) ^ s₁ * FreeGroup.of 0 ^ q * FreeGroup.of 1 ^ s₂)
  let e : FreeGroup (ULift.{u} (Fin 4)) ≃* FreeGroup (Fin 4) :=
    FreeGroup.freeGroupCongr Equiv.ulift
  have hfg : IsQuandleOp (verbalOp₁ W (FreeGroup.of (2 : Fin 4))) :=
    (isQuandleOp_verbalOp₁_congr_mulEquiv W e (FreeGroup.of (ULift.up 2))).mp
      (h (FreeGroup (ULift.{u} (Fin 4))) (FreeGroup.of (ULift.up 2)))
  exact case42_not_right_distrib_freeGroup ε s₁ q s₂ hε hs₁ hq hs₂
    (hfg.right_distrib (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 3))

/-! ### Section 4: Concrete Group Quandle, Yang--Baxter, and Negative Benchmarks -/

open PaperLib

/-- Takasaki core quandle identity on the cyclic group $\mathbb{Z}/5\mathbb{Z}$ (`main.tex`,
line 65): `coreOp` coincides with $2y - x$ (multiplicatively $y^2 x^{-1}$) and yields nontrivial
right- and left-quandle structures (`Quandle.RightQuandle`, `Quandle.RightShelf.Left`,
`Quandle.RightQuandle.AddCore`) and a non-degenerate Yang--Baxter solution. -/
theorem takasaki_zmod5_example :
    let c : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
    IsQuandleOp (verbalOp₁ (coreWord 1) c) ∧
    Nonempty (Quandle.RightQuandle (Multiplicative (ZMod 5))) ∧
    Nontrivial (Quandle.RightShelf.Left (Multiplicative (ZMod 5))) ∧
    Nontrivial (Quandle.RightQuandle.AddCore (ZMod 5)) ∧
    YangBaxter.IsNondegenerateYBESolution (quandleBraiding (verbalOp₁ (coreWord 1) c)) ∧
    (∀ a b : Multiplicative (ZMod 5), verbalOp₁ (coreWord 1) c a b = b ^ 2 * a⁻¹) := by
  dsimp only
  have hQ : IsQuandleOp (verbalOp₁ (coreWord 1) (Multiplicative.ofAdd (1 : ZMod 5))) := by
    rw [← verbalOpN_one_eq_verbalOp₁]; exact isQuandleOp_verbalOpN_coreWord ![_]
  have : Nontrivial (Multiplicative (ZMod 5)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)⟩⟩
  refine ⟨hQ, ⟨rightQuandleOfIsQuandleOp hQ⟩,
    (Quandle.RightShelf.Left.equiv _).symm.injective.nontrivial,
    ⟨⟨.ofVal 0, .ofVal 1,
      fun h ↦ absurd (congrArg Quandle.RightQuandle.AddCore.val h) (by decide)⟩⟩,
    isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp hQ, ?_⟩
  intro a b
  rw [← verbalOpN_one_eq_verbalOp₁, verbalOpN_coreWord, ← coreOp_apply, coreOp_eq_sq_mul_inv]

/-- Concrete benchmark on $S_4 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$ for the remaining
repaired families of Theorem 2, including the dual Case 5 counterexample
$W_0' = (z^{-1} y^{-1})^2 x (z y)^2$ (`main.tex`, lines 79--88, 327--333). -/
theorem repaired_families_perm_fin4_benchmark :
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let a : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let W₀' : FreeGroup (Fin 3) :=
      ((paramEmbed 1 (FreeGroup.of 0))⁻¹ * (genY 1)⁻¹) ^ 2 * genX 1 *
        (paramEmbed 1 (FreeGroup.of 0) * genY 1) ^ 2
    IsQuandleOp (verbalOp₁ W₀' c) ∧
    Nonempty (Quandle.RightQuandle (Equiv.Perm (Fin 4))) ∧
    Nontrivial (Quandle.RightShelf.Left (Equiv.Perm (Fin 4))) ∧
    YangBaxter.IsNondegenerateYBESolution (quandleBraiding (verbalOp₁ W₀' c)) ∧
    IsQuandleOp (verbalOp₁ (leftParamWord (FreeGroup.of 0)) c) ∧
    IsQuandleOp (verbalOp₁ (rightParamWord (FreeGroup.of 0)) c) ∧
    verbalOp₁ W₀' c a b ≠ verbalOp₁ (leftParamWord (FreeGroup.of 0)) c a b ∧
    verbalOp₁ W₀' c a b ≠ verbalOp₁ (rightParamWord (FreeGroup.of 0)) c a b := by
  dsimp only
  have hQ : IsQuandleOp (verbalOp₁ (((paramEmbed 1 (FreeGroup.of 0))⁻¹ * (genY 1)⁻¹) ^ 2 * genX 1 *
      (paramEmbed 1 (FreeGroup.of 0) * genY 1) ^ 2) (Equiv.swap (0 : Fin 4) 1)) := by
    rw [← verbalOpN_one_eq_verbalOp₁]
    exact isQuandleOp_verbalOpN_altRightNatPow (FreeGroup.of 0) 2 ![Equiv.swap (0 : Fin 4) 1]
  have hL : IsQuandleOp
      (verbalOp₁ (leftParamWord (FreeGroup.of 0)) (Equiv.swap (0 : Fin 4) 1)) := by
    rw [← verbalOpN_one_eq_verbalOp₁]; exact isQuandleOp_verbalOpN_leftParamWord _ ![_]
  have hR : IsQuandleOp
      (verbalOp₁ (rightParamWord (FreeGroup.of 0)) (Equiv.swap (0 : Fin 4) 1)) := by
    rw [← verbalOpN_one_eq_verbalOp₁]; exact isQuandleOp_verbalOpN_rightParamWord _ ![_]
  refine ⟨hQ, ⟨rightQuandleOfIsQuandleOp hQ⟩,
    (Quandle.RightShelf.Left.equiv (Equiv.Perm (Fin 4))).symm.injective.nontrivial,
    isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp hQ, hL, hR, ?_, ?_⟩
  · simp only [← verbalOpN_one_eq_verbalOp₁, verbalOpN_mul, verbalOpN_pow, verbalOpN_inv,
      verbalOpN_paramEmbed, verbalOpN_genY, verbalOpN_genX, verbalOpN_leftParamWord,
      FreeGroup.lift_apply_of, Matrix.cons_val_zero]
    decide
  · simp only [← verbalOpN_one_eq_verbalOp₁, verbalOpN_mul, verbalOpN_pow, verbalOpN_inv,
      verbalOpN_paramEmbed, verbalOpN_genY, verbalOpN_genX, verbalOpN_rightParamWord,
      FreeGroup.lift_apply_of, Matrix.cons_val_zero]
    decide

/-- Concrete negative benchmark on $S_4 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$: Case 2.2.2
($w = z$, $\varepsilon = -1$, `main.tex` lines 161--169) fails right self-distributivity `(q3)`. -/
theorem case222_perm_fin4_counterexample :
    let W := generalWord (-1) (FreeGroup.of 1 : FreeGroup (Fin 2))
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let a : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let d : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    verbalOp₁ W c (verbalOp₁ W c a b) d ≠
      verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) := by
  dsimp only
  simp only [verbalOp₁_generalWord, verbalOp₀_of_one, zpow_one, neg_neg]
  decide

end Papers.arxiv_2204_11308
