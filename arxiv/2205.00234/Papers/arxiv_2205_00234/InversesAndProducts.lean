module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00234.Defs

import Mathlib.Tactic.FinCases

/-!
# Inverse Sets and Products of $\sigma$-A-Nuclei

Formalization of Section 3 (Part 1: inverse sets and products of $\sigma$-A-nuclei and their
component sets) of *Characteristic properties of $\sigma$-A-nuclei of a quasigroup*
(`arXiv:2205.00234`, lines 304–652), verified under standard Lean axioms.

## Main declarations
- `sigmaANucleus_inv`, `sigmaANucleusComp_inv`: general inverse set characterizations for
  $\sigma$-A-nuclei and all three component sets.
- `sigmaANucleus_perm12_right_inv`, `sigmaANucleusComp_perm12_right_inv_1`,
  `sigmaANucleusComp_perm12_right_inv_2`: Example (6)–(7) for $\sigma = (1\,2)$ and $v = r$.
- `thm2_left`, `thm2_right`, `thm2_mid`: Theorem 2, piecewise characterization
  of $(\prescript{\sigma}{}N_u^A)^{-1}$ and its non-trivial component sets.
- `table3Target`, `table3Target_eq`, `table3_eq`, `table3_1`, `table3_12`, `table3_13`,
  `table3_23`, `table3_123`, `table3_132`: Table 3 (, all 36 cells).
- `sigmaANucleus_mul_eq_empty_iff`, `sigmaANucleus_mul`, `sigmaANucleusComp_mul`,
  `thm3_left`, `thm3_right`, `thm3_mid`: Theorem 3, products of $\sigma$- and
  $\tau$-A-nuclei and their component sets.
- `table4Factor`, `table4Prod`, `table4Factor_eq`, `table4Prod_eq`, `table4_eq`,
  `table4_perm12_perm123_mid_0_repaired`, `table4_perm12_perm123_mid_1_repaired`,
  `table4_printed_line589_counterexample`, `table4_printed_line591_counterexample`: Table 4
  (, all 216 cells with the two $N_l^A \mapsto N_m^A$ repairs at lines 589, 591).

## Source correspondence
`main.tex` (`arXiv:2205.00234`, Section 3, lines 304–652):
- Example (6)–(7) (lines 311–333): `sigmaANucleus_perm12_right_inv`,
  `sigmaANucleusComp_perm12_right_inv_1`, `sigmaANucleusComp_perm12_right_inv_2`.
- Theorem 2 (, lines 342–412): `thm2_left`, `thm2_right`, `thm2_mid`.
- Table 3 (, lines 418–455): `table3Target`, `table3_eq`, `table3_*`.
- Empty product remark (line 459): `sigmaANucleus_mul_eq_empty_iff`.
- Theorem 3 (, lines 469–549): `sigmaANucleus_mul`, `sigmaANucleusComp_mul`,
  `thm3_left`, `thm3_right`, `thm3_mid`.
- Table 4 (, lines 558–650): `table4Factor`, `table4Prod`, `table4_eq`,
  `table4_perm12_perm123_mid_*_repaired`.

## Formalization Notes
- Table 3 (line 434): omits the `=` sign in
  $(\prescript{(1\,3)}{3}N_l^A)^{-1} = \prescript{(1\,3)}{1}N_l^A$.
- Table 4 (lines 589 and 591): the RHS entries for $\sigma = (1\,2)$, $\tau = (1\,2\,3)$, $u = m$
  print $\prescript{(1\,3)}{1}N_l^A$ and $\prescript{(1\,3)}{2}N_l^A$ in place of
  $\prescript{(1\,3)}{1}N_m^A$ and $\prescript{(1\,3)}{2}N_m^A$; refuted on `(Fin 3, +)` in
  `table4_printed_line589_counterexample` and `table4_printed_line591_counterexample`, and
  repaired in `table4Prod` and `table4_perm12_perm123_mid_*_repaired`.
-/

public section

namespace Papers.arxiv_2205_00234

open scoped Pointwise

section Inverses

variable {Q : Type*}

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem ofFixedIdx_eq_ite (i : Fin 3) :
    NucleusKind.ofFixedIdx i =
      if i = 0 then .right else if i = 1 then .left else .mid := by
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [NucleusKind.ofFixedIdx_0, ↓reduceIte]
  · rw [NucleusKind.ofFixedIdx_1]; decide
  · rw [NucleusKind.ofFixedIdx_2]; decide

/-- General inverse set characterization for $\sigma$-A-nuclei:
$(\prescript{\sigma}{}N_u^A)^{-1} = \prescript{\sigma^{-1}}{}N_v^A$ with
`v = ofFixedIdx (σ⁻¹.unop u.fixedIdx)` (cf. Remark 1 and Theorem 2). -/
theorem sigmaANucleus_inv (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) :
    (sigmaANucleus q σ u)⁻¹ =
      sigmaANucleus q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx)) := by
  ext φ
  rw [Set.mem_inv, mem_sigmaANucleus_inv_iff q σ u φ⁻¹, inv_inv]

/-- General inverse set characterization for component sets of $\sigma$-A-nuclei
(cf. Theorem 2, lines 342–370). -/
theorem sigmaANucleusComp_inv (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) (i : Fin 3) :
    (sigmaANucleusComp q σ u i)⁻¹ =
      sigmaANucleusComp q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx)) (σ⁻¹.unop i) := by
  ext f
  rw [Set.mem_inv, mem_sigmaANucleusComp_iff, mem_sigmaANucleusComp_iff]
  constructor
  · rintro ⟨θ, hθ, htr⟩
    have hθ_mem := (mem_sigmaANucleus_iff q σ u θ).mp hθ
    refine ⟨θ⁻¹, (mem_sigmaANucleus_inv_iff q σ u θ).mp hθ, ?_⟩
    rw [Isostrophism.inv_triple, hθ_mem.2.1, perm3_unop_inv_apply, htr, inv_inv]
  · rintro ⟨φ, hφ, htr⟩
    have hφ_mem :=
      (mem_sigmaANucleus_iff q σ⁻¹ (NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx)) φ).mp hφ
    refine ⟨φ⁻¹, (mem_sigmaANucleus_inv_iff q σ u φ⁻¹).mpr (by simpa only [inv_inv] using hφ), ?_⟩
    rw [Isostrophism.inv_triple, hφ_mem.2.1, htr]

/-- Example equation (6) (lines 311–315):
$(\prescript{(1\,2)}{}N_r^A)^{-1} = \prescript{(1\,2)}{}N_l^A$. -/
theorem sigmaANucleus_perm12_right_inv (q : Quasigroup Q) :
    (sigmaANucleus q perm12 .right)⁻¹ = sigmaANucleus q perm12 .left := by
  rw [sigmaANucleus_inv]
  simp only [perm12_inv, NucleusKind.fixedIdx_right, perm12_unop_0, NucleusKind.ofFixedIdx_1]

/-- Example equation (7), first component (lines 331–333):
$(\prescript{(1\,2)}{2}N_r^A)^{-1} = \prescript{(1\,2)}{1}N_l^A$. -/
theorem sigmaANucleusComp_perm12_right_inv_1 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm12 .right 1)⁻¹ = sigmaANucleusComp q perm12 .left 0 := by
  rw [sigmaANucleusComp_inv]
  simp only [perm12_inv, NucleusKind.fixedIdx_right, perm12_unop_0, NucleusKind.ofFixedIdx_1,
    perm12_unop_1]

/-- Example equation (7), second component (lines 331–333):
$(\prescript{(1\,2)}{3}N_r^A)^{-1} = \prescript{(1\,2)}{3}N_l^A$. -/
theorem sigmaANucleusComp_perm12_right_inv_2 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm12 .right 2)⁻¹ = sigmaANucleusComp q perm12 .left 2 := by
  rw [sigmaANucleusComp_inv]
  simp only [perm12_inv, NucleusKind.fixedIdx_right, perm12_unop_0, NucleusKind.ofFixedIdx_1,
    perm12_unop_2]

/-- Theorem 2(1) (, lines 345–352): inverse of the left $\sigma$-A-nucleus and its
non-trivial component sets. -/
theorem thm2_left (q : Quasigroup Q) (σ : Perm3) :
    let v : NucleusKind :=
      if σ⁻¹.unop 1 = 0 then .right else if σ⁻¹.unop 1 = 1 then .left else .mid
    (sigmaANucleus q σ .left)⁻¹ = sigmaANucleus q σ⁻¹ v ∧
      (sigmaANucleusComp q σ .left 0)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 0) ∧
      (sigmaANucleusComp q σ .left 2)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 2) := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  refine ⟨by simpa only [NucleusKind.fixedIdx_left] using sigmaANucleus_inv q σ .left,
    by simpa only [NucleusKind.fixedIdx_left] using sigmaANucleusComp_inv q σ .left 0,
    by simpa only [NucleusKind.fixedIdx_left] using sigmaANucleusComp_inv q σ .left 2⟩

/-- Theorem 2(2) (, lines 354–360): inverse of the right $\sigma$-A-nucleus and its
non-trivial component sets. -/
theorem thm2_right (q : Quasigroup Q) (σ : Perm3) :
    let v : NucleusKind :=
      if σ⁻¹.unop 0 = 0 then .right else if σ⁻¹.unop 0 = 1 then .left else .mid
    (sigmaANucleus q σ .right)⁻¹ = sigmaANucleus q σ⁻¹ v ∧
      (sigmaANucleusComp q σ .right 1)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 1) ∧
      (sigmaANucleusComp q σ .right 2)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 2) := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  refine ⟨by simpa only [NucleusKind.fixedIdx_right] using sigmaANucleus_inv q σ .right,
    by simpa only [NucleusKind.fixedIdx_right] using sigmaANucleusComp_inv q σ .right 1,
    by simpa only [NucleusKind.fixedIdx_right] using sigmaANucleusComp_inv q σ .right 2⟩

/-- Theorem 2(3) (, lines 361–368): inverse of the middle $\sigma$-A-nucleus and its
non-trivial component sets. -/
theorem thm2_mid (q : Quasigroup Q) (σ : Perm3) :
    let v : NucleusKind :=
      if σ⁻¹.unop 2 = 0 then .right else if σ⁻¹.unop 2 = 1 then .left else .mid
    (sigmaANucleus q σ .mid)⁻¹ = sigmaANucleus q σ⁻¹ v ∧
      (sigmaANucleusComp q σ .mid 0)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 0) ∧
      (sigmaANucleusComp q σ .mid 1)⁻¹ = sigmaANucleusComp q σ⁻¹ v (σ⁻¹.unop 1) := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  refine ⟨by simpa only [NucleusKind.fixedIdx_mid] using sigmaANucleus_inv q σ .mid,
    by simpa only [NucleusKind.fixedIdx_mid] using sigmaANucleusComp_inv q σ .mid 0,
    by simpa only [NucleusKind.fixedIdx_mid] using sigmaANucleusComp_inv q σ .mid 1⟩

end Inverses

section Table3

variable {Q : Type*}

private def table3Row1 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (1, .left, 0) | .left, 2 => (1, .left, 2)
  | .right, 1 => (1, .right, 1) | .right, 2 => (1, .right, 2)
  | .mid, 0 => (1, .mid, 0) | .mid, 1 => (1, .mid, 1)
  | .left, 1 => (1, .left, 1) | .right, 0 => (1, .right, 0) | .mid, 2 => (1, .mid, 2)

private def table3Row12 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (perm12, .right, 1) | .left, 2 => (perm12, .right, 2)
  | .right, 1 => (perm12, .left, 0) | .right, 2 => (perm12, .left, 2)
  | .mid, 1 => (perm12, .mid, 0) | .mid, 0 => (perm12, .mid, 1)
  | .left, 1 => (perm12, .right, 0) | .right, 0 => (perm12, .left, 1)
  | .mid, 2 => (perm12, .mid, 2)

private def table3Row13 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 2 => (perm13, .left, 0) | .left, 0 => (perm13, .left, 2)
  | .right, 2 => (perm13, .mid, 0) | .right, 1 => (perm13, .mid, 1)
  | .mid, 1 => (perm13, .right, 1) | .mid, 0 => (perm13, .right, 2)
  | .left, 1 => (perm13, .left, 1) | .right, 0 => (perm13, .mid, 2)
  | .mid, 2 => (perm13, .right, 0)

private def table3Row23 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (perm23, .mid, 0) | .left, 2 => (perm23, .mid, 1)
  | .right, 2 => (perm23, .right, 1) | .right, 1 => (perm23, .right, 2)
  | .mid, 0 => (perm23, .left, 0) | .mid, 1 => (perm23, .left, 2)
  | .left, 1 => (perm23, .mid, 2) | .right, 0 => (perm23, .right, 0)
  | .mid, 2 => (perm23, .left, 1)

private def table3Row123 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 2 => (perm132, .right, 1) | .left, 0 => (perm132, .right, 2)
  | .right, 1 => (perm132, .mid, 0) | .right, 2 => (perm132, .mid, 1)
  | .mid, 1 => (perm132, .left, 0) | .mid, 0 => (perm132, .left, 2)
  | .left, 1 => (perm132, .right, 0) | .right, 0 => (perm132, .mid, 2)
  | .mid, 2 => (perm132, .left, 1)

private def table3Row132 (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  match u, i with
  | .left, 2 => (perm123, .mid, 0) | .left, 0 => (perm123, .mid, 1)
  | .right, 2 => (perm123, .left, 0) | .right, 1 => (perm123, .left, 2)
  | .mid, 0 => (perm123, .right, 1) | .mid, 1 => (perm123, .right, 2)
  | .left, 1 => (perm123, .mid, 2) | .right, 0 => (perm123, .left, 1)
  | .mid, 2 => (perm123, .right, 0)

/-- Explicit lookup encoding all 36 cells of Table 3 (, lines 418–455). -/
def table3Target (σ : Perm3) (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  if σ = 1 then table3Row1 u i
  else if σ = perm12 then table3Row12 u i
  else if σ = perm13 then table3Row13 u i
  else if σ = perm23 then table3Row23 u i
  else if σ = perm123 then table3Row123 u i
  else table3Row132 u i

/-- Verification that `table3Target` matches `(σ⁻¹, ofFixedIdx (σ⁻¹.unop u.fixedIdx), σ⁻¹.unop i)`
across all `σ`, `u`, `i`. -/
theorem table3Target_eq (σ : Perm3) (u : NucleusKind) (i : Fin 3) :
    table3Target σ u i = (σ⁻¹, NucleusKind.ofFixedIdx (σ⁻¹.unop u.fixedIdx), σ⁻¹.unop i) := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases u <;> rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [table3Target, table3Row1, table3Row12, table3Row13, table3Row23, table3Row123,
      table3Row132, perm12_ne_one, perm13_ne_one, perm13_ne_perm12, perm23_ne_one,
      perm23_ne_perm12, perm23_ne_perm13, perm123_ne_one, perm123_ne_perm12, perm123_ne_perm13,
      perm123_ne_perm23, perm132_ne_one, perm132_ne_perm12, perm132_ne_perm13, perm132_ne_perm23,
      perm132_ne_perm123, ↓reduceIte, inv_one, perm12_inv, perm13_inv, perm23_inv, perm123_inv,
      perm132_inv, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, perm12_unop_0, perm12_unop_1,
      perm12_unop_2, perm13_unop_0, perm13_unop_1, perm13_unop_2, perm23_unop_0, perm23_unop_1,
      perm23_unop_2, perm123_unop_0, perm123_unop_1, perm123_unop_2, perm132_unop_0,
      perm132_unop_1, perm132_unop_2, NucleusKind.fixedIdx_left, NucleusKind.fixedIdx_right,
      NucleusKind.fixedIdx_mid, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1,
      NucleusKind.ofFixedIdx_2]

/-- Unified Table 3 identity (, lines 418–455). -/
theorem table3_eq (q : Quasigroup Q) (σ : Perm3) (u : NucleusKind) (i : Fin 3) :
    (sigmaANucleusComp q σ u i)⁻¹ =
      sigmaANucleusComp q (table3Target σ u i).1 (table3Target σ u i).2.1
        (table3Target σ u i).2.2 := by
  rw [table3Target_eq]
  exact sigmaANucleusComp_inv q σ u i

/-- Table 3, row $\sigma = \varepsilon$ (lines 426–427, all 6 cells). -/
theorem table3_1 (q : Quasigroup Q) :
    (sigmaANucleusComp q 1 .left 0)⁻¹ = sigmaANucleusComp q 1 .left 0 ∧
      (sigmaANucleusComp q 1 .right 1)⁻¹ = sigmaANucleusComp q 1 .right 1 ∧
      (sigmaANucleusComp q 1 .mid 0)⁻¹ = sigmaANucleusComp q 1 .mid 0 ∧
      (sigmaANucleusComp q 1 .left 2)⁻¹ = sigmaANucleusComp q 1 .left 2 ∧
      (sigmaANucleusComp q 1 .right 2)⁻¹ = sigmaANucleusComp q 1 .right 2 ∧
      (sigmaANucleusComp q 1 .mid 1)⁻¹ = sigmaANucleusComp q 1 .mid 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq,
      NucleusKind.ofFixedIdx_fixedIdx]

/-- Table 3, row $\sigma = (1\,2)$ (lines 429–432, all 6 cells). -/
theorem table3_12 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm12 .left 0)⁻¹ = sigmaANucleusComp q perm12 .right 1 ∧
      (sigmaANucleusComp q perm12 .right 1)⁻¹ = sigmaANucleusComp q perm12 .left 0 ∧
      (sigmaANucleusComp q perm12 .mid 1)⁻¹ = sigmaANucleusComp q perm12 .mid 0 ∧
      (sigmaANucleusComp q perm12 .left 2)⁻¹ = sigmaANucleusComp q perm12 .right 2 ∧
      (sigmaANucleusComp q perm12 .right 2)⁻¹ = sigmaANucleusComp q perm12 .left 2 ∧
      (sigmaANucleusComp q perm12 .mid 0)⁻¹ = sigmaANucleusComp q perm12 .mid 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, perm12_inv, NucleusKind.fixedIdx_left,
      NucleusKind.fixedIdx_right, NucleusKind.fixedIdx_mid, perm12_unop_0, perm12_unop_1,
      perm12_unop_2, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1, NucleusKind.ofFixedIdx_2]

/-- Table 3, row $\sigma = (1\,3)$ (lines 434–436, all 6 cells, supplying the omitted `=` in the
first cell of line 434). -/
theorem table3_13 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm13 .left 2)⁻¹ = sigmaANucleusComp q perm13 .left 0 ∧
      (sigmaANucleusComp q perm13 .right 2)⁻¹ = sigmaANucleusComp q perm13 .mid 0 ∧
      (sigmaANucleusComp q perm13 .mid 1)⁻¹ = sigmaANucleusComp q perm13 .right 1 ∧
      (sigmaANucleusComp q perm13 .left 0)⁻¹ = sigmaANucleusComp q perm13 .left 2 ∧
      (sigmaANucleusComp q perm13 .right 1)⁻¹ = sigmaANucleusComp q perm13 .mid 1 ∧
      (sigmaANucleusComp q perm13 .mid 0)⁻¹ = sigmaANucleusComp q perm13 .right 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, perm13_inv, NucleusKind.fixedIdx_left,
      NucleusKind.fixedIdx_right, NucleusKind.fixedIdx_mid, perm13_unop_0, perm13_unop_1,
      perm13_unop_2, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1, NucleusKind.ofFixedIdx_2]

/-- Table 3, row $\sigma = (2\,3)$ (lines 438–444, all 6 cells). -/
theorem table3_23 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm23 .left 0)⁻¹ = sigmaANucleusComp q perm23 .mid 0 ∧
      (sigmaANucleusComp q perm23 .right 2)⁻¹ = sigmaANucleusComp q perm23 .right 1 ∧
      (sigmaANucleusComp q perm23 .mid 0)⁻¹ = sigmaANucleusComp q perm23 .left 0 ∧
      (sigmaANucleusComp q perm23 .left 2)⁻¹ = sigmaANucleusComp q perm23 .mid 1 ∧
      (sigmaANucleusComp q perm23 .right 1)⁻¹ = sigmaANucleusComp q perm23 .right 2 ∧
      (sigmaANucleusComp q perm23 .mid 1)⁻¹ = sigmaANucleusComp q perm23 .left 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, perm23_inv, NucleusKind.fixedIdx_left,
      NucleusKind.fixedIdx_right, NucleusKind.fixedIdx_mid, perm23_unop_0, perm23_unop_1,
      perm23_unop_2, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1, NucleusKind.ofFixedIdx_2]

/-- Table 3, row $\sigma = (1\,2\,3)$ (lines 446–447, all 6 cells). -/
theorem table3_123 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm123 .left 2)⁻¹ = sigmaANucleusComp q perm132 .right 1 ∧
      (sigmaANucleusComp q perm123 .right 1)⁻¹ = sigmaANucleusComp q perm132 .mid 0 ∧
      (sigmaANucleusComp q perm123 .mid 1)⁻¹ = sigmaANucleusComp q perm132 .left 0 ∧
      (sigmaANucleusComp q perm123 .left 0)⁻¹ = sigmaANucleusComp q perm132 .right 2 ∧
      (sigmaANucleusComp q perm123 .right 2)⁻¹ = sigmaANucleusComp q perm132 .mid 1 ∧
      (sigmaANucleusComp q perm123 .mid 0)⁻¹ = sigmaANucleusComp q perm132 .left 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, perm123_inv, NucleusKind.fixedIdx_left,
      NucleusKind.fixedIdx_right, NucleusKind.fixedIdx_mid, perm132_unop_0, perm132_unop_1,
      perm132_unop_2, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1,
      NucleusKind.ofFixedIdx_2]

/-- Table 3, row $\sigma = (1\,3\,2)$ (lines 449–450, all 6 cells). -/
theorem table3_132 (q : Quasigroup Q) :
    (sigmaANucleusComp q perm132 .left 2)⁻¹ = sigmaANucleusComp q perm123 .mid 0 ∧
      (sigmaANucleusComp q perm132 .right 2)⁻¹ = sigmaANucleusComp q perm123 .left 0 ∧
      (sigmaANucleusComp q perm132 .mid 0)⁻¹ = sigmaANucleusComp q perm123 .right 1 ∧
      (sigmaANucleusComp q perm132 .left 0)⁻¹ = sigmaANucleusComp q perm123 .mid 1 ∧
      (sigmaANucleusComp q perm132 .right 1)⁻¹ = sigmaANucleusComp q perm123 .left 2 ∧
      (sigmaANucleusComp q perm132 .mid 1)⁻¹ = sigmaANucleusComp q perm123 .right 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaANucleusComp_inv, perm132_inv, NucleusKind.fixedIdx_left,
      NucleusKind.fixedIdx_right, NucleusKind.fixedIdx_mid, perm123_unop_0, perm123_unop_1,
      perm123_unop_2, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1,
      NucleusKind.ofFixedIdx_2]

end Table3

section Products

variable {Q : Type*}

/-- Empty product remark (line 459; see also `Set.mul_eq_empty`):
a product of two $\sigma$-A-nuclei is empty iff at least one factor is empty. -/
theorem sigmaANucleus_mul_eq_empty_iff (q : Quasigroup Q) (σ τ : Perm3) (u v : NucleusKind) :
    sigmaANucleus q σ u * sigmaANucleus q τ v = ∅ ↔
      sigmaANucleus q σ u = ∅ ∨ sigmaANucleus q τ v = ∅ :=
  Set.mul_eq_empty

/-- General product characterization for $\sigma$-A-nuclei (strictly generalizes the two-factor
nonemptiness assumption: left-factor nonemptiness alone suffices). -/
theorem sigmaANucleus_mul (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind)
    (hne₁ : (sigmaANucleus q σ (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx))).Nonempty) :
    sigmaANucleus q σ (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx)) * sigmaANucleus q τ u =
      sigmaANucleus q (σ * τ) u := by
  ext φ
  rw [Set.mem_mul, mem_sigmaANucleus_iff]
  constructor
  · rintro ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩
    rw [mem_sigmaANucleus_iff] at hθ₁ hθ₂
    refine ⟨(autostrophySubgroup q).mul_mem hθ₁.1 hθ₂.1, ?_, ?_⟩
    · rw [Isostrophism.mul_perm, hθ₁.2.1, hθ₂.2.1]
    · rw [Isostrophism.mul_triple, hθ₂.2.1]
      have hfix₁ : θ₁.triple (τ⁻¹.unop u.fixedIdx) = 1 := by
        simpa only [NucleusKind.fixedIdx_ofFixedIdx] using hθ₁.2.2
      rw [hfix₁, hθ₂.2.2, mul_one]
  · rintro ⟨hφ_aus, hφ_perm, hφ_fix⟩
    obtain ⟨θ₁, hθ₁⟩ := hne₁
    have hθ₁_mem := (mem_sigmaANucleus_iff q σ _ θ₁).mp hθ₁
    refine ⟨θ₁, hθ₁, θ₁⁻¹ * φ, ?_, mul_inv_cancel_left θ₁ φ⟩
    rw [mem_sigmaANucleus_iff]
    refine ⟨(autostrophySubgroup q).mul_mem ((autostrophySubgroup q).inv_mem hθ₁_mem.1) hφ_aus,
      ?_, ?_⟩
    · rw [Isostrophism.mul_perm, Isostrophism.inv_perm, hθ₁_mem.2.1, hφ_perm, inv_mul_cancel_left]
    · have hperm_eq : θ₁.perm.unop (φ.perm⁻¹.unop u.fixedIdx) = τ⁻¹.unop u.fixedIdx := by
        rw [hθ₁_mem.2.1, hφ_perm, mul_inv_rev, perm3_mul_unop_apply, perm3_unop_inv_apply]
      have hfix₁ : θ₁.triple (τ⁻¹.unop u.fixedIdx) = 1 := by
        simpa only [NucleusKind.fixedIdx_ofFixedIdx] using hθ₁_mem.2.2
      rw [Isostrophism.mul_triple, Isostrophism.inv_triple, hperm_eq, hfix₁, inv_one, hφ_fix,
        one_mul]

/-- General product characterization for component sets of $\sigma$-A-nuclei (left-factor
nonemptiness alone suffices, strictly generalizing the two-factor condition). -/
theorem sigmaANucleusComp_mul (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind) (i : Fin 3)
    (hne₁ : (sigmaANucleus q σ (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx))).Nonempty) :
    sigmaANucleusComp q σ (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx)) (τ⁻¹.unop i) *
      sigmaANucleusComp q τ u i =
      sigmaANucleusComp q (σ * τ) u i := by
  ext h
  rw [Set.mem_mul, mem_sigmaANucleusComp_iff]
  constructor
  · rintro ⟨f, hf, g, hg, rfl⟩
    rw [mem_sigmaANucleusComp_iff] at hf hg
    obtain ⟨θ₁, hθ₁, rfl⟩ := hf
    obtain ⟨θ₂, hθ₂, rfl⟩ := hg
    have hθ₂_mem := (mem_sigmaANucleus_iff q τ u θ₂).mp hθ₂
    refine ⟨θ₁ * θ₂, ?_, ?_⟩
    · rw [← sigmaANucleus_mul q σ τ u hne₁]
      exact Set.mul_mem_mul hθ₁ hθ₂
    · rw [Isostrophism.mul_triple, hθ₂_mem.2.1]
  · rintro ⟨φ, hφ, rfl⟩
    rw [← sigmaANucleus_mul q σ τ u hne₁, Set.mem_mul] at hφ
    obtain ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩ := hφ
    have hθ₂_mem := (mem_sigmaANucleus_iff q τ u θ₂).mp hθ₂
    refine ⟨θ₁.triple (τ⁻¹.unop i), ?_, θ₂.triple i, ?_, ?_⟩
    · exact (mem_sigmaANucleusComp_iff q σ _ (τ⁻¹.unop i) _).mpr ⟨θ₁, hθ₁, rfl⟩
    · exact (mem_sigmaANucleusComp_iff q τ u i _).mpr ⟨θ₂, hθ₂, rfl⟩
    · rw [Isostrophism.mul_triple, hθ₂_mem.2.1]

/-- Left-nucleus product characterization (strictly generalizing the two-factor nonemptiness
assumption: left-factor nonemptiness alone suffices). -/
theorem thm3_left (q : Quasigroup Q) (σ τ : Perm3) :
    let v : NucleusKind :=
      if τ⁻¹.unop 1 = 0 then .right else if τ⁻¹.unop 1 = 1 then .left else .mid
    (sigmaANucleus q σ v).Nonempty →
      sigmaANucleus q σ v * sigmaANucleus q τ .left = sigmaANucleus q (σ * τ) .left ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 0) * sigmaANucleusComp q τ .left 0 =
          sigmaANucleusComp q (σ * τ) .left 0 ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 2) * sigmaANucleusComp q τ .left 2 =
          sigmaANucleusComp q (σ * τ) .left 2 := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  intro hne₁
  have hne₁' :
      (sigmaANucleus q σ (NucleusKind.ofFixedIdx
        (τ⁻¹.unop NucleusKind.left.fixedIdx))).Nonempty := by
    simpa only [NucleusKind.fixedIdx_left] using hne₁
  refine ⟨by simpa only [NucleusKind.fixedIdx_left] using
      sigmaANucleus_mul q σ τ .left hne₁',
    by simpa only [NucleusKind.fixedIdx_left] using
      sigmaANucleusComp_mul q σ τ .left 0 hne₁',
    by simpa only [NucleusKind.fixedIdx_left] using
      sigmaANucleusComp_mul q σ τ .left 2 hne₁'⟩

/-- Right-nucleus product characterization (strictly generalizing the two-factor nonemptiness
assumption: left-factor nonemptiness alone suffices). -/
theorem thm3_right (q : Quasigroup Q) (σ τ : Perm3) :
    let v : NucleusKind :=
      if τ⁻¹.unop 0 = 0 then .right else if τ⁻¹.unop 0 = 1 then .left else .mid
    (sigmaANucleus q σ v).Nonempty →
      sigmaANucleus q σ v * sigmaANucleus q τ .right = sigmaANucleus q (σ * τ) .right ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 1) * sigmaANucleusComp q τ .right 1 =
          sigmaANucleusComp q (σ * τ) .right 1 ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 2) * sigmaANucleusComp q τ .right 2 =
          sigmaANucleusComp q (σ * τ) .right 2 := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  intro hne₁
  have hne₁' :
      (sigmaANucleus q σ (NucleusKind.ofFixedIdx
        (τ⁻¹.unop NucleusKind.right.fixedIdx))).Nonempty := by
    simpa only [NucleusKind.fixedIdx_right] using hne₁
  refine ⟨by simpa only [NucleusKind.fixedIdx_right] using
      sigmaANucleus_mul q σ τ .right hne₁',
    by simpa only [NucleusKind.fixedIdx_right] using
      sigmaANucleusComp_mul q σ τ .right 1 hne₁',
    by simpa only [NucleusKind.fixedIdx_right] using
      sigmaANucleusComp_mul q σ τ .right 2 hne₁'⟩

/-- Middle-nucleus product characterization (strictly generalizing the two-factor nonemptiness
assumption: left-factor nonemptiness alone suffices). -/
theorem thm3_mid (q : Quasigroup Q) (σ τ : Perm3) :
    let v : NucleusKind :=
      if τ⁻¹.unop 2 = 0 then .right else if τ⁻¹.unop 2 = 1 then .left else .mid
    (sigmaANucleus q σ v).Nonempty →
      sigmaANucleus q σ v * sigmaANucleus q τ .mid = sigmaANucleus q (σ * τ) .mid ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 0) * sigmaANucleusComp q τ .mid 0 =
          sigmaANucleusComp q (σ * τ) .mid 0 ∧
        sigmaANucleusComp q σ v (τ⁻¹.unop 1) * sigmaANucleusComp q τ .mid 1 =
          sigmaANucleusComp q (σ * τ) .mid 1 := by
  dsimp only
  rw [← ofFixedIdx_eq_ite]
  intro hne₁
  have hne₁' :
      (sigmaANucleus q σ (NucleusKind.ofFixedIdx
        (τ⁻¹.unop NucleusKind.mid.fixedIdx))).Nonempty := by
    simpa only [NucleusKind.fixedIdx_mid] using hne₁
  refine ⟨by simpa only [NucleusKind.fixedIdx_mid] using
      sigmaANucleus_mul q σ τ .mid hne₁',
    by simpa only [NucleusKind.fixedIdx_mid] using
      sigmaANucleusComp_mul q σ τ .mid 0 hne₁',
    by simpa only [NucleusKind.fixedIdx_mid] using
      sigmaANucleusComp_mul q σ τ .mid 1 hne₁'⟩

end Products

section Table4

variable {Q : Type*}

private def table4Col1 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.left, 0) | .left, 2 => (.left, 2) | .left, 1 => (.left, 1)
  | .right, 1 => (.right, 1) | .right, 2 => (.right, 2) | .right, 0 => (.right, 0)
  | .mid, 0 => (.mid, 0) | .mid, 1 => (.mid, 1) | .mid, 2 => (.mid, 2)

private def table4Col12 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.right, 1) | .left, 2 => (.right, 2) | .left, 1 => (.right, 0)
  | .right, 1 => (.left, 0) | .right, 2 => (.left, 2) | .right, 0 => (.left, 1)
  | .mid, 0 => (.mid, 1) | .mid, 1 => (.mid, 0) | .mid, 2 => (.mid, 2)

private def table4Col13 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.left, 2) | .left, 2 => (.left, 0) | .left, 1 => (.left, 1)
  | .right, 1 => (.mid, 1) | .right, 2 => (.mid, 0) | .right, 0 => (.mid, 2)
  | .mid, 0 => (.right, 2) | .mid, 1 => (.right, 1) | .mid, 2 => (.right, 0)

private def table4Col23 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.mid, 0) | .left, 2 => (.mid, 1) | .left, 1 => (.mid, 2)
  | .right, 1 => (.right, 2) | .right, 2 => (.right, 1) | .right, 0 => (.right, 0)
  | .mid, 0 => (.left, 0) | .mid, 1 => (.left, 2) | .mid, 2 => (.left, 1)

private def table4Col123 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.right, 2) | .left, 2 => (.right, 1) | .left, 1 => (.right, 0)
  | .right, 1 => (.mid, 0) | .right, 2 => (.mid, 1) | .right, 0 => (.mid, 2)
  | .mid, 0 => (.left, 2) | .mid, 1 => (.left, 0) | .mid, 2 => (.left, 1)

private def table4Col132 (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  match u, i with
  | .left, 0 => (.mid, 1) | .left, 2 => (.mid, 0) | .left, 1 => (.mid, 2)
  | .right, 1 => (.left, 2) | .right, 2 => (.left, 0) | .right, 0 => (.left, 1)
  | .mid, 0 => (.right, 1) | .mid, 1 => (.right, 2) | .mid, 2 => (.right, 0)

private def table4ColDispatch (τ : Perm3) (u : NucleusKind) (i : Fin 3) :
    NucleusKind × Fin 3 :=
  if τ = 1 then table4Col1 u i
  else if τ = perm12 then table4Col12 u i
  else if τ = perm13 then table4Col13 u i
  else if τ = perm23 then table4Col23 u i
  else if τ = perm123 then table4Col123 u i
  else table4Col132 u i

/-- Explicit lookup encoding the left factor $(v, j)$ across all 216 LHS cells of Table 4
(, lines 558–650). -/
def table4Factor (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) : NucleusKind × Fin 3 :=
  if σ = 1 then table4ColDispatch τ u i
  else if σ = perm12 then table4ColDispatch τ u i
  else if σ = perm13 then table4ColDispatch τ u i
  else if σ = perm23 then table4ColDispatch τ u i
  else if σ = perm123 then table4ColDispatch τ u i
  else table4ColDispatch τ u i

private def table4ProdPerm (σ τ : Perm3) : Perm3 :=
  if σ = 1 then τ
  else if σ = perm12 then
    if τ = 1 then perm12 else if τ = perm12 then 1 else if τ = perm13 then perm123
    else if τ = perm23 then perm132 else if τ = perm123 then perm13 else perm23
  else if σ = perm13 then
    if τ = 1 then perm13 else if τ = perm12 then perm132 else if τ = perm13 then 1
    else if τ = perm23 then perm123 else if τ = perm123 then perm23 else perm12
  else if σ = perm23 then
    if τ = 1 then perm23 else if τ = perm12 then perm123 else if τ = perm13 then perm132
    else if τ = perm23 then 1 else if τ = perm123 then perm12 else perm13
  else if σ = perm123 then
    if τ = 1 then perm123 else if τ = perm12 then perm23 else if τ = perm13 then perm12
    else if τ = perm23 then perm13 else if τ = perm123 then perm132 else 1
  else
    if τ = 1 then perm132 else if τ = perm12 then perm13 else if τ = perm13 then perm23
    else if τ = perm23 then perm12 else if τ = perm123 then 1 else perm123

/-- Explicit lookup encoding the repaired RHS $(\sigma\tau, u, i)$ across all 216 cells of Table 4
(, lines 558–650), repairing the $N_l^A \mapsto N_m^A$ typos at lines 589 and
591. -/
def table4Prod (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) : Perm3 × NucleusKind × Fin 3 :=
  (table4ProdPerm σ τ, u, i)

private theorem table4ColDispatch_eq (τ : Perm3) (u : NucleusKind) (i : Fin 3) :
    table4ColDispatch τ u i = (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx), τ⁻¹.unop i) := by
  rcases perm3_eq_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases u <;> rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [table4ColDispatch, table4Col1, table4Col12, table4Col13, table4Col23, table4Col123,
      table4Col132, perm12_ne_one, perm13_ne_one, perm13_ne_perm12, perm23_ne_one,
      perm23_ne_perm12, perm23_ne_perm13, perm123_ne_one, perm123_ne_perm12, perm123_ne_perm13,
      perm123_ne_perm23, perm132_ne_one, perm132_ne_perm12, perm132_ne_perm13, perm132_ne_perm23,
      perm132_ne_perm123, ↓reduceIte, inv_one, perm12_inv, perm13_inv, perm23_inv, perm123_inv,
      perm132_inv, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, perm12_unop_0, perm12_unop_1,
      perm12_unop_2, perm13_unop_0, perm13_unop_1, perm13_unop_2, perm23_unop_0, perm23_unop_1,
      perm23_unop_2, perm123_unop_0, perm123_unop_1, perm123_unop_2, perm132_unop_0,
      perm132_unop_1, perm132_unop_2, NucleusKind.fixedIdx_left, NucleusKind.fixedIdx_right,
      NucleusKind.fixedIdx_mid, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_1,
      NucleusKind.ofFixedIdx_2]

/-- Verification that `table4Factor` agrees with `(ofFixedIdx (τ⁻¹.unop u.fixedIdx), τ⁻¹.unop i)`
for all `(σ, τ, u, i)`. -/
theorem table4Factor_eq (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) :
    table4Factor σ τ u i = (NucleusKind.ofFixedIdx (τ⁻¹.unop u.fixedIdx), τ⁻¹.unop i) := by
  rw [← table4ColDispatch_eq τ u i]
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [table4Factor, perm12_ne_one, perm13_ne_one, perm13_ne_perm12, perm23_ne_one,
      perm23_ne_perm12, perm23_ne_perm13, perm123_ne_one, perm123_ne_perm12, perm123_ne_perm13,
      perm123_ne_perm23, perm132_ne_one, perm132_ne_perm12, perm132_ne_perm13, perm132_ne_perm23,
      perm132_ne_perm123, ↓reduceIte]

/-- Verification that `table4Prod` agrees with `(σ * τ, u, i)` for all `(σ, τ, u, i)`. -/
theorem table4Prod_eq (σ τ : Perm3) (u : NucleusKind) (i : Fin 3) :
    table4Prod σ τ u i = (σ * τ, u, i) := by
  have hp : table4ProdPerm σ τ = σ * τ := by
    rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases perm3_eq_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [table4ProdPerm, perm12_ne_one, perm13_ne_one, perm13_ne_perm12, perm23_ne_one,
        perm23_ne_perm12, perm23_ne_perm13, perm123_ne_one, perm123_ne_perm12, perm123_ne_perm13,
        perm123_ne_perm23, perm132_ne_one, perm132_ne_perm12, perm132_ne_perm13,
        perm132_ne_perm23, perm132_ne_perm123, ↓reduceIte, one_mul, mul_one, perm12_mul_self,
        perm13_mul_self, perm23_mul_self, perm12_mul_perm13, perm12_mul_perm23, perm13_mul_perm12,
        perm13_mul_perm23, perm23_mul_perm12, perm23_mul_perm13, perm123_mul_perm123,
        perm132_mul_perm132, perm123_mul_perm132, perm132_mul_perm123] <;>
      apply perm3_ext <;>
      simp only [perm3_mul_unop_apply, perm12_unop_0, perm12_unop_1, perm12_unop_2,
        perm13_unop_0, perm13_unop_1, perm13_unop_2, perm23_unop_0, perm23_unop_1, perm23_unop_2,
        perm123_unop_0, perm123_unop_1, perm123_unop_2, perm132_unop_0, perm132_unop_1,
        perm132_unop_2]
  exact congrArg (fun p ↦ (p, u, i)) hp

/-- Unified Table 4 component-product identity for all `(σ, τ, u, i)` (left-factor nonemptiness
alone suffices). -/
theorem table4_eq (q : Quasigroup Q) (σ τ : Perm3) (u : NucleusKind) (i : Fin 3)
    (hne₁ : (sigmaANucleus q σ (table4Factor σ τ u i).1).Nonempty) :
    sigmaANucleusComp q σ (table4Factor σ τ u i).1 (table4Factor σ τ u i).2 *
      sigmaANucleusComp q τ u i =
      sigmaANucleusComp q (table4Prod σ τ u i).1 (table4Prod σ τ u i).2.1
        (table4Prod σ τ u i).2.2 := by
  rw [table4Factor_eq, table4Prod_eq]
  rw [table4Factor_eq] at hne₁
  exact sigmaANucleusComp_mul q σ τ u i hne₁

private theorem perm12_mul_perm123 : perm12 * perm123 = perm13 := by
  apply perm3_ext <;>
    simp only [perm3_mul_unop_apply, perm12_unop_0, perm12_unop_1, perm12_unop_2,
      perm123_unop_0, perm123_unop_1, perm123_unop_2, perm13_unop_0, perm13_unop_1, perm13_unop_2]

/-- Repaired Table 4 cell (`σ = (1\,2)`, `τ = (1\,2\,3)`, `u = m`, `i = 1`):
$\prescript{(1\,2)}{3}N_l^A \prescript{(1\,2\,3)}{1}N_m^A = \prescript{(1\,3)}{1}N_m^A$. -/
theorem table4_perm12_perm123_mid_0_repaired (q : Quasigroup Q)
    (hne₁ : (sigmaANucleus q perm12 .left).Nonempty) :
    sigmaANucleusComp q perm12 .left 2 * sigmaANucleusComp q perm123 .mid 0 =
      sigmaANucleusComp q perm13 .mid 0 := by
  simpa only [NucleusKind.fixedIdx_mid, perm123_inv, perm132_unop_2, perm132_unop_0,
    NucleusKind.ofFixedIdx_1, perm12_mul_perm123] using
    sigmaANucleusComp_mul q perm12 perm123 .mid 0
      (by simpa only [NucleusKind.fixedIdx_mid, perm123_inv, perm132_unop_2,
        NucleusKind.ofFixedIdx_1] using hne₁)

/-- Repaired Table 4 cell (`σ = (1\,2)`, `τ = (1\,2\,3)`, `u = m`, `i = 2`):
$\prescript{(1\,2)}{1}N_l^A \prescript{(1\,2\,3)}{2}N_m^A = \prescript{(1\,3)}{2}N_m^A$. -/
theorem table4_perm12_perm123_mid_1_repaired (q : Quasigroup Q)
    (hne₁ : (sigmaANucleus q perm12 .left).Nonempty) :
    sigmaANucleusComp q perm12 .left 0 * sigmaANucleusComp q perm123 .mid 1 =
      sigmaANucleusComp q perm13 .mid 1 := by
  simpa only [NucleusKind.fixedIdx_mid, perm123_inv, perm132_unop_2, perm132_unop_1,
    NucleusKind.ofFixedIdx_1, perm12_mul_perm123] using
    sigmaANucleusComp_mul q perm12 perm123 .mid 1
      (by simpa only [NucleusKind.fixedIdx_mid, perm123_inv, perm132_unop_2,
        NucleusKind.ofFixedIdx_1] using hne₁)

/-- The cyclic additive quasigroup `(Fin 3, +)` used as a concrete witness in Table 4
errata counterexamples. -/
@[instance_reducible]
def fin3AddQuasigroup : Quasigroup (Fin 3) where
  mul := (· + ·)
  ldiv a b := b - a
  rdiv a b := a - b
  mul_ldiv_cancel a b := by fin_cases a <;> fin_cases b <;> decide
  ldiv_mul_cancel a b := by fin_cases a <;> fin_cases b <;> decide
  rdiv_mul_cancel a b := by fin_cases a <;> fin_cases b <;> decide
  mul_rdiv_cancel a b := by fin_cases a <;> fin_cases b <;> decide

theorem qmul_fin3AddQuasigroup (a b : Fin 3) :
    qmul fin3AddQuasigroup a b = a + b := by
  rw [qmul_def]
  rfl

private def fin3AddOneRPerm : RPerm (Fin 3) :=
  MulOpposite.op ⟨(· + 1), (· - 1),
    fun x ↦ by fin_cases x <;> decide, fun x ↦ by fin_cases x <;> decide⟩

private theorem fin3AddOneRPerm_apply (x : Fin 3) : fin3AddOneRPerm.unop x = x + 1 := (rfl)

private def fin3NegSubOneRPerm : RPerm (Fin 3) :=
  MulOpposite.op ⟨fun x ↦ -x - 1, fun x ↦ -x - 1,
    fun x ↦ by fin_cases x <;> decide, fun x ↦ by fin_cases x <;> decide⟩

private theorem fin3NegSubOneRPerm_apply (x : Fin 3) :
    fin3NegSubOneRPerm.unop x = -x - 1 := (rfl)

private theorem perm12_one_mem_fin3Add :
    (⟨perm12, fun _ ↦ 1⟩ : Isostrophism (Fin 3)) ∈
      sigmaANucleus fin3AddQuasigroup perm12 .left := by
  rw [mem_sigmaANucleus_iff, mem_autostrophySubgroup_iff]
  refine ⟨fun x hx ↦ ?_, rfl, rfl⟩
  rw [mulRel_iff, qmul_fin3AddQuasigroup] at hx ⊢
  simp only [perm12_inv, perm12_unop_0, perm12_unop_1, perm12_unop_2, rperm_one_unop_apply]
  rw [← hx]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;> decide

private def fin3ShiftTriple : Fin 3 → RPerm (Fin 3)
  | 0 => fin3AddOneRPerm
  | 1 => fin3NegSubOneRPerm
  | 2 => 1

private theorem perm123_shift_mem_fin3Add :
    (⟨perm123, fin3ShiftTriple⟩ : Isostrophism (Fin 3)) ∈
      sigmaANucleus fin3AddQuasigroup perm123 .mid := by
  rw [mem_sigmaANucleus_iff, mem_autostrophySubgroup_iff]
  refine ⟨fun x hx ↦ ?_, rfl, ?_⟩
  · rw [mulRel_iff, qmul_fin3AddQuasigroup] at hx ⊢
    simp only [perm123_inv, perm132_unop_0, perm132_unop_1, perm132_unop_2, fin3ShiftTriple,
      fin3AddOneRPerm_apply, fin3NegSubOneRPerm_apply, rperm_one_unop_apply]
    rw [← hx]
    generalize x 0 = a
    generalize x 1 = b
    fin_cases a <;> fin_cases b <;> decide
  · simp only [NucleusKind.fixedIdx_mid]; rfl

/-- Counterexample refuting the printed line 589 formula ($\prescript{(1\,3)}{1}N_l^A$ on the RHS)
on the additive quasigroup `(Fin 3, +)`. -/
theorem table4_printed_line589_counterexample :
    sigmaANucleusComp fin3AddQuasigroup perm12 .left 2 *
      sigmaANucleusComp fin3AddQuasigroup perm123 .mid 0 ≠
      sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 := by
  intro heq
  have h1 : (1 : RPerm (Fin 3)) ∈ sigmaANucleusComp fin3AddQuasigroup perm12 .left 2 :=
    (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, perm12_one_mem_fin3Add, rfl⟩
  have h2 : fin3AddOneRPerm ∈ sigmaANucleusComp fin3AddQuasigroup perm123 .mid 0 :=
    (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, perm123_shift_mem_fin3Add, rfl⟩
  have hmem : fin3AddOneRPerm ∈ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 := by
    rw [← heq]
    simpa only [one_mul] using Set.mul_mem_mul h1 h2
  obtain ⟨θ, hθ, hθ0⟩ := (mem_sigmaANucleusComp_iff _ _ _ _ _).mp hmem
  obtain ⟨hθ_aus, hθ_perm, hθ_fix⟩ := (mem_sigmaANucleus_iff _ _ _ _).mp hθ
  rw [mem_autostrophySubgroup_iff] at hθ_aus
  rw [NucleusKind.fixedIdx_left] at hθ_fix
  let x₁ : Fin 3 → Fin 3 := fun | 0 => 1 | 1 => 0 | 2 => 1
  let x₂ : Fin 3 → Fin 3 := fun | 0 => 1 | 1 => 1 | 2 => 2
  have h₁ := hθ_aus x₁ (by rw [mulRel_iff, qmul_fin3AddQuasigroup]; decide)
  have h₂ := hθ_aus x₂ (by rw [mulRel_iff, qmul_fin3AddQuasigroup]; decide)
  rw [mulRel_iff, qmul_fin3AddQuasigroup] at h₁ h₂
  simp only [hθ_perm, perm13_inv, perm13_unop_0, perm13_unop_1, perm13_unop_2, hθ0,
    hθ_fix, rperm_one_unop_apply, fin3AddOneRPerm_apply, x₁, x₂] at h₁ h₂
  have hcontra : ((1 : Fin 3) + 1) + 0 = ((2 : Fin 3) + 1) + 1 := h₁.trans h₂.symm
  revert hcontra
  decide

/-- Counterexample refuting the printed line 591 formula ($\prescript{(1\,3)}{2}N_l^A$ on the RHS)
on the additive quasigroup `(Fin 3, +)`. -/
theorem table4_printed_line591_counterexample :
    sigmaANucleusComp fin3AddQuasigroup perm12 .left 0 *
      sigmaANucleusComp fin3AddQuasigroup perm123 .mid 1 ≠
      sigmaANucleusComp fin3AddQuasigroup perm13 .left 1 := by
  intro heq
  have h1 : (1 : RPerm (Fin 3)) ∈ sigmaANucleusComp fin3AddQuasigroup perm12 .left 0 :=
    (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, perm12_one_mem_fin3Add, rfl⟩
  have h2 : fin3NegSubOneRPerm ∈ sigmaANucleusComp fin3AddQuasigroup perm123 .mid 1 :=
    (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, perm123_shift_mem_fin3Add, rfl⟩
  have hmem : fin3NegSubOneRPerm ∈ sigmaANucleusComp fin3AddQuasigroup perm13 .left 1 := by
    rw [← heq]
    simpa only [one_mul] using Set.mul_mem_mul h1 h2
  obtain ⟨θ, hθ, hθ1⟩ := (mem_sigmaANucleusComp_iff _ _ _ _ _).mp hmem
  have hfix := ((mem_sigmaANucleus_iff _ _ _ _).mp hθ).2.2
  rw [NucleusKind.fixedIdx_left, hθ1] at hfix
  have h0 := congrArg (fun f : RPerm (Fin 3) ↦ f.unop 0) hfix
  simp only [fin3NegSubOneRPerm_apply, rperm_one_unop_apply] at h0
  revert h0
  decide

end Table4

end Papers.arxiv_2205_00234

end
