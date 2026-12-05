module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.CotangentHomology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cotangent Superalgebra Homology (`wt = -6`), Table 2 Refutation, and Type 3 Separation

Computes the degree-`2` and degree-`3` weighted super Chevalley–Eilenberg homology invariants at
primary weight `-6` (`engel-like-w3.tex`, Section 3, Table 2) for the 16-dimensional cotangent Lie
superalgebra `cotangentSuper`:

1. Universal `kerDim 2 (-6) = 38` for every 4-dimensional Lie algebra
   (`cotangentSuper_kerDim2_wtNeg6`), yielding the Case 1 refutation
   `table2_wt6_type5_kerDim2_printed_false` of the printed `KerD = 6` entry for `Type 5` in
   Table 2 (`engel-like-w3.tex:1220`).
2. Exact weight-`-6` homology `(kerDim 2 (-6), kerDim 3 (-6), betti 2 (-6))` over any field `K`
   with `(2 : K) ≠ 0` for generic `Type 3` (`38, 12, 18`), `Type 4` (`38, 10, 16`), and `Type 2`
   (`38, 10, 16`), via sparse polynomial-matrix pivot/kernel certificates on `spType3n` and
   `spType4n` and the universal isomorphism `type2_iso_type4`.
3. Direct weight-`-6` separation of generic `Type 3` from generic `Type 2` and `Type 4`
   (`cotangent_wtNeg6_separates_type3_from_type24`), resolving the weight-`-5` ambiguity
   `{Type 2, Type 3, Type 4}` into `{Type 3}` and `{Type 2, Type 4}`, together with an
   unconditional joint non-vacuity witness over `ℚ` (`cotangent_wtNeg6_nonvacuity`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

/-! ### Sparse Weight-`-6` Basis Tables and Triangular Certificates -/

section Wt6Certificates

private structure Wt6Cert where
  pivCols : List (List (ℕ × Poly4))
  pivRows : List ℕ
  pivTargets : List Poly4
  kerCols : List (List (ℕ × Poly4))
  kerRows : List ℕ
  kerTargets : List Poly4

private abbrev c1 : Poly4 := pC 1
private abbrev cm1 : Poly4 := pC (-1)
private abbrev c2 : Poly4 := pC 2
private abbrev cm2 : Poly4 := pC (-2)
private abbrev a4 : Poly4 → Poly4 → Poly4 := addPoly4

private abbrev words2_6 : List (Fin 2 → Fin 16) :=
  [![0, 15], ![1, 7], ![1, 11], ![1, 13], ![1, 14], ![2, 7], ![2, 11], ![2, 13], ![2, 14],
   ![3, 3], ![3, 5], ![3, 6], ![3, 9], ![3, 10], ![3, 12], ![4, 7], ![4, 11], ![4, 13], ![4, 14],
   ![5, 5], ![5, 6], ![5, 9], ![5, 10], ![5, 12], ![6, 6], ![6, 9], ![6, 10], ![6, 12], ![7, 8],
   ![8, 11], ![8, 13], ![8, 14], ![9, 9], ![9, 10], ![9, 12], ![10, 10], ![10, 12], ![12, 12]]

private abbrev words3_6 : List (Fin 3 → Fin 16) :=
  [![0, 0, 7], ![0, 0, 11], ![0, 0, 13], ![0, 0, 14], ![0, 1, 3], ![0, 1, 5], ![0, 1, 6],
   ![0, 1, 9], ![0, 1, 10], ![0, 1, 12], ![0, 2, 3], ![0, 2, 5], ![0, 2, 6], ![0, 2, 9],
   ![0, 2, 10], ![0, 2, 12], ![0, 3, 4], ![0, 3, 8], ![0, 4, 5], ![0, 4, 6], ![0, 4, 9],
   ![0, 4, 10], ![0, 4, 12], ![0, 5, 8], ![0, 6, 8], ![0, 8, 9], ![0, 8, 10], ![0, 8, 12],
   ![1, 2, 4], ![1, 2, 8], ![1, 4, 8], ![2, 4, 8]]

private abbrev certT3_6 : Wt6Cert where
  pivCols :=
    [[(16, c1)], [(23, c1)], [(14, c1)], [(19, c1)], [(22, c1)], [(26, c1)], [(27, c1)],
     [(21, c1)], [(24, c1)], [(31, c1)], [(8, c1)], [(17, c1)], [(15, c1)], [(20, c1)],
     [(25, c1)], [(9, c1)], [(3, c1), (15, cm2)], [(13, c1)],
     [(3, pX1 1), (12, c2), (15, pX1 (-2))], [(6, cm1), (9, pX1 1)]]
  pivRows :=
    [9, 19, 5, 11, 14, 22, 23, 13, 20, 15, 1, 10, 0, 12, 21, 2, 6, 32, 25, 3]
  pivTargets :=
    [c1, c1, cm1, c1, c1, c1, c1, c1, c1, c1, cm1, c1, c1, c1, c1, cm1, c2, pX0 1, pX0 2,
     a4 (pX0 (-1)) (pX1 (-1))]
  kerCols :=
    [[(0, c1)], [(1, c1)], [(2, c1)], [(4, c1)], [(5, c1)], [(7, c1)], [(6, cm1), (28, c1)],
     [(8, c1), (29, cm1)], [(9, c1), (30, cm1)], [(10, c1), (13, pX1 1), (20, pX0 (-1))],
     [(11, c1), (13, c1), (25, pX0 (-1))], [(17, cm1), (18, c1), (20, c1), (25, pX1 (-1))]]
  kerRows := [0, 1, 2, 4, 5, 7, 28, 8, 9, 10, 11, 17]
  kerTargets := [c1, c1, c1, c1, c1, c1, c1, c1, c1, c1, c1, cm1]

private abbrev certT4_6 : Wt6Cert where
  pivCols :=
    [[(16, c1)], [(22, c1)], [(26, c1)], [(23, c1)], [(27, c1)], [(20, c1)], [(25, c1)],
     [(30, c1)], [(17, c1)], [(21, c1)], [(31, c1)], [(7, c1)], [(15, c1)], [(19, c1)],
     [(24, c1)], [(8, c1)], [(11, c1)], [(7, cm1), (8, cm1), (9, cm1)], [(6, c1)],
     [(8, cm1), (11, c1), (15, cm1), (29, c1)],
     [(2, cm1), (7, c2), (9, c2), (11, c2), (15, cm2), (29, c2)],
     [(11, c1), (13, cm1), (15, cm1)]]
  pivRows :=
    [9, 14, 35, 19, 23, 12, 21, 16, 10, 13, 15, 2, 6, 11, 20, 1, 5, 0, 24, 26, 25, 8]
  pivTargets :=
    [c1, c1, c1, c1, c1, c1, c1, cm1, c1, c1, c1, c1, cm1, c1, c1, cm1, c1, c2, pX0 1,
     pX0 (-1), pX0 2, a4 (pX0 1) (pC 2)]
  kerCols :=
    [[(0, c1)], [(1, c1)], [(3, c1)], [(10, c1)], [(12, c1)], [(11, c1), (14, c1)],
     [(11, c1), (28, c1)], [(4, c1), (6, c1), (19, pX0 (-1))],
     [(5, cm1), (6, cm1), (8, cm1), (24, pX0 1)],
     [(17, cm1), (18, c1), (19, c1), (21, c1), (24, cm1)]]
  kerRows := [0, 1, 3, 10, 12, 14, 11, 4, 8, 17]
  kerTargets := [c1, c1, c1, c1, c1, c1, c1, c1, cm1, cm1]

private lemma wtNeg6_m2_check {K : Type*} [Field K] (c : StructConst4 K) (hc : c.IsJacobi)
    (k : ℕ) (x0 x1 x2 x3 : K) (spL : List (Fin 6 × Fin 4 × Poly4))
    (hsp : ∀ f : Fin 6 → Fin 4 → K, ∑ s : Fin 6, ∑ p : Fin 4, f s p * cCoord c s p =
      (spL.map fun t ↦ f t.1 t.2.1 * evalPoly4 x0 x1 x2 x3 t.2.2).sum)
    (cert : Wt6Cert) (hpNZ : ∀ p ∈ cert.pivTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0)
    (hkNZ : ∀ p ∈ cert.kerTargets, evalPoly4 x0 x1 x2 x3 p ≠ 0)
    (hcard : cert.pivCols.length + k = 32 := by rfl)
    (hk : cert.kerCols.length = k := by rfl)
    (hp : checkPivots sortWord2 spL words3_6 words2_6
      cert.pivCols cert.pivRows cert.pivTargets = true := by decide)
    (hker : checkKernels sortWord2 spL words3_6
      cert.kerCols cert.kerRows cert.kerTargets = true := by decide) :
    kerDim (cotangentSuper c hc) 3 (-6) = k :=
  triangular_of_checks c hc 2 cert.pivCols.length k (-6) x0 x1 x2 x3 sortWord2
    (wordEval_cotangent_two c hc · · ·) spL hsp words3_6 words2_6
    (by decide) (by decide) (by decide)
    ((cotangentSuper_spaceDim_wtNeg6 c hc).2.2.2.1.trans hcard.symm)
    cert.pivCols cert.pivRows cert.pivTargets rfl hp hpNZ
    cert.kerCols cert.kerRows cert.kerTargets hk hker hkNZ

private abbrev stdPolys6 : List Poly4 := [c1, cm1, c2, cm2]

private lemma nzStd6 {K : Type*} [Field K] {x0 x1 x2 x3 : K} (h2 : (2 : K) ≠ 0)
    (qs : List Poly4) (hqs : ∀ q ∈ qs, evalPoly4 x0 x1 x2 x3 q ≠ 0) {l : List Poly4}
    (hl : l.all (fun p ↦ (stdPolys6 ++ qs).any (p == ·)) = true := by decide) :
    ∀ p ∈ l, evalPoly4 x0 x1 x2 x3 p ≠ 0 :=
  evalPoly4_mem_of_mem (stdPolys6 ++ qs) l (forall_mem_append (fun _ h ↦ by
    simp only [stdPolys6, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [evalPoly4_pC, h2]) hqs) hl

end Wt6Certificates

/-! ### Weight `-6` Homology, Table 2 Refutation, and Type 3 Separation -/

section WeightNeg6

variable {K : Type*} [Field K]

/-- For every 4-dimensional Lie algebra `c`, `kerDim 2 (-6) = 38` because the degree-`1`
weight-`-6` chain space vanishes (`spaceDim 1 (-6) = 0`), forcing `boundary 1 (-6) = 0`. -/
theorem cotangentSuper_kerDim2_wtNeg6 (c : StructConst4 K) (hc : c.IsJacobi) :
    kerDim (cotangentSuper c hc) 2 (-6) = 38 := by
  have hsp := cotangentSuper_spaceDim_wtNeg6 c hc
  have hrn := LinearMap.finrank_range_add_finrank_ker (boundary (cotangentSuper c hc) 1 (-6))
  have h0 := (Submodule.finrank_le (LinearMap.range (boundary (cotangentSuper c hc) 1
    (-6)))).trans_eq (by rw [← spaceDim_def, hsp.2.1])
  rw [← spaceDim_def, hsp.2.2.1] at hrn
  rw [kerDim_succ]
  omega

/-- Refutation of the printed `KerD = 6` entry for `Type 5` at `(m = 2, w = -6)`: for all
parameters, the true cycle dimension is `38 ≠ 6`. -/
theorem table2_wt6_type5_kerDim2_printed_false (c142 c143 c234 : K) :
    kerDim (cotangentSuper (type5Struct c142 c143 c234) (type5_isJacobi c142 c143 c234)) 2 (-6)
      ≠ 6 := by
  rw [cotangentSuper_kerDim2_wtNeg6]
  decide

private lemma wtNeg6_summary (c : StructConst4 K) (hc : c.IsJacobi) {k3 b2 : ℕ}
    (hk3 : kerDim (cotangentSuper c hc) 3 (-6) = k3)
    (hb2 : 38 - (32 - k3) = b2 := by rfl) :
    let S := cotangentSuper c hc
    kerDim S 2 (-6) = 38 ∧ kerDim S 3 (-6) = k3 ∧ betti S 2 (-6) = b2 := by
  have hsp := cotangentSuper_spaceDim_wtNeg6 c hc
  have hk2 := cotangentSuper_kerDim2_wtNeg6 c hc
  exact ⟨hk2, hk3, by rw [betti_eq_sub_kerDim, hk2, hk3, hsp.2.2.2.1, hb2]⟩

/-- Weight-`-6` homology at `m = 2, 3` for generic `Type 3` (`(2 : K) ≠ 0`, `c144 ≠ 0`,
`c142 ≠ 0`, `c142 + c143 * c144 ≠ 0`): `kerDim 2 (-6) = 38`, `kerDim 3 (-6) = 12`, and
`betti 2 (-6) = 18`. -/
theorem cotangentSuper_wtNeg6_type3 (c142 c143 c144 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0) (hsum : c142 + c143 * c144 ≠ 0) :
    let S := cotangentSuper (type3Struct c142 c143 c144 c244)
      (type3_isJacobi c142 c143 c144 c244 hc144)
    kerDim S 2 (-6) = 38 ∧ kerDim S 3 (-6) = 12 ∧ betti S 2 (-6) = 18 := by
  let a : K := c142 / c144 ^ 3
  let b : K := c143 / c144 ^ 2
  have ha : a ≠ 0 := div_ne_zero hc142 (pow_ne_zero 3 hc144)
  have hab : -a + -b ≠ 0 := by
    rw [show -a + -b = -(c142 + c143 * c144) / c144 ^ 3 by dsimp [a, b]; field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hsum) (pow_ne_zero 3 hc144)
  have hk3n : kerDim (cotangentSuper (type3Struct a b 1 0) (type3_isJacobi a b 1 0 one_ne_zero))
      3 (-6) = 12 :=
    wtNeg6_m2_check (type3Struct a b 1 0) (type3_isJacobi a b 1 0 one_ne_zero) 12 a b 0 0
      spType3n (spType3n_ok a b) certT3_6
      (nzStd6 h2 [pX0 1, pX0 2, a4 (pX0 (-1)) (pX1 (-1))] (fun _ hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · simp [evalPoly4_pX0, ha]
        · simp [evalPoly4_pX0, h2, ha]
        · simpa [evalPoly4_add, evalPoly4_pX0, evalPoly4_pX1] using hab))
      (nzStd6 h2 [] (by simp))
  exact wtNeg6_summary _ _
    ((cotangentSuper_kerDim_eq (type3NormIso c142 c143 c144 c244 hc144) h2 3 (-6)).trans hk3n)

/-- Weight-`-6` homology at `m = 2, 3` for generic `Type 4` (`(2 : K) ≠ 0`, `c244 ≠ 0`,
`c231 ≠ 0`, `c231 + 2 * c244 ^ 2 ≠ 0`): `kerDim 2 (-6) = 38`, `kerDim 3 (-6) = 10`, and
`betti 2 (-6) = 16`. -/
theorem cotangentSuper_wtNeg6_type4 (c231 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc244 : c244 ≠ 0) (hc231 : c231 ≠ 0) (hc231' : c231 + 2 * c244 ^ 2 ≠ 0) :
    let S := cotangentSuper (type4Struct c231 c234 c244) (type4_isJacobi c231 c234 c244)
    kerDim S 2 (-6) = 38 ∧ kerDim S 3 (-6) = 10 ∧ betti S 2 (-6) = 16 := by
  let α : K := c231 / c244 ^ 2
  have hα : α ≠ 0 := div_ne_zero hc231 (pow_ne_zero 2 hc244)
  have hα2 : α + 2 ≠ 0 := by
    rw [show α + 2 = (c231 + 2 * c244 ^ 2) / c244 ^ 2 by dsimp [α]; field_simp]
    exact div_ne_zero hc231' (pow_ne_zero 2 hc244)
  have hk3n : kerDim (cotangentSuper (type4Struct α 1 1) (type4_isJacobi α 1 1)) 3 (-6) = 10 :=
    wtNeg6_m2_check (type4Struct α 1 1) (type4_isJacobi α 1 1) 10 α 0 0 0
      spType4n (spType4n_ok α) certT4_6
      (nzStd6 h2 [pX0 1, pX0 (-1), pX0 2, a4 (pX0 1) (pC 2)] (fun _ hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp [evalPoly4_pX0, hα]
        · simp [evalPoly4_pX0, hα]
        · simp [evalPoly4_pX0, h2, hα]
        · simpa [evalPoly4_add, evalPoly4_pX0, evalPoly4_pC] using hα2))
      (nzStd6 h2 [] (by simp))
  exact wtNeg6_summary _ _
    ((cotangentSuper_kerDim_eq (type4_normalize_iso c231 c234 c244 hc244) h2 3 (-6)).trans hk3n)

/-- Weight-`-6` homology at `m = 2, 3` for generic `Type 2` via `type2_iso_type4`:
`kerDim 2 (-6) = 38`, `kerDim 3 (-6) = 10`, and `betti 2 (-6) = 16`. -/
theorem cotangentSuper_wtNeg6_type2 (c143 c144 c234 c244 : K) (h2 : (2 : K) ≠ 0)
    (hc144 : c144 ≠ 0) (hD : c144 ^ 2 + 4 * c143 ≠ 0) (hD' : c144 ^ 2 - 4 * c143 ≠ 0)
    (hA : c144 * c234 - c244 ≠ 0) :
    let S := cotangentSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)
    kerDim S 2 (-6) = 38 ∧ kerDim S 3 (-6) = 10 ∧ betti S 2 (-6) = 16 := by
  have h4 := cotangentSuper_wtNeg6_type4 (-(c144 ^ 2 + 4 * c143) / c144 ^ 2)
    (1 / (c144 * c234 - c244)) 1 h2 one_ne_zero
    (div_ne_zero (neg_ne_zero.mpr hD) (pow_ne_zero 2 hc144))
    (by rw [show -(c144 ^ 2 + 4 * c143) / c144 ^ 2 + 2 * (1 : K) ^ 2 =
          (c144 ^ 2 - 4 * c143) / c144 ^ 2 by field_simp; ring]
        exact div_ne_zero hD' (pow_ne_zero 2 hc144))
  exact wtNeg6_summary _ _
    ((cotangentSuper_kerDim_eq (type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA) h2 3 (-6)).trans
      h4.2.1)

/-- Weight-`-6` Betti number `betti 2 (-6)` directly separates generic `Type 3` (`18`) from
generic `Type 4` (`16`) and generic `Type 2` (`16`) over any field `K` with `(2 : K) ≠ 0`. -/
theorem cotangent_wtNeg6_separates_type3_from_type24 (h2 : (2 : K) ≠ 0)
    (c142 c143 c144 c244 : K) (hc144 : c144 ≠ 0) (hc142 : c142 ≠ 0)
    (hcsum : c142 + c143 * c144 ≠ 0)
    (d231 d234 d244 : K) (hd244 : d244 ≠ 0) (hd231 : d231 ≠ 0)
    (hd231' : d231 + 2 * d244 ^ 2 ≠ 0)
    (b143 b144 b234 b244 : K) (hb144 : b144 ≠ 0) (hbD : b144 ^ 2 + 4 * b143 ≠ 0)
    (hbD' : b144 ^ 2 - 4 * b143 ≠ 0) (hbA : b144 * b234 - b244 ≠ 0) :
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type4Lie d231 d234 d244) ∧
    IsEmpty (Type3Lie c142 c143 c144 c244 hc144 ≃ₗ⁅K⁆ Type2Lie b143 b144 b234 b244 h2 hb144) := by
  have h3 := cotangentSuper_wtNeg6_type3 c142 c143 c144 c244 h2 hc144 hc142 hcsum
  have h4 := cotangentSuper_wtNeg6_type4 d231 d234 d244 h2 hd244 hd231 hd231'
  have h2' := cotangentSuper_wtNeg6_type2 b143 b144 b234 b244 h2 hb144 hbD hbD' hbA
  exact ⟨⟨fun e ↦ by have heq := cotangentSuper_betti_eq e h2 2 (-6); omega⟩,
    ⟨fun e ↦ by have heq := cotangentSuper_betti_eq e h2 2 (-6); omega⟩⟩

/-- Unconditional joint non-vacuity witness over `ℚ`: generic `Type 3` at `(1, 1, 1, 1)`,
`Type 4` at `(-5, 1, 1)`, and `Type 2` at `(1, 1, 2, 1)` simultaneously realize the weight-`-6`
Betti separation (`18 ≠ 16`) and are non-isomorphic. -/
theorem cotangent_wtNeg6_nonvacuity :
    betti (cotangentSuper (type3Struct (1 : ℚ) 1 1 1)
      (type3_isJacobi 1 1 1 1 one_ne_zero)) 2 (-6) = 18 ∧
    betti (cotangentSuper (type4Struct (-5 : ℚ) 1 1)
      (type4_isJacobi (-5) 1 1)) 2 (-6) = 16 ∧
    betti (cotangentSuper (type2Struct (1 : ℚ) 1 2 1)
      (type2_isJacobi 1 1 2 1 (by decide) one_ne_zero)) 2 (-6) = 16 ∧
    IsEmpty (Type3Lie (1 : ℚ) 1 1 1 one_ne_zero ≃ₗ⁅ℚ⁆ Type4Lie (-5 : ℚ) 1 1) ∧
    IsEmpty (Type3Lie (1 : ℚ) 1 1 1 one_ne_zero ≃ₗ⁅ℚ⁆
      Type2Lie (1 : ℚ) 1 2 1 (by decide) one_ne_zero) := by
  have hsum : (1 : ℚ) + 1 * 1 ≠ 0 := by rw [show (1 : ℚ) + 1 * 1 = 2 by ring]; decide
  have hd' : (-5 : ℚ) + 2 * 1 ^ 2 ≠ 0 := by rw [show (-5 : ℚ) + 2 * 1 ^ 2 = -3 by ring]; decide
  have hbD : (1 : ℚ) ^ 2 + 4 * 1 ≠ 0 := by rw [show (1 : ℚ) ^ 2 + 4 * 1 = 5 by ring]; decide
  have hbD' : (1 : ℚ) ^ 2 - 4 * 1 ≠ 0 := by rw [show (1 : ℚ) ^ 2 - 4 * 1 = -3 by ring]; decide
  have hbA : (1 : ℚ) * 2 - 1 ≠ 0 := by rw [show (1 : ℚ) * 2 - 1 = 1 by ring]; decide
  have h3 := cotangentSuper_wtNeg6_type3 (1 : ℚ) 1 1 1 (by decide) one_ne_zero one_ne_zero hsum
  have h4 := cotangentSuper_wtNeg6_type4 (-5 : ℚ) 1 1 (by decide) one_ne_zero (by decide) hd'
  have h2 := cotangentSuper_wtNeg6_type2 (1 : ℚ) 1 2 1 (by decide) one_ne_zero hbD hbD' hbA
  have hsep := cotangent_wtNeg6_separates_type3_from_type24 (K := ℚ) (by decide)
    1 1 1 1 one_ne_zero one_ne_zero hsum (-5) 1 1 one_ne_zero (by decide) hd'
    1 1 2 1 one_ne_zero hbD hbD' hbA
  exact ⟨h3.2.2, h4.2.2, h2.2.2, hsep.1, hsep.2⟩

end WeightNeg6

end Papers.arxiv_2212_14495
