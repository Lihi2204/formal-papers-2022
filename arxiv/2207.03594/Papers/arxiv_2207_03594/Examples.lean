module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03594.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Erratum 3 Counterexample, and Interlacing Graph (Examples 1.1, 3.1, 3.2)

Formalizes the concrete worked examples, the Example 3.1 denominator erratum counterexample, the
interlacing graph on representative sequences and its general $n$-clique bijection with rotational
sets, and the exact Figure 1 clique counts from Yee Ern Tan, *Counting rotational subsets of the
circle $\mathbb{R}/\mathbb{Z}$ under the angle-multiplying map $t \mapsto dt$*, arXiv:2207.03594
(`main.tex`, `\date{June 24, 2023}`).

## Main declarations

- **Example 1.1 (`main.tex`, lines 52–57)**:
  - `Papers.arxiv_2207_03594.example_1_1_orbit_1_15`:
    $\{1/15, 2/15, 4/15, 8/15\}$ is a $\sigma_2$-rotational orbit with rotation number $1/4$.
  - `Papers.arxiv_2207_03594.example_1_1_two_orbit_set`:
    $\{8/26, 17/26, 20/26, 23/26, 24/26, 25/26\}$ is a $\sigma_3$-rotational set with rotation
    number $4/6 = 2/3$, decomposing into two disjoint $\sigma_3$-rotational orbits of rotation
    number $2/3$.
- **Example 3.1 (`\label{alg}`, lines 200–204) and Erratum 3**:
  - `Papers.arxiv_2207_03594.example_3_1_inv`,
    `Papers.arxiv_2207_03594.example_3_1_repSeq`,
    `Papers.arxiv_2207_03594.example_3_1_repSeqToTuple`,
    `Papers.arxiv_2207_03594.example_3_1_periodicTuple`,
    `Papers.arxiv_2207_03594.example_3_1_orbit_1023`:
    explicit evaluation of the orbit-construction algorithm for $(d, p, q) = (4, 2, 5)$ and
    representative $3$-sequence $(0, 1, 1, 1, 2)$, giving the $\sigma_4$-rotational orbit
    $\{118/1023, 391/1023, 472/1023, 541/1023, 865/1023\}$.
  - `Papers.arxiv_2207_03594.counterexample_example_3_1_printed_1028`:
    disproof showing that the printed denominator $1028$ in `main.tex` line 203 is not
    $\sigma_4$-invariant (since $\sigma_4(472/1028) = 860/1028 \notin S_{1028}$) and hence neither
    rotational nor a rotational orbit.
- **Example 3.2 (`\label{alg2}`, lines 206–208) and Figure 1 (lines 210–299)**:
  - `Papers.arxiv_2207_03594.interlacingGraph`,
    `Papers.arxiv_2207_03594.interlacingGraph_adj_iff`:
    undirected interlacing graph on `RSequence (d - 1) q`.
  - `Papers.arxiv_2207_03594.isNClique_interlacingGraph_iff`,
    `Papers.arxiv_2207_03594.nCliqueEquivInterlacedStrictChain`,
    `Papers.arxiv_2207_03594.nCliqueEquivRotationalSet`:
    bijection between $n$-cliques in `interlacingGraph d q`, strictly increasing interlaced chains,
    and $n$-orbit $\sigma_d$-rotational sets of rotation number $p / q$.
  - `Papers.arxiv_2207_03594.example_3_2_card_vertices`,
    `Papers.arxiv_2207_03594.example_3_2_card_1_cliques`,
    `Papers.arxiv_2207_03594.example_3_2_card_2_cliques`,
    `Papers.arxiv_2207_03594.example_3_2_card_3_cliques`,
    `Papers.arxiv_2207_03594.example_3_2_card_cliques_ge_4`,
    `Papers.arxiv_2207_03594.example_3_2_cliqueFinset_cards`,
    `Papers.arxiv_2207_03594.example_3_2_total_rotational_sets`:
    exact counts for Figure 1 ($d = 4, q = 4$): $15$ vertices ($1$-cliques), $30$ edges
    ($2$-cliques), $16$ triangles ($3$-cliques), $0$ cliques of size $\ge 4$, and $61$ total
    $\sigma_4$-rotational sets with rotation number $p / 4$ ($\gcd(p, 4) = 1$).

## Source correspondence

- `main.tex`:
  - Example 1.1 (lines 52–57): `example_1_1_orbit_1_15`, `example_1_1_two_orbit_set`.
  - Example 3.1 (`\label{alg}`, lines 200–204): `example_3_1_inv`, `example_3_1_repSeq`,
    `example_3_1_repSeqToTuple`, `example_3_1_periodicTuple`, `example_3_1_orbit_1023`,
    `counterexample_example_3_1_printed_1028`.
  - Example 3.2 (`\label{alg2}`, lines 206–208) and Figure 1 (lines 210–299): `interlacingGraph`,
    `isNClique_interlacingGraph_iff`, `nCliqueEquivInterlacedStrictChain`,
    `nCliqueEquivRotationalSet`, `example_3_2_card_vertices`, `example_3_2_card_1_cliques`,
    `example_3_2_card_2_cliques`, `example_3_2_card_3_cliques`, `example_3_2_card_cliques_ge_4`,
    `example_3_2_cliqueFinset_cards`, `example_3_2_total_rotational_sets`.

## Formalization Notes

- **Erratum 3 (Example 3.1 denominator typo, `main.tex` line 203)**:
  For the periodic base-$4$ tuple $(0, 1, 3, 1, 2)$, the geometric-series denominator is
  $4^5 - 1 = 1023$, giving $118/1023$ and the $\sigma_4$-rotational orbit
  $\{118/1023, 391/1023, 472/1023, 541/1023, 865/1023\}$ (`example_3_1_orbit_1023`).
  The source prints denominator $1028$ in place of $1023$; the resulting set is not
  $\sigma_4$-invariant since $\sigma_4(472/1028) = 860/1028$ does not belong to it
  (`counterexample_example_3_1_printed_1028`).
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set
open scoped Combinatorics

/-! ### Private arithmetic and finite-circle helpers -/

section Helpers

private lemma unitCircleRep_nat_div {a n : ℕ} (han : a < n) :
    unitCircleRep (((a : ℝ) / (n : ℝ)) : UnitAddCircle) = (a : ℝ) / (n : ℝ) := by
  apply unitCircleRep_coe_of_mem_Ico
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast han)⟩

private lemma nat_div_coe_ne {a b n : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (((a : ℝ) / (n : ℝ)) : UnitAddCircle) ≠ (((b : ℝ) / (n : ℝ)) : UnitAddCircle) := by
  intro h
  have hrep := congrArg unitCircleRep h
  rw [unitCircleRep_nat_div ha, unitCircleRep_nat_div hb] at hrep
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab_r : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hn).mp hrep
  exact hab (Nat.cast_injective hab_r)

private lemma circleMulMap_nat_div (d a k n : ℕ) (hn : n ≠ 0)
    (h : d * a = n * ((d * a) / n) + k) :
    circleMulMap d (((a : ℝ) / (n : ℝ)) : UnitAddCircle) =
      (((k : ℝ) / (n : ℝ)) : UnitAddCircle) := by
  rw [circleMulMap_coe]
  have hmul : (d : ℝ) * ((a : ℝ) / (n : ℝ)) = ((d * a : ℕ) : ℝ) / (n : ℝ) := by
    push_cast
    ring
  rw [hmul]
  exact coe_add_nat_div_eq h hn

private lemma isRotationalWith_of_nat_div {d p q n : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq : p < q)
    (hn : n ≠ 0) (v : Fin q → ℕ) (hv_lt : ∀ i, v i < n) (hv_mono : StrictMono v)
    (hv_map : ∀ i : Fin q,
      (d * v i) % n = v ⟨(i.val + p) % q, Nat.mod_lt _ (by omega)⟩) :
    IsRotationalWith d p q
      (Finset.univ.image fun i : Fin q ↦ (((v i : ℝ) / (n : ℝ)) : UnitAddCircle)) := by
  let f : Fin q → UnitAddCircle := fun i ↦ (((v i : ℝ) / (n : ℝ)) : UnitAddCircle)
  refine isRotationalWith_of_finVec hd hp hpq f ?_ ?_ ?_
  · intro i j hij
    change unitCircleRep (f i) < unitCircleRep (f j)
    dsimp only [f]
    rw [unitCircleRep_nat_div (hv_lt i), unitCircleRep_nat_div (hv_lt j)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact div_lt_div_of_pos_right (by exact_mod_cast hv_mono hij) hn_pos
  · ext x
    simp [f]
  · intro i
    dsimp only [f]
    apply circleMulMap_nat_div d (v i) _ n hn
    rw [← hv_map i]
    exact (Nat.div_add_mod (d * v i) n).symm

end Helpers

/-! ### Example 1.1 (`main.tex`, lines 52–57) -/

section Example11

/-- Example 1.1 (part 1, `main.tex` line 52): $\{1/15, 2/15, 4/15, 8/15\}$ is a
$\sigma_2$-rotational orbit with rotation number $1/4$. -/
theorem example_1_1_orbit_1_15 :
    IsRotationalOrbitWith 2 1 4
      ({((1 / 15 : ℝ) : UnitAddCircle), ((2 / 15 : ℝ) : UnitAddCircle),
        ((4 / 15 : ℝ) : UnitAddCircle), ((8 / 15 : ℝ) : UnitAddCircle)} :
        Finset UnitAddCircle) := by
  rw [isRotationalOrbitWith_iff_coprime]
  refine ⟨?_, by decide⟩
  let v : Fin 4 → ℕ := ![1, 2, 4, 8]
  have hrot := isRotationalWith_of_nat_div (d := 2) (p := 1) (q := 4) (n := 15)
    (by decide) (by decide) (by decide) (by decide) v
    (by decide) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]) (by decide)
  have hset :
      (Finset.univ.image fun i : Fin 4 ↦ (((v i : ℝ) / (15 : ℝ)) : UnitAddCircle)) =
        ({((1 / 15 : ℝ) : UnitAddCircle), ((2 / 15 : ℝ) : UnitAddCircle),
          ((4 / 15 : ℝ) : UnitAddCircle), ((8 / 15 : ℝ) : UnitAddCircle)} :
          Finset UnitAddCircle) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.exists_fin_zero, or_false, Finset.mem_insert, Finset.mem_singleton, v,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    tauto
  exact hset ▸ hrot

/-- Example 1.1 (part 2, `main.tex` lines 53–57):
$A = \{8/26, 17/26, 20/26, 23/26, 24/26, 25/26\}$ is a $\sigma_3$-rotational set with rotation
number $4/6 = 2/3$, equal to the disjoint union of the two $\sigma_3$-rotational orbits
$O_1 = \{8/26, 24/26, 20/26\}$ and $O_2 = \{17/26, 25/26, 23/26\}$ of rotation number $2/3$. -/
theorem example_1_1_two_orbit_set :
    let A : Finset UnitAddCircle :=
      {((8 / 26 : ℝ) : UnitAddCircle), ((17 / 26 : ℝ) : UnitAddCircle),
       ((20 / 26 : ℝ) : UnitAddCircle), ((23 / 26 : ℝ) : UnitAddCircle),
       ((24 / 26 : ℝ) : UnitAddCircle), ((25 / 26 : ℝ) : UnitAddCircle)}
    let O₁ : Finset UnitAddCircle :=
      {((8 / 26 : ℝ) : UnitAddCircle), ((24 / 26 : ℝ) : UnitAddCircle),
       ((20 / 26 : ℝ) : UnitAddCircle)}
    let O₂ : Finset UnitAddCircle :=
      {((17 / 26 : ℝ) : UnitAddCircle), ((25 / 26 : ℝ) : UnitAddCircle),
       ((23 / 26 : ℝ) : UnitAddCircle)}
    IsRotationalWith 3 4 6 A ∧
      rotationNumber 4 6 = rotationNumber 2 3 ∧
      IsRotationalOrbitWith 3 2 3 O₁ ∧
      IsRotationalOrbitWith 3 2 3 O₂ ∧
      A = O₁ ∪ O₂ ∧
      Disjoint O₁ O₂ := by
  intro A O₁ O₂
  have hA : IsRotationalWith 3 4 6 A := by
    let v : Fin 6 → ℕ := ![8, 17, 20, 23, 24, 25]
    have hrot := isRotationalWith_of_nat_div (d := 3) (p := 4) (q := 6) (n := 26)
      (by decide) (by decide) (by decide) (by decide) v
      (by decide) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]) (by decide)
    have hset :
        (Finset.univ.image fun i : Fin 6 ↦ (((v i : ℝ) / (26 : ℝ)) : UnitAddCircle)) = A := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.exists_fin_zero, or_false, Finset.mem_insert, Finset.mem_singleton, A, v,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
      tauto
    exact hset ▸ hrot
  have hO₁ : IsRotationalOrbitWith 3 2 3 O₁ := by
    rw [isRotationalOrbitWith_iff_coprime]
    refine ⟨?_, by decide⟩
    let v : Fin 3 → ℕ := ![8, 20, 24]
    have hrot := isRotationalWith_of_nat_div (d := 3) (p := 2) (q := 3) (n := 26)
      (by decide) (by decide) (by decide) (by decide) v
      (by decide) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]) (by decide)
    have hset :
        (Finset.univ.image fun i : Fin 3 ↦ (((v i : ℝ) / (26 : ℝ)) : UnitAddCircle)) = O₁ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.exists_fin_zero, or_false, Finset.mem_insert, Finset.mem_singleton, O₁, v,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
      tauto
    exact hset ▸ hrot
  have hO₂ : IsRotationalOrbitWith 3 2 3 O₂ := by
    rw [isRotationalOrbitWith_iff_coprime]
    refine ⟨?_, by decide⟩
    let v : Fin 3 → ℕ := ![17, 23, 25]
    have hrot := isRotationalWith_of_nat_div (d := 3) (p := 2) (q := 3) (n := 26)
      (by decide) (by decide) (by decide) (by decide) v
      (by decide) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]) (by decide)
    have hset :
        (Finset.univ.image fun i : Fin 3 ↦ (((v i : ℝ) / (26 : ℝ)) : UnitAddCircle)) = O₂ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.exists_fin_zero, or_false, Finset.mem_insert, Finset.mem_singleton, O₂, v,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
      tauto
    exact hset ▸ hrot
  have hrot_eq : rotationNumber 4 6 = rotationNumber 2 3 := by
    norm_num [rotationNumber_apply]
  have hunion : A = O₁ ∪ O₂ := by
    ext x
    simp only [A, O₁, O₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [O₁, O₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact nat_div_coe_ne (a := 8) (b := 17) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 8) (b := 25) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 8) (b := 23) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 24) (b := 17) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 24) (b := 25) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 24) (b := 23) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 20) (b := 17) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 20) (b := 25) (n := 26) (by decide) (by decide) (by decide) h
    · exact nat_div_coe_ne (a := 20) (b := 23) (n := 26) (by decide) (by decide) (by decide) h
  exact ⟨hA, hrot_eq, hO₁, hO₂, hunion, hdisj⟩

end Example11

/-! ### Example 3.1 (`\label{alg}`, lines 200–204) and Erratum 3 -/

section Example31

private lemma zmod5_two_inv : ((2 : ℕ) : ZMod 5)⁻¹ = 3 := by
  have h1 : ((2 : ℕ) : ZMod 5) * 3 = 1 := by decide
  have h2 : ((2 : ℕ) : ZMod 5) * ((2 : ℕ) : ZMod 5)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 (by decide)
  calc ((2 : ℕ) : ZMod 5)⁻¹
      = ((2 : ℕ) : ZMod 5)⁻¹ * 1 := (mul_one _).symm
    _ = ((2 : ℕ) : ZMod 5)⁻¹ * (((2 : ℕ) : ZMod 5) * 3) := by rw [h1]
    _ = (((2 : ℕ) : ZMod 5)⁻¹ * ((2 : ℕ) : ZMod 5)) * 3 := (mul_assoc _ _ _).symm
    _ = 1 * 3 := by rw [mul_comm ((2 : ℕ) : ZMod 5)⁻¹, h2]
    _ = 3 := one_mul 3

/-- Example 3.1 (`main.tex` line 201): the multiplicative inverse of $2$ in $\mathbb{Z}/5\mathbb{Z}$
is $3$. -/
theorem example_3_1_inv : zmodInvNat 2 5 = 3 := by
  rw [zmodInvNat_def, zmod5_two_inv]
  rfl

/-- The representative $3$-sequence $(0, 1, 1, 1, 2)$ of length $5$ from Example 3.1. -/
def example_3_1_repSeq : RSequence 3 5 :=
  ⟨![0, 1, 1, 1, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Definitional equality for `example_3_1_repSeq`. -/
lemma example_3_1_repSeq_def :
    (example_3_1_repSeq : Fin 5 → Fin 3) = ![0, 1, 1, 1, 2] := by
  rfl

/-- Entrywise evaluation of `example_3_1_repSeq`. -/
@[simp] lemma example_3_1_repSeq_apply (i : Fin 5) :
    example_3_1_repSeq i = ![0, 1, 1, 1, 2] i := by
  rfl

/-- Example 3.1 (`main.tex` line 201): applying the orbit-construction algorithm to
`example_3_1_repSeq` with $(d, p, q) = (4, 2, 5)$ produces the $5$-tuple $(0, 1, 3, 1, 2)$. -/
theorem example_3_1_repSeqToTuple :
    let a := repSeqToTuple 4 2 5 (by decide) (by decide) (by decide) example_3_1_repSeq
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 1 ∧ a 4 = 2 := by
  intro a
  have h2inv : (2 : ZMod 5)⁻¹ = 3 := by simpa only [Nat.cast_ofNat] using zmod5_two_inv
  have hval (k : Fin 5) :
      (a ((k.val : ZMod 5) * (2 : ZMod 5)⁻¹) : ℕ) =
        if k.val ≤ 2 then (example_3_1_repSeq k).val else (example_3_1_repSeq k).val + 1 :=
    repSeqToTuple_mul_inv_val (d := 4) (p := 2) (q := 5)
      (by decide) (by decide) (by decide) (by decide) example_3_1_repSeq k
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · have h0 := hval 0
    have hidx : ((0 : Fin 5).val : ZMod 5) * (2 : ZMod 5)⁻¹ = 0 := by rw [h2inv]; decide
    rw [hidx] at h0
    simpa [example_3_1_repSeq_apply] using h0
  · have h2 := hval 2
    have hidx : ((2 : Fin 5).val : ZMod 5) * (2 : ZMod 5)⁻¹ = 1 := by rw [h2inv]; decide
    rw [hidx] at h2
    simpa [example_3_1_repSeq_apply] using h2
  · have h4 := hval 4
    have hidx : ((4 : Fin 5).val : ZMod 5) * (2 : ZMod 5)⁻¹ = 2 := by rw [h2inv]; decide
    rw [hidx] at h4
    simpa [example_3_1_repSeq_apply] using h4
  · have h1 := hval 1
    have hidx : ((1 : Fin 5).val : ZMod 5) * (2 : ZMod 5)⁻¹ = 3 := by rw [h2inv]; decide
    rw [hidx] at h1
    simpa [example_3_1_repSeq_apply] using h1
  · have h3 := hval 3
    have hidx : ((3 : Fin 5).val : ZMod 5) * (2 : ZMod 5)⁻¹ = 4 := by rw [h2inv]; decide
    rw [hidx] at h3
    simpa [example_3_1_repSeq_apply] using h3

/-- Example 3.1 (corrected denominator $4^5 - 1 = 1023$): the periodic base-$4$ tuple
$(0, 1, 3, 1, 2)$ represents $118 / 1023 \in \mathbb{R}/\mathbb{Z}$. -/
theorem example_3_1_periodicTuple :
    periodicTuple 4 5
        (repSeqToTuple 4 2 5 (by decide) (by decide) (by decide) example_3_1_repSeq) =
      ((118 / 1023 : ℝ) : UnitAddCircle) := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := example_3_1_repSeqToTuple
  rw [periodicTuple_def, periodicTupleReal_def, periodicTupleNat_def, Fin.sum_univ_five]
  have h0 : ((0 : Fin 5).val : ZMod 5) = 0 := rfl
  have h1 : ((1 : Fin 5).val : ZMod 5) = 1 := rfl
  have h2 : ((2 : Fin 5).val : ZMod 5) = 2 := rfl
  have h3 : ((3 : Fin 5).val : ZMod 5) = 3 := rfl
  have h4 : ((4 : Fin 5).val : ZMod 5) = 4 := rfl
  rw [h0, h1, h2, h3, h4, ha0, ha1, ha2, ha3, ha4]
  congr 1
  norm_num

/-- Example 3.1 (corrected denominator $1023$): the orbit generated by `example_3_1_repSeq`
is $\{118/1023, 391/1023, 472/1023, 541/1023, 865/1023\}$, which is a $\sigma_4$-rotational orbit
with rotation number $2/5$. -/
theorem example_3_1_orbit_1023 :
    let O_1023 : Finset UnitAddCircle :=
      {((118 / 1023 : ℝ) : UnitAddCircle), ((391 / 1023 : ℝ) : UnitAddCircle),
       ((472 / 1023 : ℝ) : UnitAddCircle), ((541 / 1023 : ℝ) : UnitAddCircle),
       ((865 / 1023 : ℝ) : UnitAddCircle)}
    orbitOfRepSeq 4 2 5 (by decide) (by decide) (by decide) example_3_1_repSeq = O_1023 ∧
      IsRotationalOrbitWith 4 2 5 O_1023 := by
  intro O_1023
  have h1 : circleMulMap 4 ((118 / 1023 : ℝ) : UnitAddCircle) =
      ((472 / 1023 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using circleMulMap_nat_div 4 118 472 1023 (by decide) (by decide)
  have h2 : circleMulMap 4 ((472 / 1023 : ℝ) : UnitAddCircle) =
      ((865 / 1023 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using circleMulMap_nat_div 4 472 865 1023 (by decide) (by decide)
  have h3 : circleMulMap 4 ((865 / 1023 : ℝ) : UnitAddCircle) =
      ((391 / 1023 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using circleMulMap_nat_div 4 865 391 1023 (by decide) (by decide)
  have h4 : circleMulMap 4 ((391 / 1023 : ℝ) : UnitAddCircle) =
      ((541 / 1023 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using circleMulMap_nat_div 4 391 541 1023 (by decide) (by decide)
  have hi1 : (circleMulMap 4)^[1] ((118 / 1023 : ℝ) : UnitAddCircle) =
      ((472 / 1023 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_one, h1]
  have hi2 : (circleMulMap 4)^[2] ((118 / 1023 : ℝ) : UnitAddCircle) =
      ((865 / 1023 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_succ_apply', hi1, h2]
  have hi3 : (circleMulMap 4)^[3] ((118 / 1023 : ℝ) : UnitAddCircle) =
      ((391 / 1023 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_succ_apply', hi2, h3]
  have hi4 : (circleMulMap 4)^[4] ((118 / 1023 : ℝ) : UnitAddCircle) =
      ((541 / 1023 : ℝ) : UnitAddCircle) := by
    rw [Function.iterate_succ_apply', hi3, h4]
  have horb_eq :
      orbitOfRepSeq 4 2 5 (by decide) (by decide) (by decide) example_3_1_repSeq = O_1023 := by
    rw [orbitOfRepSeq_def, example_3_1_periodicTuple]
    ext x
    rw [mem_circleMulOrbitFinset_iff]
    simp only [O_1023, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hi1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hi2)))
      · exact Or.inr (Or.inl hi3)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi4)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨3, by decide, hi3⟩
      · exact ⟨1, by decide, hi1⟩
      · exact ⟨4, by decide, hi4⟩
      · exact ⟨2, by decide, hi2⟩
  refine ⟨horb_eq, ?_⟩
  rw [← horb_eq]
  exact (isRotationalOrbitWith_orbitOfRepSeq (d := 4) (p := 2) (q := 5)
    (by decide) (by decide) (by decide) (by decide) example_3_1_repSeq).1

/-- Erratum 3 counterexample (`main.tex` line 203): using the printed denominator $1028$ in place
of $1023$ yields a set $S_{1028}$ that is not forward-invariant under $\sigma_4$
($\sigma_4(472/1028) = 860/1028 \notin S_{1028}$), hence neither $\sigma_4$-rotational nor a
$\sigma_4$-rotational orbit. -/
theorem counterexample_example_3_1_printed_1028 :
    let S_1028 : Finset UnitAddCircle :=
      {((118 / 1028 : ℝ) : UnitAddCircle), ((391 / 1028 : ℝ) : UnitAddCircle),
       ((472 / 1028 : ℝ) : UnitAddCircle), ((541 / 1028 : ℝ) : UnitAddCircle),
       ((865 / 1028 : ℝ) : UnitAddCircle)}
    circleMulMap 4 ((472 / 1028 : ℝ) : UnitAddCircle) ∉ S_1028 ∧
      ¬ IsRotationalWith 4 2 5 S_1028 ∧
      ¬ IsRotationalOrbitWith 4 2 5 S_1028 := by
  intro S_1028
  have hmap : circleMulMap 4 ((472 / 1028 : ℝ) : UnitAddCircle) =
      ((860 / 1028 : ℝ) : UnitAddCircle) := by
    simpa only [Nat.cast_ofNat] using circleMulMap_nat_div 4 472 860 1028 (by decide) (by decide)
  have hnotmem : circleMulMap 4 ((472 / 1028 : ℝ) : UnitAddCircle) ∉ S_1028 := by
    rw [hmap]
    simp only [S_1028, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact nat_div_coe_ne (a := 860) (b := 118) (n := 1028) (by decide) (by decide) (by decide)
    · exact nat_div_coe_ne (a := 860) (b := 391) (n := 1028) (by decide) (by decide) (by decide)
    · exact nat_div_coe_ne (a := 860) (b := 472) (n := 1028) (by decide) (by decide) (by decide)
    · exact nat_div_coe_ne (a := 860) (b := 541) (n := 1028) (by decide) (by decide) (by decide)
    · exact nat_div_coe_ne (a := 860) (b := 865) (n := 1028) (by decide) (by decide) (by decide)
  have hnotrot : ¬ IsRotationalWith 4 2 5 S_1028 := by
    intro hrot
    have hmem : ((472 / 1028 : ℝ) : UnitAddCircle) ∈ S_1028 := by simp [S_1028]
    exact hnotmem (hrot.circleMulMap_mem hmem)
  have hnotorb : ¬ IsRotationalOrbitWith 4 2 5 S_1028 := fun horb ↦
    hnotrot ((isRotationalOrbitWith_iff).mp horb).1
  exact ⟨hnotmem, hnotrot, hnotorb⟩

end Example31

/-! ### Example 3.2 (`\label{alg2}`, lines 206–208) and Figure 1 (lines 210–299) -/

section InterlacingGraphAndCliques

/-- The undirected interlacing graph on representative sequences `RSequence (d - 1) q`: two distinct
representative sequences are adjacent if and only if they can be interlaced (Example 3.2,
lines 206–208). -/
def interlacingGraph (d q : ℕ) : SimpleGraph (RSequence (d - 1) q) where
  Adj u v := u ≠ v ∧ CanBeInterlaced ![u, v]
  symm := ⟨by
    rintro u v ⟨hne, hI⟩
    obtain ⟨σ, hσ⟩ := (canBeInterlaced_iff _).mp hI
    let τ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1 * σ
    refine ⟨hne.symm, (canBeInterlaced_iff _).mpr ⟨τ, ?_⟩⟩
    have hcomp : ![v, u] ∘ ⇑τ = ![u, v] ∘ ⇑σ := by
      funext i
      change ![v, u] (Equiv.swap (0 : Fin 2) 1 (σ i)) = ![u, v] (σ i)
      generalize σ i = j
      fin_cases j <;> rfl
    rw [hcomp]
    exact hσ⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for adjacency in `interlacingGraph`. -/
lemma interlacingGraph_adj_def (d q : ℕ) (u v : RSequence (d - 1) q) :
    (interlacingGraph d q).Adj u v = (u ≠ v ∧ CanBeInterlaced ![u, v]) := by
  rfl

/-- Explicit order-and-wrap-around characterization of adjacency in `interlacingGraph d q`. -/
theorem interlacingGraph_adj_iff (d q : ℕ) (u v : RSequence (d - 1) q) :
    (interlacingGraph d q).Adj u v ↔
      (u < v ∧ ∀ j : Fin q, (hj : j.val + 1 < q) → v j ≤ u ⟨j.val + 1, hj⟩) ∨
      (v < u ∧ ∀ j : Fin q, (hj : j.val + 1 < q) → u j ≤ v ⟨j.val + 1, hj⟩) := by
  rw [interlacingGraph_adj_def, canBeInterlaced_iff]
  constructor
  · rintro ⟨hne, σ, hI⟩
    have ⟨hmono, hwrap⟩ := (isInterlacedOrder_iff (by decide : 1 ≤ 2) (![u, v] ∘ σ)).mp hI
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    have hle := hmono h01
    change ![u, v] (σ 0) ≤ ![u, v] (σ 1) at hle
    have hσ0 : σ 0 = 0 ∨ σ 0 = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (σ 0).isLt with h | h
      · exact Or.inl (Fin.ext (by simp only [Fin.val_zero]; omega))
      · exact Or.inr (Fin.ext h)
    have hσ1 : σ 1 = 0 ∨ σ 1 = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (σ 1).isLt with h | h
      · exact Or.inl (Fin.ext (by simp only [Fin.val_zero]; omega))
      · exact Or.inr (Fin.ext h)
    have hσ_ne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    rcases hσ0 with h0 | h0 <;> rcases hσ1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hσ_ne
    · left
      rw [h0, h1] at hle
      refine ⟨lt_of_le_of_ne hle hne, fun j hj ↦ ?_⟩
      have hw := hwrap j hj
      change ![u, v] (σ 1) j ≤ ![u, v] (σ 0) ⟨j.val + 1, hj⟩ at hw
      rwa [h0, h1] at hw
    · right
      rw [h0, h1] at hle
      refine ⟨lt_of_le_of_ne hle hne.symm, fun j hj ↦ ?_⟩
      have hw := hwrap j hj
      change ![u, v] (σ 1) j ≤ ![u, v] (σ 0) ⟨j.val + 1, hj⟩ at hw
      rwa [h0, h1] at hw
    · exact absurd (h0.trans h1.symm) hσ_ne
  · rintro (⟨hlt, hwrap⟩ | ⟨hlt, hwrap⟩)
    · refine ⟨hlt.ne, Equiv.refl _, (isInterlacedOrder_iff (by decide : 1 ≤ 2) _).mpr ⟨?_, ?_⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hlt.le
        · exact absurd hij (by decide)
        · exact le_rfl
      · intro j hj
        exact hwrap j hj
    · refine ⟨hlt.ne', Equiv.swap 0 1,
        (isInterlacedOrder_iff (by decide : 1 ≤ 2) _).mpr ⟨?_, ?_⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hlt.le
        · exact absurd hij (by decide)
        · exact le_rfl
      · intro j hj
        exact hwrap j hj

private lemma exists_min_of_total {α : Type*} [PartialOrder α] (T : Finset α)
    (hne : T.Nonempty) (htot : ∀ x ∈ T, ∀ y ∈ T, x ≤ y ∨ y ≤ x) :
    ∃ a ∈ T, ∀ x ∈ T, a ≤ x := by
  classical
  induction T using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert b s hbs ih =>
    by_cases hs : s.Nonempty
    · have htot_s : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x := fun x hx y hy ↦
        htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      obtain ⟨a, ha, ha_min⟩ := ih hs htot_s
      rcases htot b (Finset.mem_insert_self b s) a (Finset.mem_insert_of_mem ha) with hba | hab
      · refine ⟨b, Finset.mem_insert_self b s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_rfl
        · exact hba.trans (ha_min x hxs)
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hab
        · exact ha_min x hxs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨b, Finset.mem_singleton_self b, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]⟩

private lemma exists_orderEmb_of_total {α : Type*} [PartialOrder α] [DecidableEq α] :
    ∀ (m : ℕ) (T : Finset α), T.card = m → (∀ x ∈ T, ∀ y ∈ T, x ≤ y ∨ y ≤ x) →
      ∃ u : Fin m ↪o α, Finset.univ.image (fun i ↦ u i) = T := by
  intro m
  induction m with
  | zero =>
    intro T hT _
    refine ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i), ?_⟩
    rw [Finset.card_eq_zero.mp hT]
    simp
  | succ m ih =>
    intro T hT htot
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, ha_min⟩ := exists_min_of_total T hne htot
    let T' : Finset α := T.erase a
    have hT'_card : T'.card = m := by
      change (T.erase a).card = m
      rw [Finset.card_erase_of_mem ha, hT]
      rfl
    have hT'_tot : ∀ x ∈ T', ∀ y ∈ T', x ≤ y ∨ y ≤ x := fun x hx y hy ↦
      htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    obtain ⟨u', hu'⟩ := ih T' hT'_card hT'_tot
    let f : Fin (m + 1) → α := Fin.cons a u'
    have hf_strict : StrictMono f := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd hij (lt_irrefl _)
      · simp only [f, Fin.cons_zero, Fin.cons_succ]
        have hj_mem : u' j' ∈ T' := hu' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j')
        exact lt_of_le_of_ne (ha_min _ (Finset.mem_of_mem_erase hj_mem))
          (Finset.ne_of_mem_erase hj_mem).symm
      · exact absurd hij (by simp)
      · simp only [f, Fin.cons_succ]
        exact u'.strictMono (Fin.succ_lt_succ_iff.mp hij)
    refine ⟨OrderEmbedding.ofStrictMono f hf_strict, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, OrderEmbedding.coe_ofStrictMono]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simpa [f] using ha
      · have hi_mem : u' i' ∈ T' := hu' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i')
        exact Finset.mem_of_mem_erase hi_mem
    · intro hx
      by_cases hxa : x = a
      · exact ⟨0, by simp [f, hxa]⟩
      · have hx' : x ∈ T' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        rw [← hu', Finset.mem_image] at hx'
        obtain ⟨i', -, hi'⟩ := hx'
        exact ⟨i'.succ, by simpa [f] using hi'⟩

private lemma strictMono_fin_id_le {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ i : Fin n, i.val ≤ (g i).val := by
  have hstep : ∀ m : ℕ, ∀ hm : m < n, m ≤ (g ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (g ⟨m, Nat.lt_of_succ_lt hm⟩).val < (g ⟨m + 1, hm⟩).val :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hprev := ih (Nat.lt_of_succ_lt hm)
      omega
  intro i
  exact hstep i.val i.isLt

private lemma orderEmb_eq_of_image_eq {α : Type*} [PartialOrder α] [DecidableEq α] {n : ℕ}
    {u v : Fin n ↪o α}
    (h : Finset.univ.image (fun i ↦ u i) = Finset.univ.image (fun i ↦ v i)) :
    u = v := by
  have hex_g : ∀ i : Fin n, ∃ j : Fin n, v j = u i := fun i ↦ by
    have hi : u i ∈ Finset.univ.image (fun j ↦ v j) :=
      h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  have hex_h : ∀ j : Fin n, ∃ i : Fin n, u i = v j := fun j ↦ by
    have hj : v j ∈ Finset.univ.image (fun i ↦ u i) :=
      h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi⟩
  choose g hg using hex_g
  choose f hf using hex_h
  have hg_mono : StrictMono g := fun i₁ i₂ hi ↦ by
    have hlt : v (g i₁) < v (g i₂) := by rw [hg i₁, hg i₂]; exact u.strictMono hi
    exact v.lt_iff_lt.mp hlt
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦ by
    have hlt : u (f j₁) < u (f j₂) := by rw [hf j₁, hf j₂]; exact v.strictMono hj
    exact u.lt_iff_lt.mp hlt
  refine DFunLike.ext _ _ fun i ↦ ?_
  have h1 : i.val ≤ (g i).val := strictMono_fin_id_le hg_mono i
  have h2 : (g i).val ≤ (f (g i)).val := strictMono_fin_id_le hf_mono (g i)
  have hfg : f (g i) = i := u.injective (by rw [hf (g i), hg i])
  have hgi : g i = i := Fin.ext (by rw [hfg] at h2; omega)
  rw [← hg i, hgi]

/-- General $n$-clique characterization for `interlacingGraph d q` ($n \ge 1$): a finset `S` is
an $n$-clique if and only if it is the image of a strictly increasing interlaced chain
`u : InterlacedStrictChain (d - 1) q n hn`. -/
theorem isNClique_interlacingGraph_iff {d q n : ℕ} (hn : 1 ≤ n)
    (S : Finset (RSequence (d - 1) q)) :
    (interlacingGraph d q).IsNClique n S ↔
      ∃ u : InterlacedStrictChain (d - 1) q n hn,
        Finset.univ.image (fun i ↦ u.1 i) = S := by
  rw [SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hclique, hcard⟩
    have htot : ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x := by
      intro x hx y hy
      by_cases hxy : x = y
      · exact Or.inl hxy.le
      · have hadj := (interlacingGraph_adj_iff d q x y).mp (hclique hx hy hxy)
        rcases hadj with ⟨hlt, _⟩ | ⟨hlt, _⟩
        · exact Or.inl hlt.le
        · exact Or.inr hlt.le
    obtain ⟨u, hu_img⟩ := exists_orderEmb_of_total n S hcard htot
    have hlast_lt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    refine ⟨⟨u, fun j hj ↦ ?_⟩, hu_img⟩
    by_cases hn1 : n = 1
    · have hidx : (⟨n - 1, hlast_lt⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      rw [show (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 1, hlast_lt⟩ from rfl, hidx]
      exact (u ⟨0, hn⟩).monotone (Fin.mk_le_mk.mpr (Nat.le_succ j.val))
    · have hlt_idx : (⟨0, hn⟩ : Fin n) < ⟨n - 1, hlast_lt⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hlt_u : u ⟨0, hn⟩ < u ⟨n - 1, hlast_lt⟩ := u.strictMono hlt_idx
      have h0_mem : u ⟨0, hn⟩ ∈ S := hu_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hl_mem : u ⟨n - 1, hlast_lt⟩ ∈ S :=
        hu_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hadj := (interlacingGraph_adj_iff d q (u ⟨0, hn⟩) (u ⟨n - 1, hlast_lt⟩)).mp
        (hclique h0_mem hl_mem hlt_u.ne)
      rcases hadj with ⟨_, hwrap⟩ | ⟨hlt', _⟩
      · exact hwrap j hj
      · exact absurd (lt_trans hlt_u hlt') (lt_irrefl _)
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg u.1 h)
      rw [interlacingGraph_adj_iff]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · left
        refine ⟨u.1.strictMono hlt, fun k hk ↦ ?_⟩
        calc u.1 j k
            ≤ u.1 ⟨n - 1, by omega⟩ k :=
              u.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt)) k
          _ ≤ u.1 ⟨0, hn⟩ ⟨k.val + 1, hk⟩ := u.2 k hk
          _ ≤ u.1 i ⟨k.val + 1, hk⟩ :=
              u.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) _
      · right
        refine ⟨u.1.strictMono hlt, fun k hk ↦ ?_⟩
        calc u.1 i k
            ≤ u.1 ⟨n - 1, by omega⟩ k :=
              u.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt)) k
          _ ≤ u.1 ⟨0, hn⟩ ⟨k.val + 1, hk⟩ := u.2 k hk
          _ ≤ u.1 j ⟨k.val + 1, hk⟩ :=
              u.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) _
    · rw [Finset.card_image_of_injective _ u.1.injective, Finset.card_fin]

/-- Canonical equivalence between $n$-cliques of `interlacingGraph d q` ($n \ge 1$) and strictly
increasing interlaced chains `InterlacedStrictChain (d - 1) q n hn`. -/
noncomputable def nCliqueEquivInterlacedStrictChain (d q n : ℕ) (hn : 1 ≤ n) :
    { S : Finset (RSequence (d - 1) q) // (interlacingGraph d q).IsNClique n S } ≃
      InterlacedStrictChain (d - 1) q n hn := by
  let invFun : InterlacedStrictChain (d - 1) q n hn →
      { S : Finset (RSequence (d - 1) q) // (interlacingGraph d q).IsNClique n S } :=
    fun u ↦ ⟨Finset.univ.image (fun i ↦ u.1 i),
      (isNClique_interlacingGraph_iff hn _).mpr ⟨u, rfl⟩⟩
  have hbij : Function.Bijective invFun := by
    refine ⟨fun u v huv ↦ ?_, fun S ↦ ?_⟩
    · exact Subtype.ext (orderEmb_eq_of_image_eq (congrArg Subtype.val huv))
    · obtain ⟨u, hu⟩ := (isNClique_interlacingGraph_iff hn S.1).mp S.2
      exact ⟨u, Subtype.ext hu⟩
  exact (Equiv.ofBijective invFun hbij).symm

/-- Underlying clique finset of `(nCliqueEquivInterlacedStrictChain d q n hn).symm u`. -/
@[simp] theorem nCliqueEquivInterlacedStrictChain_symm_coe (d q n : ℕ) (hn : 1 ≤ n)
    (u : InterlacedStrictChain (d - 1) q n hn) :
    ((nCliqueEquivInterlacedStrictChain d q n hn).symm u).1 =
      Finset.univ.image (fun i ↦ u.1 i) := by
  rfl

/-- Canonical equivalence between $n$-cliques of `interlacingGraph d q` ($n \ge 1$) and $n$-orbit
$\sigma_d$-rotational sets with lowest-terms rotation number $p / q$ (Example 3.2,
lines 206–208). -/
noncomputable def nCliqueEquivRotationalSet (d p q n : ℕ)
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    { S : Finset (RSequence (d - 1) q) // (interlacingGraph d q).IsNClique n S } ≃
      { A : Finset UnitAddCircle // IsRotationalWith d (n * p) (n * q) A } :=
  (nCliqueEquivInterlacedStrictChain d q n hn).trans
    (rotationalSetEquivInterlacedStrictChain d p q n hd hp hpq_lt hpq hn).symm

/-- Definitional equality for `nCliqueEquivRotationalSet`. -/
lemma nCliqueEquivRotationalSet_def (d p q n : ℕ)
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    nCliqueEquivRotationalSet d p q n hd hp hpq_lt hpq hn =
      (nCliqueEquivInterlacedStrictChain d q n hn).trans
        (rotationalSetEquivInterlacedStrictChain d p q n hd hp hpq_lt hpq hn).symm := by
  rfl

/-- For any `Fintype`, `DecidableEq`, and `DecidableRel` instances on `interlacingGraph d q`,
the cardinality of `cliqueFinset n` equals
`Nat.card { S // (interlacingGraph d q).IsNClique n S }`. -/
theorem card_cliqueFinset_interlacingGraph (d q n : ℕ)
    [Fintype (RSequence (d - 1) q)] [DecidableEq (RSequence (d - 1) q)]
    [DecidableRel (interlacingGraph d q).Adj] :
    ((interlacingGraph d q).cliqueFinset n).card =
      Nat.card { S : Finset (RSequence (d - 1) q) // (interlacingGraph d q).IsNClique n S } := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_cliqueFinset_iff)

/-! ### Exact clique counts for Figure 1 (`d = 4, q = 4`, Example 3.2) -/

private lemma block_row_lt_mul' {q k : ℕ} (m : Fin q) (i : Fin k) :
    m.val * k + i.val < k * q := by
  have h1 : (m.val + 1) * k ≤ q * k := Nat.mul_le_mul_right k m.isLt
  rw [add_mul, one_mul, mul_comm q k] at h1
  omega

private noncomputable def rSequenceMulEquivInterlacedSigma (r q k : ℕ) (hk : 1 ≤ k) :
    RSequence r (k * q) ≃
      Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
        InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos j.val) := by
  let P : (Fin k →o RSequence r q) → Prop := fun s ↦
    ∀ m : Fin q, (hm : m.val + 1 < q) → s ⟨k - 1, by omega⟩ m ≤ s ⟨0, hk⟩ ⟨m.val + 1, hm⟩
  let e1 : RSequence r (k * q) ≃ { s : Fin k →o RSequence r q // P s } :=
    { toFun := fun f ↦
        let s₀ : Fin k → RSequence r q := fun i ↦
          ⟨fun m ↦ f ⟨m.val * k + i.val, block_row_lt_mul' m i⟩,
            fun m₁ m₂ hm ↦ f.monotone
              (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right k hm) _))⟩
        have hI : IsInterlacedOrder s₀ := by
          rw [isInterlacedOrder_iff_monotone]
          have hfeq : interlaceRepSeq s₀ = f := by
            funext t
            rw [interlaceRepSeq_def]
            exact congrArg f (Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod t.val k))
          rw [hfeq]
          exact f.monotone
        have ⟨hmono, hwrap⟩ := (isInterlacedOrder_iff hk s₀).mp hI
        ⟨⟨s₀, hmono⟩, hwrap⟩
      invFun := fun s ↦
        ⟨interlaceRepSeq (fun i ↦ s.1 i),
          (isInterlacedOrder_iff_monotone _).mp
            ((isInterlacedOrder_iff hk _).mpr ⟨s.1.monotone, s.2⟩)⟩
      left_inv := fun f ↦ by
        refine DFunLike.ext _ _ fun t ↦ ?_
        change interlaceRepSeq _ t = f t
        rw [interlaceRepSeq_def]
        exact congrArg f (Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod t.val k))
      right_inv := fun s ↦ by
        refine Subtype.ext (DFunLike.ext _ _ fun i ↦ DFunLike.ext _ _ fun m ↦ ?_)
        change interlaceRepSeq (fun i' ↦ s.1 i') ⟨m.val * k + i.val, block_row_lt_mul' m i⟩ =
          s.1 i m
        rw [interlaceRepSeq_mk] }
  let eJump := Combinatorics.monotoneEquivJumpStrictChain (α := RSequence r q) k hk
  let Q : (Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
      (Fin (j.val + 1) ↪o RSequence r q)) → Prop := fun x ↦
    ∀ m : Fin q, (hm : m.val + 1 < q) →
      x.2.2 ⟨x.1.val + 1 - 1, by omega⟩ m ≤ x.2.2 ⟨0, Nat.succ_pos x.1.val⟩ ⟨m.val + 1, hm⟩
  let e2 : { s : Fin k →o RSequence r q // P s } ≃
      { x : Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
          (Fin (j.val + 1) ↪o RSequence r q) // Q x } :=
    Equiv.subtypeEquiv eJump fun s ↦ by
      have hinv : eJump.symm (eJump s) = s := eJump.left_inv s
      have h0 : s ⟨0, hk⟩ = (eJump s).2.2 ⟨0, Nat.succ_pos (eJump s).1.val⟩ := by
        have h := Combinatorics.monotoneEquivJumpStrictChain_symm_zero (α := RSequence r q) k hk
          (j := (eJump s).1) (D := (eJump s).2.1) (r := (eJump s).2.2)
        have hs0 := congrArg (fun g : Fin k →o RSequence r q ↦ g ⟨0, hk⟩) hinv
        exact hs0.symm.trans h
      have hlast : s ⟨k - 1, by omega⟩ = (eJump s).2.2 ⟨(eJump s).1.val + 1 - 1, by omega⟩ := by
        have h := Combinatorics.monotoneEquivJumpStrictChain_symm_last (α := RSequence r q) k hk
          (j := (eJump s).1) (D := (eJump s).2.1) (r := (eJump s).2.2)
        have hsl := congrArg (fun g : Fin k →o RSequence r q ↦ g ⟨k - 1, by omega⟩) hinv
        have hidx : Fin.last (eJump s).1.val = ⟨(eJump s).1.val + 1 - 1, by omega⟩ :=
          Fin.ext (by simp [Fin.last])
        rw [hidx] at h
        exact hsl.symm.trans h
      simp only [P, Q, h0, hlast]
  let e3 : { x : Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
        (Fin (j.val + 1) ↪o RSequence r q) // Q x } ≃
      Σ j : Fin k, { D : Finset (Fin (k - 1)) // D.card = j.val } ×
        InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos j.val) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, ⟨x.1.2.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e1.trans e2).trans e3

private lemma finite_interlacedStrictChain (r q k : ℕ) (hk : 1 ≤ k) :
    Finite (InterlacedStrictChain r q k hk) := by
  have hfin_rseq : Finite (RSequence r q) :=
    Finite.of_injective (fun f : RSequence r q ↦ (f : Fin q → Fin r)) DFunLike.coe_injective
  have hfin_emb : Finite (Fin k ↪o RSequence r q) :=
    Finite.of_injective (fun u : Fin k ↪o RSequence r q ↦ (u : Fin k → RSequence r q))
      DFunLike.coe_injective
  exact Subtype.finite

private lemma choose_card_rSequence_eq_sum_interlaced (r q k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (r - 1 + k * q).choose (r - 1) =
      ∑ j : Fin k, (k - 1).choose j.val *
        Nat.card (InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos j.val)) := by
  have h1 : (r - 1 + k * q).choose (r - 1) = Nat.card (RSequence r (k * q)) := by
    rw [Nat.card_eq_fintype_card, card_rSequence r (k * q) hr]
  rw [h1, Nat.card_congr (rSequenceMulEquivInterlacedSigma r q k hk)]
  have hfin_fib : ∀ j : Fin k,
      Finite ({ D : Finset (Fin (k - 1)) // D.card = j.val } ×
        InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos j.val)) := fun j ↦ by
    have := finite_interlacedStrictChain r q (j.val + 1) (Nat.succ_pos j.val)
    infer_instance
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card]
  have hcard_D :
      Fintype.card { D : Finset (Fin (k - 1)) // D.card = j.val } =
        (Finset.powersetCard j.val (Finset.univ : Finset (Fin (k - 1)))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun D ↦ ?_)
    simp [Finset.mem_powersetCard]
  rw [hcard_D, Finset.card_powersetCard, Finset.card_fin]

private lemma isEmpty_interlacedStrictChain_of_lt {r q k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hrk : r < k) : IsEmpty (InterlacedStrictChain r q k hk) := by
  refine ⟨fun u ↦ ?_⟩
  let f : Fin (k * q) →o Fin r :=
    ⟨interlaceRepSeq (fun i ↦ u.1 i), (isInterlacedOrder_iff_monotone _).mp u.isInterlacedOrder⟩
  have hex_j : ∀ i : Fin (k - 1),
      ∃ j : Fin q, u.1 ⟨i.val, by omega⟩ j < u.1 ⟨i.val + 1, by omega⟩ j := by
    intro i
    have hlt : u.1 ⟨i.val, by omega⟩ < u.1 ⟨i.val + 1, by omega⟩ :=
      u.1.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    by_contra hno
    push Not at hno
    have heq : u.1 ⟨i.val, by omega⟩ = u.1 ⟨i.val + 1, by omega⟩ :=
      DFunLike.ext _ _ fun j ↦ le_antisymm (hlt.le j) (hno j)
    exact hlt.ne heq
  choose jOf hjOf using hex_j
  have hq_pos : 0 < q := (jOf ⟨0, by omega⟩).pos
  have hφ_lt : ∀ i : Fin (k - 1), (jOf i).val * k + i.val < k * q - 1 := fun i ↦ by
    have h1 : ((jOf i).val + 1) * k ≤ q * k := Nat.mul_le_mul_right k (jOf i).isLt
    rw [add_mul, one_mul, mul_comm q k] at h1
    omega
  let φ : Fin (k - 1) → Fin (k * q - 1) := fun i ↦ ⟨(jOf i).val * k + i.val, hφ_lt i⟩
  have hφ_inj : Function.Injective φ := by
    intro i₁ i₂ h
    have hval : (jOf i₁).val * k + i₁.val = (jOf i₂).val * k + i₂.val := congrArg Fin.val h
    have hmod := congrArg (· % k) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : i₁.val < k),
      Nat.mod_eq_of_lt (by omega : i₂.val < k)] at hmod
    exact Fin.ext hmod
  let J : Finset (Fin (k * q - 1)) :=
    Finset.univ.filter fun t : Fin (k * q - 1) ↦
      f ⟨t.val, by omega⟩ < f ⟨t.val + 1, by omega⟩
  have hsub : Finset.univ.image φ ⊆ J := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hbi := hφ_lt i
    change interlaceRepSeq (fun i' ↦ u.1 i') ⟨(jOf i).val * k + i.val, by omega⟩ <
      interlaceRepSeq (fun i' ↦ u.1 i') ⟨(jOf i).val * k + i.val + 1, by omega⟩
    have h1 : interlaceRepSeq (fun i' ↦ u.1 i')
        ⟨(jOf i).val * k + i.val, block_row_lt_mul' (jOf i) ⟨i.val, by omega⟩⟩ =
        u.1 ⟨i.val, by omega⟩ (jOf i) := interlaceRepSeq_mk _ (jOf i) ⟨i.val, by omega⟩
    have h2 : interlaceRepSeq (fun i' ↦ u.1 i')
        ⟨(jOf i).val * k + (i.val + 1), block_row_lt_mul' (jOf i) ⟨i.val + 1, by omega⟩⟩ =
        u.1 ⟨i.val + 1, by omega⟩ (jOf i) :=
      interlaceRepSeq_mk _ (jOf i) ⟨i.val + 1, by omega⟩
    rw [show (⟨(jOf i).val * k + i.val, by omega⟩ : Fin (k * q)) =
        ⟨(jOf i).val * k + i.val, block_row_lt_mul' (jOf i) ⟨i.val, by omega⟩⟩ from rfl,
      show (⟨(jOf i).val * k + i.val + 1, by omega⟩ : Fin (k * q)) =
        ⟨(jOf i).val * k + (i.val + 1), block_row_lt_mul' (jOf i) ⟨i.val + 1, by omega⟩⟩ from
        Fin.ext (by dsimp only; omega),
      h1, h2]
    exact hjOf i
  have hle1 : k - 1 ≤ J.card := by
    calc k - 1 = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
      _ ≤ J.card := Finset.card_le_card hsub
  have hle2 : J.card ≤ r - 1 := Combinatorics.card_jumpIndices_le hr f
  omega

/-- Example 3.2 and Figure 1 (`main.tex` lines 206–299): the interlacing graph for $d = 4, q = 4$
has $15$ vertices (representative $3$-sequences of length $4$). -/
theorem example_3_2_card_vertices : Nat.card (RSequence 3 4) = 15 := by
  rw [Nat.card_eq_fintype_card, card_rSequence 3 4 (by decide)]
  decide

private lemma card_interlacedStrictChain_3_4_1 :
    Nat.card (InterlacedStrictChain 3 4 1 (by decide)) = 15 := by
  have h := choose_card_rSequence_eq_sum_interlaced 3 4 1 (by decide) (by decide)
  rw [Fin.sum_univ_one] at h
  change 15 = 1 * Nat.card (InterlacedStrictChain 3 4 1 (by decide)) at h
  omega

private lemma card_interlacedStrictChain_3_4_2 :
    Nat.card (InterlacedStrictChain 3 4 2 (by decide)) = 30 := by
  have h := choose_card_rSequence_eq_sum_interlaced 3 4 2 (by decide) (by decide)
  rw [Fin.sum_univ_two] at h
  change 45 =
      1 * Nat.card (InterlacedStrictChain 3 4 1 (by decide)) +
      1 * Nat.card (InterlacedStrictChain 3 4 2 (by decide)) at h
  rw [card_interlacedStrictChain_3_4_1] at h
  omega

private lemma card_interlacedStrictChain_3_4_3 :
    Nat.card (InterlacedStrictChain 3 4 3 (by decide)) = 16 := by
  have h := choose_card_rSequence_eq_sum_interlaced 3 4 3 (by decide) (by decide)
  rw [Fin.sum_univ_three] at h
  change 91 =
      1 * Nat.card (InterlacedStrictChain 3 4 1 (by decide)) +
      2 * Nat.card (InterlacedStrictChain 3 4 2 (by decide)) +
      1 * Nat.card (InterlacedStrictChain 3 4 3 (by decide)) at h
  rw [card_interlacedStrictChain_3_4_1, card_interlacedStrictChain_3_4_2] at h
  omega

/-- Example 3.2 (`main.tex` line 208): `interlacingGraph 4 4` has $15$ $1$-cliques. -/
theorem example_3_2_card_1_cliques :
    Nat.card { S : Finset (RSequence 3 4) // (interlacingGraph 4 4).IsNClique 1 S } = 15 := by
  rw [Nat.card_congr (nCliqueEquivInterlacedStrictChain 4 4 1 (by decide))]
  exact card_interlacedStrictChain_3_4_1

/-- Example 3.2 (`main.tex` line 208): `interlacingGraph 4 4` has $30$ $2$-cliques (edges). -/
theorem example_3_2_card_2_cliques :
    Nat.card { S : Finset (RSequence 3 4) // (interlacingGraph 4 4).IsNClique 2 S } = 30 := by
  rw [Nat.card_congr (nCliqueEquivInterlacedStrictChain 4 4 2 (by decide))]
  exact card_interlacedStrictChain_3_4_2

/-- Example 3.2 (`main.tex` line 208): `interlacingGraph 4 4` has $16$ $3$-cliques (triangles). -/
theorem example_3_2_card_3_cliques :
    Nat.card { S : Finset (RSequence 3 4) // (interlacingGraph 4 4).IsNClique 3 S } = 16 := by
  rw [Nat.card_congr (nCliqueEquivInterlacedStrictChain 4 4 3 (by decide))]
  exact card_interlacedStrictChain_3_4_3

/-- Example 3.2 (`main.tex` lines 206–208): `interlacingGraph 4 4` has no $k$-cliques for
$k \ge 4$. -/
theorem example_3_2_card_cliques_ge_4 :
    ∀ k : ℕ, 4 ≤ k →
      Nat.card { S : Finset (RSequence 3 4) // (interlacingGraph 4 4).IsNClique k S } = 0 := by
  intro k hk
  rw [Nat.card_congr (nCliqueEquivInterlacedStrictChain 4 4 k (by omega))]
  have : IsEmpty (InterlacedStrictChain 3 4 k (by omega)) :=
    isEmpty_interlacedStrictChain_of_lt (by decide) (by omega) (by omega)
  exact Nat.card_of_isEmpty

/-- Example 3.2 (`main.tex` line 208) stated on `SimpleGraph.cliqueFinset`: for any `DecidableRel`
instance on `interlacingGraph 4 4`, the graph has $15$ $1$-cliques, $30$ $2$-cliques, $16$
$3$-cliques, and is $k$-clique-free for all $k \ge 4$. -/
theorem example_3_2_cliqueFinset_cards [DecidableRel (interlacingGraph 4 4).Adj] :
    ((interlacingGraph 4 4).cliqueFinset 1).card = 15 ∧
      ((interlacingGraph 4 4).cliqueFinset 2).card = 30 ∧
      ((interlacingGraph 4 4).cliqueFinset 3).card = 16 ∧
      ∀ k : ℕ, 4 ≤ k → (interlacingGraph 4 4).CliqueFree k := by
  refine ⟨?_, ?_, ?_, fun k hk S hS ↦ ?_⟩
  · rw [card_cliqueFinset_interlacingGraph]; exact example_3_2_card_1_cliques
  · rw [card_cliqueFinset_interlacingGraph]; exact example_3_2_card_2_cliques
  · rw [card_cliqueFinset_interlacingGraph]; exact example_3_2_card_3_cliques
  · have : IsEmpty (InterlacedStrictChain 3 4 k (by omega)) :=
      isEmpty_interlacedStrictChain_of_lt (by decide) (by omega) (by omega)
    exact this.false (nCliqueEquivInterlacedStrictChain 4 4 k (by omega) ⟨S, hS⟩)

private lemma sigma_subtype_ext {ι α : Type*} {P : ι → α → Prop}
    {x y : Σ i : ι, { a : α // P i a }} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨i, ⟨a, ha⟩⟩
  rcases y with ⟨j, ⟨b, hb⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Example 3.2 (`main.tex` line 208): for each $p$ with $1 \le p < 4$ and $\gcd(p, 4) = 1$
(i.e. $p \in \{1, 3\}$), there are altogether $15 + 30 + 16 = 61$ $\sigma_4$-rotational sets
with rotation number $p / 4$. -/
theorem example_3_2_total_rotational_sets {p : ℕ} (hp : 1 ≤ p) (hp4 : p < 4)
    (hcop : Nat.Coprime p 4) :
    (∑ k ∈ Finset.Icc 1 3,
        Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (k * p) (k * 4) A }) = 61 ∧
      Nat.card { A : Finset UnitAddCircle //
        ∃ k : ℕ, 1 ≤ k ∧ IsRotationalWith 4 (k * p) (k * 4) A } = 61 := by
  have hcard1 : Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (1 * p) (1 * 4) A } =
      15 := by
    rw [← Nat.card_congr (nCliqueEquivRotationalSet 4 p 4 1 (by decide) hp hp4 hcop (by decide))]
    exact example_3_2_card_1_cliques
  have hcard2 : Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (2 * p) (2 * 4) A } =
      30 := by
    rw [← Nat.card_congr (nCliqueEquivRotationalSet 4 p 4 2 (by decide) hp hp4 hcop (by decide))]
    exact example_3_2_card_2_cliques
  have hcard3 : Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (3 * p) (3 * 4) A } =
      16 := by
    rw [← Nat.card_congr (nCliqueEquivRotationalSet 4 p 4 3 (by decide) hp hp4 hcop (by decide))]
    exact example_3_2_card_3_cliques
  have hsum : (∑ k ∈ Finset.Icc 1 3,
      Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (k * p) (k * 4) A }) = 61 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hcard1, hcard2, hcard3]
    norm_num
  refine ⟨hsum, ?_⟩
  let eTotal :
      { A : Finset UnitAddCircle // ∃ k : ℕ, 1 ≤ k ∧ IsRotationalWith 4 (k * p) (k * 4) A } ≃
        Σ j : Fin 3,
          { A : Finset UnitAddCircle //
            IsRotationalWith 4 ((j.val + 1) * p) ((j.val + 1) * 4) A } :=
    { toFun := fun A ↦
        have hk_exists := A.2
        have hlt : A.1.card / 4 - 1 < 3 := by
          obtain ⟨k, hk, hrot⟩ := hk_exists
          have hcard_eq : A.1.card = k * 4 := hrot.card_eq
          have hk_le : k ≤ 3 := by
            by_contra hgt
            have : IsEmpty (InterlacedStrictChain 3 4 k (by omega)) :=
              isEmpty_interlacedStrictChain_of_lt (by decide) (by omega) (by omega)
            exact this.false
              (rotationalSetEquivInterlacedStrictChain 4 p 4 k (by decide) hp hp4 hcop hk
                ⟨A.1, hrot⟩)
          omega
        have hrot_div :
            IsRotationalWith 4 (((A.1.card / 4 - 1) + 1) * p)
              (((A.1.card / 4 - 1) + 1) * 4) A.1 := by
          obtain ⟨k, hk, hrot⟩ := hk_exists
          have hcard_eq : A.1.card = k * 4 := hrot.card_eq
          have hk_eq : A.1.card / 4 - 1 + 1 = k := by omega
          simpa only [hk_eq] using hrot
        ⟨⟨A.1.card / 4 - 1, hlt⟩, ⟨A.1, hrot_div⟩⟩
      invFun := fun x ↦ ⟨x.2.1, ⟨x.1.val + 1, Nat.succ_pos _, x.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun x ↦ by
        have hcard_eq : x.2.1.card = (x.1.val + 1) * 4 := x.2.2.card_eq
        exact sigma_subtype_ext (Fin.ext (by dsimp only; omega)) rfl }
  have hfin_fib : ∀ j : Fin 3,
      Finite { A : Finset UnitAddCircle //
        IsRotationalWith 4 ((j.val + 1) * p) ((j.val + 1) * 4) A } := fun j ↦ by
    have hfin_chain := finite_interlacedStrictChain 3 4 (j.val + 1) (Nat.succ_pos j.val)
    exact Finite.of_equiv _
      (rotationalSetEquivInterlacedStrictChain 4 p 4 (j.val + 1)
        (by decide) hp hp4 hcop (Nat.succ_pos j.val)).symm
  rw [Nat.card_congr eTotal, Nat.card_sigma, Fin.sum_univ_three]
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] using
    show Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (1 * p) (1 * 4) A } +
        Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (2 * p) (2 * 4) A } +
        Nat.card { A : Finset UnitAddCircle // IsRotationalWith 4 (3 * p) (3 * 4) A } = 61 by
      rw [hcard1, hcard2, hcard3]

end InterlacingGraphAndCliques

end Papers.arxiv_2207_03594
