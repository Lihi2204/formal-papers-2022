module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisbeth Danyeli Delgado Ordoñez, John H.
   Castillo, Alexander Holguín-Villa, "A graphical representation of binary linear codes",
   arXiv:2205.10574 (v1), https://arxiv.org/abs/2205.10574. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10574.GraphProperties

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Concrete Examples, Counterexamples, and Intended-Domain Non-Vacuity

This module formalizes the concrete binary linear codes, coset decompositions, orphans, Hasse
diagrams, and counterexamples from Sections 2 and 3 of `arXiv:2205.10574v1`:

1. **Counterexamples to Case 2 of Corollary 3.1**:
   * **Unique-leader ancestor-shortcut counterexample (`counterexample_cor2_1_repetition_six`)**:
     for the $[6, 1, 6]$ binary repetition code $\mathcal{C} = \{000000, 111111\} \le
     \mathbb{F}_2^6$, the weight-$2$ cosets $\mathcal{C}_k = 110000 + \mathcal{C}$ and
     $\mathcal{C}_l = 000110 + \mathcal{C}$ satisfy $\mathcal{C}_k \not\prec \mathcal{C}_l$ and
     $\mathcal{C}_l \not\prec \mathcal{C}_k$, have *unique* coset leaders
     $\boldsymbol{x}_k = 110000$ and $\boldsymbol{x}_l = 000110$, and have $\mathcal{C}_0 = 0$
     as their unique common strict descendant ($\Omega = \{\mathcal{C}_0\}$, with unique coset
     leader $\boldsymbol{x}'' = 000000$). The formula in Case 2 of Corollary 3.1 evaluates to
     $d(\boldsymbol{x}_k, \boldsymbol{x}'') + d(\boldsymbol{x}'', \boldsymbol{x}_l) = 2 + 2 = 4$,
     whereas both $\mathcal{C}_k$ and $\mathcal{C}_l$ are children of the weight-$3$ coset
     $\mathcal{C}_p = 111000 + \mathcal{C} = 000111 + \mathcal{C}$, so the actual graph distance in
     $\Gamma(\mathcal{C})$ is $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) = 2 < 4$.
   * **Multiple-leader choice counterexample on Example 2.1 (`counterexample_cor2_1_example21`)**:
     on the paper's $[5, 2, 3]$ code from Example 2.1, the weight-$2$ orphans $\mathcal{C}_6$ and
     $\mathcal{C}_7$ are incomparable, have graph distance $d_\Gamma(\mathcal{C}_6, \mathcal{C}_7)
     = 2$, and have maximum-weight common descendant $\mathcal{C}_1 = 10000 + \mathcal{C} \in
     \Omega$ of weight $1$, yet for the valid coset leader choices
     $\boldsymbol{x}_6 = 10100 \in CL(\mathcal{C}_6)$ and
     $\boldsymbol{x}_7 = 01100 \in CL(\mathcal{C}_7)$,
     $d(\boldsymbol{x}_6, 10000) + d(10000, \boldsymbol{x}_7) = 1 + 3 = 4 \ne 2$.
2. **Example 2.1 (, Figure 1 `Ejemplo_grafo1.pdf`)**:
   the $[5, 2, 3]$ binary linear code `example21Code` with generator matrix
   $G = \begin{pmatrix} 1 & 1 & 1 & 1 & 0 \\ 0 & 0 & 1 & 1 & 1 \end{pmatrix}$, its parameters
   ($k = 2$, $d = 3$, $8$ cosets), double coset leaders of $\mathcal{C}_6$ and $\mathcal{C}_7$,
   complete classification of its three orphans $\mathcal{C}_5, \mathcal{C}_6, \mathcal{C}_7$
   (including the weight-$1$ orphan $\mathcal{C}_5 = 00001 + \mathcal{C}$), and joint
   intended-domain instantiation of the Section 3 theorems.
3. **Example 2.2 (Figure 2 `Ejemplo_grafo4.pdf`)**:
   the $[6, 2, 4]$ binary linear code `example22Code` with generator matrix
   $G = \begin{pmatrix} 1 & 1 & 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 & 1 & 1 \end{pmatrix}$, its
   parameters ($k = 2$, $d = 4$, $16$ cosets), and complete classification of its three orphans
   $\mathcal{C}_7$ (weight $2$) and $\mathcal{C}_{14}, \mathcal{C}_{15}$ (weight $3$).
4. **Example 3.1 (Figure 3 `Ejemplo_grafo3.pdf`)**:
   the $[6, 3, 3]$ binary linear code `example31CodeC` and the $[8, 5, 2]$ binary linear code
   `example31CodeD` have different minimum distances ($3 \ne 2$, hence are not permutation
   equivalent), yet their coset Hasse graphs $\Gamma(\mathcal{C})$ and $\Gamma(\mathcal{D})$ are
   both isomorphic to the $8$-vertex spindle graph $K_{2, 6}$, demonstrating that the converse of
   Theorem 3.4 does not hold.
5. **Star graph witness (Theorem 3.5, Figure 4 `Estrella_infinita.pdf`)**:
   the $[3, 1, 3]$ binary repetition code has covering radius $1$ and coset Hasse graph isomorphic
   to $S_3 = K_{1, 3}$ (and not isomorphic to the literal off-by-one $S_4 = K_{1, 4}$).

## Main declarations

All declarations live in `namespace Papers.arxiv_2205_10574`:

* `counterexample_cor2_1_repetition_six`.
* `example21GenMatrix`, `example21Code`, `finrank_example21Code`, `hammingMinDist_example21Code`,
  `natCard_cosets_example21Code`, `isOrphan_example21Coset5`, `isOrphan_example21Coset6`,
  `isOrphan_example21Coset7`, `isOrphan_example21Code_iff`, `counterexample_cor2_1_example21`,
  `example21_main_theorems_witness`.
* `example22GenMatrix`, `example22Code`, `finrank_example22Code`, `hammingMinDist_example22Code`,
  `natCard_cosets_example22Code`, `isOrphan_example22Coset7`, `isOrphan_example22Coset14`,
  `isOrphan_example22Coset15`, `isOrphan_example22Code_iff`.
* `example31MatrixM`, `example31CodeC`, `example31MatrixN`, `example31CodeD`,
  `hammingMinDist_example31CodeC`, `hammingMinDist_example31CodeD`,
  `not_isPermutationEquivalent_example31`, `nonempty_cosetGraph_iso_example31`.
* `starGraph_repetition_three_witness`.

## Source correspondence

* `Graph_Codes_Final.tex` (`arXiv:2205.10574v1`):
  * Section 2, Example 2.1 (, lines 227–251, Figure 1
    `Ejemplo_grafo1.pdf`): `example21GenMatrix`, `example21Code`, `finrank_example21Code`,
    `hammingMinDist_example21Code`, `natCard_cosets_example21Code`, `isOrphan_example21Coset5`,
    `isOrphan_example21Coset6`, `isOrphan_example21Coset7`, `isOrphan_example21Code_iff`,
    `example21_main_theorems_witness`.
  * Section 2, Example 2.2 (lines 256–270, Figure 2 `Ejemplo_grafo4.pdf`):
    `example22GenMatrix`, `example22Code`, `finrank_example22Code`,
    `hammingMinDist_example22Code`, `natCard_cosets_example22Code`, `isOrphan_example22Coset7`,
    `isOrphan_example22Coset14`, `isOrphan_example22Coset15`, `isOrphan_example22Code_iff`.
  * Section 3, Corollary 3.1 (, lines 330–340) counterexamples:
    `counterexample_cor2_1_repetition_six`, `counterexample_cor2_1_example21`.
  * Section 3, Example 3.1 (lines 388–409, Figure 3 `Ejemplo_grafo3.pdf`):
    `example31MatrixM`, `example31CodeC`, `example31MatrixN`, `example31CodeD`,
    `hammingMinDist_example31CodeC`, `hammingMinDist_example31CodeD`,
    `not_isPermutationEquivalent_example31`, `nonempty_cosetGraph_iso_example31`.
  * Section 3, Theorem 3.5 (lines 417–431, Figure 4 `Estrella_infinita.pdf`) witness:
    `starGraph_repetition_three_witness`.

## Formalization Notes

See `counterexample_cor2_1_repetition_six` and `counterexample_cor2_1_example21` for compiling
counterexamples to the Case 2 equality in Corollary 3.1 (, lines 330–340), and
`starGraph_repetition_three_witness` together with
`not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow` for the off-by-one star index in
Theorem 3.5 (lines 417 and 428–431).
-/

@[expose] public section

namespace Papers.arxiv_2205_10574

open Finset Function Matrix Set SimpleGraph
open TauCeti (LinearCode coveringRadius hammingBall hammingDistInf repetitionCode)
open TauCeti.LinearCode (IsCosetLeader IsGeneratorMatrix IsParityCheckMatrix cosetWeight)

/-! ### Helper lemmas for finite matrix-presented binary codes -/

section MatrixHelpers

variable {k m n : ℕ}

private lemma linearIndependent_row_of_vecMul_eq_zero
    {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (h : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) :
    LinearIndependent (ZMod 2) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : a ᵥ* G = 0 := by
    rw [Matrix.vecMul_eq_sum]
    simpa only [Matrix.row_apply'] using ha
  exact congrFun (h a h0)

private lemma finrank_generatedBy_eq_of_vecMul_eq_zero
    {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (h : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) :
    Module.finrank (ZMod 2) G.generatedBy = k := by
  have hli := linearIndependent_row_of_vecMul_eq_zero h
  have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) hli
  simpa using hcard.symm

private lemma generatedBy_eq_checkedBy_of_mul_transpose
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hG : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0)
    (hH : ∀ b : Fin m → ZMod 2, b ᵥ* H = 0 → b = 0)
    (hkm : k + m = n) (hmul : H * Gᵀ = 0) :
    G.generatedBy = H.checkedBy := by
  have hle : G.generatedBy ≤ H.checkedBy := Matrix.generatedBy_le_checkedBy_iff.mpr hmul
  have hdimG : Module.finrank (ZMod 2) G.generatedBy = k :=
    finrank_generatedBy_eq_of_vecMul_eq_zero hG
  have hliH := linearIndependent_row_of_vecMul_eq_zero hH
  have hdimH : Module.finrank (ZMod 2) H.checkedBy = n - m := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin, hliH.rank_matrix, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private lemma isCosetLeader_generatedBy_iff
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    G.generatedBy.IsCosetLeader x ↔
      ∀ a : Fin k → ZMod 2, hammingNorm x ≤ hammingNorm (x + a ᵥ* G) := by
  rw [LinearCode.isCosetLeader_iff]
  constructor
  · intro h a
    exact h (a ᵥ* G) (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
  · intro h c hc
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    exact h a

private lemma hammingMinDist_generatedBy_eq
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {d : ℕ}
    (a₀ : Fin k → ZMod 2) (ha₀ : a₀ ᵥ* G ≠ 0) (hw₀ : hammingNorm (a₀ ᵥ* G) = d)
    (hmin : ∀ a : Fin k → ZMod 2, a ᵥ* G ≠ 0 → d ≤ hammingNorm (a ᵥ* G)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  have hne_bot : (G.generatedBy.toAddSubgroup : AddSubgroup (Fin n → ZMod 2)) ≠ ⊥ := by
    intro hbot
    have hmem : a₀ ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩
    have h0 : a₀ ᵥ* G = 0 := (AddSubgroup.mem_bot.mp (hbot ▸ hmem))
    exact ha₀ h0
  apply le_antisymm
  · rw [← hw₀]
    exact Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
      (Matrix.mem_generatedBy_iff.mpr ⟨a₀, rfl⟩) ha₀
  · rw [show (G.generatedBy : Set (Fin n → ZMod 2)) =
      (G.generatedBy.toAddSubgroup : Set (Fin n → ZMod 2)) from rfl]
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact hmin a hx0

private lemma isOrphan_of_forall_single_add_not_isCosetLeader
    {C : LinearCode (ZMod 2) (Fin n)} {u : (Fin n → ZMod 2) ⧸ C}
    (h : ∀ x ∈ cosetLeaders C u, ∀ i : Fin n, x i = 0 → ¬ C.IsCosetLeader (x + Pi.single i 1)) :
    IsOrphan C u := by
  rw [isOrphan_iff]
  intro v ⟨huv, hw⟩
  obtain ⟨x₁, hx₁⟩ := cosetLeaders_nonempty C u
  obtain ⟨x₂, hx₂, h12⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE huv.1 hx₁
  have hwx₁ := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁
  have hwx₂ := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂
  have hlt := cosetWeight_lt_of_cosetLT huv
  have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp h12
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (x₂ - x₁) i ≠ 0).card = 1 := by
    change hammingNorm (x₂ - x₁) = 1
    omega
  obtain ⟨i, hi_set⟩ := Finset.card_eq_one.mp hcard
  have hi_mem : i ∈ Finset.univ.filter (fun l : Fin n ↦ (x₂ - x₁) l ≠ 0) := by
    rw [hi_set, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
  have hx₁_i : x₁ i = 0 := by
    by_contra hne
    have heq := (wordSupportLE_iff_forall_eq.mp h12) i hne
    exact hi_mem (sub_eq_zero.mpr heq)
  have hx₂_eq : x₂ = x₁ + Pi.single i 1 := by
    have hdiff : x₂ - x₁ = Pi.single i 1 := by
      ext j
      have hj : j ∈ Finset.univ.filter (fun l : Fin n ↦ (x₂ - x₁) l ≠ 0) ↔ j = i := by
        rw [hi_set, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same]
        exact eq_one_of_ne_zero_zmod_two (hj.mpr rfl)
      · rw [Pi.single_eq_of_ne hji]
        exact not_not.mp (mt hj.mp hji)
    calc
      x₂ = x₁ + (x₂ - x₁) := (add_sub_cancel x₁ x₂).symm
      _ = x₁ + Pi.single i 1 := by rw [hdiff]
  exact h x₁ hx₁ i hx₁_i (hx₂_eq ▸ hx₂.2)

private lemma isOrphan_and_cosetWeight_generatedBy {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {x₀ : Fin n → ZMod 2} {w : ℕ}
    (hleader₀ : ∀ a : Fin k → ZMod 2, hammingNorm x₀ ≤ hammingNorm (x₀ + a ᵥ* G))
    (hw₀ : hammingNorm x₀ = w)
    (horphan : ∀ a : Fin k → ZMod 2, ∀ i : Fin n,
      (x₀ + a ᵥ* G) i = 0 →
      (∀ b : Fin k → ZMod 2, hammingNorm (x₀ + a ᵥ* G) ≤ hammingNorm (x₀ + a ᵥ* G + b ᵥ* G)) →
      ¬ ∀ b : Fin k → ZMod 2,
        hammingNorm (x₀ + a ᵥ* G + Pi.single i 1) ≤
          hammingNorm (x₀ + a ᵥ* G + Pi.single i 1 + b ᵥ* G)) :
    IsOrphan G.generatedBy (Submodule.Quotient.mk x₀) ∧
      cosetWeight G.generatedBy (Submodule.Quotient.mk x₀) = w := by
  have hmem : x₀ ∈ cosetLeaders G.generatedBy (Submodule.Quotient.mk x₀) :=
    ⟨rfl, (isCosetLeader_generatedBy_iff G x₀).mpr hleader₀⟩
  have hwt : cosetWeight G.generatedBy (Submodule.Quotient.mk x₀) = w :=
    (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hmem).symm.trans hw₀
  refine ⟨isOrphan_of_forall_single_add_not_isCosetLeader fun x hx i hi0 ↦ ?_, hwt⟩
  have hsub : x - x₀ ∈ G.generatedBy :=
    (quotient_mk_eq_iff_sub_mem _ _ _).mp hx.1.symm
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hsub
  have hx_eq : x = x₀ + a ᵥ* G := eq_add_of_sub_eq' ha.symm
  subst hx_eq
  rw [isCosetLeader_generatedBy_iff]
  exact horphan a i hi0 ((isCosetLeader_generatedBy_iff G _).mp hx.2)

private lemma not_isOrphan_of_single_add_isCosetLeader {C : LinearCode (ZMod 2) (Fin n)}
    {u : (Fin n → ZMod 2) ⧸ C} {x : Fin n → ZMod 2} (hx : x ∈ cosetLeaders C u) {i : Fin n}
    (hi0 : x i = 0) (hnext : C.IsCosetLeader (x + Pi.single i 1)) : ¬ IsOrphan C u := by
  intro horph
  let y : Fin n → ZMod 2 := x + Pi.single i 1
  let v : (Fin n → ZMod 2) ⧸ C := Submodule.Quotient.mk y
  have hy_mem : y ∈ cosetLeaders C v := ⟨rfl, hnext⟩
  have hxy : wordSupportLE x y := by
    intro j hj
    have hji : j ≠ i := fun h ↦ by simp [h, hi0] at hj
    simp [y, Function.mem_support, Pi.single_eq_of_ne hji, Function.mem_support.mp hj]
  have hwy : hammingNorm y = hammingNorm x + 1 := by
    have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp hxy
    have hsub : y - x = (Pi.single i 1 : Fin n → ZMod 2) := add_sub_cancel_left x (Pi.single i 1)
    rw [hsub, hammingNorm_single_one_zmod_two] at hsum
    exact hsum
  have hwu := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx
  have hwv := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy_mem
  have huv : cosetLT C u v := ⟨⟨x, hx, y, hy_mem, hxy⟩, fun heq ↦ by
    have : cosetWeight C u = cosetWeight C v := congrArg (cosetWeight C) heq
    omega⟩
  exact horph v ⟨huv, by omega⟩

end MatrixHelpers

/-! ### Counterexample to Case 2 of Corollary 3.1 on the $[6, 1, 6]$ code -/

section Corollary31Counterexample

/-- First weight-`2` word `110000` in `Fin 6 → ZMod 2` for the Corollary 3.1 counterexample. -/
def rep6WordK : Fin 6 → ZMod 2 := ![1, 1, 0, 0, 0, 0]

/-- Second weight-`2` word `000110` in `Fin 6 → ZMod 2` for the Corollary 3.1 counterexample. -/
def rep6WordL : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 0]

/-- First weight-`3` leader `111000` of the common parent coset in the $[6, 1, 6]$ repetition
code. -/
def rep6WordP1 : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]

/-- Second weight-`3` leader `000111` of the common parent coset in the $[6, 1, 6]$ repetition
code. -/
def rep6WordP2 : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 1]

/-- **Counterexample to Case 2 of Corollary 3.1**:
In the $[6, 1, 6]$ binary repetition code `C = repetitionCode (ZMod 2) (Fin 6)`, the cosets
`u_k = Submodule.Quotient.mk rep6WordK` and `u_l = Submodule.Quotient.mk rep6WordL` satisfy:
1. `¬ cosetLT C u_k u_l` and `¬ cosetLT C u_l u_k` (neither is a descendant of the other);
2. `cosetLeaders C u_k = {rep6WordK}` and `cosetLeaders C u_l = {rep6WordL}` (each has a unique
   coset leader);
3. `commonDescendants C u_k u_l = {0}` (their unique common strict descendant is `0`, which has
   unique coset leader `0`);
4. `hammingDist rep6WordK 0 + hammingDist 0 rep6WordL = 4`, whereas
   `(cosetGraph C).dist u_k u_l = 2` (via their common weight-`3` parent
   `u_p = Submodule.Quotient.mk rep6WordP1 = Submodule.Quotient.mk rep6WordP2`), so
   `(cosetGraph C).dist u_k u_l ≠ hammingDist rep6WordK 0 + hammingDist 0 rep6WordL`. -/
theorem counterexample_cor2_1_repetition_six :
    let C : LinearCode (ZMod 2) (Fin 6) := repetitionCode (ZMod 2) (Fin 6)
    let u_k : (Fin 6 → ZMod 2) ⧸ C := Submodule.Quotient.mk rep6WordK
    let u_l : (Fin 6 → ZMod 2) ⧸ C := Submodule.Quotient.mk rep6WordL
    ¬ cosetLT C u_k u_l ∧ ¬ cosetLT C u_l u_k ∧
      cosetLeaders C u_k = {rep6WordK} ∧ cosetLeaders C u_l = {rep6WordL} ∧
      commonDescendants C u_k u_l = {0} ∧
      (cosetGraph C).dist u_k u_l = 2 ∧
      hammingDist rep6WordK 0 + hammingDist 0 rep6WordL = 4 ∧
      (cosetGraph C).dist u_k u_l ≠ hammingDist rep6WordK 0 + hammingDist 0 rep6WordL := by
  intro C u_k u_l
  have hd : 2 * 2 + 1 ≤ (C : Set (Fin 6 → ZMod 2)).hammingMinDist := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hwk_norm : hammingNorm rep6WordK = 2 := by decide
  have hwl_norm : hammingNorm rep6WordL = 2 := by decide
  have hk_leader : C.IsCosetLeader rep6WordK :=
    LinearCode.isCosetLeader_of_hammingNorm_le hd (hwk_norm.le)
  have hl_leader : C.IsCosetLeader rep6WordL :=
    LinearCode.isCosetLeader_of_hammingNorm_le hd (hwl_norm.le)
  have hk_mem : rep6WordK ∈ cosetLeaders C u_k := ⟨rfl, hk_leader⟩
  have hl_mem : rep6WordL ∈ cosetLeaders C u_l := ⟨rfl, hl_leader⟩
  have hwk : cosetWeight C u_k = 2 :=
    (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hk_mem).symm.trans hwk_norm
  have hwl : cosetWeight C u_l = 2 :=
    (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hl_mem).symm.trans hwl_norm
  have hnot_kl : ¬ cosetLT C u_k u_l := fun h ↦ by
    have := cosetWeight_lt_of_cosetLT h; omega
  have hnot_lk : ¬ cosetLT C u_l u_k := fun h ↦ by
    have := cosetWeight_lt_of_cosetLT h; omega
  have hCL_k : cosetLeaders C u_k = {rep6WordK} := by
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hk_mem⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_mem_cosetLeaders_of_cosetWeight_le hd hwk.le
    exact (huniq x hx).trans (huniq rep6WordK hk_mem).symm
  have hCL_l : cosetLeaders C u_l = {rep6WordL} := by
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hl_mem⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_mem_cosetLeaders_of_cosetWeight_le hd hwl.le
    exact (huniq x hx).trans (huniq rep6WordL hl_mem).symm
  have hΩ : commonDescendants C u_k u_l = {0} := by
    ext w
    rw [mem_commonDescendants_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwk_lt, hwl_lt⟩
      obtain ⟨x_w, hxw⟩ := cosetLeaders_nonempty C w
      obtain ⟨y_k, hyk, hwk_le⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE hwk_lt.1 hxw
      obtain ⟨y_l, hyl, hwl_le⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE hwl_lt.1 hxw
      rw [hCL_k, Set.mem_singleton_iff] at hyk
      rw [hCL_l, Set.mem_singleton_iff] at hyl
      subst hyk hyl
      have hxw0 : x_w = 0 := by
        ext i
        by_contra hne0
        have h1 : rep6WordK i ≠ 0 := hwk_le hne0
        have h2 : rep6WordL i ≠ 0 := hwl_le hne0
        revert h1 h2
        fin_cases i <;> decide
      rw [← hxw.1, hxw0, Submodule.Quotient.mk_zero]
    · rintro rfl
      have huk0 : u_k ≠ 0 := by
        intro h0
        have := congrArg (cosetWeight C) h0
        rw [LinearCode.cosetWeight_zero] at this
        omega
      have hul0 : u_l ≠ 0 := by
        intro h0
        have := congrArg (cosetWeight C) h0
        rw [LinearCode.cosetWeight_zero] at this
        omega
      exact zero_mem_commonDescendants huk0 hul0
  let u_p : (Fin 6 → ZMod 2) ⧸ C := Submodule.Quotient.mk rep6WordP1
  have hp_eq : (Submodule.Quotient.mk rep6WordP2 : (Fin 6 → ZMod 2) ⧸ C) = u_p := by
    rw [Submodule.Quotient.eq]
    rw [TauCeti.mem_repetitionCode]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> decide
  have hp1_leader : C.IsCosetLeader rep6WordP1 := by
    rw [LinearCode.isCosetLeader_iff]
    intro c hc
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 6)).mp hc
    fin_cases a <;> decide
  have hp2_leader : C.IsCosetLeader rep6WordP2 := by
    rw [LinearCode.isCosetLeader_iff]
    intro c hc
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 6)).mp hc
    fin_cases a <;> decide
  have hp1_mem : rep6WordP1 ∈ cosetLeaders C u_p := ⟨rfl, hp1_leader⟩
  have hp2_mem : rep6WordP2 ∈ cosetLeaders C u_p := ⟨hp_eq, hp2_leader⟩
  have hwp : cosetWeight C u_p = 3 := by
    rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hp1_mem]
    decide
  have hkp_le : wordSupportLE rep6WordK rep6WordP1 := by
    rw [wordSupportLE_iff_forall_eq]
    intro i
    fin_cases i <;> decide
  have hlp_le : wordSupportLE rep6WordL rep6WordP2 := by
    rw [wordSupportLE_iff_forall_eq]
    intro i
    fin_cases i <;> decide
  have hadj_kp : (cosetGraph C).Adj u_k u_p := by
    rw [cosetGraph_adj_iff_add_one]
    exact Or.inl ⟨⟨rep6WordK, hk_mem, rep6WordP1, hp1_mem, hkp_le⟩, by omega⟩
  have hadj_pl : (cosetGraph C).Adj u_p u_l := by
    rw [cosetGraph_adj_iff_add_one]
    exact Or.inr ⟨⟨rep6WordL, hl_mem, rep6WordP2, hp2_mem, hlp_le⟩, by omega⟩
  have hdist_le : (cosetGraph C).dist u_k u_l ≤ 2 :=
    SimpleGraph.dist_le (Walk.cons hadj_kp (Walk.cons hadj_pl Walk.nil))
  have hne_kl : u_k ≠ u_l := by
    intro heq
    have := hCL_k.symm.trans (heq ▸ hCL_l)
    have hword : rep6WordK = rep6WordL := Set.singleton_eq_singleton_iff.mp this
    have h0 := congrFun hword 0
    revert h0; decide
  have hnot_adj_kl : ¬ (cosetGraph C).Adj u_k u_l := by
    rw [cosetGraph_adj_iff_add_one]
    rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> omega
  have hdist_pos : 0 < (cosetGraph C).dist u_k u_l :=
    (connected_cosetGraph C u_k u_l).pos_dist_of_ne hne_kl
  have hdist_ne_one : (cosetGraph C).dist u_k u_l ≠ 1 :=
    mt SimpleGraph.dist_eq_one_iff_adj.mp hnot_adj_kl
  have hdist_eq : (cosetGraph C).dist u_k u_l = 2 := by omega
  have hham : hammingDist rep6WordK 0 + hammingDist 0 rep6WordL = 4 := by decide
  exact ⟨hnot_kl, hnot_lk, hCL_k, hCL_l, hΩ, hdist_eq, hham, by omega⟩

end Corollary31Counterexample

/-! ### Section 2: Example 2.1 (, Figure 1 `Ejemplo_grafo1.pdf`) -/

section Example21

/-- Generator matrix $G = \begin{pmatrix} 1 & 1 & 1 & 1 & 0 \\ 0 & 0 & 1 & 1 & 1 \end{pmatrix}$
of the $[5, 2, 3]$ binary linear code from Example 2.1. -/
def example21GenMatrix : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 0], ![0, 0, 1, 1, 1]]

/-- Parity-check matrix for `example21Code`. -/
def example21CheckMatrix : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![0, 0, 1, 1, 0], ![1, 0, 1, 0, 1]]

/-- The $[5, 2, 3]$ binary linear code $\mathcal{C}$ of Example 2.1. -/
def example21Code : LinearCode (ZMod 2) (Fin 5) :=
  example21GenMatrix.generatedBy

/-- `example21Code` has dimension $2$ over $\mathbb{F}_2$. -/
theorem finrank_example21Code : Module.finrank (ZMod 2) example21Code = 2 := by
  apply finrank_generatedBy_eq_of_vecMul_eq_zero
  decide

/-- `example21Code` equals the code checked by `example21CheckMatrix`. -/
theorem example21Code_eq_checkedBy : example21Code = example21CheckMatrix.checkedBy :=
  generatedBy_eq_checkedBy_of_mul_transpose (by decide) (by decide) rfl (by decide)

/-- `example21Code` has minimum Hamming distance $3$. -/
theorem hammingMinDist_example21Code :
    (example21Code : Set (Fin 5 → ZMod 2)).hammingMinDist = 3 :=
  hammingMinDist_generatedBy_eq ![0, 1] (by decide) (by decide) (by decide)

/-- `example21Code` has $2^{5-2} = 8$ cosets. -/
theorem natCard_cosets_example21Code :
    Nat.card ((Fin 5 → ZMod 2) ⧸ example21Code) = 8 := by
  rw [natCard_cosets, Fintype.card_fin, finrank_example21Code]
  rfl

/-- The weight-`1` orphan coset $\mathcal{C}_5 = 00001 + \mathcal{C}$ in Example 2.1. -/
def example21Coset5 : (Fin 5 → ZMod 2) ⧸ example21Code :=
  Submodule.Quotient.mk ![0, 0, 0, 0, 1]

/-- The weight-`2` orphan coset $\mathcal{C}_6 = 10100 + \mathcal{C} = 01010 + \mathcal{C}$ in
Example 2.1. -/
def example21Coset6 : (Fin 5 → ZMod 2) ⧸ example21Code :=
  Submodule.Quotient.mk ![1, 0, 1, 0, 0]

/-- The weight-`2` orphan coset $\mathcal{C}_7 = 10010 + \mathcal{C} = 01100 + \mathcal{C}$ in
Example 2.1. -/
def example21Coset7 : (Fin 5 → ZMod 2) ⧸ example21Code :=
  Submodule.Quotient.mk ![1, 0, 0, 1, 0]

/-- In Example 2.1, $10100 + \mathcal{C} = 01010 + \mathcal{C}$ and $10010 + \mathcal{C} =
01100 + \mathcal{C}$, and both pairs are coset leaders of $\mathcal{C}_6$ and $\mathcal{C}_7$
respectively. -/
theorem example21_double_cosetLeaders :
    ![1, 0, 1, 0, 0] ∈ cosetLeaders example21Code example21Coset6 ∧
      ![0, 1, 0, 1, 0] ∈ cosetLeaders example21Code example21Coset6 ∧
      ![1, 0, 0, 1, 0] ∈ cosetLeaders example21Code example21Coset7 ∧
      ![0, 1, 1, 0, 0] ∈ cosetLeaders example21Code example21Coset7 := by
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [example21Code, isCosetLeader_generatedBy_iff]; decide
  · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [quotient_mk_eq_iff_sub_mem, example21Code_eq_checkedBy, Matrix.mem_checkedBy_iff]; decide
  · rw [example21Code, isCosetLeader_generatedBy_iff]; decide
  · rw [example21Code, isCosetLeader_generatedBy_iff]; decide
  · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [quotient_mk_eq_iff_sub_mem, example21Code_eq_checkedBy, Matrix.mem_checkedBy_iff]; decide
  · rw [example21Code, isCosetLeader_generatedBy_iff]; decide

/-- In Example 2.1 (Figure 1), $\mathcal{C}_5 = 00001 + \mathcal{C}$ is an orphan of weight $1$. -/
theorem isOrphan_example21Coset5 :
    IsOrphan example21Code example21Coset5 ∧
      cosetWeight example21Code example21Coset5 = 1 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.1 (Figure 1), $\mathcal{C}_6 = 10100 + \mathcal{C}$ is an orphan of weight $2$. -/
theorem isOrphan_example21Coset6 :
    IsOrphan example21Code example21Coset6 ∧
      cosetWeight example21Code example21Coset6 = 2 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.1 (Figure 1), $\mathcal{C}_7 = 10010 + \mathcal{C}$ is an orphan of weight $2$. -/
theorem isOrphan_example21Coset7 :
    IsOrphan example21Code example21Coset7 ∧
      cosetWeight example21Code example21Coset7 = 2 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.1 (Figure 1 `Ejemplo_grafo1.pdf`), the orphans of `example21Code` are precisely
the three cosets $\mathcal{C}_5$, $\mathcal{C}_6$, and $\mathcal{C}_7$. -/
theorem isOrphan_example21Code_iff (u : (Fin 5 → ZMod 2) ⧸ example21Code) :
    IsOrphan example21Code u ↔
      u = example21Coset5 ∨ u = example21Coset6 ∨ u = example21Coset7 := by
  constructor
  · intro horph
    obtain ⟨x, hx⟩ := cosetLeaders_nonempty example21Code u
    have hlead : ∀ a : Fin 2 → ZMod 2,
        hammingNorm x ≤ hammingNorm (x + a ᵥ* example21GenMatrix) :=
      (isCosetLeader_generatedBy_iff example21GenMatrix x).mp hx.2
    have hcases :
        ∀ x : Fin 5 → ZMod 2,
          (∀ a : Fin 2 → ZMod 2,
            hammingNorm x ≤ hammingNorm (x + a ᵥ* example21GenMatrix)) →
          (example21CheckMatrix *ᵥ (x - ![0, 0, 0, 0, 1]) = 0 ∨
            example21CheckMatrix *ᵥ (x - ![1, 0, 1, 0, 0]) = 0 ∨
            example21CheckMatrix *ᵥ (x - ![1, 0, 0, 1, 0]) = 0) ∨
          ∃ i : Fin 5, x i = 0 ∧
            ∀ a : Fin 2 → ZMod 2,
              hammingNorm (x + Pi.single i 1) ≤
                hammingNorm (x + Pi.single i 1 + a ᵥ* example21GenMatrix) := by
      decide
    rcases hcases x hlead with (h5 | h6 | h7) | ⟨i, hi0, hnext⟩
    · left
      rw [← hx.1, example21Coset5, quotient_mk_eq_iff_sub_mem, example21Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h5
    · right; left
      rw [← hx.1, example21Coset6, quotient_mk_eq_iff_sub_mem, example21Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h6
    · right; right
      rw [← hx.1, example21Coset7, quotient_mk_eq_iff_sub_mem, example21Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h7
    · exact False.elim (not_isOrphan_of_single_add_isCosetLeader hx hi0
        ((isCosetLeader_generatedBy_iff example21GenMatrix _).mpr hnext) horph)
  · rintro (rfl | rfl | rfl)
    · exact isOrphan_example21Coset5.1
    · exact isOrphan_example21Coset6.1
    · exact isOrphan_example21Coset7.1

/-- **Leader-choice counterexample to Case 2 of Corollary 3.1 on Example 2.1**:
For the incomparable cosets $\mathcal{C}_6$ and $\mathcal{C}_7$ in Example 2.1,
$\mathcal{C}_1 = 10000 + \mathcal{C} \in \Omega(\mathcal{C}_6, \mathcal{C}_7)$ has maximum weight
$1$ in $\Omega(\mathcal{C}_6, \mathcal{C}_7)$ and $d_\Gamma(\mathcal{C}_6, \mathcal{C}_7) = 2$,
yet for the valid coset leaders $\boldsymbol{x}_6 = 10100 \in CL(\mathcal{C}_6)$,
$\boldsymbol{x}_7 = 01100 \in CL(\mathcal{C}_7)$, and $\boldsymbol{x}_1 = 10000 \in
CL(\mathcal{C}_1)$, we have $d(\boldsymbol{x}_6, \boldsymbol{x}_1) + d(\boldsymbol{x}_1,
\boldsymbol{x}_7) = 1 + 3 = 4 \ne d_\Gamma(\mathcal{C}_6, \mathcal{C}_7)$. -/
theorem counterexample_cor2_1_example21 :
    let u₁ : (Fin 5 → ZMod 2) ⧸ example21Code := Submodule.Quotient.mk ![1, 0, 0, 0, 0]
    ¬ cosetLT example21Code example21Coset6 example21Coset7 ∧
      ¬ cosetLT example21Code example21Coset7 example21Coset6 ∧
      ![1, 0, 1, 0, 0] ∈ cosetLeaders example21Code example21Coset6 ∧
      ![0, 1, 1, 0, 0] ∈ cosetLeaders example21Code example21Coset7 ∧
      ![1, 0, 0, 0, 0] ∈ cosetLeaders example21Code u₁ ∧
      u₁ ∈ commonDescendants example21Code example21Coset6 example21Coset7 ∧
      (∀ w' ∈ commonDescendants example21Code example21Coset6 example21Coset7,
        cosetWeight example21Code w' ≤ cosetWeight example21Code u₁) ∧
      (cosetGraph example21Code).dist example21Coset6 example21Coset7 = 2 ∧
      hammingDist (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ![1, 0, 0, 0, 0] +
        hammingDist (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ![0, 1, 1, 0, 0] = 4 ∧
      (cosetGraph example21Code).dist example21Coset6 example21Coset7 ≠
        hammingDist (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ![1, 0, 0, 0, 0] +
          hammingDist (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ![0, 1, 1, 0, 0] := by
  intro u₁
  have h6 := example21_double_cosetLeaders.1
  have h7a := example21_double_cosetLeaders.2.2.1
  have h7b := example21_double_cosetLeaders.2.2.2
  have h1_leader : example21Code.IsCosetLeader ![1, 0, 0, 0, 0] := by
    rw [example21Code, isCosetLeader_generatedBy_iff]; decide
  have h1 : ![1, 0, 0, 0, 0] ∈ cosetLeaders example21Code u₁ := ⟨rfl, h1_leader⟩
  have hw1 : cosetWeight example21Code u₁ = 1 := by
    rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders h1]; decide
  have hw6 := isOrphan_example21Coset6.2
  have hw7 := isOrphan_example21Coset7.2
  have hnot_67 : ¬ cosetLT example21Code example21Coset6 example21Coset7 := fun h ↦ by
    have := cosetWeight_lt_of_cosetLT h; omega
  have hnot_76 : ¬ cosetLT example21Code example21Coset7 example21Coset6 := fun h ↦ by
    have := cosetWeight_lt_of_cosetLT h; omega
  have hle16 : wordSupportLE ![1, 0, 0, 0, 0] ![1, 0, 1, 0, 0] := by
    rw [wordSupportLE_iff_forall_eq]; decide
  have hle17 : wordSupportLE ![1, 0, 0, 0, 0] ![1, 0, 0, 1, 0] := by
    rw [wordSupportLE_iff_forall_eq]; decide
  have hlt16 : cosetLT example21Code u₁ example21Coset6 :=
    ⟨⟨_, h1, _, h6, hle16⟩, fun heq ↦ by
      have := congrArg (cosetWeight example21Code) heq; omega⟩
  have hlt17 : cosetLT example21Code u₁ example21Coset7 :=
    ⟨⟨_, h1, _, h7a, hle17⟩, fun heq ↦ by
      have := congrArg (cosetWeight example21Code) heq; omega⟩
  have hmax : ∀ w' ∈ commonDescendants example21Code example21Coset6 example21Coset7,
      cosetWeight example21Code w' ≤ cosetWeight example21Code u₁ := fun w' hw' ↦ by
    have hlt := cosetWeight_lt_of_cosetLT hw'.1
    omega
  have hadj61 : (cosetGraph example21Code).Adj example21Coset6 u₁ :=
    Or.inr ⟨hlt16, by omega⟩
  have hadj17 : (cosetGraph example21Code).Adj u₁ example21Coset7 :=
    Or.inl ⟨hlt17, by omega⟩
  have hdist_le : (cosetGraph example21Code).dist example21Coset6 example21Coset7 ≤ 2 :=
    SimpleGraph.dist_le (Walk.cons hadj61 (Walk.cons hadj17 Walk.nil))
  have hne67 : example21Coset6 ≠ example21Coset7 := by
    intro heq
    have hmem : ![1, 0, 1, 0, 0] - ![1, 0, 0, 1, 0] ∈ example21Code :=
      (quotient_mk_eq_iff_sub_mem _ _ _).mp heq.symm
    rw [example21Code_eq_checkedBy, Matrix.mem_checkedBy_iff] at hmem
    revert hmem; decide
  have hnot_adj67 : ¬ (cosetGraph example21Code).Adj example21Coset6 example21Coset7 := by
    rw [cosetGraph_adj_iff_add_one]
    rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> omega
  have hdist_pos : 0 < (cosetGraph example21Code).dist example21Coset6 example21Coset7 :=
    (connected_cosetGraph example21Code _ _).pos_dist_of_ne hne67
  have hdist_ne_one : (cosetGraph example21Code).dist example21Coset6 example21Coset7 ≠ 1 :=
    mt SimpleGraph.dist_eq_one_iff_adj.mp hnot_adj67
  have hdist : (cosetGraph example21Code).dist example21Coset6 example21Coset7 = 2 := by omega
  have hham :
      hammingDist (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ![1, 0, 0, 0, 0] +
        hammingDist (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ![0, 1, 1, 0, 0] = 4 := by decide
  exact ⟨hnot_67, hnot_76, h6, h7b, h1, ⟨hlt16, hlt17⟩, hmax, hdist, hham, by omega⟩

/-- **Intended-domain joint non-vacuity check on `example21Code`**:
`example21Code` is a proper $[5, 2, 3]$ binary linear code whose coset Hasse graph simultaneously
satisfies connectedness (Theorem 3.1), the diameter lower bound (Corollary 3.2), triangle-freeness
(Theorem 3.2), and bipartiteness with chromatic number $2$ (Theorem 3.3). -/
theorem example21_main_theorems_witness :
    example21Code ≠ ⊤ ∧
      Module.finrank (ZMod 2) example21Code = 2 ∧
      (example21Code : Set (Fin 5 → ZMod 2)).hammingMinDist = 3 ∧
      (cosetGraph example21Code).Connected ∧
      coveringRadius (example21Code : Set (Fin 5 → ZMod 2)) ≤
        (cosetGraph example21Code).diam ∧
      (cosetGraph example21Code).CliqueFree 3 ∧
      (cosetGraph example21Code).IsBipartite ∧
      (cosetGraph example21Code).chromaticNumber = 2 := by
  have hne_top : example21Code ≠ ⊤ := by
    intro htop
    have hdim := finrank_example21Code
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  exact ⟨hne_top, finrank_example21Code, hammingMinDist_example21Code,
    connected_cosetGraph example21Code, coveringRadius_le_diam_cosetGraph example21Code,
    cliqueFree_cosetGraph_three example21Code, isBipartite_cosetGraph example21Code,
    chromaticNumber_cosetGraph_eq_two hne_top⟩

end Example21

/-! ### Section 2: Example 2.2 (Figure 2 `Ejemplo_grafo4.pdf`) -/

section Example22

/-- Generator matrix $G = \begin{pmatrix} 1 & 1 & 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 & 1 & 1
\end{pmatrix}$ of the $[6, 2, 4]$ binary linear code from Example 2.2. -/
def example22GenMatrix : Matrix (Fin 2) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1]]

/-- Parity-check matrix for `example22Code`. -/
def example22CheckMatrix : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0],
              ![0, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 0]]

/-- The $[6, 2, 4]$ binary linear code $\mathcal{C}$ of Example 2.2. -/
def example22Code : LinearCode (ZMod 2) (Fin 6) :=
  example22GenMatrix.generatedBy

/-- `example22Code` has dimension $2$ over $\mathbb{F}_2$. -/
theorem finrank_example22Code : Module.finrank (ZMod 2) example22Code = 2 := by
  apply finrank_generatedBy_eq_of_vecMul_eq_zero
  decide

/-- `example22Code` equals the code checked by `example22CheckMatrix`. -/
theorem example22Code_eq_checkedBy : example22Code = example22CheckMatrix.checkedBy :=
  generatedBy_eq_checkedBy_of_mul_transpose (by decide) (by decide) rfl (by decide)

/-- `example22Code` has minimum Hamming distance $4$. -/
theorem hammingMinDist_example22Code :
    (example22Code : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 :=
  hammingMinDist_generatedBy_eq ![1, 0] (by decide) (by decide) (by decide)

/-- `example22Code` has $2^{6-2} = 16$ cosets. -/
theorem natCard_cosets_example22Code :
    Nat.card ((Fin 6 → ZMod 2) ⧸ example22Code) = 16 := by
  rw [natCard_cosets, Fintype.card_fin, finrank_example22Code]
  rfl

/-- The weight-`2` orphan coset $\mathcal{C}_7 = 110000 + \mathcal{C}$ in Example 2.2 (Figure 2). -/
def example22Coset7 : (Fin 6 → ZMod 2) ⧸ example22Code :=
  Submodule.Quotient.mk ![1, 1, 0, 0, 0, 0]

/-- The first weight-`3` orphan coset $\mathcal{C}_{14} = 101010 + \mathcal{C}$ in Example 2.2
(Figure 2). -/
def example22Coset14 : (Fin 6 → ZMod 2) ⧸ example22Code :=
  Submodule.Quotient.mk ![1, 0, 1, 0, 1, 0]

/-- The second weight-`3` orphan coset $\mathcal{C}_{15} = 101001 + \mathcal{C}$ in Example 2.2
(Figure 2). -/
def example22Coset15 : (Fin 6 → ZMod 2) ⧸ example22Code :=
  Submodule.Quotient.mk ![1, 0, 1, 0, 0, 1]

/-- In Example 2.2 (Figure 2), $\mathcal{C}_7 = 110000 + \mathcal{C}$ is an orphan of weight $2$. -/
theorem isOrphan_example22Coset7 :
    IsOrphan example22Code example22Coset7 ∧
      cosetWeight example22Code example22Coset7 = 2 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.2 (Figure 2), $\mathcal{C}_{14} = 101010 + \mathcal{C}$ is an orphan of weight
$3$. -/
theorem isOrphan_example22Coset14 :
    IsOrphan example22Code example22Coset14 ∧
      cosetWeight example22Code example22Coset14 = 3 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.2 (Figure 2), $\mathcal{C}_{15} = 101001 + \mathcal{C}$ is an orphan of weight
$3$. -/
theorem isOrphan_example22Coset15 :
    IsOrphan example22Code example22Coset15 ∧
      cosetWeight example22Code example22Coset15 = 3 :=
  isOrphan_and_cosetWeight_generatedBy (by decide) (by decide) (by decide)

/-- In Example 2.2 (Figure 2 `Ejemplo_grafo4.pdf`), the orphans of `example22Code` are precisely
the three cosets $\mathcal{C}_7$, $\mathcal{C}_{14}$, and $\mathcal{C}_{15}$. -/
theorem isOrphan_example22Code_iff (u : (Fin 6 → ZMod 2) ⧸ example22Code) :
    IsOrphan example22Code u ↔
      u = example22Coset7 ∨ u = example22Coset14 ∨ u = example22Coset15 := by
  constructor
  · intro horph
    obtain ⟨x, hx⟩ := cosetLeaders_nonempty example22Code u
    have hlead : ∀ a : Fin 2 → ZMod 2,
        hammingNorm x ≤ hammingNorm (x + a ᵥ* example22GenMatrix) :=
      (isCosetLeader_generatedBy_iff example22GenMatrix x).mp hx.2
    have hcases :
        ∀ x : Fin 6 → ZMod 2,
          (∀ a : Fin 2 → ZMod 2,
            hammingNorm x ≤ hammingNorm (x + a ᵥ* example22GenMatrix)) →
          (example22CheckMatrix *ᵥ (x - ![1, 1, 0, 0, 0, 0]) = 0 ∨
            example22CheckMatrix *ᵥ (x - ![1, 0, 1, 0, 1, 0]) = 0 ∨
            example22CheckMatrix *ᵥ (x - ![1, 0, 1, 0, 0, 1]) = 0) ∨
          ∃ i : Fin 6, x i = 0 ∧
            ∀ a : Fin 2 → ZMod 2,
              hammingNorm (x + Pi.single i 1) ≤
                hammingNorm (x + Pi.single i 1 + a ᵥ* example22GenMatrix) := by
      decide
    rcases hcases x hlead with (h7 | h14 | h15) | ⟨i, hi0, hnext⟩
    · left
      rw [← hx.1, example22Coset7, quotient_mk_eq_iff_sub_mem, example22Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h7
    · right; left
      rw [← hx.1, example22Coset14, quotient_mk_eq_iff_sub_mem, example22Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h14
    · right; right
      rw [← hx.1, example22Coset15, quotient_mk_eq_iff_sub_mem, example22Code_eq_checkedBy,
        Matrix.mem_checkedBy_iff]
      simpa [sub_eq_add_zmod_two, add_comm] using h15
    · exact False.elim (not_isOrphan_of_single_add_isCosetLeader hx hi0
        ((isCosetLeader_generatedBy_iff example22GenMatrix _).mpr hnext) horph)
  · rintro (rfl | rfl | rfl)
    · exact isOrphan_example22Coset7.1
    · exact isOrphan_example22Coset14.1
    · exact isOrphan_example22Coset15.1

end Example22

/-! ### Section 3: Example 3.1 (Figure 3 `Ejemplo_grafo3.pdf`) -/

section Example31

/-- Generator matrix $M$ ($3 \times 6$) of the $[6, 3, 3]$ binary linear code $\mathcal{C}$ in
Example 3.1. -/
def example31MatrixM : Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 1, 0]]

/-- Standard-form parity-check matrix $H_M$ ($3 \times 6$) for `example31CodeC`. -/
def example31CheckM : Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 1]]

/-- The $[6, 3, 3]$ binary linear code $\mathcal{C}$ of Example 3.1. -/
def example31CodeC : LinearCode (ZMod 2) (Fin 6) :=
  example31MatrixM.generatedBy

/-- Generator matrix $N$ ($5 \times 8$) of the $[8, 5, 2]$ binary linear code $\mathcal{D}$ in
Example 3.1. -/
def example31MatrixN : Matrix (Fin 5) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 1, 0],
              ![0, 1, 0, 0, 0, 1, 0, 1],
              ![0, 0, 1, 0, 0, 0, 1, 0],
              ![0, 0, 0, 1, 0, 0, 0, 1],
              ![0, 0, 0, 0, 1, 1, 1, 1]]

/-- Standard-form parity-check matrix $H_N$ ($3 \times 8$) for `example31CodeD`. -/
def example31CheckN : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 1, 1, 0, 0],
              ![1, 0, 1, 0, 1, 0, 1, 0],
              ![0, 1, 0, 1, 1, 0, 0, 1]]

/-- The $[8, 5, 2]$ binary linear code $\mathcal{D}$ of Example 3.1. -/
def example31CodeD : LinearCode (ZMod 2) (Fin 8) :=
  example31MatrixN.generatedBy

/-- `example31CodeC` has minimum Hamming distance $d(\mathcal{C}) = 3$. -/
theorem hammingMinDist_example31CodeC :
    (example31CodeC : Set (Fin 6 → ZMod 2)).hammingMinDist = 3 :=
  hammingMinDist_generatedBy_eq ![1, 0, 0] (by decide) (by decide) (by decide)

/-- `example31CodeD` has minimum Hamming distance $d(\mathcal{D}) = 2$. -/
theorem hammingMinDist_example31CodeD :
    (example31CodeD : Set (Fin 8 → ZMod 2)).hammingMinDist = 2 :=
  hammingMinDist_generatedBy_eq ![0, 0, 1, 0, 0] (by decide) (by decide) (by decide)

/-- `example31CodeC` and `example31CodeD` are not permutation equivalent because their minimum
distances differ ($3 \ne 2$). -/
theorem not_isPermutationEquivalent_example31 :
    ¬ TauCeti.IsPermutationEquivalent example31CodeC example31CodeD := by
  intro h
  have hd := h.hammingMinDist_eq
  rw [hammingMinDist_example31CodeC, hammingMinDist_example31CodeD] at hd
  omega

/-- `example31CodeC` is checked by `example31CheckM`. -/
theorem example31CodeC_eq_checkedBy : example31CodeC = example31CheckM.checkedBy :=
  generatedBy_eq_checkedBy_of_mul_transpose (by decide) (by decide) rfl (by decide)

/-- `example31CodeD` is checked by `example31CheckN`. -/
theorem example31CodeD_eq_checkedBy : example31CodeD = example31CheckN.checkedBy :=
  generatedBy_eq_checkedBy_of_mul_transpose (by decide) (by decide) rfl (by decide)

/-- Weight-`2` top coset $\mathcal{C}_7 = 100100 + \mathcal{C}$ of `example31CodeC` in Figure 3. -/
def example31TopC : (Fin 6 → ZMod 2) ⧸ example31CodeC :=
  Submodule.Quotient.mk ![1, 0, 0, 1, 0, 0]

/-- Weight-`2` top coset $\mathcal{D}_7 = 00110000 + \mathcal{D}$ of `example31CodeD` in
Figure 3. -/
def example31TopD : (Fin 8 → ZMod 2) ⧸ example31CodeD :=
  Submodule.Quotient.mk ![0, 0, 1, 1, 0, 0, 0, 0]

private def example31RepC : Fin 8 → (Fin 6 → ZMod 2)
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, 0]
  | 6 => ![0, 0, 0, 0, 0, 1]
  | 7 => ![1, 0, 0, 1, 0, 0]

private def example31RepD : Fin 8 → (Fin 8 → ZMod 2)
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 7 => ![0, 0, 1, 1, 0, 0, 0, 0]

private lemma example31RepC_leaders (r : Fin 8) :
    example31CodeC.IsCosetLeader (example31RepC r) := by
  rw [example31CodeC, isCosetLeader_generatedBy_iff]
  revert r; decide

private lemma example31RepD_leaders (r : Fin 8) :
    example31CodeD.IsCosetLeader (example31RepD r) := by
  rw [example31CodeD, isCosetLeader_generatedBy_iff]
  revert r; decide

private lemma example31RepC_syndromes_inj :
    Function.Injective (fun r : Fin 8 ↦
      (Submodule.Quotient.mk (example31RepC r) : (Fin 6 → ZMod 2) ⧸ example31CodeC)) := by
  intro r₁ r₂ h
  rw [quotient_mk_eq_iff_sub_mem, example31CodeC_eq_checkedBy, Matrix.mem_checkedBy_iff] at h
  revert r₁ r₂ h; decide

private lemma example31RepD_syndromes_inj :
    Function.Injective (fun r : Fin 8 ↦
      (Submodule.Quotient.mk (example31RepD r) : (Fin 8 → ZMod 2) ⧸ example31CodeD)) := by
  intro r₁ r₂ h
  rw [quotient_mk_eq_iff_sub_mem, example31CodeD_eq_checkedBy, Matrix.mem_checkedBy_iff] at h
  revert r₁ r₂ h; decide

private noncomputable def example31EquivC :
    Fin 8 ≃ ((Fin 6 → ZMod 2) ⧸ example31CodeC) := by
  classical
  refine Equiv.ofBijective (fun r ↦ Submodule.Quotient.mk (example31RepC r)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨example31RepC_syndromes_inj, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_cosets, Fintype.card_fin,
    show Module.finrank (ZMod 2) example31CodeC = 3 from
      finrank_generatedBy_eq_of_vecMul_eq_zero (by decide)]
  rfl

private noncomputable def example31EquivD :
    Fin 8 ≃ ((Fin 8 → ZMod 2) ⧸ example31CodeD) := by
  classical
  refine Equiv.ofBijective (fun r ↦ Submodule.Quotient.mk (example31RepD r)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨example31RepD_syndromes_inj, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_cosets, Fintype.card_fin,
    show Module.finrank (ZMod 2) example31CodeD = 5 from
      finrank_generatedBy_eq_of_vecMul_eq_zero (by decide)]
  rfl

private lemma cosetWeight_example31EquivC (r : Fin 8) :
    cosetWeight example31CodeC (example31EquivC r) =
      if r = 0 then 0 else if r = 7 then 2 else 1 := by
  have hmem : example31RepC r ∈ cosetLeaders example31CodeC (example31EquivC r) :=
    ⟨rfl, example31RepC_leaders r⟩
  rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hmem]
  clear hmem
  revert r; decide

private lemma cosetWeight_example31EquivD (r : Fin 8) :
    cosetWeight example31CodeD (example31EquivD r) =
      if r = 0 then 0 else if r = 7 then 2 else 1 := by
  have hmem : example31RepD r ∈ cosetLeaders example31CodeD (example31EquivD r) :=
    ⟨rfl, example31RepD_leaders r⟩
  rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hmem]
  clear hmem
  revert r; decide

private lemma example31_adj_equivC (r s : Fin 8) :
    (cosetGraph example31CodeC).Adj (example31EquivC r) (example31EquivC s) ↔
      ((r = 0 ∨ r = 7) ∧ s ≠ 0 ∧ s ≠ 7) ∨ ((s = 0 ∨ s = 7) ∧ r ≠ 0 ∧ r ≠ 7) := by
  have h0C : example31EquivC 0 = 0 := by
    change Submodule.Quotient.mk (example31RepC 0) = Submodule.Quotient.mk 0
    congr 1; decide
  have htop : ∀ t : Fin 8, t ≠ 0 → t ≠ 7 →
      cosetLE example31CodeC (example31EquivC t) (example31EquivC 7) := by
    intro t ht0 ht7
    have hex : ∃ a : Fin 3 → ZMod 2,
        hammingNorm (example31RepC 7 + a ᵥ* example31MatrixM) = 2 ∧
          wordSupportLE (example31RepC t) (example31RepC 7 + a ᵥ* example31MatrixM) := by
      clear h0C
      simp only [wordSupportLE_iff_forall_eq]
      revert t ht0 ht7; decide
    obtain ⟨a, hnorm, hle⟩ := hex
    have hmem_t : example31RepC t ∈ cosetLeaders example31CodeC (example31EquivC t) :=
      ⟨rfl, example31RepC_leaders t⟩
    have hmk : (Submodule.Quotient.mk (example31RepC 7 + a ᵥ* example31MatrixM) :
        (Fin 6 → ZMod 2) ⧸ example31CodeC) = example31EquivC 7 := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk (example31RepC 7)
      rw [Submodule.Quotient.eq, add_sub_cancel_left]
      exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hw7 : cosetWeight example31CodeC (example31EquivC 7) = 2 := by
      rw [cosetWeight_example31EquivC]; decide
    have hmem_7 : example31RepC 7 + a ᵥ* example31MatrixM ∈
        cosetLeaders example31CodeC (example31EquivC 7) :=
      mem_cosetLeaders_iff_hammingNorm_eq.mpr ⟨hmk, hnorm.trans hw7.symm⟩
    exact ⟨example31RepC t, hmem_t, _, hmem_7, hle⟩
  rw [cosetGraph_adj_iff_add_one, cosetWeight_example31EquivC, cosetWeight_example31EquivC]
  constructor
  · rintro (⟨hle, hw⟩ | ⟨hle, hw⟩)
    · clear hle htop h0C; revert r s hw; decide
    · clear hle htop h0C; revert r s hw; decide
  · rintro (⟨rfl | rfl, hs0, hs7⟩ | ⟨rfl | rfl, hr0, hr7⟩)
    · exact Or.inl ⟨h0C ▸ zero_cosetLE _ _, by simp [hs0, hs7]⟩
    · exact Or.inr ⟨htop s hs0 hs7, by simp [hs0, hs7]⟩
    · exact Or.inr ⟨h0C ▸ zero_cosetLE _ _, by simp [hr0, hr7]⟩
    · exact Or.inl ⟨htop r hr0 hr7, by simp [hr0, hr7]⟩

private lemma example31_adj_equivD (r s : Fin 8) :
    (cosetGraph example31CodeD).Adj (example31EquivD r) (example31EquivD s) ↔
      ((r = 0 ∨ r = 7) ∧ s ≠ 0 ∧ s ≠ 7) ∨ ((s = 0 ∨ s = 7) ∧ r ≠ 0 ∧ r ≠ 7) := by
  have h0D : example31EquivD 0 = 0 := by
    change Submodule.Quotient.mk (example31RepD 0) = Submodule.Quotient.mk 0
    congr 1; decide
  have htop : ∀ t : Fin 8, t ≠ 0 → t ≠ 7 →
      cosetLE example31CodeD (example31EquivD t) (example31EquivD 7) := by
    intro t ht0 ht7
    have hex : ∃ a : Fin 5 → ZMod 2,
        hammingNorm (example31RepD 7 + a ᵥ* example31MatrixN) = 2 ∧
          wordSupportLE (example31RepD t) (example31RepD 7 + a ᵥ* example31MatrixN) := by
      clear h0D
      simp only [wordSupportLE_iff_forall_eq]
      revert t ht0 ht7; decide
    obtain ⟨a, hnorm, hle⟩ := hex
    have hmem_t : example31RepD t ∈ cosetLeaders example31CodeD (example31EquivD t) :=
      ⟨rfl, example31RepD_leaders t⟩
    have hmk : (Submodule.Quotient.mk (example31RepD 7 + a ᵥ* example31MatrixN) :
        (Fin 8 → ZMod 2) ⧸ example31CodeD) = example31EquivD 7 := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk (example31RepD 7)
      rw [Submodule.Quotient.eq, add_sub_cancel_left]
      exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hw7 : cosetWeight example31CodeD (example31EquivD 7) = 2 := by
      rw [cosetWeight_example31EquivD]; decide
    have hmem_7 : example31RepD 7 + a ᵥ* example31MatrixN ∈
        cosetLeaders example31CodeD (example31EquivD 7) :=
      mem_cosetLeaders_iff_hammingNorm_eq.mpr ⟨hmk, hnorm.trans hw7.symm⟩
    exact ⟨example31RepD t, hmem_t, _, hmem_7, hle⟩
  rw [cosetGraph_adj_iff_add_one, cosetWeight_example31EquivD, cosetWeight_example31EquivD]
  constructor
  · rintro (⟨hle, hw⟩ | ⟨hle, hw⟩)
    · clear hle htop h0D; revert r s hw; decide
    · clear hle htop h0D; revert r s hw; decide
  · rintro (⟨rfl | rfl, hs0, hs7⟩ | ⟨rfl | rfl, hr0, hr7⟩)
    · exact Or.inl ⟨h0D ▸ zero_cosetLE _ _, by simp [hs0, hs7]⟩
    · exact Or.inr ⟨htop s hs0 hs7, by simp [hs0, hs7]⟩
    · exact Or.inr ⟨h0D ▸ zero_cosetLE _ _, by simp [hr0, hr7]⟩
    · exact Or.inl ⟨htop r hr0 hr7, by simp [hr0, hr7]⟩

/-- **Example 3.1 (Figure 3)**: The $[6, 3, 3]$ code `example31CodeC` and the $[8, 5, 2]$ code
`example31CodeD` have isomorphic coset Hasse graphs (`cosetGraph example31CodeC ≃g
cosetGraph example31CodeD`) even though they are not permutation equivalent. -/
theorem nonempty_cosetGraph_iso_example31 :
    Nonempty (cosetGraph example31CodeC ≃g cosetGraph example31CodeD) ∧
      ¬ TauCeti.IsPermutationEquivalent example31CodeC example31CodeD := by
  refine ⟨⟨{
    toEquiv := example31EquivC.symm.trans example31EquivD
    map_rel_iff' := fun {u v} ↦ by
      obtain ⟨r, rfl⟩ := example31EquivC.surjective u
      obtain ⟨s, rfl⟩ := example31EquivC.surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [example31_adj_equivD, example31_adj_equivC]
  }⟩, not_isPermutationEquivalent_example31⟩

end Example31

/-! ### Section 3: Star graph witness (Theorem 3.5, Figure 4 `Estrella_infinita.pdf`) -/

section StarGraphWitness

/-- **Intended-domain witness for Theorem 3.5 (Figure 4 `Estrella_infinita.pdf`) and its
off-by-one star index**: The $[3, 1, 3]$ binary repetition code
`C = repetitionCode (ZMod 2) (Fin 3)` is a proper binary linear code of dimension $1$,
minimum distance $3$, and covering radius $1$. By Theorem 3.5, its coset Hasse graph is
isomorphic to the star graph $S_{2^{3-1}-1} = S_3 = K_{1, 3}$, and is not isomorphic to the
literal off-by-one star graph $S_{2^{3-1}} = S_4 = K_{1, 4}$. -/
theorem starGraph_repetition_three_witness :
    let C : LinearCode (ZMod 2) (Fin 3) := repetitionCode (ZMod 2) (Fin 3)
    C ≠ ⊤ ∧
      Module.finrank (ZMod 2) C = 1 ∧
      (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 ∧
      coveringRadius (C : Set (Fin 3 → ZMod 2)) = 1 ∧
      Nonempty (cosetGraph C ≃g completeBipartiteGraph Unit (Fin 3)) ∧
      ¬ Nonempty (cosetGraph C ≃g completeBipartiteGraph Unit (Fin 4)) := by
  intro C
  have hdim : Module.finrank (ZMod 2) C = 1 := by
    have hgen :
        C = (Matrix.of ![![1, 1, 1]] : Matrix (Fin 1) (Fin 3) (ZMod 2)).generatedBy := by
      ext x
      rw [TauCeti.mem_repetitionCode, Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨![a], ?_⟩
        ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
      · rintro ⟨a, rfl⟩
        refine ⟨a 0, ?_⟩
        ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
    rw [hgen]
    exact finrank_generatedBy_eq_of_vecMul_eq_zero (by decide)
  have hne_top : C ≠ ⊤ := by
    intro htop
    have h := hdim
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hdist : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hcov_le : coveringRadius (C : Set (Fin 3 → ZMod 2)) ≤ 1 := by
    obtain ⟨u, hu⟩ := exists_cosetWeight_eq_coveringRadius C
    rw [← hu]
    obtain ⟨x, rfl⟩ := Quot.exists_rep u
    have hcase :
        ∀ y : Fin 3 → ZMod 2,
          hammingNorm y ≤ 1 ∨
            hammingNorm (y + Function.const (Fin 3) (1 : ZMod 2)) ≤ 1 := by
      decide
    rcases hcase x with hx | hx
    · exact (LinearCode.cosetWeight_mk_le C x).trans hx
    · have hmk : (Submodule.Quotient.mk (x + Function.const (Fin 3) (1 : ZMod 2)) :
          (Fin 3 → ZMod 2) ⧸ C) = Submodule.Quotient.mk x := by
        rw [Submodule.Quotient.eq, add_sub_cancel_left]
        exact (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩
      change cosetWeight C (Submodule.Quotient.mk x) ≤ 1
      rw [← hmk]
      exact (LinearCode.cosetWeight_mk_le C _).trans hx
  have hcov_ne : coveringRadius (C : Set (Fin 3 → ZMod 2)) ≠ 0 :=
    mt (coveringRadius_eq_zero_iff_eq_top C).mp hne_top
  have hcov : coveringRadius (C : Set (Fin 3 → ZMod 2)) = 1 := by omega
  have hiso : Nonempty (cosetGraph C ≃g completeBipartiteGraph Unit (Fin 3)) := by
    have h :=
      (nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one hne_top).mpr hcov
    have hfin : 2 ^ (Fintype.card (Fin 3) - Module.finrank (ZMod 2) C) - 1 = 3 := by
      rw [Fintype.card_fin, hdim]
      rfl
    rw [hfin] at h
    exact h
  have hnot_iso : ¬ Nonempty (cosetGraph C ≃g completeBipartiteGraph Unit (Fin 4)) := by
    have h := not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow C
    have hfin : 2 ^ (Fintype.card (Fin 3) - Module.finrank (ZMod 2) C) = 4 := by
      rw [Fintype.card_fin, hdim]
      rfl
    rw [hfin] at h
    exact h
  exact ⟨hne_top, hdim, hdist, hcov, hiso, hnot_iso⟩

end StarGraphWitness

end Papers.arxiv_2205_10574
