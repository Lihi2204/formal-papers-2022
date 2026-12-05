module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "A characterization of
   finite simple set-theoretic solutions of the Yang-Baxter equation", arXiv:2203.16693,
   https://arxiv.org/abs/2203.16693, DOI: https://doi.org/10.1090/proc/16329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16693.ExamplesSmall
public import Mathlib.Tactic.IntervalCases

/-!
# Section 3 (Part 2): Examples 4–5 (`B_{32,24526}`, `B_{81,705}`) and Final Remark

This module formalizes Examples 4 and 5 and the concluding remark of Section 3 (`Examples`,
`main.tex:476-618`) of Marco Castelli, *A characterization of finite simple set-theoretic
solutions of the Yang-Baxter equation* (`arXiv:2203.16693`, DOI `10.1090/proc/16329`):

- Example 4 (`ex3`, `main.tex:476-527`): `B_{32,24526}` (size 32, unique proper ideal of size 16,
  simple cycle set of size 16).
- Example 5 (`ex4`, `main.tex:530-614`): `B_{81,705}` (size 81, unique proper ideal of size 27,
  simple cycle set of size 27).
- Final Remark (`main.tex:616-618`): `remark_ex3_distinct_from_cedo_okninski` and
  `remark_ex5_distinct_from_cedo_okninski`.
-/

public section

namespace Papers.arxiv_2203_16693

open YangBaxter YangBaxter.CycleSet PaperLib.YangBaxter.CycleSet LeftBrace

/-! ### Example 4 (`B_{32,24526}`, `ex3`, `main.tex:476-527`): size `16`, `|𝒢| = 32` -/

namespace Ex4

/-- Multiplication table of `σ_x` for Example 4 (`B_{32,24526}`). -/
@[expose] def sigmaTable : Array (Array ℕ) :=
  #[
    #[12, 3, 14, 1, 4, 11, 6, 9, 8, 7, 10, 5, 0, 15, 2, 13],
    #[2, 13, 0, 15, 10, 5, 8, 7, 6, 9, 4, 11, 14, 1, 12, 3],
    #[10, 5, 8, 7, 2, 13, 0, 15, 14, 1, 12, 3, 6, 9, 4, 11],
    #[4, 11, 6, 9, 12, 3, 14, 1, 0, 15, 2, 13, 8, 7, 10, 5],
    #[6, 9, 4, 11, 14, 1, 12, 3, 2, 13, 0, 15, 10, 5, 8, 7],
    #[8, 7, 10, 5, 0, 15, 2, 13, 12, 3, 14, 1, 4, 11, 6, 9],
    #[0, 15, 2, 13, 8, 7, 10, 5, 4, 11, 6, 9, 12, 3, 14, 1],
    #[14, 1, 12, 3, 6, 9, 4, 11, 10, 5, 8, 7, 2, 13, 0, 15],
    #[7, 8, 5, 10, 15, 0, 13, 2, 3, 12, 1, 14, 11, 4, 9, 6],
    #[9, 6, 11, 4, 1, 14, 3, 12, 13, 2, 15, 0, 5, 10, 7, 8],
    #[1, 14, 3, 12, 9, 6, 11, 4, 5, 10, 7, 8, 13, 2, 15, 0],
    #[15, 0, 13, 2, 7, 8, 5, 10, 11, 4, 9, 6, 3, 12, 1, 14],
    #[13, 2, 15, 0, 5, 10, 7, 8, 9, 6, 11, 4, 1, 14, 3, 12],
    #[3, 12, 1, 14, 11, 4, 9, 6, 7, 8, 5, 10, 15, 0, 13, 2],
    #[11, 4, 9, 6, 3, 12, 1, 14, 15, 0, 13, 2, 7, 8, 5, 10],
    #[5, 10, 7, 8, 13, 2, 15, 0, 1, 14, 3, 12, 9, 6, 11, 4]
  ]

/-- Inverse table of `σ_x⁻¹` for Example 4 (`B_{32,24526}`). -/
@[expose] def invTable : Array (Array ℕ) :=
  #[
    #[12, 3, 14, 1, 4, 11, 6, 9, 8, 7, 10, 5, 0, 15, 2, 13],
    #[2, 13, 0, 15, 10, 5, 8, 7, 6, 9, 4, 11, 14, 1, 12, 3],
    #[6, 9, 4, 11, 14, 1, 12, 3, 2, 13, 0, 15, 10, 5, 8, 7],
    #[8, 7, 10, 5, 0, 15, 2, 13, 12, 3, 14, 1, 4, 11, 6, 9],
    #[10, 5, 8, 7, 2, 13, 0, 15, 14, 1, 12, 3, 6, 9, 4, 11],
    #[4, 11, 6, 9, 12, 3, 14, 1, 0, 15, 2, 13, 8, 7, 10, 5],
    #[0, 15, 2, 13, 8, 7, 10, 5, 4, 11, 6, 9, 12, 3, 14, 1],
    #[14, 1, 12, 3, 6, 9, 4, 11, 10, 5, 8, 7, 2, 13, 0, 15],
    #[5, 10, 7, 8, 13, 2, 15, 0, 1, 14, 3, 12, 9, 6, 11, 4],
    #[11, 4, 9, 6, 3, 12, 1, 14, 15, 0, 13, 2, 7, 8, 5, 10],
    #[15, 0, 13, 2, 7, 8, 5, 10, 11, 4, 9, 6, 3, 12, 1, 14],
    #[1, 14, 3, 12, 9, 6, 11, 4, 5, 10, 7, 8, 13, 2, 15, 0],
    #[3, 12, 1, 14, 11, 4, 9, 6, 7, 8, 5, 10, 15, 0, 13, 2],
    #[13, 2, 15, 0, 5, 10, 7, 8, 9, 6, 11, 4, 1, 14, 3, 12],
    #[9, 6, 11, 4, 1, 14, 3, 12, 13, 2, 15, 0, 5, 10, 7, 8],
    #[7, 8, 5, 10, 15, 0, 13, 2, 3, 12, 1, 14, 11, 4, 9, 6]
  ]

/-- Forward cycle-set operation `σ_x(y)` for Example 4 (`B_{32,24526}`). -/
@[expose] def sigmaFn (x y : Fin 16) : Fin 16 :=
  ⟨(sigmaTable.getD x.val #[]).getD y.val 0 % 16, Nat.mod_lt _ (by decide)⟩

/-- Inverse cycle-set operation `σ_x⁻¹(y)` for Example 4 (`B_{32,24526}`). -/
@[expose] def invFn (x y : Fin 16) : Fin 16 :=
  ⟨(invTable.getD x.val #[]).getD y.val 0 % 16, Nat.mod_lt _ (by decide)⟩

/-- The cycle set `C` of size `16` from Example 4 (`B_{32,24526}`, `main.tex:476-527`),
represented on `Fin 16` (0-indexed from `{1, ..., 16}`). -/
scoped instance instCycleSet : CycleSet (Fin 16) :=
  cycleSetOfTable sigmaFn invFn (by decide) (by decide) (cycle_eq_of_lt (by decide))

/-- Example 4 (`B_{32,24526}`) is non-degenerate. -/
scoped instance instIsNondegenerate : IsNondegenerate (Fin 16) :=
  (isNondegenerate_iff_injective (X := Fin 16)).mpr (by decide)

/-- Example 4 (`B_{32,24526}`) is irretractable. -/
theorem isIrretractable : IsIrretractable (Fin 16) := by
  intro x y hxy
  have hfun : ∀ z : Fin 16, sigmaFn x z = sigmaFn y z := fun z ↦ Equiv.congr_fun hxy z
  clear hxy
  revert x y hfun
  decide

private def gens : List (Fin 16) := [0, 2, 8]

private def wordsArr : Array (List (Fin 16)) :=
  #[
    [], [0], [2], [8], [0, 2], [0, 8], [2, 0], [2, 2], [2, 8], [8, 0], [8, 2], [8, 8], [0, 2, 0],
    [0, 2, 2], [0, 2, 8], [0, 8, 0], [0, 8, 2], [0, 8, 8], [2, 0, 8], [2, 2, 8], [2, 8, 8],
    [0, 2, 0, 8], [0, 2, 2, 8], [0, 2, 8, 8], [2, 0, 8, 0], [2, 0, 8, 2], [2, 0, 8, 8],
    [2, 2, 8, 8], [0, 2, 0, 8, 0], [0, 2, 0, 8, 2], [0, 2, 0, 8, 8], [0, 2, 2, 8, 8]
  ]

private def el (i : Fin 32) : Equiv.Perm (Fin 16) :=
  evalWordPerm (wordsArr.getD i.val [])

private def actArr : Array (Array ℕ) :=
  #[
    #[1, 2, 3],
    #[0, 4, 5],
    #[6, 7, 8],
    #[9, 10, 11],
    #[12, 13, 14],
    #[15, 16, 17],
    #[2, 1, 18],
    #[13, 12, 19],
    #[16, 15, 20],
    #[3, 18, 1],
    #[14, 19, 12],
    #[17, 20, 15],
    #[4, 0, 21],
    #[7, 6, 22],
    #[10, 9, 23],
    #[5, 21, 0],
    #[8, 22, 6],
    #[11, 23, 9],
    #[24, 25, 26],
    #[25, 24, 27],
    #[26, 27, 24],
    #[28, 29, 30],
    #[29, 28, 31],
    #[30, 31, 28],
    #[18, 3, 2],
    #[19, 14, 13],
    #[20, 17, 16],
    #[31, 30, 29],
    #[21, 5, 4],
    #[22, 8, 7],
    #[23, 11, 10],
    #[27, 26, 25]
  ]

private def act (i : Fin 32) (k : Fin gens.length) : Fin 32 :=
  ⟨(actArr.getD i.val #[]).getD k.val 0 % 32, Nat.mod_lt _ (by decide)⟩

private def idxArr : Array ℕ :=
  #[1, 31, 2, 30, 12, 20, 13, 17, 3, 29, 18, 28, 14, 16, 19, 15]

private def idxOfSigma (x : Fin 16) : Fin 32 :=
  ⟨idxArr.getD x.val 0 % 32, Nat.mod_lt _ (by decide)⟩

private def keyArr : Array ℕ :=
  #[1, 195, 165, 120, 171, 152, 103, 205, 254, 186, 16, 35, 105, 15, 210, 90, 60, 225, 30, 180,
    135, 50, 84, 137, 220, 118, 69, 239, 240, 150, 75, 45]

private def keyOrdArr : Array ℕ :=
  #[0, 13, 10, 18, 11, 31, 21, 16, 26, 30, 22, 15, 6, 12, 25, 3, 20, 23, 29, 5, 2, 4, 19, 9, 1, 7,
    14, 24, 17, 27, 28, 8]

private def keyInvArr : Array ℕ :=
  #[0, 24, 20, 15, 21, 19, 12, 25, 31, 23, 2, 4, 13, 1, 26, 11, 7, 28, 3, 22, 16, 6, 10, 17, 27, 14,
    8, 29, 30, 18, 9, 5]

private lemma el_key (i : Fin 32) :
    (el i 0).val * 16 + (el i 1).val = keyArr.getD i.val 0 := by
  revert i; decide

private lemma el_injective : Function.Injective el := by
  have hkey_inj : Function.Injective (fun i : Fin 32 ↦ keyArr.getD i.val 0) :=
    fin_injective_of_sorted_keys (fun i : Fin 32 ↦ keyArr.getD i.val 0)
      (fun i ↦ ⟨keyOrdArr.getD i.val 0 % 32, Nat.mod_lt _ (by decide)⟩)
      (fun i ↦ ⟨keyInvArr.getD i.val 0 % 32, Nat.mod_lt _ (by decide)⟩)
      (by decide) (by decide)
  intro i j hij
  apply hkey_inj
  dsimp only
  rw [← el_key i, ← el_key j, hij]

private lemma el_act (i : Fin 32) (k : Fin gens.length) :
    el (act i k) = el i * sigma (gens.get k) := by
  ext y; revert i k y; decide

private lemma el_idxOfSigma (x : Fin 16) : el (idxOfSigma x) = sigma x := by
  ext y; revert x y; decide

private lemma el_gens_reach (i : Fin 32) :
    el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_mem_closure gens (wordsArr.getD i.val []) (by revert i; decide)

/-- The associated left brace `𝒢(C)` of Example 4 (`B_{32,24526}`) has cardinality `32`. -/
theorem card_permGroupBrace : Nat.card (PermGroupBrace (Fin 16)) = 32 :=
  (permGroup_range_and_card_of_genAct el rfl el_injective
    (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
    el_gens_reach idxOfSigma el_idxOfSigma).2

private def reach0Arr : Array ℕ :=
  #[0, 10, 11, 16, 26, 15, 6, 3, 20, 5, 2, 9, 1, 14, 17, 8]

/-- Example 4 (`B_{32,24526}`) is indecomposable. -/
theorem isIndecomposable : IsIndecomposable (Fin 16) :=
  isIndecomposable_of_reach0 el (fun _ ↦ evalWordPerm_mem_permGroup _)
    (fun z ↦ ⟨reach0Arr.getD z.val 0 % 32, Nat.mod_lt _ (by decide)⟩) (by decide)

private def moveArr : Array ℕ :=
  #[0, 10, 11, 14, 20, 3, 2, 15, 23, 5, 4, 9, 1, 16, 17, 8]

private def move (u : Fin 16) : Equiv.Perm (Fin 16) :=
  el ⟨moveArr.getD u.val 0 % 32, Nat.mod_lt _ (by decide)⟩

private def toOneNextArr : Array ℕ :=
  #[0, 0, 6, 13, 6, 4, 12, 2, 11, 11, 13, 13, 1, 1, 7, 1]

private def toOneKindArr : Array Bool :=
  #[false, false, true, false, true, true, true, true, true, false, true, true, true, true,
    true, false]

private def toOneXArr : Array ℕ :=
  #[0, 0, 3, 1, 0, 3, 0, 0, 3, 1, 3, 0, 3, 0, 3, 1]

private def toOneDepthArr : Array ℕ :=
  #[0, 0, 3, 2, 3, 4, 2, 4, 3, 3, 2, 2, 1, 1, 5, 1]

private def fromOnePrevArr : Array ℕ :=
  #[0, 0, 7, 11, 5, 14, 4, 14, 5, 15, 4, 15, 6, 11, 1, 1]

private def fromOneKindArr : Array Bool :=
  #[false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false]

private def fromOneXArr : Array ℕ :=
  #[0, 0, 0, 3, 3, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 1]

private def fromOneDepthArr : Array ℕ :=
  #[0, 0, 3, 3, 3, 2, 4, 2, 3, 2, 4, 2, 5, 3, 1, 1]

/-- Example 4 (`B_{32,24526}`, `main.tex:476-527`) is a simple cycle set. -/
theorem isSimple : CycleSet.IsSimple (Fin 16) :=
  isSimple_of_reach_one (by decide) move
    (fun _ ↦ evalWordPerm_mem_permGroup _) (by decide)
    (fun y ↦ ⟨toOneNextArr.getD y.val 0 % 16, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneKindArr.getD y.val false)
    (fun y ↦ ⟨toOneXArr.getD y.val 0 % 16, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneDepthArr.getD y.val 0) (by decide)
    (fun z ↦ ⟨fromOnePrevArr.getD z.val 0 % 16, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneKindArr.getD z.val false)
    (fun z ↦ ⟨fromOneXArr.getD z.val 0 % 16, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneDepthArr.getD z.val 0) (by decide)

private def valArr : Array ℕ :=
  #[0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    1, 1]

private def val (i : Fin 32) : ZMod 2 := (valArr.getD i.val 0 : ZMod 2)

/-- Example 4 (`B_{32,24526}`, `ex3`, `main.tex:476-527`): the left brace `B = 𝒢(C)` has size
`32`, trivial socle, a unique proper non-trivial ideal `I` of size `16`, and a
transitive cycle base `X` of size `16` isomorphic to `C` on which `I` acts transitively,
so `C` is simple by Theorem `bracestransi`. -/
theorem example_summary :
    let B := PermGroupBrace (Fin 16)
    let X : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := Fin 16))
    Nat.card B = 32 ∧ LeftBrace.socle B = ⊥ ∧
      LeftBrace.IsTransitiveCycleBase X ∧ Nat.card X = 16 ∧
      Nonempty (CycleSetEquiv (Fin 16) X) ∧
      (∃ I : Subgroup B, LeftBrace.IsIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
        Nat.card I = 16 ∧
        (∀ J : Subgroup B, LeftBrace.IsIdeal J → J ≠ ⊥ → J ≠ ⊤ → J = I) ∧
        LeftBrace.IdealActsTransitively I X) ∧
      CycleSet.IsSimple (Fin 16) := by
  have hnp : ¬ (Nat.card (Fin 16)).Prime := by rw [Nat.card_fin]; decide
  have hp : Nat.Prime 2 := by decide
  rcases permGroupMulHom_of_genAct el rfl el_injective
      (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
      el_gens_reach idxOfSigma el_idxOfSigma val rfl
      (by decide) (by decide) with ⟨χ, hχ⟩
  let f := zmodLeftBraceHom_of_mulHom χ hχ
  have hfsurj := zmodLeftBraceHom_of_mulHom_surjective χ hχ
  have hfsig := zmodLeftBraceHom_of_mulHom_ofSigma χ hχ
  have hord : orderOf (sigma (0 : Fin 16)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  rcases unique_proper_ideal_of_zmodHom hp isSimple hnp f hfsurj hfsig
      (0 : Fin 16) hord with ⟨hI, hIne, hInt, hIcard, hIuniq⟩
  have hsoc : LeftBrace.socle (PermGroupBrace (Fin 16)) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable isIrretractable
  have hX : LeftBrace.IsTransitiveCycleBase
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 16))) :=
    isTransitiveCycleBase_range_ofSigmaInv isIndecomposable
  let eX := equivRangeOfSigmaInv isIrretractable
  have hcardX : Nat.card (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 16))) = 16 := by
    rw [← Nat.card_congr eX.toEquiv, Nat.card_fin]
  have : Nontrivial (PermGroupBrace (Fin 16)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_permGroupBrace]; decide)
  have htfae := isSimple_transitiveCycleBase_tfae hsoc hX
  have hXsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 16))) :=
    (CycleSet.isSimple_congr eX).mp isSimple
  have hItrans : LeftBrace.IdealActsTransitively (minimalIdealOfSimple isSimple hnp)
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 16))) := by
    have hall := (htfae.out 1 2).mp hXsimp
    exact hall _ hI hIne
  have hIsize : Nat.card (minimalIdealOfSimple isSimple hnp) = 16 := by
    rw [card_permGroupBrace] at hIcard; omega
  exact ⟨card_permGroupBrace, hsoc, hX, hcardX, ⟨eX⟩,
    ⟨minimalIdealOfSimple isSimple hnp, hI, hIne, hInt, hIsize, hIuniq, hItrans⟩,
    isSimple⟩

end Ex4

/-! ### Example 5 (`B_{81,705}`, `ex4`, `main.tex:530-614`): size `27`, `|𝒢| = 81` -/

namespace Ex5

/-- Multiplication table of `σ_x` for Example 5 (`B_{81,705}`). -/
@[expose] def sigmaTable : Array (Array ℕ) :=
  #[
    #[16, 19, 22, 26, 2, 13, 21, 18, 11, 8, 25, 9, 1, 24, 6, 3, 17, 0, 23, 12, 10, 14, 4, 7, 5,
      20, 15],
    #[6, 22, 14, 23, 5, 8, 9, 1, 4, 0, 2, 3, 17, 12, 10, 21, 18, 13, 20, 15, 16, 19, 7, 11, 25,
      26, 24],
    #[7, 26, 23, 13, 21, 19, 1, 25, 15, 22, 3, 17, 2, 10, 11, 18, 5, 14, 8, 16, 4, 20, 24, 12, 9,
      0, 6],
    #[25, 12, 16, 4, 23, 6, 19, 20, 5, 11, 22, 26, 0, 2, 3, 13, 14, 15, 24, 21, 18, 7, 9, 17, 8,
      10, 1],
    #[17, 4, 24, 6, 19, 12, 0, 22, 1, 16, 13, 14, 23, 18, 5, 20, 8, 7, 11, 25, 9, 10, 2, 21, 26,
      15, 3],
    #[8, 2, 18, 5, 4, 25, 7, 24, 23, 17, 12, 10, 11, 22, 26, 15, 16, 21, 1, 13, 14, 9, 19, 0, 6,
      3, 20],
    #[10, 14, 19, 20, 25, 0, 3, 17, 7, 13, 5, 21, 18, 15, 16, 9, 1, 8, 26, 24, 6, 22, 11, 4, 2,
      23, 12],
    #[2, 15, 6, 7, 20, 10, 22, 26, 25, 4, 14, 23, 13, 5, 21, 8, 19, 24, 12, 9, 1, 11, 3, 18, 0,
      16, 17],
    #[14, 9, 2, 3, 12, 21, 15, 16, 0, 25, 6, 7, 24, 20, 8, 10, 11, 17, 5, 22, 26, 18, 23, 19, 4,
      1, 13],
    #[19, 3, 5, 21, 15, 9, 24, 6, 13, 2, 10, 11, 12, 26, 0, 16, 4, 18, 25, 14, 23, 1, 20, 22, 7,
      17, 8],
    #[11, 23, 20, 8, 9, 22, 17, 2, 24, 14, 21, 18, 5, 16, 4, 1, 25, 19, 0, 6, 7, 26, 12, 15, 3,
      13, 10],
    #[3, 16, 7, 24, 8, 11, 26, 0, 9, 15, 23, 13, 14, 21, 18, 19, 20, 6, 10, 1, 25, 12, 17, 5, 22,
      4, 2],
    #[22, 21, 25, 9, 24, 3, 12, 10, 8, 5, 16, 4, 15, 23, 13, 6, 7, 1, 2, 19, 20, 17, 26, 14, 11,
      18, 0],
    #[18, 7, 12, 10, 22, 15, 13, 14, 17, 6, 8, 19, 20, 1, 25, 26, 0, 11, 4, 2, 3, 16, 5, 9, 23,
      24, 21],
    #[13, 25, 17, 2, 11, 5, 4, 15, 26, 1, 24, 6, 7, 19, 20, 12, 10, 3, 18, 0, 22, 21, 14, 8, 16,
      9, 23],
    #[26, 18, 9, 1, 6, 17, 10, 11, 19, 21, 4, 15, 16, 13, 14, 7, 24, 25, 3, 20, 8, 2, 0, 23, 12,
      5, 22],
    #[12, 13, 8, 19, 1, 26, 2, 3, 6, 23, 18, 5, 21, 4, 15, 25, 9, 20, 22, 7, 24, 0, 10, 16, 17,
      14, 11],
    #[20, 17, 21, 18, 16, 1, 6, 7, 14, 3, 11, 12, 10, 0, 22, 4, 15, 5, 9, 23, 13, 25, 8, 26, 24,
      2, 19],
    #[9, 10, 4, 15, 13, 7, 20, 8, 21, 12, 26, 0, 22, 3, 17, 14, 23, 16, 6, 18, 5, 24, 1, 2, 19,
      11, 25],
    #[15, 8, 0, 22, 17, 23, 5, 21, 10, 20, 1, 25, 9, 7, 24, 2, 3, 26, 14, 11, 12, 13, 16, 6, 18,
      19, 4],
    #[5, 24, 10, 11, 26, 16, 14, 23, 2, 7, 19, 20, 8, 25, 9, 0, 22, 12, 15, 3, 17, 4, 21, 1, 13,
      6, 18],
    #[24, 0, 13, 14, 18, 20, 25, 9, 16, 26, 17, 2, 3, 11, 12, 5, 21, 23, 19, 4, 15, 8, 6, 10, 1,
      22, 7],
    #[21, 6, 11, 12, 0, 4, 23, 13, 3, 24, 20, 8, 19, 9, 1, 22, 26, 10, 16, 17, 2, 15, 18, 25, 14,
      7, 5],
    #[4, 20, 26, 0, 3, 14, 18, 5, 12, 19, 9, 1, 25, 6, 7, 17, 2, 22, 13, 10, 11, 23, 15, 24, 21,
      8, 16],
    #[0, 5, 1, 25, 7, 2, 11, 12, 20, 18, 15, 16, 4, 14, 23, 24, 6, 9, 17, 8, 19, 3, 22, 13, 10,
      21, 26],
    #[1, 11, 15, 16, 14, 24, 8, 19, 18, 10, 0, 22, 26, 17, 2, 23, 13, 4, 7, 5, 21, 6, 25, 3, 20,
      12, 9],
    #[23, 1, 3, 17, 10, 18, 16, 4, 22, 9, 7, 24, 6, 8, 19, 11, 12, 2, 21, 26, 0, 5, 13, 20, 15,
      25, 14]
  ]

/-- Inverse table of `σ_x⁻¹` for Example 5 (`B_{81,705}`). -/
@[expose] def invTable : Array (Array ℕ) :=
  #[
    #[17, 12, 4, 15, 22, 24, 14, 23, 9, 11, 20, 8, 19, 5, 21, 26, 0, 16, 7, 1, 25, 6, 2, 18, 13,
      10, 3],
    #[9, 7, 10, 11, 8, 4, 0, 22, 5, 6, 14, 23, 13, 17, 2, 19, 20, 12, 16, 21, 18, 15, 1, 3, 26,
      24, 25],
    #[25, 6, 12, 10, 20, 16, 26, 0, 18, 24, 13, 14, 23, 3, 17, 8, 19, 11, 15, 5, 21, 4, 9, 2, 22,
      7, 1],
    #[12, 26, 13, 14, 3, 8, 5, 21, 24, 22, 25, 9, 1, 15, 16, 17, 2, 23, 20, 6, 7, 19, 10, 4, 18,
      0, 11],
    #[6, 8, 22, 26, 1, 14, 3, 17, 16, 20, 21, 18, 5, 10, 11, 25, 9, 0, 13, 4, 15, 23, 7, 12, 2,
      19, 24],
    #[23, 18, 1, 25, 4, 3, 24, 6, 0, 21, 11, 12, 10, 19, 20, 15, 16, 9, 2, 22, 26, 17, 13, 8, 7,
      5, 14],
    #[5, 16, 24, 6, 23, 10, 20, 8, 17, 15, 0, 22, 26, 9, 1, 13, 14, 7, 12, 2, 3, 11, 21, 25, 19,
      4, 18],
    #[24, 20, 0, 22, 9, 13, 2, 3, 15, 19, 5, 21, 18, 12, 10, 1, 25, 26, 23, 16, 4, 14, 6, 11, 17,
      8, 7],
    #[8, 25, 2, 3, 24, 18, 10, 11, 14, 1, 15, 16, 4, 26, 0, 6, 7, 17, 21, 23, 13, 5, 19, 22, 12,
      9, 20],
    #[14, 21, 9, 1, 16, 2, 7, 24, 26, 5, 10, 11, 12, 8, 19, 4, 15, 25, 17, 0, 22, 3, 23, 20, 6,
      18, 13],
    #[18, 15, 7, 24, 14, 12, 19, 20, 3, 4, 26, 0, 22, 25, 9, 23, 13, 6, 11, 17, 2, 10, 5, 1, 8,
      16, 21],
    #[7, 19, 26, 0, 25, 23, 17, 2, 4, 8, 18, 5, 21, 11, 12, 9, 1, 22, 14, 15, 16, 13, 24, 10, 3,
      20, 6],
    #[26, 17, 18, 5, 11, 9, 15, 16, 8, 3, 7, 24, 6, 14, 23, 12, 10, 21, 25, 19, 20, 1, 0, 13, 4,
      2, 22],
    #[16, 13, 19, 20, 18, 22, 9, 1, 10, 23, 3, 17, 2, 6, 7, 5, 21, 8, 0, 11, 12, 26, 4, 24, 25,
      14, 15],
    #[19, 9, 3, 17, 6, 5, 11, 12, 23, 25, 16, 4, 15, 0, 22, 7, 24, 2, 18, 13, 14, 21, 20, 26, 10,
      1, 8],
    #[22, 3, 21, 18, 10, 25, 4, 15, 20, 2, 6, 7, 24, 13, 14, 11, 12, 5, 1, 8, 19, 9, 26, 23, 16,
      17, 0],
    #[21, 4, 6, 7, 13, 11, 8, 19, 2, 16, 22, 26, 0, 1, 25, 14, 23, 24, 10, 3, 17, 12, 18, 9, 20,
      15, 5],
    #[13, 5, 25, 9, 15, 17, 6, 7, 22, 18, 12, 10, 11, 20, 8, 16, 4, 1, 3, 26, 0, 2, 14, 19, 24,
      21, 23],
    #[11, 22, 23, 13, 2, 20, 18, 5, 7, 0, 1, 25, 9, 4, 15, 3, 17, 14, 19, 24, 6, 8, 12, 16, 21,
      26, 10],
    #[2, 10, 15, 16, 26, 6, 23, 13, 1, 12, 8, 19, 20, 21, 18, 0, 22, 4, 24, 25, 9, 7, 3, 5, 14,
      11, 17],
    #[15, 23, 8, 19, 21, 0, 25, 9, 12, 14, 2, 3, 17, 24, 6, 18, 5, 20, 26, 10, 11, 22, 16, 7, 1,
      13, 4],
    #[1, 24, 11, 12, 19, 15, 22, 26, 21, 7, 23, 13, 14, 2, 3, 20, 8, 10, 4, 18, 5, 16, 25, 17, 0,
      6, 9],
    #[4, 14, 20, 8, 5, 26, 1, 25, 11, 13, 17, 2, 3, 7, 24, 21, 18, 19, 22, 12, 10, 0, 15, 6, 9,
      23, 16],
    #[3, 11, 16, 4, 0, 7, 13, 14, 25, 10, 19, 20, 8, 18, 5, 22, 26, 15, 6, 9, 1, 24, 17, 21, 23,
      12, 2],
    #[0, 2, 5, 21, 12, 1, 16, 4, 19, 17, 24, 6, 7, 23, 13, 10, 11, 18, 9, 20, 8, 25, 22, 14, 15,
      3, 26],
    #[10, 0, 14, 23, 17, 19, 21, 18, 6, 26, 9, 1, 25, 16, 4, 2, 3, 13, 8, 7, 24, 20, 11, 15, 5,
      22, 12],
    #[20, 1, 17, 2, 7, 21, 12, 10, 13, 9, 4, 15, 16, 22, 26, 24, 6, 3, 5, 14, 23, 18, 8, 0, 11,
      25, 19]
  ]

/-- Forward cycle-set operation `σ_x(y)` for Example 5 (`B_{81,705}`). -/
@[expose] def sigmaFn (x y : Fin 27) : Fin 27 :=
  ⟨(sigmaTable.getD x.val #[]).getD y.val 0 % 27, Nat.mod_lt _ (by decide)⟩

/-- Inverse cycle-set operation `σ_x⁻¹(y)` for Example 5 (`B_{81,705}`). -/
@[expose] def invFn (x y : Fin 27) : Fin 27 :=
  ⟨(invTable.getD x.val #[]).getD y.val 0 % 27, Nat.mod_lt _ (by decide)⟩

private lemma cycle_eq_0 : ∀ r : Fin 2, ∀ y : Fin 27, (⟨r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨r.val, by omega⟩ y) (sigmaFn ⟨r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_1 : ∀ r : Fin 2, ∀ y : Fin 27, (⟨2 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨2 + r.val, by omega⟩ y) (sigmaFn ⟨2 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨2 + r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_2 : ∀ r : Fin 2, ∀ y : Fin 27, (⟨4 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨4 + r.val, by omega⟩ y) (sigmaFn ⟨4 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨4 + r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_3 : ∀ r : Fin 3, ∀ y : Fin 27, (⟨6 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨6 + r.val, by omega⟩ y) (sigmaFn ⟨6 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨6 + r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_4 : ∀ r : Fin 3, ∀ y : Fin 27, (⟨9 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨9 + r.val, by omega⟩ y) (sigmaFn ⟨9 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨9 + r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_5 : ∀ r : Fin 4, ∀ y : Fin 27, (⟨12 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨12 + r.val, by omega⟩ y) (sigmaFn ⟨12 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨12 + r.val, by omega⟩) (sigmaFn y z) := by decide

private lemma cycle_eq_6 : ∀ r : Fin 11, ∀ y : Fin 27, (⟨16 + r.val, by omega⟩ : Fin 27) < y →
    ∀ z : Fin 27, sigmaFn (sigmaFn ⟨16 + r.val, by omega⟩ y) (sigmaFn ⟨16 + r.val, by omega⟩ z) =
      sigmaFn (sigmaFn y ⟨16 + r.val, by omega⟩) (sigmaFn y z) := by decide

/-- Cycle-set identity for `Ex5.sigmaFn` on ordered pairs `x < y`. -/
lemma cycle_eq_lt : ∀ x y : Fin 27, x < y → ∀ z : Fin 27,
    sigmaFn (sigmaFn x y) (sigmaFn x z) = sigmaFn (sigmaFn y x) (sigmaFn y z) := by
  intro x y hxy z
  by_cases h0 : x.val < 2
  · exact cycle_eq_0 ⟨x.val, h0⟩ y hxy z
  · by_cases h1 : x.val < 4
    · have hx : 2 + (x.val - 2) = x.val := by omega
      simpa [hx] using cycle_eq_1 ⟨x.val - 2, by omega⟩ y (by simpa [hx] using hxy) z
    · by_cases h2 : x.val < 6
      · have hx : 4 + (x.val - 4) = x.val := by omega
        simpa [hx] using cycle_eq_2 ⟨x.val - 4, by omega⟩ y (by simpa [hx] using hxy) z
      · by_cases h3 : x.val < 9
        · have hx : 6 + (x.val - 6) = x.val := by omega
          simpa [hx] using cycle_eq_3 ⟨x.val - 6, by omega⟩ y (by simpa [hx] using hxy) z
        · by_cases h4 : x.val < 12
          · have hx : 9 + (x.val - 9) = x.val := by omega
            simpa [hx] using cycle_eq_4 ⟨x.val - 9, by omega⟩ y (by simpa [hx] using hxy) z
          · by_cases h5 : x.val < 16
            · have hx : 12 + (x.val - 12) = x.val := by omega
              simpa [hx] using cycle_eq_5 ⟨x.val - 12, by omega⟩ y (by simpa [hx] using hxy) z
            · have hx : 16 + (x.val - 16) = x.val := by omega
              simpa [hx] using cycle_eq_6 ⟨x.val - 16, by omega⟩ y (by simpa [hx] using hxy) z

/-- The cycle set `C` of size `27` from Example 5 (`B_{81,705}`, `main.tex:530-614`),
represented on `Fin 27` (0-indexed from `{1, ..., 27}`). -/
scoped instance instCycleSet : CycleSet (Fin 27) :=
  cycleSetOfTable sigmaFn invFn (by decide) (by decide) (cycle_eq_of_lt cycle_eq_lt)

/-- Example 5 (`B_{81,705}`) is non-degenerate. -/
scoped instance instIsNondegenerate : IsNondegenerate (Fin 27) :=
  (isNondegenerate_iff_injective (X := Fin 27)).mpr (by decide)

/-- Example 5 (`B_{81,705}`) is irretractable. -/
theorem isIrretractable : IsIrretractable (Fin 27) := by
  intro x y hxy
  have hfun : ∀ z : Fin 27, sigmaFn x z = sigmaFn y z := fun z ↦ Equiv.congr_fun hxy z
  clear hxy
  revert x y hfun
  decide

private def gens : List (Fin 27) := [0, 3]

private def wordsArr : Array (List (Fin 27)) :=
  #[
    [], [0], [3], [0, 0], [0, 3], [3, 0], [3, 3], [0, 0, 3], [0, 3, 0], [0, 3, 3], [3, 0, 0],
    [3, 0, 3], [3, 3, 0], [3, 3, 3], [0, 0, 3, 0], [0, 0, 3, 3], [0, 3, 0, 0], [0, 3, 0, 3],
    [0, 3, 3, 0], [0, 3, 3, 3], [3, 0, 0, 3], [3, 0, 3, 0], [3, 0, 3, 3], [3, 3, 0, 0],
    [3, 3, 0, 3], [3, 3, 3, 3], [0, 0, 3, 0, 0], [0, 0, 3, 0, 3], [0, 0, 3, 3, 0],
    [0, 0, 3, 3, 3], [0, 3, 0, 0, 3], [0, 3, 0, 3, 0], [0, 3, 0, 3, 3], [0, 3, 3, 0, 0],
    [0, 3, 3, 0, 3], [0, 3, 3, 3, 3], [3, 0, 0, 3, 3], [3, 0, 3, 3, 0], [3, 0, 3, 3, 3],
    [3, 3, 0, 0, 3], [3, 3, 0, 3, 0], [3, 3, 0, 3, 3], [3, 3, 3, 3, 3], [0, 0, 3, 0, 0, 3],
    [0, 0, 3, 0, 3, 0], [0, 0, 3, 0, 3, 3], [0, 0, 3, 3, 0, 0], [0, 0, 3, 3, 0, 3],
    [0, 0, 3, 3, 3, 3], [0, 3, 0, 0, 3, 3], [0, 3, 0, 3, 3, 0], [0, 3, 0, 3, 3, 3],
    [0, 3, 3, 0, 0, 3], [0, 3, 3, 0, 3, 0], [0, 3, 3, 0, 3, 3], [0, 3, 3, 3, 3, 3],
    [3, 0, 0, 3, 3, 3], [3, 3, 0, 0, 3, 3], [3, 3, 0, 3, 3, 0], [3, 3, 0, 3, 3, 3],
    [3, 3, 3, 3, 3, 3], [0, 0, 3, 0, 0, 3, 3], [0, 0, 3, 0, 3, 3, 0], [0, 0, 3, 0, 3, 3, 3],
    [0, 0, 3, 3, 0, 0, 3], [0, 0, 3, 3, 0, 3, 0], [0, 0, 3, 3, 0, 3, 3], [0, 0, 3, 3, 3, 3, 3],
    [0, 3, 0, 0, 3, 3, 3], [0, 3, 3, 0, 0, 3, 3], [0, 3, 3, 0, 3, 3, 0], [0, 3, 3, 0, 3, 3, 3],
    [0, 3, 3, 3, 3, 3, 3], [3, 3, 0, 0, 3, 3, 3], [0, 0, 3, 0, 0, 3, 3, 3],
    [0, 0, 3, 3, 0, 0, 3, 3], [0, 0, 3, 3, 0, 3, 3, 0], [0, 0, 3, 3, 0, 3, 3, 3],
    [0, 0, 3, 3, 3, 3, 3, 3], [0, 3, 3, 0, 0, 3, 3, 3], [0, 0, 3, 3, 0, 0, 3, 3, 3]
  ]

private def el (i : Fin 81) : Equiv.Perm (Fin 27) :=
  evalWordPerm (wordsArr.getD i.val [])

private def actArr : Array (Array ℕ) :=
  #[
    #[1, 2],
    #[3, 4],
    #[5, 6],
    #[0, 7],
    #[8, 9],
    #[10, 11],
    #[12, 13],
    #[14, 15],
    #[16, 17],
    #[18, 19],
    #[2, 20],
    #[21, 22],
    #[23, 24],
    #[19, 25],
    #[26, 27],
    #[28, 29],
    #[4, 30],
    #[31, 32],
    #[33, 34],
    #[29, 35],
    #[27, 36],
    #[30, 3],
    #[37, 38],
    #[6, 39],
    #[40, 41],
    #[38, 42],
    #[7, 43],
    #[44, 45],
    #[46, 47],
    #[13, 48],
    #[11, 49],
    #[43, 0],
    #[50, 51],
    #[9, 52],
    #[53, 54],
    #[51, 55],
    #[47, 56],
    #[52, 8],
    #[56, 46],
    #[45, 57],
    #[49, 10],
    #[58, 59],
    #[59, 60],
    #[17, 61],
    #[20, 1],
    #[62, 63],
    #[15, 64],
    #[65, 66],
    #[63, 67],
    #[24, 68],
    #[64, 14],
    #[68, 23],
    #[22, 69],
    #[61, 16],
    #[70, 71],
    #[71, 72],
    #[25, 18],
    #[66, 73],
    #[69, 21],
    #[73, 65],
    #[72, 70],
    #[34, 74],
    #[39, 5],
    #[74, 33],
    #[32, 75],
    #[36, 26],
    #[76, 77],
    #[77, 78],
    #[35, 28],
    #[41, 79],
    #[75, 31],
    #[79, 40],
    #[78, 76],
    #[42, 37],
    #[48, 12],
    #[54, 80],
    #[57, 44],
    #[80, 53],
    #[60, 58],
    #[55, 50],
    #[67, 62]
  ]

private def act (i : Fin 81) (k : Fin gens.length) : Fin 81 :=
  ⟨(actArr.getD i.val #[]).getD k.val 0 % 81, Nat.mod_lt _ (by decide)⟩

private def idxArr : Array ℕ :=
  #[1, 65, 61, 2, 68, 67, 22, 66, 73, 21, 64, 16, 20, 63, 23, 18, 62, 15, 25, 72, 69, 24, 14,
    19, 71, 70, 17]

private def idxOfSigma (x : Fin 27) : Fin 81 :=
  ⟨idxArr.getD x.val 0 % 81, Nat.mod_lt _ (by decide)⟩

private def keyArr : Array ℕ :=
  #[1, 451, 687, 471, 541, 399, 270, 289, 176, 691, 405, 498, 88, 619, 573, 557, 97, 622, 720,
    128, 615, 516, 284, 376, 648, 253, 719, 208, 428, 64, 122, 350, 681, 668, 151, 241, 501,
    51, 639, 250, 571, 597, 319, 60, 42, 561, 145, 368, 317, 624, 518, 212, 234, 380, 134, 247,
    454, 661, 332, 483, 711, 215, 337, 493, 320, 184, 69, 218, 463, 159, 38, 5, 413, 387, 2,
    356, 522, 445, 92, 170, 578]

private def keyOrdArr : Array ℕ :=
  #[0, 74, 71, 70, 44, 37, 43, 29, 66, 12, 78, 16, 30, 19, 54, 46, 34, 69, 79, 8, 65, 27, 51, 61,
    67, 52, 35, 55, 39, 25, 6, 22, 7, 48, 42, 64, 58, 62, 31, 75, 47, 23, 53, 73, 5, 10, 72, 28,
    77, 1, 56, 68, 3, 59, 63, 11, 36, 21, 50, 76, 4, 15, 45, 40, 14, 80, 41, 20, 13, 17, 49, 38,
    24, 57, 33, 32, 2, 9, 60, 26, 18]

private def keyInvArr : Array ℕ :=
  #[0, 49, 76, 52, 60, 44, 30, 32, 19, 77, 45, 55, 9, 68, 64, 61, 11, 69, 80, 13, 67, 57, 31, 41,
    72, 29, 79, 21, 47, 7, 12, 38, 75, 74, 16, 26, 56, 5, 71, 28, 63, 66, 34, 6, 4, 62, 15, 40, 33,
    70, 58, 22, 25, 42, 14, 27, 50, 73, 36, 53, 78, 23, 37, 54, 35, 20, 8, 24, 51, 17, 3, 2, 46,
    43, 1, 39, 59, 48, 10, 18, 65]

private lemma el_key (i : Fin 81) :
    (el i 0).val * 27 + (el i 1).val = keyArr.getD i.val 0 :=
  forall_fin_mul (a := 9) (b := 9)
    (P := fun i : Fin 81 ↦ (el i 0).val * 27 + (el i 1).val = keyArr.getD i.val 0)
    (by decide) i

private lemma el_injective : Function.Injective el := by
  have hkey_inj : Function.Injective (fun i : Fin 81 ↦ keyArr.getD i.val 0) :=
    fin_injective_of_sorted_keys (fun i : Fin 81 ↦ keyArr.getD i.val 0)
      (fun i ↦ ⟨keyOrdArr.getD i.val 0 % 81, Nat.mod_lt _ (by decide)⟩)
      (fun i ↦ ⟨keyInvArr.getD i.val 0 % 81, Nat.mod_lt _ (by decide)⟩)
      (forall_fin_mul (a := 9) (b := 9) (by decide))
      (forall_fin_mul (a := 9) (b := 9) (by decide))
  intro i j hij
  apply hkey_inj
  dsimp only
  rw [← el_key i, ← el_key j, hij]

private lemma el_act_0 : ∀ (q : Fin 3) (r : Fin 9) (k : Fin gens.length) (y : Fin 27),
    el (act ⟨q.val * 9 + r.val, by omega⟩ k) y =
      (el ⟨q.val * 9 + r.val, by omega⟩ * sigma (gens.get k)) y := by decide

private lemma el_act_1 : ∀ (q : Fin 3) (r : Fin 9) (k : Fin gens.length) (y : Fin 27),
    el (act ⟨27 + q.val * 9 + r.val, by omega⟩ k) y =
      (el ⟨27 + q.val * 9 + r.val, by omega⟩ * sigma (gens.get k)) y := by decide

private lemma el_act_2 : ∀ (q : Fin 3) (r : Fin 9) (k : Fin gens.length) (y : Fin 27),
    el (act ⟨54 + q.val * 9 + r.val, by omega⟩ k) y =
      (el ⟨54 + q.val * 9 + r.val, by omega⟩ * sigma (gens.get k)) y := by decide

private lemma el_act (i : Fin 81) (k : Fin gens.length) :
    el (act i k) = el i * sigma (gens.get k) := by
  apply Equiv.ext
  intro y
  by_cases h0 : i.val < 27
  · have h := el_act_0 ⟨i.val / 9, by omega⟩ ⟨i.val % 9, Nat.mod_lt _ (by decide)⟩ k y
    simpa [Nat.div_add_mod' i.val 9] using h
  · by_cases h1 : i.val < 54
    · have h := el_act_1 ⟨(i.val - 27) / 9, by omega⟩
        ⟨(i.val - 27) % 9, Nat.mod_lt _ (by decide)⟩ k y
      have heq : 27 + (i.val - 27) / 9 * 9 + (i.val - 27) % 9 = i.val := by omega
      simpa [heq] using h
    · have h := el_act_2 ⟨(i.val - 54) / 9, by omega⟩
        ⟨(i.val - 54) % 9, Nat.mod_lt _ (by decide)⟩ k y
      have heq : 54 + (i.val - 54) / 9 * 9 + (i.val - 54) % 9 = i.val := by omega
      simpa [heq] using h

private lemma el_idxOfSigma (x : Fin 27) : el (idxOfSigma x) = sigma x := by
  apply Equiv.ext
  intro y
  have h : ∀ (q : Fin 3) (r : Fin 9) (q' : Fin 3) (r' : Fin 9),
      el (idxOfSigma ⟨q.val * 9 + r.val, by omega⟩) ⟨q'.val * 9 + r'.val, by omega⟩ =
        sigma ⟨q.val * 9 + r.val, by omega⟩ ⟨q'.val * 9 + r'.val, by omega⟩ := by decide
  exact forall_fin_mul (a := 3) (b := 9)
    (P := fun x : Fin 27 ↦ ∀ y : Fin 27, el (idxOfSigma x) y = sigma x y)
    (fun q r ↦ forall_fin_mul (a := 3) (b := 9) (h q r)) x y

private lemma el_gens_reach (i : Fin 81) :
    el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_mem_closure gens (wordsArr.getD i.val [])
    (forall_fin_mul (a := 9) (b := 9)
      (P := fun j : Fin 81 ↦ ∀ x ∈ wordsArr.getD j.val [], x ∈ gens) (by decide) i)

/-- The associated left brace `𝒢(C)` of Example 5 (`B_{81,705}`) has cardinality `81`. -/
theorem card_permGroupBrace : Nat.card (PermGroupBrace (Fin 27)) = 81 :=
  (permGroup_range_and_card_of_genAct el rfl el_injective
    (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
    el_gens_reach idxOfSigma el_idxOfSigma).2

private def reach0Arr : Array ℕ :=
  #[0, 37, 29, 12, 19, 34, 8, 27, 35, 25, 6, 42, 31, 23, 5, 10, 1, 3, 11, 21, 4, 14, 13, 17,
    24, 2, 18]

/-- Example 5 (`B_{81,705}`) is indecomposable. -/
theorem isIndecomposable : IsIndecomposable (Fin 27) :=
  isIndecomposable_of_reach0 el (fun _ ↦ evalWordPerm_mem_permGroup _)
    (fun z ↦ ⟨reach0Arr.getD z.val 0 % 81, Nat.mod_lt _ (by decide)⟩) (by decide)

private def moveArr : Array ℕ :=
  #[0, 6, 7, 19, 9, 22, 11, 16, 38, 42, 34, 25, 2, 15, 21, 29, 3, 1, 8, 5, 17, 30, 18, 4, 37,
    31, 13]

private def move (u : Fin 27) : Equiv.Perm (Fin 27) :=
  el ⟨moveArr.getD u.val 0 % 81, Nat.mod_lt _ (by decide)⟩

private def toOneNextArr : Array ℕ :=
  #[0, 0, 1, 12, 12, 1, 8, 12, 1, 1, 8, 12, 1, 12, 1, 1, 8, 1, 9, 8, 8, 14, 12, 14, 1, 12, 1]

private def toOneKindArr : Array Bool :=
  #[false, false, false, true, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, false, false, false, true, true, false, true, true, true]

private def toOneXArr : Array ℕ :=
  #[0, 0, 1, 1, 2, 2, 3, 1, 23, 0, 0, 5, 3, 7, 5, 4, 1, 6, 2, 1, 2, 1, 14, 2, 7, 0, 2]

private def toOneDepthArr : Array ℕ :=
  #[0, 0, 1, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 1]

private def fromOnePrevArr : Array ℕ :=
  #[0, 0, 1, 14, 13, 1, 13, 13, 16, 14, 13, 13, 13, 1, 1, 13, 13, 14, 14, 16, 16, 14, 23, 1,
    13, 14, 19]

private def fromOneKindArr : Array Bool :=
  #[false, false, false, true, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true]

private def fromOneXArr : Array ℕ :=
  #[0, 0, 2, 3, 5, 1, 20, 0, 1, 23, 14, 3, 7, 3, 0, 23, 2, 14, 1, 0, 3, 20, 0, 1, 1, 2, 0]

private def fromOneDepthArr : Array ℕ :=
  #[0, 0, 1, 2, 2, 1, 2, 2, 3, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 2, 2, 1, 2, 2, 4]

/-- Example 5 (`B_{81,705}`, `main.tex:530-614`) is a simple cycle set. -/
theorem isSimple : CycleSet.IsSimple (Fin 27) :=
  isSimple_of_reach_one (by decide) move
    (fun _ ↦ evalWordPerm_mem_permGroup _) (by decide)
    (fun y ↦ ⟨toOneNextArr.getD y.val 0 % 27, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneKindArr.getD y.val false)
    (fun y ↦ ⟨toOneXArr.getD y.val 0 % 27, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneDepthArr.getD y.val 0) (by decide)
    (fun z ↦ ⟨fromOnePrevArr.getD z.val 0 % 27, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneKindArr.getD z.val false)
    (fun z ↦ ⟨fromOneXArr.getD z.val 0 % 27, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneDepthArr.getD z.val 0) (by decide)

private def valArr : Array ℕ :=
  #[0, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0]

private def val (i : Fin 81) : ZMod 3 := (valArr.getD i.val 0 : ZMod 3)

/-- Example 5 (`B_{81,705}`, `ex4`, `main.tex:530-614`): the left brace `B = 𝒢(C)` has size
`81`, trivial socle, a unique proper non-trivial ideal `I` of size `27`, and a
transitive cycle base `X` of size `27` isomorphic to `C` on which `I` acts transitively,
so `C` is simple by Theorem `bracestransi`. -/
theorem example_summary :
    let B := PermGroupBrace (Fin 27)
    let X : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := Fin 27))
    Nat.card B = 81 ∧ LeftBrace.socle B = ⊥ ∧
      LeftBrace.IsTransitiveCycleBase X ∧ Nat.card X = 27 ∧
      Nonempty (CycleSetEquiv (Fin 27) X) ∧
      (∃ I : Subgroup B, LeftBrace.IsIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
        Nat.card I = 27 ∧
        (∀ J : Subgroup B, LeftBrace.IsIdeal J → J ≠ ⊥ → J ≠ ⊤ → J = I) ∧
        LeftBrace.IdealActsTransitively I X) ∧
      CycleSet.IsSimple (Fin 27) := by
  have hnp : ¬ (Nat.card (Fin 27)).Prime := by rw [Nat.card_fin]; decide
  have hp : Nat.Prime 3 := by decide
  rcases permGroupMulHom_of_genAct el rfl el_injective
      (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
      el_gens_reach idxOfSigma el_idxOfSigma val rfl
      (forall_fin_mul (a := 9) (b := 9) (by decide)) (by decide) with ⟨χ, hχ⟩
  let f := zmodLeftBraceHom_of_mulHom χ hχ
  have hfsurj := zmodLeftBraceHom_of_mulHom_surjective χ hχ
  have hfsig := zmodLeftBraceHom_of_mulHom_ofSigma χ hχ
  have hord : orderOf (sigma (0 : Fin 27)) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  rcases unique_proper_ideal_of_zmodHom hp isSimple hnp f hfsurj hfsig
      (0 : Fin 27) hord with ⟨hI, hIne, hInt, hIcard, hIuniq⟩
  have hsoc : LeftBrace.socle (PermGroupBrace (Fin 27)) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable isIrretractable
  have hX : LeftBrace.IsTransitiveCycleBase
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 27))) :=
    isTransitiveCycleBase_range_ofSigmaInv isIndecomposable
  let eX := equivRangeOfSigmaInv isIrretractable
  have hcardX : Nat.card (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 27))) = 27 := by
    rw [← Nat.card_congr eX.toEquiv, Nat.card_fin]
  have : Nontrivial (PermGroupBrace (Fin 27)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_permGroupBrace]; decide)
  have htfae := isSimple_transitiveCycleBase_tfae hsoc hX
  have hXsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 27))) :=
    (CycleSet.isSimple_congr eX).mp isSimple
  have hItrans : LeftBrace.IdealActsTransitively (minimalIdealOfSimple isSimple hnp)
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 27))) := by
    have hall := (htfae.out 1 2).mp hXsimp
    exact hall _ hI hIne
  have hIsize : Nat.card (minimalIdealOfSimple isSimple hnp) = 27 := by
    rw [card_permGroupBrace] at hIcard; omega
  exact ⟨card_permGroupBrace, hsoc, hX, hcardX, ⟨eX⟩,
    ⟨minimalIdealOfSimple isSimple hnp, hI, hIne, hInt, hIsize, hIuniq, hItrans⟩,
    isSimple⟩

end Ex5

/-! ### Final Remark (`main.tex:616-618`): Distinction from Cedó–Okniński Families -/

/-- Final Remark (`main.tex:616-618`, Part 1):
The simple cycle set of Example 3 (`ex2`, size `12`, associated left brace `B_{48,1532}` of size
`48`) is distinct from all three families constructed in Cedó–Okniński (2021, 2022):
1. it is not isomorphic to a transitive cycle base of any finite simple non-trivial left brace;
2. its cardinality `12` is not a perfect square;
3. no left multiplication `σ_x` has order `12` (so none is a `12`-cycle). -/
theorem remark_ex3_distinct_from_cedo_okninski.{u} :
    let : CycleSet (Fin 12) := Ex3.instCycleSet
    let : IsNondegenerate (Fin 12) := Ex3.instIsNondegenerate
    (∀ (B : Type u) [LeftBrace B] [Finite B], LeftBrace.IsSimple B → ¬ LeftBrace.IsTrivial B →
      ∀ (X : Set B) [LeftBrace.IsLambdaInvariant X], LeftBrace.IsTransitiveCycleBase X →
        IsEmpty (CycleSetEquiv (Fin 12) X)) ∧
    (¬ ∃ m : ℕ, Nat.card (Fin 12) = m ^ 2) ∧
    (∀ x : Fin 12, orderOf (sigma x) ≠ Nat.card (Fin 12)) := by
  let : CycleSet (Fin 12) := Ex3.instCycleSet
  let : IsNondegenerate (Fin 12) := Ex3.instIsNondegenerate
  have hnotSimp : ¬ LeftBrace.IsSimple (PermGroupBrace (Fin 12)) := by
    intro hsimp
    rcases Ex3.example_summary.2.2.2.2.2.1 with ⟨I, hI, hIne, hInt, _, _, _⟩
    rcases (LeftBrace.isSimple_iff.mp hsimp).2 I hI with hbot | htop
    · exact hIne hbot
    · exact hInt htop
  refine ⟨fun B _ _ hBsimp hBntriv X _ hX ↦
    not_equiv_transitiveCycleBase_of_simple_leftBrace hnotSimp hBsimp hBntriv hX, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [Nat.card_fin] at hm
    have hlt : m < 4 := by nlinarith
    interval_cases m <;> omega
  · intro x hord
    rw [Nat.card_fin] at hord
    have hpow : (sigma x) ^ 4 = 1 ∨ (sigma x) ^ 6 = 1 := by
      clear hord
      by_cases h4 : ∀ y : Fin 12, ((sigma x) ^ 4) y = y
      · exact Or.inl (Equiv.ext h4)
      · right
        have h6 : ∀ y : Fin 12, ((sigma x) ^ 6) y = y := by
          revert x h4; decide
        exact Equiv.ext h6
    rcases hpow with h4 | h6
    · have hdvd : orderOf (sigma x) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
      have hle : orderOf (sigma x) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      omega
    · have hdvd : orderOf (sigma x) ∣ 6 := orderOf_dvd_of_pow_eq_one h6
      have hle : orderOf (sigma x) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      omega

/-- Final Remark (`main.tex:616-618`, Part 2):
The simple cycle set of Example 5 (`ex4`, size `27`, associated left brace `B_{81,705}` of size
`81`) is distinct from all three families constructed in Cedó–Okniński (2021, 2022):
1. it is not isomorphic to a transitive cycle base of any finite simple non-trivial left brace;
2. its cardinality `27` is not a perfect square;
3. no left multiplication `σ_x` has order `27` (so none is a `27`-cycle). -/
theorem remark_ex5_distinct_from_cedo_okninski.{u} :
    let : CycleSet (Fin 27) := Ex5.instCycleSet
    let : IsNondegenerate (Fin 27) := Ex5.instIsNondegenerate
    (∀ (B : Type u) [LeftBrace B] [Finite B], LeftBrace.IsSimple B → ¬ LeftBrace.IsTrivial B →
      ∀ (X : Set B) [LeftBrace.IsLambdaInvariant X], LeftBrace.IsTransitiveCycleBase X →
        IsEmpty (CycleSetEquiv (Fin 27) X)) ∧
    (¬ ∃ m : ℕ, Nat.card (Fin 27) = m ^ 2) ∧
    (∀ x : Fin 27, orderOf (sigma x) ≠ Nat.card (Fin 27)) := by
  let : CycleSet (Fin 27) := Ex5.instCycleSet
  let : IsNondegenerate (Fin 27) := Ex5.instIsNondegenerate
  have hnotSimp : ¬ LeftBrace.IsSimple (PermGroupBrace (Fin 27)) := by
    intro hsimp
    rcases Ex5.example_summary.2.2.2.2.2.1 with ⟨I, hI, hIne, hInt, _, _, _⟩
    rcases (LeftBrace.isSimple_iff.mp hsimp).2 I hI with hbot | htop
    · exact hIne hbot
    · exact hInt htop
  refine ⟨fun B _ _ hBsimp hBntriv X _ hX ↦
    not_equiv_transitiveCycleBase_of_simple_leftBrace hnotSimp hBsimp hBntriv hX, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [Nat.card_fin] at hm
    have hlt : m < 6 := by nlinarith
    interval_cases m <;> omega
  · intro x hord
    rw [Nat.card_fin] at hord
    have hpow : (sigma x) ^ 9 = 1 := by clear hord; ext y; revert x y; decide
    have hdvd : orderOf (sigma x) ∣ 9 := orderOf_dvd_of_pow_eq_one hpow
    have hle : orderOf (sigma x) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    omega

end Papers.arxiv_2203_16693
