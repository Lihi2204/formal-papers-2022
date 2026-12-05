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

public import Papers.arxiv_2203_16693.MainTheorems

/-!
# Section 3 (Part 1): Examples 1–3 (`B_{8,27}`, `B_{24,94}`, `B_{48,1532}`)

This module formalizes the first three concrete examples of Section 3 (`Examples`,
`main.tex:367-474`) of Marco Castelli, *A characterization of finite simple set-theoretic
solutions of the Yang-Baxter equation* (`arXiv:2203.16693`, DOI `10.1090/proc/16329`):

- Example 1 (`ex1`, `main.tex:375-390`): `B_{8,27}` (size 8, unique proper ideal of size 4,
  simple cycle set of size 4).
- Example 2 (`main.tex:394-433`): `B_{24,94}` (simple left brace of size 24, simple cycle set
  of size 12).
- Example 3 (`ex2`, `main.tex:435-474`): `B_{48,1532}` (size 48, unique proper ideal of size 24,
  simple cycle set of size 12).
-/

public section

namespace Papers.arxiv_2203_16693

open YangBaxter YangBaxter.CycleSet PaperLib.YangBaxter.CycleSet LeftBrace

/-! ### Example 1 (`B_{8,27}`, `ex1`, `main.tex:375-390`): size `4`, `|𝒢| = 8` -/

namespace Ex1

/-- Multiplication table of `σ_x` for Example 1 (`B_{8,27}`). -/
@[expose] def sigmaTable : Array (Array ℕ) :=
  #[
    #[0, 3, 2, 1],
    #[2, 1, 0, 3],
    #[1, 2, 3, 0],
    #[3, 0, 1, 2]
  ]

/-- Inverse table of `σ_x⁻¹` for Example 1 (`B_{8,27}`). -/
@[expose] def invTable : Array (Array ℕ) :=
  #[
    #[0, 3, 2, 1],
    #[2, 1, 0, 3],
    #[3, 0, 1, 2],
    #[1, 2, 3, 0]
  ]

/-- Forward cycle-set operation `σ_x(y)` for Example 1 (`B_{8,27}`). -/
@[expose] def sigmaFn (x y : Fin 4) : Fin 4 :=
  ⟨(sigmaTable.getD x.val #[]).getD y.val 0 % 4, Nat.mod_lt _ (by decide)⟩

/-- Inverse cycle-set operation `σ_x⁻¹(y)` for Example 1 (`B_{8,27}`). -/
@[expose] def invFn (x y : Fin 4) : Fin 4 :=
  ⟨(invTable.getD x.val #[]).getD y.val 0 % 4, Nat.mod_lt _ (by decide)⟩

/-- The cycle set `C` of size `4` from Example 1 (`B_{8,27}`, `main.tex:375-390`),
represented on `Fin 4` (0-indexed from `{1, ..., 4}`). -/
scoped instance instCycleSet : CycleSet (Fin 4) :=
  cycleSetOfTable sigmaFn invFn (by decide) (by decide) (cycle_eq_of_lt (by decide))

/-- Example 1 (`B_{8,27}`) is non-degenerate. -/
scoped instance instIsNondegenerate : IsNondegenerate (Fin 4) :=
  (isNondegenerate_iff_injective (X := Fin 4)).mpr (by decide)

/-- Example 1 (`B_{8,27}`) is irretractable. -/
theorem isIrretractable : IsIrretractable (Fin 4) := by
  intro x y hxy
  have hfun : ∀ z : Fin 4, sigmaFn x z = sigmaFn y z := fun z ↦ Equiv.congr_fun hxy z
  clear hxy
  revert x y hfun
  decide

private def gens : List (Fin 4) := [0, 2]

private def wordsArr : Array (List (Fin 4)) :=
  #[
    [], [0], [2], [0, 2], [2, 0], [2, 2], [0, 2, 0], [0, 2, 2]
  ]

private def el (i : Fin 8) : Equiv.Perm (Fin 4) :=
  evalWordPerm (wordsArr.getD i.val [])

private def actArr : Array (Array ℕ) :=
  #[
    #[1, 2],
    #[0, 3],
    #[4, 5],
    #[6, 7],
    #[2, 1],
    #[7, 6],
    #[3, 0],
    #[5, 4]
  ]

private def act (i : Fin 8) (k : Fin gens.length) : Fin 8 :=
  ⟨(actArr.getD i.val #[]).getD k.val 0 % 8, Nat.mod_lt _ (by decide)⟩

private def idxArr : Array ℕ :=
  #[1, 7, 2, 6]

private def idxOfSigma (x : Fin 4) : Fin 8 :=
  ⟨idxArr.getD x.val 0 % 8, Nat.mod_lt _ (by decide)⟩

private def keyArr : Array ℕ :=
  #[1, 3, 6, 14, 4, 11, 12, 9]

private lemma el_key (i : Fin 8) :
    (el i 0).val * 4 + (el i 1).val = keyArr.getD i.val 0 := by
  revert i; decide

private lemma el_injective : Function.Injective el := by
  have hkey_inj : ∀ i j : Fin 8, keyArr.getD i.val 0 = keyArr.getD j.val 0 →
      i = j := by decide
  intro i j hij
  apply hkey_inj
  rw [← el_key i, ← el_key j, hij]

private lemma el_act (i : Fin 8) (k : Fin gens.length) :
    el (act i k) = el i * sigma (gens.get k) := by
  ext y; revert i k y; decide

private lemma el_idxOfSigma (x : Fin 4) : el (idxOfSigma x) = sigma x := by
  ext y; revert x y; decide

private lemma el_gens_reach (i : Fin 8) :
    el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_mem_closure gens (wordsArr.getD i.val []) (by revert i; decide)

/-- The associated left brace `𝒢(C)` of Example 1 (`B_{8,27}`) has cardinality `8`. -/
theorem card_permGroupBrace : Nat.card (PermGroupBrace (Fin 4)) = 8 :=
  (permGroup_range_and_card_of_genAct el rfl el_injective
    (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
    el_gens_reach idxOfSigma el_idxOfSigma).2

private def reach0Arr : Array ℕ :=
  #[0, 2, 5, 3]

/-- Example 1 (`B_{8,27}`) is indecomposable. -/
theorem isIndecomposable : IsIndecomposable (Fin 4) :=
  isIndecomposable_of_reach0 el (fun _ ↦ evalWordPerm_mem_permGroup _)
    (fun z ↦ ⟨reach0Arr.getD z.val 0 % 8, Nat.mod_lt _ (by decide)⟩) (by decide)

private def moveArr : Array ℕ :=
  #[0, 4, 5, 2]

private def move (u : Fin 4) : Equiv.Perm (Fin 4) :=
  el ⟨moveArr.getD u.val 0 % 8, Nat.mod_lt _ (by decide)⟩

private def toOneNextArr : Array ℕ :=
  #[0, 0, 1, 1]

private def toOneKindArr : Array Bool :=
  #[false, false, true, false]

private def toOneXArr : Array ℕ :=
  #[0, 0, 0, 0]

private def toOneDepthArr : Array ℕ :=
  #[0, 0, 1, 1]

private def fromOnePrevArr : Array ℕ :=
  #[0, 0, 1, 1]

private def fromOneKindArr : Array Bool :=
  #[false, false, true, false]

private def fromOneXArr : Array ℕ :=
  #[0, 0, 0, 0]

private def fromOneDepthArr : Array ℕ :=
  #[0, 0, 1, 1]

/-- Example 1 (`B_{8,27}`, `main.tex:375-390`) is a simple cycle set. -/
theorem isSimple : CycleSet.IsSimple (Fin 4) :=
  isSimple_of_reach_one (by decide) move
    (fun _ ↦ evalWordPerm_mem_permGroup _) (by decide)
    (fun y ↦ ⟨toOneNextArr.getD y.val 0 % 4, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneKindArr.getD y.val false)
    (fun y ↦ ⟨toOneXArr.getD y.val 0 % 4, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneDepthArr.getD y.val 0) (by decide)
    (fun z ↦ ⟨fromOnePrevArr.getD z.val 0 % 4, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneKindArr.getD z.val false)
    (fun z ↦ ⟨fromOneXArr.getD z.val 0 % 4, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneDepthArr.getD z.val 0) (by decide)

private def valArr : Array ℕ :=
  #[0, 1, 1, 0, 0, 0, 1, 1]

private def val (i : Fin 8) : ZMod 2 := (valArr.getD i.val 0 : ZMod 2)

/-- Example 1 (`B_{8,27}`, `ex1`, `main.tex:375-390`): the left brace `B = 𝒢(C)` has size
`8`, trivial socle, a unique proper non-trivial ideal `I` of size `4`, and a
transitive cycle base `X` of size `4` isomorphic to `C` on which `I` acts transitively,
so `C` is simple by Theorem `bracestransi`. -/
theorem example_summary :
    let B := PermGroupBrace (Fin 4)
    let X : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := Fin 4))
    Nat.card B = 8 ∧ LeftBrace.socle B = ⊥ ∧
      LeftBrace.IsTransitiveCycleBase X ∧ Nat.card X = 4 ∧
      Nonempty (CycleSetEquiv (Fin 4) X) ∧
      (∃ I : Subgroup B, LeftBrace.IsIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
        Nat.card I = 4 ∧
        (∀ J : Subgroup B, LeftBrace.IsIdeal J → J ≠ ⊥ → J ≠ ⊤ → J = I) ∧
        LeftBrace.IdealActsTransitively I X) ∧
      CycleSet.IsSimple (Fin 4) := by
  have hnp : ¬ (Nat.card (Fin 4)).Prime := by rw [Nat.card_fin]; decide
  have hp : Nat.Prime 2 := by decide
  rcases permGroupMulHom_of_genAct el rfl el_injective
      (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
      el_gens_reach idxOfSigma el_idxOfSigma val rfl
      (by decide) (by decide) with ⟨χ, hχ⟩
  let f := zmodLeftBraceHom_of_mulHom χ hχ
  have hfsurj := zmodLeftBraceHom_of_mulHom_surjective χ hχ
  have hfsig := zmodLeftBraceHom_of_mulHom_ofSigma χ hχ
  have hord : orderOf (sigma (0 : Fin 4)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  rcases unique_proper_ideal_of_zmodHom hp isSimple hnp f hfsurj hfsig
      (0 : Fin 4) hord with ⟨hI, hIne, hInt, hIcard, hIuniq⟩
  have hsoc : LeftBrace.socle (PermGroupBrace (Fin 4)) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable isIrretractable
  have hX : LeftBrace.IsTransitiveCycleBase
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 4))) :=
    isTransitiveCycleBase_range_ofSigmaInv isIndecomposable
  let eX := equivRangeOfSigmaInv isIrretractable
  have hcardX : Nat.card (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 4))) = 4 := by
    rw [← Nat.card_congr eX.toEquiv, Nat.card_fin]
  have : Nontrivial (PermGroupBrace (Fin 4)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_permGroupBrace]; decide)
  have htfae := isSimple_transitiveCycleBase_tfae hsoc hX
  have hXsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 4))) :=
    (CycleSet.isSimple_congr eX).mp isSimple
  have hItrans : LeftBrace.IdealActsTransitively (minimalIdealOfSimple isSimple hnp)
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 4))) := by
    have hall := (htfae.out 1 2).mp hXsimp
    exact hall _ hI hIne
  have hIsize : Nat.card (minimalIdealOfSimple isSimple hnp) = 4 := by
    rw [card_permGroupBrace] at hIcard; omega
  exact ⟨card_permGroupBrace, hsoc, hX, hcardX, ⟨eX⟩,
    ⟨minimalIdealOfSimple isSimple hnp, hI, hIne, hInt, hIsize, hIuniq, hItrans⟩,
    isSimple⟩

end Ex1

/-! ### Example 2 (`B_{24,94}`, `(unlabeled)`, `main.tex:394-433`): size `12`, `|𝒢| = 24` -/

namespace Ex2

/-- Multiplication table of `σ_x` for Example 2 (`B_{24,94}`). -/
@[expose] def sigmaTable : Array (Array ℕ) :=
  #[
    #[7, 9, 10, 8, 5, 4, 11, 0, 3, 1, 2, 6],
    #[8, 4, 10, 7, 5, 9, 2, 3, 0, 1, 11, 6],
    #[8, 9, 6, 7, 1, 4, 11, 3, 0, 5, 2, 10],
    #[1, 11, 3, 5, 8, 2, 9, 6, 10, 7, 4, 0],
    #[9, 10, 7, 4, 0, 6, 5, 11, 2, 3, 1, 8],
    #[5, 2, 3, 1, 8, 11, 4, 10, 6, 7, 9, 0],
    #[9, 6, 8, 4, 3, 10, 1, 11, 2, 0, 5, 7],
    #[4, 10, 8, 9, 3, 6, 5, 2, 11, 0, 1, 7],
    #[2, 3, 5, 11, 10, 0, 8, 4, 9, 6, 7, 1],
    #[11, 3, 1, 2, 6, 0, 8, 9, 4, 10, 7, 5],
    #[11, 0, 5, 2, 10, 3, 7, 9, 4, 6, 8, 1],
    #[5, 11, 0, 1, 7, 2, 9, 10, 6, 8, 4, 3]
  ]

/-- Inverse table of `σ_x⁻¹` for Example 2 (`B_{24,94}`). -/
@[expose] def invTable : Array (Array ℕ) :=
  #[
    #[7, 9, 10, 8, 5, 4, 11, 0, 3, 1, 2, 6],
    #[8, 9, 6, 7, 1, 4, 11, 3, 0, 5, 2, 10],
    #[8, 4, 10, 7, 5, 9, 2, 3, 0, 1, 11, 6],
    #[11, 0, 5, 2, 10, 3, 7, 9, 4, 6, 8, 1],
    #[4, 10, 8, 9, 3, 6, 5, 2, 11, 0, 1, 7],
    #[11, 3, 1, 2, 6, 0, 8, 9, 4, 10, 7, 5],
    #[9, 6, 8, 4, 3, 10, 1, 11, 2, 0, 5, 7],
    #[9, 10, 7, 4, 0, 6, 5, 11, 2, 3, 1, 8],
    #[5, 11, 0, 1, 7, 2, 9, 10, 6, 8, 4, 3],
    #[5, 2, 3, 1, 8, 11, 4, 10, 6, 7, 9, 0],
    #[1, 11, 3, 5, 8, 2, 9, 6, 10, 7, 4, 0],
    #[2, 3, 5, 11, 10, 0, 8, 4, 9, 6, 7, 1]
  ]

/-- Forward cycle-set operation `σ_x(y)` for Example 2 (`B_{24,94}`). -/
@[expose] def sigmaFn (x y : Fin 12) : Fin 12 :=
  ⟨(sigmaTable.getD x.val #[]).getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩

/-- Inverse cycle-set operation `σ_x⁻¹(y)` for Example 2 (`B_{24,94}`). -/
@[expose] def invFn (x y : Fin 12) : Fin 12 :=
  ⟨(invTable.getD x.val #[]).getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩

/-- The cycle set `C` of size `12` from Example 2 (`B_{24,94}`, `main.tex:394-433`),
represented on `Fin 12` (0-indexed from `{1, ..., 12}`). -/
scoped instance instCycleSet : CycleSet (Fin 12) :=
  cycleSetOfTable sigmaFn invFn (by decide) (by decide) (cycle_eq_of_lt (by decide))

/-- Example 2 (`B_{24,94}`) is non-degenerate. -/
scoped instance instIsNondegenerate : IsNondegenerate (Fin 12) :=
  (isNondegenerate_iff_injective (X := Fin 12)).mpr (by decide)

/-- Example 2 (`B_{24,94}`) is irretractable. -/
theorem isIrretractable : IsIrretractable (Fin 12) := by
  intro x y hxy
  have hfun : ∀ z : Fin 12, sigmaFn x z = sigmaFn y z := fun z ↦ Equiv.congr_fun hxy z
  clear hxy
  revert x y hfun
  decide

private def gens : List (Fin 12) := [0, 4]

private def wordsArr : Array (List (Fin 12)) :=
  #[
    [], [0], [4], [0, 4], [4, 0], [4, 4], [0, 4, 0], [0, 4, 4], [4, 0, 4], [4, 4, 0], [4, 4, 4],
    [0, 4, 0, 4], [0, 4, 4, 0], [0, 4, 4, 4], [4, 0, 4, 4], [4, 4, 0, 4], [0, 4, 0, 4, 4],
    [0, 4, 4, 0, 4], [4, 0, 4, 4, 0], [4, 0, 4, 4, 4], [4, 4, 0, 4, 4], [0, 4, 0, 4, 4, 0],
    [0, 4, 0, 4, 4, 4], [0, 4, 4, 0, 4, 4]
  ]

private def el (i : Fin 24) : Equiv.Perm (Fin 12) :=
  evalWordPerm (wordsArr.getD i.val [])

private def actArr : Array (Array ℕ) :=
  #[
    #[1, 2],
    #[0, 3],
    #[4, 5],
    #[6, 7],
    #[2, 8],
    #[9, 10],
    #[3, 11],
    #[12, 13],
    #[13, 14],
    #[5, 15],
    #[11, 0],
    #[10, 16],
    #[7, 17],
    #[8, 1],
    #[18, 19],
    #[19, 20],
    #[21, 22],
    #[22, 23],
    #[14, 12],
    #[15, 4],
    #[23, 21],
    #[16, 9],
    #[17, 6],
    #[20, 18]
  ]

private def act (i : Fin 24) (k : Fin gens.length) : Fin 24 :=
  ⟨(actArr.getD i.val #[]).getD k.val 0 % 24, Nat.mod_lt _ (by decide)⟩

private def idxArr : Array ℕ :=
  #[1, 9, 7, 15, 2, 13, 17, 10, 14, 4, 22, 21]

private def idxOfSigma (x : Fin 12) : Fin 24 :=
  ⟨idxArr.getD x.val 0 % 24, Nat.mod_lt _ (by decide)⟩

private def keyArr : Array ℕ :=
  #[1, 93, 118, 14, 135, 37, 80, 105, 127, 100, 58, 24, 41, 62, 27, 23, 128, 114, 54, 79, 88,
    71, 132, 5]

private lemma el_key (i : Fin 24) :
    (el i 0).val * 12 + (el i 1).val = keyArr.getD i.val 0 := by
  revert i; decide

private lemma el_injective : Function.Injective el := by
  have hkey_inj : ∀ i j : Fin 24, keyArr.getD i.val 0 = keyArr.getD j.val 0 →
      i = j := by decide
  intro i j hij
  apply hkey_inj
  rw [← el_key i, ← el_key j, hij]

private lemma el_act (i : Fin 24) (k : Fin gens.length) :
    el (act i k) = el i * sigma (gens.get k) := by
  ext y; revert i k y; decide

private lemma el_idxOfSigma (x : Fin 12) : el (idxOfSigma x) = sigma x := by
  ext y; revert x y; decide

private lemma el_gens_reach (i : Fin 24) :
    el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_mem_closure gens (wordsArr.getD i.val []) (by revert i; decide)

/-- The associated left brace `𝒢(C)` of Example 2 (`B_{24,94}`) has cardinality `24`. -/
theorem card_permGroupBrace : Nat.card (PermGroupBrace (Fin 12)) = 24 :=
  (permGroup_range_and_card_of_genAct el rfl el_injective
    (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
    el_gens_reach idxOfSigma el_idxOfSigma).2

private def reach0Arr : Array ℕ :=
  #[0, 3, 11, 5, 10, 13, 6, 1, 7, 2, 8, 4]

/-- Example 2 (`B_{24,94}`) is indecomposable. -/
theorem isIndecomposable : IsIndecomposable (Fin 12) :=
  isIndecomposable_of_reach0 el (fun _ ↦ evalWordPerm_mem_permGroup _)
    (fun z ↦ ⟨reach0Arr.getD z.val 0 % 24, Nat.mod_lt _ (by decide)⟩) (by decide)

private def moveArr : Array ℕ :=
  #[0, 11, 3, 5, 2, 4, 8, 1, 7, 10, 6, 13]

private def move (u : Fin 12) : Equiv.Perm (Fin 12) :=
  el ⟨moveArr.getD u.val 0 % 24, Nat.mod_lt _ (by decide)⟩

private def toOneNextArr : Array ℕ :=
  #[0, 0, 3, 4, 1, 1, 1, 1, 4, 4, 4, 4]

private def toOneKindArr : Array Bool :=
  #[false, false, true, true, true, false, true, true, true, false, true, true]

private def toOneXArr : Array ℕ :=
  #[0, 0, 0, 3, 0, 2, 0, 1, 7, 2, 1, 0]

private def toOneDepthArr : Array ℕ :=
  #[0, 0, 3, 2, 1, 1, 1, 1, 2, 2, 2, 2]

private def fromOnePrevArr : Array ℕ :=
  #[0, 0, 7, 1, 3, 1, 3, 3, 5, 3, 3, 7]

private def fromOneKindArr : Array Bool :=
  #[false, false, true, true, true, false, true, true, true, true, true, true]

private def fromOneXArr : Array ℕ :=
  #[0, 0, 4, 0, 3, 2, 7, 1, 1, 0, 2, 6]

private def fromOneDepthArr : Array ℕ :=
  #[0, 0, 3, 1, 2, 1, 2, 2, 2, 2, 2, 3]

/-- Example 2 (`B_{24,94}`, `main.tex:394-433`) is a simple cycle set. -/
theorem isSimple : CycleSet.IsSimple (Fin 12) :=
  isSimple_of_reach_one (by decide) move
    (fun _ ↦ evalWordPerm_mem_permGroup _) (by decide)
    (fun y ↦ ⟨toOneNextArr.getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneKindArr.getD y.val false)
    (fun y ↦ ⟨toOneXArr.getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneDepthArr.getD y.val 0) (by decide)
    (fun z ↦ ⟨fromOnePrevArr.getD z.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneKindArr.getD z.val false)
    (fun z ↦ ⟨fromOneXArr.getD z.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneDepthArr.getD z.val 0) (by decide)

/-- Example 2 (`B_{24,94}`, `main.tex:394-433`): the associated left brace `𝒢(C)` is a
simple non-trivial left brace of size `24` with a transitive cycle base `X` of size `12`
isomorphic to `C`, and `X` is simple by Corollary `corcedo`. -/
theorem example_summary :
    let B := PermGroupBrace (Fin 12)
    let X : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))
    Nat.card B = 24 ∧ LeftBrace.IsSimple B ∧ ¬ LeftBrace.IsTrivial B ∧
      LeftBrace.IsTransitiveCycleBase X ∧ Nat.card X = 12 ∧
      Nonempty (CycleSetEquiv (Fin 12) X) ∧ CycleSet.IsSimple X ∧
      Nonempty (LeftBraceEquiv (PermGroupBrace X) B) := by
  have hnp : ¬ (Nat.card (Fin 12)).Prime := by rw [Nat.card_fin]; decide
  have hord1 : orderOf (sigma (0 : Fin 12)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  have hord2 : orderOf (sigma (3 : Fin 12)) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  have hcop : Nat.Coprime (orderOf (sigma (0 : Fin 12)))
      (orderOf (sigma (3 : Fin 12))) :=
    (Nat.Coprime.coprime_dvd_left hord1 (Nat.Coprime.coprime_dvd_right hord2 (by decide)))
  have hBsimp : LeftBrace.IsSimple (PermGroupBrace (Fin 12)) :=
    isSimple_permGroupBrace_of_coprime_orders isSimple hnp hcop
  have hsoc : LeftBrace.socle (PermGroupBrace (Fin 12)) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable isIrretractable
  have : Nontrivial (PermGroupBrace (Fin 12)) := (LeftBrace.isSimple_iff.mp hBsimp).1
  have hBntriv : ¬ LeftBrace.IsTrivial (PermGroupBrace (Fin 12)) := by
    rw [LeftBrace.isTrivial_iff_socle_eq_top, hsoc]
    intro hbot
    rcases exists_ne (1 : PermGroupBrace (Fin 12)) with ⟨a, ha⟩
    have hmem : a ∈ (⊥ : Subgroup (PermGroupBrace (Fin 12))) := hbot ▸ Subgroup.mem_top a
    exact ha (Subgroup.mem_bot.mp hmem)
  have hX : LeftBrace.IsTransitiveCycleBase
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) :=
    isTransitiveCycleBase_range_ofSigmaInv isIndecomposable
  let eX := equivRangeOfSigmaInv isIrretractable
  have hcardX : Nat.card (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) = 12 := by
    rw [← Nat.card_congr eX.toEquiv, Nat.card_fin]
  exact ⟨card_permGroupBrace, hBsimp, hBntriv, hX, hcardX, ⟨eX⟩,
    isSimple_of_simple_nontrivial_leftBrace hBsimp hBntriv hX,
    ⟨permGroupBraceEquivOfTransitiveCycleBase hsoc hX⟩⟩

end Ex2

/-! ### Example 3 (`B_{48,1532}`, `ex2`, `main.tex:435-474`): size `12`, `|𝒢| = 48` -/

namespace Ex3

/-- Multiplication table of `σ_x` for Example 3 (`B_{48,1532}`). -/
@[expose] def sigmaTable : Array (Array ℕ) :=
  #[
    #[7, 4, 3, 8, 1, 0, 11, 10, 9, 2, 5, 6],
    #[3, 8, 1, 0, 7, 4, 5, 6, 11, 10, 9, 2],
    #[5, 4, 9, 2, 1, 10, 11, 0, 3, 8, 7, 6],
    #[9, 2, 1, 10, 5, 4, 7, 6, 11, 0, 3, 8],
    #[5, 6, 3, 2, 11, 0, 1, 10, 9, 8, 7, 4],
    #[3, 2, 11, 0, 5, 6, 7, 4, 1, 10, 9, 8],
    #[2, 9, 4, 5, 10, 1, 0, 11, 6, 7, 8, 3],
    #[4, 5, 10, 1, 2, 9, 8, 3, 0, 11, 6, 7],
    #[2, 3, 6, 5, 0, 11, 10, 1, 4, 7, 8, 9],
    #[6, 5, 0, 11, 2, 3, 8, 9, 10, 1, 4, 7],
    #[8, 3, 4, 7, 0, 1, 10, 11, 6, 5, 2, 9],
    #[4, 7, 0, 1, 8, 3, 2, 9, 10, 11, 6, 5]
  ]

/-- Inverse table of `σ_x⁻¹` for Example 3 (`B_{48,1532}`). -/
@[expose] def invTable : Array (Array ℕ) :=
  #[
    #[5, 4, 9, 2, 1, 10, 11, 0, 3, 8, 7, 6],
    #[3, 2, 11, 0, 5, 6, 7, 4, 1, 10, 9, 8],
    #[7, 4, 3, 8, 1, 0, 11, 10, 9, 2, 5, 6],
    #[9, 2, 1, 10, 5, 4, 7, 6, 11, 0, 3, 8],
    #[5, 6, 3, 2, 11, 0, 1, 10, 9, 8, 7, 4],
    #[3, 8, 1, 0, 7, 4, 5, 6, 11, 10, 9, 2],
    #[6, 5, 0, 11, 2, 3, 8, 9, 10, 1, 4, 7],
    #[8, 3, 4, 7, 0, 1, 10, 11, 6, 5, 2, 9],
    #[4, 7, 0, 1, 8, 3, 2, 9, 10, 11, 6, 5],
    #[2, 9, 4, 5, 10, 1, 0, 11, 6, 7, 8, 3],
    #[4, 5, 10, 1, 2, 9, 8, 3, 0, 11, 6, 7],
    #[2, 3, 6, 5, 0, 11, 10, 1, 4, 7, 8, 9]
  ]

/-- Forward cycle-set operation `σ_x(y)` for Example 3 (`B_{48,1532}`). -/
@[expose] def sigmaFn (x y : Fin 12) : Fin 12 :=
  ⟨(sigmaTable.getD x.val #[]).getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩

/-- Inverse cycle-set operation `σ_x⁻¹(y)` for Example 3 (`B_{48,1532}`). -/
@[expose] def invFn (x y : Fin 12) : Fin 12 :=
  ⟨(invTable.getD x.val #[]).getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩

/-- The cycle set `C` of size `12` from Example 3 (`B_{48,1532}`, `main.tex:435-474`),
represented on `Fin 12` (0-indexed from `{1, ..., 12}`). -/
scoped instance instCycleSet : CycleSet (Fin 12) :=
  cycleSetOfTable sigmaFn invFn (by decide) (by decide) (cycle_eq_of_lt (by decide))

/-- Example 3 (`B_{48,1532}`) is non-degenerate. -/
scoped instance instIsNondegenerate : IsNondegenerate (Fin 12) :=
  (isNondegenerate_iff_injective (X := Fin 12)).mpr (by decide)

/-- Example 3 (`B_{48,1532}`) is irretractable. -/
theorem isIrretractable : IsIrretractable (Fin 12) := by
  intro x y hxy
  have hfun : ∀ z : Fin 12, sigmaFn x z = sigmaFn y z := fun z ↦ Equiv.congr_fun hxy z
  clear hxy
  revert x y hfun
  decide

private def gens : List (Fin 12) := [0, 6]

private def wordsArr : Array (List (Fin 12)) :=
  #[
    [], [0], [6], [0, 0], [0, 6], [6, 0], [6, 6], [0, 0, 0], [0, 0, 6], [0, 6, 0], [0, 6, 6],
    [6, 0, 0], [6, 6, 0], [6, 6, 6], [0, 0, 0, 6], [0, 0, 6, 0], [0, 0, 6, 6], [0, 6, 0, 0],
    [0, 6, 6, 0], [0, 6, 6, 6], [6, 0, 0, 0], [6, 0, 0, 6], [6, 6, 0, 0], [6, 6, 6, 6],
    [0, 0, 0, 6, 0], [0, 0, 0, 6, 6], [0, 0, 6, 0, 0], [0, 0, 6, 6, 0], [0, 0, 6, 6, 6],
    [0, 6, 0, 0, 0], [0, 6, 0, 0, 6], [0, 6, 6, 0, 0], [0, 6, 6, 6, 6], [6, 0, 0, 0, 6],
    [6, 0, 0, 6, 0], [6, 0, 0, 6, 6], [6, 6, 0, 0, 6], [0, 0, 0, 6, 0, 0], [0, 0, 0, 6, 6, 0],
    [0, 0, 0, 6, 6, 6], [0, 0, 6, 0, 0, 0], [0, 0, 6, 6, 6, 6], [0, 6, 0, 0, 0, 6],
    [0, 6, 0, 0, 6, 6], [0, 6, 6, 0, 0, 6], [6, 0, 0, 0, 6, 0], [0, 0, 0, 6, 0, 0, 0],
    [0, 0, 6, 0, 0, 0, 6]
  ]

private def el (i : Fin 48) : Equiv.Perm (Fin 12) :=
  evalWordPerm (wordsArr.getD i.val [])

private def actArr : Array (Array ℕ) :=
  #[
    #[1, 2],
    #[3, 4],
    #[5, 6],
    #[7, 8],
    #[9, 10],
    #[11, 7],
    #[12, 13],
    #[0, 14],
    #[15, 16],
    #[17, 0],
    #[18, 19],
    #[20, 21],
    #[22, 20],
    #[19, 23],
    #[24, 25],
    #[26, 1],
    #[27, 28],
    #[29, 30],
    #[31, 29],
    #[28, 32],
    #[2, 33],
    #[34, 35],
    #[32, 36],
    #[25, 9],
    #[37, 3],
    #[38, 39],
    #[40, 22],
    #[21, 40],
    #[39, 41],
    #[4, 42],
    #[23, 43],
    #[41, 44],
    #[6, 15],
    #[45, 17],
    #[16, 5],
    #[44, 38],
    #[43, 18],
    #[46, 31],
    #[30, 46],
    #[13, 34],
    #[8, 47],
    #[10, 24],
    #[33, 26],
    #[35, 12],
    #[36, 27],
    #[47, 11],
    #[14, 45],
    #[42, 37]
  ]

private def act (i : Fin 48) (k : Fin gens.length) : Fin 48 :=
  ⟨(actArr.getD i.val #[]).getD k.val 0 % 48, Nat.mod_lt _ (by decide)⟩

private def idxArr : Array ℕ :=
  #[1, 12, 7, 27, 47, 34, 2, 29, 26, 9, 8, 46]

private def idxOfSigma (x : Fin 12) : Fin 48 :=
  ⟨idxArr.getD x.val 0 % 48, Nat.mod_lt _ (by decide)⟩

private def keyArr : Array ℕ :=
  #[14, 1059, 400, 1460, 457, 1709, 670, 777, 1192, 924, 269, 1266, 529, 1580, 1393, 1591, 636,
    1331, 1264, 801, 271, 934, 948, 1194, 958, 151, 330, 1321, 134, 646, 1589, 1711, 1403,
    1089, 467, 1454, 20, 539, 328, 1083, 149, 402, 1574, 771, 1065, 140, 660, 795]

private def keyOrdArr : Array ℕ :=
  #[0, 36, 28, 45, 40, 25, 10, 20, 38, 26, 2, 41, 4, 34, 12, 37, 16, 29, 46, 6, 43, 7, 47, 19,
    9, 21, 22, 24, 1, 44, 39, 33, 8, 23, 18, 11, 27, 17, 14, 32, 35, 3, 42, 13, 30, 15, 5, 31]

private def keyInvArr : Array ℕ :=
  #[0, 28, 10, 41, 12, 46, 19, 21, 32, 24, 6, 35, 14, 43, 38, 45, 16, 37, 34, 23, 7, 25, 26, 33,
    27, 5, 9, 36, 2, 17, 44, 47, 39, 31, 13, 40, 1, 15, 8, 30, 4, 11, 42, 20, 29, 3, 18, 22]

private lemma el_key (i : Fin 48) :
    (el i 0).val * 144 + (el i 1).val * 12 + (el i 2).val =
      keyArr.getD i.val 0 := by
  revert i; decide

private lemma el_injective : Function.Injective el := by
  have hkey_inj : Function.Injective (fun i : Fin 48 ↦ keyArr.getD i.val 0) :=
    fin_injective_of_sorted_keys (fun i : Fin 48 ↦ keyArr.getD i.val 0)
      (fun i ↦ ⟨keyOrdArr.getD i.val 0 % 48, Nat.mod_lt _ (by decide)⟩)
      (fun i ↦ ⟨keyInvArr.getD i.val 0 % 48, Nat.mod_lt _ (by decide)⟩)
      (by decide) (by decide)
  intro i j hij
  apply hkey_inj
  dsimp only
  rw [← el_key i, ← el_key j, hij]

private lemma el_act (i : Fin 48) (k : Fin gens.length) :
    el (act i k) = el i * sigma (gens.get k) := by
  ext y; revert i k y; decide

private lemma el_idxOfSigma (x : Fin 12) : el (idxOfSigma x) = sigma x := by
  ext y; revert x y; decide

private lemma el_gens_reach (i : Fin 48) :
    el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_mem_closure gens (wordsArr.getD i.val []) (by revert i; decide)

/-- The associated left brace `𝒢(C)` of Example 3 (`B_{48,1532}`) has cardinality `48`. -/
theorem card_permGroupBrace : Nat.card (PermGroupBrace (Fin 12)) = 48 :=
  (permGroup_range_and_card_of_genAct el rfl el_injective
    (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
    el_gens_reach idxOfSigma el_idxOfSigma).2

private def reach0Arr : Array ℕ :=
  #[0, 10, 2, 4, 6, 7, 9, 1, 8, 14, 3, 5]

/-- Example 3 (`B_{48,1532}`) is indecomposable. -/
theorem isIndecomposable : IsIndecomposable (Fin 12) :=
  isIndecomposable_of_reach0 el (fun _ ↦ evalWordPerm_mem_permGroup _)
    (fun z ↦ ⟨reach0Arr.getD z.val 0 % 48, Nat.mod_lt _ (by decide)⟩) (by decide)

private def moveArr : Array ℕ :=
  #[0, 15, 9, 4, 8, 1, 2, 7, 6, 14, 3, 5]

private def move (u : Fin 12) : Equiv.Perm (Fin 12) :=
  el ⟨moveArr.getD u.val 0 % 48, Nat.mod_lt _ (by decide)⟩

private def toOneNextArr : Array ℕ :=
  #[0, 0, 8, 6, 6, 6, 1, 1, 1, 1, 1, 1]

private def toOneKindArr : Array Bool :=
  #[false, false, false, true, false, true, true, true, true, true, true, true]

private def toOneXArr : Array ℕ :=
  #[0, 0, 3, 3, 1, 5, 4, 0, 6, 1, 5, 0]

private def toOneDepthArr : Array ℕ :=
  #[0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]

private def fromOnePrevArr : Array ℕ :=
  #[0, 0, 1, 11, 1, 6, 1, 11, 2, 6, 2, 1]

private def fromOneKindArr : Array Bool :=
  #[false, false, true, true, true, true, true, true, false, true, true, false]

private def fromOneXArr : Array ℕ :=
  #[0, 0, 0, 2, 3, 1, 1, 3, 3, 0, 0, 1]

private def fromOneDepthArr : Array ℕ :=
  #[0, 0, 1, 2, 1, 2, 1, 2, 2, 2, 2, 1]

/-- Example 3 (`B_{48,1532}`, `main.tex:435-474`) is a simple cycle set. -/
theorem isSimple : CycleSet.IsSimple (Fin 12) :=
  isSimple_of_reach_one (by decide) move
    (fun _ ↦ evalWordPerm_mem_permGroup _) (by decide)
    (fun y ↦ ⟨toOneNextArr.getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneKindArr.getD y.val false)
    (fun y ↦ ⟨toOneXArr.getD y.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun y ↦ toOneDepthArr.getD y.val 0) (by decide)
    (fun z ↦ ⟨fromOnePrevArr.getD z.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneKindArr.getD z.val false)
    (fun z ↦ ⟨fromOneXArr.getD z.val 0 % 12, Nat.mod_lt _ (by decide)⟩)
    (fun z ↦ fromOneDepthArr.getD z.val 0) (by decide)

private def valArr : Array ℕ :=
  #[0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

private def val (i : Fin 48) : ZMod 2 := (valArr.getD i.val 0 : ZMod 2)

/-- Example 3 (`B_{48,1532}`, `ex2`, `main.tex:435-474`): the left brace `B = 𝒢(C)` has size
`48`, trivial socle, a unique proper non-trivial ideal `I` of size `24`, and a
transitive cycle base `X` of size `12` isomorphic to `C` on which `I` acts transitively,
so `C` is simple by Theorem `bracestransi`. -/
theorem example_summary :
    let B := PermGroupBrace (Fin 12)
    let X : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))
    Nat.card B = 48 ∧ LeftBrace.socle B = ⊥ ∧
      LeftBrace.IsTransitiveCycleBase X ∧ Nat.card X = 12 ∧
      Nonempty (CycleSetEquiv (Fin 12) X) ∧
      (∃ I : Subgroup B, LeftBrace.IsIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
        Nat.card I = 24 ∧
        (∀ J : Subgroup B, LeftBrace.IsIdeal J → J ≠ ⊥ → J ≠ ⊤ → J = I) ∧
        LeftBrace.IdealActsTransitively I X) ∧
      CycleSet.IsSimple (Fin 12) := by
  have hnp : ¬ (Nat.card (Fin 12)).Prime := by rw [Nat.card_fin]; decide
  have hp : Nat.Prime 2 := by decide
  rcases permGroupMulHom_of_genAct el rfl el_injective
      (fun _ ↦ evalWordPerm_mem_permGroup _) gens act el_act
      el_gens_reach idxOfSigma el_idxOfSigma val rfl
      (by decide) (by decide) with ⟨χ, hχ⟩
  let f := zmodLeftBraceHom_of_mulHom χ hχ
  have hfsurj := zmodLeftBraceHom_of_mulHom_surjective χ hχ
  have hfsig := zmodLeftBraceHom_of_mulHom_ofSigma χ hχ
  have hord : orderOf (sigma (3 : Fin 12)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by ext y; revert y; decide)
  rcases unique_proper_ideal_of_zmodHom hp isSimple hnp f hfsurj hfsig
      (3 : Fin 12) hord with ⟨hI, hIne, hInt, hIcard, hIuniq⟩
  have hsoc : LeftBrace.socle (PermGroupBrace (Fin 12)) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable isIrretractable
  have hX : LeftBrace.IsTransitiveCycleBase
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) :=
    isTransitiveCycleBase_range_ofSigmaInv isIndecomposable
  let eX := equivRangeOfSigmaInv isIrretractable
  have hcardX : Nat.card (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) = 12 := by
    rw [← Nat.card_congr eX.toEquiv, Nat.card_fin]
  have : Nontrivial (PermGroupBrace (Fin 12)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_permGroupBrace]; decide)
  have htfae := isSimple_transitiveCycleBase_tfae hsoc hX
  have hXsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) :=
    (CycleSet.isSimple_congr eX).mp isSimple
  have hItrans : LeftBrace.IdealActsTransitively (minimalIdealOfSimple isSimple hnp)
      (Set.range (PermGroupBrace.ofSigmaInv (X := Fin 12))) := by
    have hall := (htfae.out 1 2).mp hXsimp
    exact hall _ hI hIne
  have hIsize : Nat.card (minimalIdealOfSimple isSimple hnp) = 24 := by
    rw [card_permGroupBrace] at hIcard; omega
  exact ⟨card_permGroupBrace, hsoc, hX, hcardX, ⟨eX⟩,
    ⟨minimalIdealOfSimple isSimple hnp, hI, hIne, hInt, hIsize, hIuniq, hItrans⟩,
    isSimple⟩

end Ex3

end Papers.arxiv_2203_16693
