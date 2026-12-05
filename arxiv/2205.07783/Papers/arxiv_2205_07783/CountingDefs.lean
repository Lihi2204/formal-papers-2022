module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "Strong Equivalence of
   Logic Programs with Counting", arXiv:2205.07783, https://arxiv.org/abs/2205.07783. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07783.Translation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Counting Definitions `Defs`, `gr(Defs)`, and Translation `τ*`

This module formalizes the counting formulas `∃_{≥ r} X F` and `∃_{≤ r} X F`, the defining
sentences `Defs` and their grounded counterparts `gr(Defs)` (Sections 7 and 9), the translation
`τ*` of pure rules and `MGC` programs into sentences over `σ₁` (Section 8 of Lifschitz,
`arXiv:2205.07783`), and their HT-satisfaction characterizations.

## Main definitions

* `Papers.arxiv_2205_07783.atleastFormula₀`, `atmostFormula₀`, `defAtleastSentence`,
  `defAtmostSentence`, `Defs`, `grDefs`: counting definitions and grounded axioms.
* `Papers.arxiv_2205_07783.aggPredIndexOf`, `tauStarAggAtom`, `tauStarBody`, `tauStarRule`,
  `tauStarProgram`: translation `τ*` into sentences over `σ₁`.

## Main results

* `Papers.arxiv_2205_07783.isSentence_of_mem_Defs`, `isSentence_tauStarRule`,
  `isSentence_tauStarProgram`: closedness of `Defs` and `τ*`.
* `Papers.arxiv_2205_07783.htSat_grEnv₀_atleastFormula₀`, `htSat_grEnv₀_atmostFormula₀`:
  HT-satisfaction characterizations of grounded counting definitions.
* `Papers.arxiv_2205_07783.equivHTInf_grDefs_atleast`, `equivHTInf_grDefs_atmost`:
  instantiated `HT∞ + gr(Defs)` defining equivalences.
-/

public section

namespace Papers.arxiv_2205_07783

/-! ### Counting Formulas `∃_{≥ r} X F`, `∃_{≤ r} X F`, `Defs`, and `gr(Defs)` (Section 7) -/

section DefsAxioms

variable {Sym : Type}

/-- Fresh-variable base strictly above all variables in `idx`. -/
@[expose] def AggPredIndex.freshBase (idx : AggPredIndex Sym) : ℕ :=
  (idx.formula.allGenVars ∪ idx.xs.toFinset ∪ idx.vs.toFinset).sup id + 1

/-- Fresh general variable for entry `j` of the `i`-th fresh tuple in `∃_{≥ n}` / `∃_{≤ n}`. -/
@[expose] def freshTupleVar (base k : ℕ) (i : ℕ) (j : ℕ) : GenVar :=
  base + i * k + j

theorem freshTupleVar_inj {base k i₁ i₂ j₁ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (heq : freshTupleVar base k i₁ j₁ = freshTupleVar base k i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  unfold freshTupleVar at heq
  rw [Nat.add_assoc, Nat.add_assoc] at heq
  have h1 : i₁ * k + j₁ = i₂ * k + j₂ := Nat.add_left_cancel heq
  have hk : 0 < k := Nat.zero_lt_of_lt hj₁
  have hi : i₁ = i₂ := by
    have hd := congrArg (· / k) h1
    rw [Nat.add_comm (i₁ * k), Nat.add_comm (i₂ * k),
      Nat.add_mul_div_right _ _ hk, Nat.add_mul_div_right _ _ hk,
      Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂, Nat.zero_add, Nat.zero_add] at hd
    exact hd
  subst hi
  exact ⟨rfl, Nat.add_left_cancel h1⟩

theorem le_freshTupleVar (base k i j : ℕ) : base ≤ freshTupleVar base k i j := by
  unfold freshTupleVar
  omega

/-- List of all `n * k` fresh variables `X₁, ..., Xₙ` flattened in order. -/
@[expose] def freshTupleVarsList (base k n : ℕ) : List GenVar :=
  (List.finRange n).flatMap fun i ↦ (List.finRange k).map fun j ↦ freshTupleVar base k i.val j.val

theorem mem_freshTupleVarsList {base k n : ℕ} {x : GenVar} :
    x ∈ freshTupleVarsList base k n ↔
      ∃ (i : Fin n) (j : Fin k), x = freshTupleVar base k i.val j.val := by
  simp only [freshTupleVarsList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩

/-- Tuple equality formula `(u₁, ..., uₖ) = (v₁, ..., vₖ)` (Footnote 4 of `arXiv:2205.07783`). -/
@[expose] def tupleEqFormula {k : ℕ} (u v : Fin k → GenVar) : Formula₀ Sym :=
  Formula₀.conjList ((List.finRange k).map fun j ↦ .cmp .eq (.var (u j)) (.var (v j)))

/-- Substitution map replacing `xs[j]` by `var (ys j)` and fixing all other variables. -/
@[expose] def substVarTupleMap (xs : List GenVar) (ys : Fin xs.length → GenVar) :
    GenVar → GenTerm Sym :=
  match xs with
  | [] => GenTerm.var
  | x :: xs' =>
    Function.update (substVarTupleMap xs' (fun j ↦ ys j.succ)) x (.var (ys 0))

theorem substVarTupleMap_get {xs : List GenVar} (hnodup : xs.Nodup)
    (ys : Fin xs.length → GenVar) (i : Fin xs.length) :
    substVarTupleMap (Sym := Sym) xs ys (xs.get i) = .var (ys i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    refine Fin.cases ?_ ?_ i
    · change Function.update (substVarTupleMap xs' (fun j ↦ ys j.succ)) x (.var (ys 0)) x =
        .var (ys 0)
      simp only [Function.update_self]
    · intro j
      simp only [substVarTupleMap, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
      have hne : xs'[j.val] ≠ x := fun heq ↦ hnodup.1 (heq ▸ List.getElem_mem j.isLt)
      rw [Function.update_of_ne hne]
      exact ih hnodup.2 (fun k ↦ ys k.succ) j

theorem substVarTupleMap_of_not_mem {xs : List GenVar} (ys : Fin xs.length → GenVar)
    {y : GenVar} (hy : y ∉ xs) :
    substVarTupleMap (Sym := Sym) xs ys y = .var y := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.mem_cons, not_or] at hy
    simp only [substVarTupleMap, Function.update_of_ne hy.1]
    exact ih (fun k ↦ ys k.succ) hy.2

theorem substVarTupleMap_intVars_empty (xs : List GenVar) (ys : Fin xs.length → GenVar)
    (y : GenVar) : (substVarTupleMap (Sym := Sym) xs ys y).intVars = ∅ := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    by_cases hy : y = x
    · subst hy; simp [substVarTupleMap]
    · simp [substVarTupleMap, Function.update_of_ne hy, ih]

/-- Ordered pairs `(i, j)` with `i < j` in `Fin m`. -/
@[expose] def ltPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i ↦
    ((List.finRange m).filter fun j ↦ decide (i.val < j.val)).map (i, ·)

theorem mem_ltPairs_iff {m : ℕ} {p : Fin m × Fin m} : p ∈ ltPairs m ↔ p.1.val < p.2.val := by
  simp only [ltPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, rfl⟩; exact hij
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

/-- Formula (9) of `arXiv:2205.07783` for a positive integer `n`:
`∃ X₁ ... Xₙ (⋀_{i=1}^n F^{X}_{Xᵢ} ∧ ⋀_{i<j} ¬(Xᵢ = Xⱼ))`. -/
@[expose] def atleastPosFormula₀ (idx : AggPredIndex Sym) (n : ℕ) : Formula₀ Sym :=
  let base := idx.freshBase
  let k := idx.xs.length
  let tup (i : Fin n) : Fin k → GenVar := fun j ↦ freshTupleVar base k i.val j.val
  let copies := (List.finRange n).map fun i ↦
    idx.formula.substGenMap (substVarTupleMap idx.xs (tup i))
  let neqs := (ltPairs n).map fun p ↦ Formula₀.neg (tupleEqFormula (tup p.1) (tup p.2))
  Formula₀.existsGenList (freshTupleVarsList base k n)
    (.and (Formula₀.conjList copies) (Formula₀.conjList neqs))

/-- Formula (10) of `arXiv:2205.07783` for a nonnegative integer `n`:
`∀ X₁ ... X_{n+1} (⋀_{i=1}^{n+1} F^{X}_{Xᵢ} → ⋁_{i<j} (Xᵢ = Xⱼ))`. -/
@[expose] def atmostNonnegFormula₀ (idx : AggPredIndex Sym) (n : ℕ) : Formula₀ Sym :=
  let base := idx.freshBase
  let k := idx.xs.length
  let m := n + 1
  let tup (i : Fin m) : Fin k → GenVar := fun j ↦ freshTupleVar base k i.val j.val
  let copies := (List.finRange m).map fun i ↦
    idx.formula.substGenMap (substVarTupleMap idx.xs (tup i))
  let eqs := (ltPairs m).map fun p ↦ tupleEqFormula (tup p.1) (tup p.2)
  Formula₀.forallGenList (freshTupleVarsList base k m)
    (.imp (Formula₀.conjList copies) (Formula₀.disjList eqs))

/-- The `σ₀`-formula `∃_{≥ r} X F` for any precomputed term `r` (Section 7). -/
@[expose] def atleastFormula₀ (ord : PrecomputedOrder Sym) (idx : AggPredIndex Sym)
    (r : PrecomputedTerm Sym) : Formula₀ Sym :=
  let _ := ord.toLinearOrder
  match r with
  | .num z => if 0 < z then atleastPosFormula₀ idx z.toNat else .top
  | _ => if ord.le r (.num 0) then .top else .bot

/-- The `σ₀`-formula `∃_{≤ r} X F` for any precomputed term `r` (Section 7). -/
@[expose] def atmostFormula₀ (ord : PrecomputedOrder Sym) (idx : AggPredIndex Sym)
    (r : PrecomputedTerm Sym) : Formula₀ Sym :=
  let _ := ord.toLinearOrder
  match r with
  | .num z => if 0 ≤ z then atmostNonnegFormula₀ idx z.toNat else .bot
  | _ => if ord.lt r (.num 0) then .bot else .top

/-- Defining sentence (11) for `Atleast^{X;V}_F` at precomputed term `r`. -/
@[expose] def defAtleastSentence (ord : PrecomputedOrder Sym) (idx : AggPredIndex Sym)
    (r : PrecomputedTerm Sym) : Formula₁ Sym :=
  Formula₁.forallGenList idx.vs
    (.iff (.atleast idx (fun i ↦ .var (idx.vs.get i)) (.precomp r))
      (atleastFormula₀ ord idx r).toFormula₁)

/-- Defining sentence (12) for `Atmost^{X;V}_F` at precomputed term `r`. -/
@[expose] def defAtmostSentence (ord : PrecomputedOrder Sym) (idx : AggPredIndex Sym)
    (r : PrecomputedTerm Sym) : Formula₁ Sym :=
  Formula₁.forallGenList idx.vs
    (.iff (.atmost idx (fun i ↦ .var (idx.vs.get i)) (.precomp r))
      (atmostFormula₀ ord idx r).toFormula₁)

/-- The set `Defs` of all defining sentences (11) and (12) (Section 7 of `arXiv:2205.07783`). -/
@[expose] def Defs (ord : PrecomputedOrder Sym) : Set (Formula₁ Sym) :=
  { F | ∃ (idx : AggPredIndex Sym) (r : PrecomputedTerm Sym),
      F = defAtleastSentence ord idx r ∨ F = defAtmostSentence ord idx r }

/-- The set `gr(Defs)` of grounded definitional axioms (Section 9 of `arXiv:2205.07783`). -/
@[expose] def grDefs [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    Set (InfFormula (ExtAtom Sym)) :=
  gr₁ ord '' Defs ord

private theorem mem_foldr_freeGenVars {x : GenVar} {Fs : List (Formula₀ Sym)} :
    x ∈ Fs.foldr (fun F acc ↦ F.freeGenVars ∪ acc) ∅ ↔ ∃ F ∈ Fs, x ∈ F.freeGenVars := by
  induction Fs with
  | nil => simp
  | cons F Fs ih => simp [ih]

private theorem mem_foldr_freeIntVars {i : IntVar} {Fs : List (Formula₀ Sym)} :
    i ∈ Fs.foldr (fun F acc ↦ F.freeIntVars ∪ acc) ∅ ↔ ∃ F ∈ Fs, i ∈ F.freeIntVars := by
  induction Fs with
  | nil => simp
  | cons F Fs ih => simp [ih]

private theorem freeGenVars_tupleEqFormula {k : ℕ} (u v : Fin k → GenVar) (x : GenVar) :
    x ∈ (tupleEqFormula (Sym := Sym) u v).freeGenVars →
      ∃ j : Fin k, x = u j ∨ x = v j := by
  intro hx
  rw [tupleEqFormula, Formula₀.freeGenVars_conjList, mem_foldr_freeGenVars] at hx
  obtain ⟨_, hmem, hx'⟩ := hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hmem
  simp only [Formula₀.freeGenVars_cmp, GenTerm.genVars_var, Finset.mem_union,
    Finset.mem_singleton] at hx'
  exact ⟨j, hx'⟩

private theorem freeIntVars_tupleEqFormula {k : ℕ} (u v : Fin k → GenVar) :
    (tupleEqFormula (Sym := Sym) u v).freeIntVars = ∅ := by
  ext i
  rw [tupleEqFormula, Formula₀.freeIntVars_conjList, mem_foldr_freeIntVars]
  simp only [List.mem_map, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro _ ⟨j, _, rfl⟩
  simp

private theorem freeGenVars_atleastPosFormula₀_subset (idx : AggPredIndex Sym) (n : ℕ) :
    (atleastPosFormula₀ idx n).freeGenVars ⊆ idx.vs.toFinset := by
  intro z hz
  rw [atleastPosFormula₀, Formula₀.freeGenVars_existsGenList, Finset.mem_sdiff] at hz
  obtain ⟨hbody, hnotFresh⟩ := hz
  simp only [Formula₀.freeGenVars_and, Formula₀.freeGenVars_conjList, Finset.mem_union,
    mem_foldr_freeGenVars, List.mem_map] at hbody
  rcases hbody with ⟨_, ⟨i, _, rfl⟩, hz'⟩ | ⟨_, ⟨p, _, rfl⟩, hz'⟩
  · obtain ⟨y, hy, hzy⟩ := Formula₀.substGenMap_freeGenVars_subset _ idx.formula z hz'
    rcases idx.freeGenVars_subset y hy with hyX | hyV
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hyX
      rw [substVarTupleMap_get idx.nodup_xs] at hzy
      simp only [GenTerm.genVars_var, Finset.mem_singleton] at hzy
      exfalso
      apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]
      exact ⟨i, j, hzy⟩
    · have hyNotX : y ∉ idx.xs := fun hx ↦ idx.disjoint_xs_vs y hx hyV
      rw [substVarTupleMap_of_not_mem _ hyNotX] at hzy
      simp only [GenTerm.genVars_var, Finset.mem_singleton] at hzy
      exact List.mem_toFinset.2 (hzy ▸ hyV)
  · simp only [Formula₀.freeGenVars_neg] at hz'
    obtain ⟨j, rfl | rfl⟩ := freeGenVars_tupleEqFormula _ _ z hz'
    · exfalso; apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]; exact ⟨p.1, j, rfl⟩
    · exfalso; apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]; exact ⟨p.2, j, rfl⟩

private theorem freeIntVars_atleastPosFormula₀_eq_empty (idx : AggPredIndex Sym) (n : ℕ) :
    (atleastPosFormula₀ idx n).freeIntVars = ∅ := by
  ext i
  simp only [atleastPosFormula₀, Formula₀.freeIntVars_existsGenList, Formula₀.freeIntVars_and,
    Formula₀.freeIntVars_conjList, Finset.mem_union, mem_foldr_freeIntVars, List.mem_map,
    Finset.notMem_empty, iff_false, not_or, not_exists, not_and]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩ hi
    have hsub := Formula₀.substGenMap_freeIntVars_subset _
      (substVarTupleMap_intVars_empty idx.xs _) idx.formula hi
    rw [idx.freeIntVars_empty] at hsub
    exact Finset.notMem_empty i hsub
  · rintro _ ⟨_, _, rfl⟩ hi
    rw [Formula₀.freeIntVars_neg, freeIntVars_tupleEqFormula] at hi
    exact Finset.notMem_empty i hi

private theorem freeGenVars_atmostNonnegFormula₀_subset (idx : AggPredIndex Sym) (n : ℕ) :
    (atmostNonnegFormula₀ idx n).freeGenVars ⊆ idx.vs.toFinset := by
  intro z hz
  rw [atmostNonnegFormula₀, Formula₀.freeGenVars_forallGenList, Finset.mem_sdiff] at hz
  obtain ⟨hbody, hnotFresh⟩ := hz
  simp only [Formula₀.freeGenVars_imp, Formula₀.freeGenVars_conjList, Formula₀.freeGenVars_disjList,
    Finset.mem_union, mem_foldr_freeGenVars, List.mem_map] at hbody
  rcases hbody with ⟨_, ⟨i, _, rfl⟩, hz'⟩ | ⟨_, ⟨p, _, rfl⟩, hz'⟩
  · obtain ⟨y, hy, hzy⟩ := Formula₀.substGenMap_freeGenVars_subset _ idx.formula z hz'
    rcases idx.freeGenVars_subset y hy with hyX | hyV
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hyX
      rw [substVarTupleMap_get idx.nodup_xs] at hzy
      simp only [GenTerm.genVars_var, Finset.mem_singleton] at hzy
      exfalso
      apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]
      exact ⟨i, j, hzy⟩
    · have hyNotX : y ∉ idx.xs := fun hx ↦ idx.disjoint_xs_vs y hx hyV
      rw [substVarTupleMap_of_not_mem _ hyNotX] at hzy
      simp only [GenTerm.genVars_var, Finset.mem_singleton] at hzy
      exact List.mem_toFinset.2 (hzy ▸ hyV)
  · obtain ⟨j, rfl | rfl⟩ := freeGenVars_tupleEqFormula _ _ z hz'
    · exfalso; apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]; exact ⟨p.1, j, rfl⟩
    · exfalso; apply hnotFresh
      rw [List.mem_toFinset, mem_freshTupleVarsList]; exact ⟨p.2, j, rfl⟩

private theorem freeIntVars_atmostNonnegFormula₀_eq_empty (idx : AggPredIndex Sym) (n : ℕ) :
    (atmostNonnegFormula₀ idx n).freeIntVars = ∅ := by
  ext i
  simp only [atmostNonnegFormula₀, Formula₀.freeIntVars_forallGenList, Formula₀.freeIntVars_imp,
    Formula₀.freeIntVars_conjList, Formula₀.freeIntVars_disjList, Finset.mem_union,
    mem_foldr_freeIntVars, List.mem_map, Finset.notMem_empty, iff_false, not_or, not_exists,
    not_and]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩ hi
    have hsub := Formula₀.substGenMap_freeIntVars_subset _
      (substVarTupleMap_intVars_empty idx.xs _) idx.formula hi
    rw [idx.freeIntVars_empty] at hsub
    exact Finset.notMem_empty i hsub
  · rintro _ ⟨_, _, rfl⟩ hi
    rw [freeIntVars_tupleEqFormula] at hi
    exact Finset.notMem_empty i hi

/-- Every defining axiom in `Defs` is a sentence over `σ₁` (Section 7). -/
theorem isSentence_of_mem_Defs (ord : PrecomputedOrder Sym) {F : Formula₁ Sym}
    (hF : F ∈ Defs ord) : F.IsSentence := by
  obtain ⟨idx, r, rfl | rfl⟩ := hF
  · constructor
    · rw [defAtleastSentence, Formula₁.freeGenVars_forallGenList, Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      simp only [Formula₁.freeGenVars_iff, Formula₁.freeGenVars_atleast,
        Formula₁.freeGenVars_toFormula₁, GenTerm.genVars_var, GenTerm.genVars_precomp,
        Finset.union_empty, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hz
      rcases hz with ⟨i, rfl⟩ | hform
      · exact List.mem_toFinset.2 (List.get_mem _ i)
      · unfold atleastFormula₀ at hform
        cases r with
        | num k =>
          dsimp only at hform
          split_ifs at hform
          · exact freeGenVars_atleastPosFormula₀_subset idx k.toNat hform
          · exact False.elim (Finset.notMem_empty z hform)
        | _ =>
          dsimp only at hform
          split_ifs at hform <;> exact False.elim (Finset.notMem_empty z hform)
    · rw [defAtleastSentence, Formula₁.freeIntVars_forallGenList]
      simp only [Formula₁.freeIntVars_iff, Formula₁.freeIntVars_atleast,
        Formula₁.freeIntVars_toFormula₁, GenTerm.intVars_var, GenTerm.intVars_precomp,
        Finset.union_empty]
      have hbi : (Finset.univ.biUnion fun _ : Fin idx.vs.length ↦ (∅ : Finset IntVar)) = ∅ := by
        ext i; simp
      rw [hbi, Finset.empty_union]
      unfold atleastFormula₀
      cases r with
      | num k =>
        dsimp only
        split_ifs
        · exact freeIntVars_atleastPosFormula₀_eq_empty idx k.toNat
        · rfl
      | _ =>
        dsimp only
        split_ifs <;> rfl
  · constructor
    · rw [defAtmostSentence, Formula₁.freeGenVars_forallGenList, Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      simp only [Formula₁.freeGenVars_iff, Formula₁.freeGenVars_atmost,
        Formula₁.freeGenVars_toFormula₁, GenTerm.genVars_var, GenTerm.genVars_precomp,
        Finset.union_empty, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hz
      rcases hz with ⟨i, rfl⟩ | hform
      · exact List.mem_toFinset.2 (List.get_mem _ i)
      · unfold atmostFormula₀ at hform
        cases r with
        | num k =>
          dsimp only at hform
          split_ifs at hform
          · exact freeGenVars_atmostNonnegFormula₀_subset idx k.toNat hform
          · exact False.elim (Finset.notMem_empty z hform)
        | _ =>
          dsimp only at hform
          split_ifs at hform <;> exact False.elim (Finset.notMem_empty z hform)
    · rw [defAtmostSentence, Formula₁.freeIntVars_forallGenList]
      simp only [Formula₁.freeIntVars_iff, Formula₁.freeIntVars_atmost,
        Formula₁.freeIntVars_toFormula₁, GenTerm.intVars_var, GenTerm.intVars_precomp,
        Finset.union_empty]
      have hbi : (Finset.univ.biUnion fun _ : Fin idx.vs.length ↦ (∅ : Finset IntVar)) = ∅ := by
        ext i; simp
      rw [hbi, Finset.empty_union]
      unfold atmostFormula₀
      cases r with
      | num k =>
        dsimp only
        split_ifs
        · exact freeIntVars_atmostNonnegFormula₀_eq_empty idx k.toNat
        · rfl
      | _ =>
        dsimp only
        split_ifs <;> rfl

end DefsAxioms

/-! ### Translation `τ*` for Pure Rules and `MGC` Programs (Sections 6 and 8) -/

section TranslationTauStar

variable {Sym : Type}

/-- Build the `AggPredIndex` for an aggregate atom `count{X:L} ≺ t` occurring in a pure rule `R`
(Section 8 of `arXiv:2205.07783`). -/
@[expose] def aggPredIndexOf (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) : AggPredIndex Sym where
  xs := a.elem.vars
  vs := sortedVars (basicBodyListVars a.elem.body ∩ R.rule.globalVars)
  formula :=
    let W := sortedVars ((basicBodyListVars a.elem.body \ R.rule.globalVars) \ a.elem.vars.toFinset)
    Formula₀.existsGenList W (tauBList a.elem.body)
  nodup_xs := a.elem.nodup_vars
  nodup_vs := nodup_sortedVars _
  disjoint_xs_vs := fun x hx hvs ↦ by
    rw [mem_sortedVars, Finset.mem_inter] at hvs
    exact R.pure.not_mem_globalVars ha hx hvs.2
  freeGenVars_subset := fun x hx ↦ by
    rw [Formula₀.freeGenVars_existsGenList, Finset.mem_sdiff] at hx
    have hxL : x ∈ basicBodyListVars a.elem.body := freeGenVars_tauBList_subset a.elem.body hx.1
    by_cases hglob : x ∈ R.rule.globalVars
    · exact Or.inr (mem_sortedVars.2 (Finset.mem_inter.2 ⟨hxL, hglob⟩))
    · by_cases hxs : x ∈ a.elem.vars
      · exact Or.inl hxs
      · exfalso
        apply hx.2
        rw [List.mem_toFinset, mem_sortedVars]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hxL, hglob⟩,
          fun hmem ↦ hxs (List.mem_toFinset.1 hmem)⟩
  freeIntVars_empty := by
    rw [Formula₀.freeIntVars_existsGenList]
    exact freeIntVars_tauBList_eq_empty a.elem.body

/-- Translation `B_i^*` of an aggregate atom `count{X:L} ≺ t` inside a pure rule `R`
(Section 8 of `arXiv:2205.07783`). -/
@[expose] def tauStarAggAtom (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) : Formula₁ Sym :=
  let idx := aggPredIndexOf R a ha
  let cVar := (a.bound.vars ∪ idx.vs.toFinset).sup id + 1
  let vArgs : Fin idx.vs.length → GenTerm Sym := fun i ↦ .var (idx.vs.get i)
  match a.op with
  | .ge =>
    .existsGen cVar
      (.and (valFormula a.bound (.var cVar)).toFormula₁ (.atleast idx vArgs (.var cVar)))
  | .le =>
    .existsGen cVar
      (.and (valFormula a.bound (.var cVar)).toFormula₁ (.atmost idx vArgs (.var cVar)))

/-- Translation `B₁^* ∧ ... ∧ Bₙ^*` of the body of a pure rule `R`. -/
@[expose] def tauStarBody (R : PureRule Sym) : Formula₁ Sym :=
  R.rule.body.attach.foldr
    (fun ⟨item, hitem⟩ acc ↦
      let itemF :=
        match item with
        | .basic b => (tauB b).toFormula₁
        | .agg a => tauStarAggAtom R a hitem
      .and itemF acc)
    .top

/-- Translation `τ*(R)` of a pure rule `R` into a sentence over `σ₁`
(Sections 6 and 8 of `arXiv:2205.07783`). -/
@[expose] def tauStarRule (R : PureRule Sym) : Formula₁ Sym :=
  let V := sortedVars R.rule.globalVars
  let bodyF := tauStarBody R
  match R.rule.head with
  | .basic a =>
    let base := (R.rule.globalVars ∪ bodyF.freeGenVars).sup id + 1
    let zs := freshGenVars base a.args.length
    Formula₁.forallGenList V
      (Formula₁.forallGenList zs
        (.imp (.and bodyF (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
          (.pred a.pred (zs.map GenTerm.var))))
  | .choice a =>
    let base := (R.rule.globalVars ∪ bodyF.freeGenVars).sup id + 1
    let zs := freshGenVars base a.args.length
    Formula₁.forallGenList V
      (Formula₁.forallGenList zs
        (.imp (.and bodyF (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
          (.or (.pred a.pred (zs.map GenTerm.var))
            (.neg (.pred a.pred (zs.map GenTerm.var))))))
  | .constraint =>
    Formula₁.forallGenList V (.neg bodyF)

/-- Translation `τ*(P)` of an `MGC` program `P` into a sentence over `σ₁` (Section 8). -/
@[expose] def tauStarProgram : MGCProgram Sym → Formula₁ Sym
  | [] => .top
  | R :: Rs => .and (tauStarRule R) (tauStarProgram Rs)

theorem freeGenVars_tauStarAggAtom_subset (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) :
    (tauStarAggAtom R a ha).freeGenVars ⊆ R.rule.globalVars := by
  intro x hx
  unfold tauStarAggAtom at hx
  dsimp only at hx
  cases haop : a.op <;>
    simp only [haop, Formula₁.freeGenVars_existsGen, Formula₁.freeGenVars_and,
      Formula₁.freeGenVars_atleast, Formula₁.freeGenVars_atmost, Formula₁.freeGenVars_toFormula₁,
      GenTerm.genVars_var, Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_singleton] at hx
  · obtain ⟨hne, hbody⟩ := hx
    rcases hbody with hval | (⟨i, hi⟩ | hxc)
    · have hv := freeGenVars_valFormula_subset a.bound _ hval
      simp only [GenTerm.genVars_var, Finset.mem_union, Finset.mem_singleton] at hv
      exact agg_bound_vars_subset_globalVars ha (hv.resolve_right hne)
    · have hmem : x ∈ (aggPredIndexOf R a ha).vs := hi ▸ List.get_mem _ i
      exact (Finset.mem_inter.1 (mem_sortedVars.1 hmem)).2
    · exact False.elim (hne hxc)
  · obtain ⟨hne, hbody⟩ := hx
    rcases hbody with hval | (⟨i, hi⟩ | hxc)
    · have hv := freeGenVars_valFormula_subset a.bound _ hval
      simp only [GenTerm.genVars_var, Finset.mem_union, Finset.mem_singleton] at hv
      exact agg_bound_vars_subset_globalVars ha (hv.resolve_right hne)
    · have hmem : x ∈ (aggPredIndexOf R a ha).vs := hi ▸ List.get_mem _ i
      exact (Finset.mem_inter.1 (mem_sortedVars.1 hmem)).2
    · exact False.elim (hne hxc)

theorem freeIntVars_tauStarAggAtom_eq_empty (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) :
    (tauStarAggAtom R a ha).freeIntVars = ∅ := by
  unfold tauStarAggAtom
  dsimp only
  have hval := freeIntVars_valFormula_subset a.bound
    (.var ((a.bound.vars ∪ (aggPredIndexOf R a ha).vs.toFinset).sup id + 1))
  simp only [GenTerm.intVars_var, Finset.subset_empty] at hval
  cases a.op <;>
    · simp only [Formula₁.freeIntVars_existsGen, Formula₁.freeIntVars_and,
        Formula₁.freeIntVars_atleast, Formula₁.freeIntVars_atmost, Formula₁.freeIntVars_toFormula₁,
        GenTerm.intVars_var, hval, Finset.union_empty, Finset.empty_union]
      ext x
      simp

theorem freeGenVars_tauStarBody_subset (R : PureRule Sym) :
    (tauStarBody R).freeGenVars ⊆ R.rule.globalVars := by
  unfold tauStarBody
  suffices h : ∀ (l : List {item : BodyItem Sym // item ∈ R.rule.body}),
      (l.foldr (fun (p : {item : BodyItem Sym // item ∈ R.rule.body}) acc ↦
        Formula₁.and (match p.1, p.2 with
          | .basic b, _ => (tauB b).toFormula₁
          | .agg a, ha => tauStarAggAtom R a ha) acc) (.top : Formula₁ Sym)).freeGenVars ⊆
        R.rule.globalVars from
    h R.rule.body.attach
  intro l
  induction l with
  | nil => exact Finset.empty_subset _
  | cons hd tl ih =>
    rcases hd with ⟨item, hitem⟩
    refine Finset.union_subset ?_ ih
    cases item with
    | basic b =>
      rw [Formula₁.freeGenVars_toFormula₁]
      exact Finset.Subset.trans (freeGenVars_tauB_subset b) (basic_vars_subset_globalVars hitem)
    | agg a => exact freeGenVars_tauStarAggAtom_subset R a hitem

theorem freeIntVars_tauStarBody_eq_empty (R : PureRule Sym) :
    (tauStarBody R).freeIntVars = ∅ := by
  unfold tauStarBody
  suffices h : ∀ (l : List {item : BodyItem Sym // item ∈ R.rule.body}),
      (l.foldr (fun (p : {item : BodyItem Sym // item ∈ R.rule.body}) acc ↦
        Formula₁.and (match p.1, p.2 with
          | .basic b, _ => (tauB b).toFormula₁
          | .agg a, ha => tauStarAggAtom R a ha) acc) (.top : Formula₁ Sym)).freeIntVars = ∅ from
    h R.rule.body.attach
  intro l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨item, hitem⟩
    simp only [List.foldr_cons, Formula₁.freeIntVars_and, ih, Finset.union_empty]
    cases item with
    | basic b =>
      rw [Formula₁.freeIntVars_toFormula₁]
      exact freeIntVars_tauB_eq_empty b
    | agg a => exact freeIntVars_tauStarAggAtom_eq_empty R a hitem

/-- `τ*(R)` is a sentence over `σ₁` for every pure rule `R` (Section 8). -/
theorem isSentence_tauStarRule (R : PureRule Sym) : (tauStarRule R).IsSentence := by
  unfold tauStarRule
  have hhead : ∀ (a : Atom Sym), a.vars ⊆ R.rule.globalVars →
      let V := sortedVars R.rule.globalVars
      let bodyF := tauStarBody R
      let base := (R.rule.globalVars ∪ bodyF.freeGenVars).sup id + 1
      let zs := freshGenVars base a.args.length
      ((bodyF.freeGenVars ∪ (valTupleFormula a.args (zs.map GenTerm.var)).freeGenVars ∪
          zs.toFinset) \ zs.toFinset) \ V.toFinset = ∅ := by
    intro a ha
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, mem_sortedVars,
      Finset.notMem_empty, iff_false, not_and, not_not]
    rintro ⟨h1, hnz⟩
    rcases h1 with (hb | hval) | hzs
    · exact freeGenVars_tauStarBody_subset R hb
    · have hv := freeGenVars_valTupleFormula_subset a.args _ hval
      rw [Finset.mem_union] at hv
      have hxts : x ∈ termListVars a.args :=
        hv.resolve_right fun hmem ↦ hnz (List.mem_toFinset.1 hmem)
      exact ha (by rwa [atom_vars_eq])
    · exact False.elim (hnz hzs)
  cases hhd : R.rule.head with
  | basic a =>
    have ha : a.vars ⊆ R.rule.globalVars := by
      have h := head_vars_subset_globalVars R.rule
      rw [hhd, ruleHead_vars_basic] at h
      exact h
    constructor
    · simpa only [Formula₁.freeGenVars_forallGenList, Formula₁.freeGenVars_imp,
        Formula₁.freeGenVars_and, Formula₁.freeGenVars_pred, Formula₁.freeGenVars_toFormula₁,
        freeGenVars_foldr_var] using hhead a ha
    · simp only [Formula₁.freeIntVars_forallGenList, Formula₁.freeIntVars_imp,
        Formula₁.freeIntVars_and, Formula₁.freeIntVars_pred, Formula₁.freeIntVars_toFormula₁,
        freeIntVars_tauStarBody_eq_empty, freeIntVars_valTupleFormula_eq_empty,
        freeIntVars_foldr_var, Finset.union_empty]
  | choice a =>
    have ha : a.vars ⊆ R.rule.globalVars := by
      have h := head_vars_subset_globalVars R.rule
      rw [hhd, ruleHead_vars_choice] at h
      exact h
    constructor
    · simpa only [Formula₁.freeGenVars_forallGenList, Formula₁.freeGenVars_imp,
        Formula₁.freeGenVars_and, Formula₁.freeGenVars_or, Formula₁.freeGenVars_neg,
        Formula₁.freeGenVars_pred, Formula₁.freeGenVars_toFormula₁, freeGenVars_foldr_var,
        Finset.union_idempotent] using hhead a ha
    · simp only [Formula₁.freeIntVars_forallGenList, Formula₁.freeIntVars_imp,
        Formula₁.freeIntVars_and, Formula₁.freeIntVars_or, Formula₁.freeIntVars_neg,
        Formula₁.freeIntVars_pred, Formula₁.freeIntVars_toFormula₁,
        freeIntVars_tauStarBody_eq_empty, freeIntVars_valTupleFormula_eq_empty,
        freeIntVars_foldr_var, Finset.union_empty]
  | constraint =>
    constructor
    · simp only [Formula₁.freeGenVars_forallGenList, Formula₁.freeGenVars_neg,
        Finset.sdiff_eq_empty_iff_subset]
      intro x hx
      rw [List.mem_toFinset, mem_sortedVars]
      exact freeGenVars_tauStarBody_subset R hx
    · simp only [Formula₁.freeIntVars_forallGenList, Formula₁.freeIntVars_neg,
        freeIntVars_tauStarBody_eq_empty]

/-- `τ*(P)` is a sentence over `σ₁` for every `MGC` program `P` (Section 8). -/
theorem isSentence_tauStarProgram (P : MGCProgram Sym) : (tauStarProgram P).IsSentence := by
  induction P with
  | nil => exact ⟨rfl, rfl⟩
  | cons R Rs ih =>
    have hR := isSentence_tauStarRule R
    exact ⟨by simp [tauStarProgram, hR.1, ih.1],
      by simp [tauStarProgram, hR.2, ih.2]⟩

@[simp]
theorem tauStarProgram_nil : tauStarProgram ([] : MGCProgram Sym) = .top := by rfl

@[simp]
theorem tauStarProgram_cons (R : PureRule Sym) (Rs : MGCProgram Sym) :
    tauStarProgram (R :: Rs) = .and (tauStarRule R) (tauStarProgram Rs) := by rfl

theorem tauStarAggAtom_ge (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) (hop : a.op = .ge) :
    tauStarAggAtom R a ha =
      let idx := aggPredIndexOf R a ha
      let cVar := (a.bound.vars ∪ idx.vs.toFinset).sup id + 1
      .existsGen cVar
        (.and (valFormula a.bound (.var cVar)).toFormula₁
          (.atleast idx (fun i ↦ .var (idx.vs.get i)) (.var cVar))) := by
  simp [tauStarAggAtom, hop]

theorem tauStarAggAtom_le (R : PureRule Sym) (a : AggregateAtom Sym)
    (ha : BodyItem.agg a ∈ R.rule.body) (hop : a.op = .le) :
    tauStarAggAtom R a ha =
      let idx := aggPredIndexOf R a ha
      let cVar := (a.bound.vars ∪ idx.vs.toFinset).sup id + 1
      .existsGen cVar
        (.and (valFormula a.bound (.var cVar)).toFormula₁
          (.atmost idx (fun i ↦ .var (idx.vs.get i)) (.var cVar))) := by
  simp [tauStarAggAtom, hop]

theorem tauStarRule_basic (R : PureRule Sym) (a : Atom Sym) (hhd : R.rule.head = .basic a) :
    tauStarRule R =
      let V := sortedVars R.rule.globalVars
      let bodyF := tauStarBody R
      let base := (R.rule.globalVars ∪ bodyF.freeGenVars).sup id + 1
      let zs := freshGenVars base a.args.length
      Formula₁.forallGenList V
        (Formula₁.forallGenList zs
          (.imp (.and bodyF (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
            (.pred a.pred (zs.map GenTerm.var)))) := by
  simp [tauStarRule, hhd]

theorem tauStarRule_choice (R : PureRule Sym) (a : Atom Sym) (hhd : R.rule.head = .choice a) :
    tauStarRule R =
      let V := sortedVars R.rule.globalVars
      let bodyF := tauStarBody R
      let base := (R.rule.globalVars ∪ bodyF.freeGenVars).sup id + 1
      let zs := freshGenVars base a.args.length
      Formula₁.forallGenList V
        (Formula₁.forallGenList zs
          (.imp (.and bodyF (valTupleFormula a.args (zs.map GenTerm.var)).toFormula₁)
            (.or (.pred a.pred (zs.map GenTerm.var))
              (.neg (.pred a.pred (zs.map GenTerm.var)))))) := by
  simp [tauStarRule, hhd]

theorem tauStarRule_constraint (R : PureRule Sym) (hhd : R.rule.head = .constraint) :
    tauStarRule R =
      Formula₁.forallGenList (sortedVars R.rule.globalVars) (.neg (tauStarBody R)) := by
  simp [tauStarRule, hhd]

end TranslationTauStar


section CountingSemantics

variable {Sym : Type}

private theorem nodup_freshTupleVarsList (base k n : ℕ) : (freshTupleVarsList base k n).Nodup := by
  unfold freshTupleVarsList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange k).map fun j₁ j₂ h ↦
      Fin.ext (freshTupleVar_inj j₁.isLt j₂.isLt h).2, ?_⟩
  refine (List.nodup_finRange n).imp_of_mem fun {i₁ i₂} _ _ hne x hx₁ hx₂ ↦ ?_
  obtain ⟨j₁, _, rfl⟩ := List.mem_map.1 hx₁
  obtain ⟨j₂, _, hEq⟩ := List.mem_map.1 hx₂
  exact hne (Fin.ext (freshTupleVar_inj j₂.isLt j₁.isLt hEq).1.symm)

private def lookupFreshTuple (base k n : ℕ) (u : Fin n → Fin k → PrecomputedTerm Sym)
    (x : GenVar) : PrecomputedTerm Sym :=
  let i := (x - base) / k
  let j := (x - base) % k
  if hi : i < n then if hj : j < k then u ⟨i, hi⟩ ⟨j, hj⟩ else .inf else .inf

private theorem lookupFreshTuple_eq (base k n : ℕ) (u : Fin n → Fin k → PrecomputedTerm Sym)
    (i : Fin n) (j : Fin k) :
    lookupFreshTuple base k n u (freshTupleVar base k i.val j.val) = u i j := by
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  have hsub : freshTupleVar base k i.val j.val - base = i.val * k + j.val := by
    unfold freshTupleVar
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  unfold lookupFreshTuple
  simp only [hsub, hdiv, hmod, i.isLt, j.isLt, ↓reduceDIte]

private theorem bindTuple_freshTupleVarsList_exists (base k n : ℕ)
    (ρg : GenVar → PrecomputedTerm Sym) (u : Fin n → Fin k → PrecomputedTerm Sym) :
    ∃ v : Fin (freshTupleVarsList base k n).length → PrecomputedTerm Sym,
      ∀ (i : Fin n) (j : Fin k),
        bindTuple (freshTupleVarsList base k n) v ρg (freshTupleVar base k i.val j.val) =
          u i j := by
  refine ⟨fun t ↦ lookupFreshTuple base k n u ((freshTupleVarsList base k n).get t), fun i j ↦ ?_⟩
  have hmem : freshTupleVar base k i.val j.val ∈ freshTupleVarsList base k n :=
    mem_freshTupleVarsList.2 ⟨i, j, rfl⟩
  obtain ⟨t, ht⟩ := List.mem_iff_get.1 hmem
  rw [← ht, bindTuple_get (nodup_freshTupleVarsList base k n), ht, lookupFreshTuple_eq]

private theorem grEnv₀_subst_freshTuple [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (idx : AggPredIndex Sym) (n : ℕ)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (v : Fin (freshTupleVarsList idx.freshBase idx.xs.length n).length → PrecomputedTerm Sym)
    (i : Fin n) :
    let ρ' := bindTuple (freshTupleVarsList idx.freshBase idx.xs.length n) v ρg
    let tup : Fin idx.xs.length → GenVar :=
      fun j ↦ freshTupleVar idx.freshBase idx.xs.length i.val j.val
    let u : Fin idx.xs.length → PrecomputedTerm Sym := fun j ↦ ρ' (tup j)
    grEnv₀ ord ρ' ρi (idx.formula.substGenMap (substVarTupleMap idx.xs tup)) =
      grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula := by
  intro ρ' tup u
  have hfresh : ∀ (j : Fin idx.xs.length), tup j ∉ idx.formula.allGenVars := fun j hm ↦ by
    have hle : tup j ≤ (idx.formula.allGenVars ∪ idx.xs.toFinset ∪ idx.vs.toFinset).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    exact Nat.not_succ_le_self _ (Nat.le_trans (le_freshTupleVar _ _ _ _) hle)
  have hsub : idx.formula.SubstitutableGenMap (substVarTupleMap idx.xs tup) := by
    refine Formula₀.substitutableGenMap_of_fresh_vars (fun y _ z hz ↦ ?_)
      (substVarTupleMap_intVars_empty idx.xs tup)
    by_cases hy : y ∈ idx.xs
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hy
      rw [substVarTupleMap_get idx.nodup_xs] at hz
      rw [GenTerm.genVars_var, Finset.mem_singleton] at hz
      exact Or.inr (hz ▸ hfresh j)
    · rw [substVarTupleMap_of_not_mem _ hy, GenTerm.genVars_var, Finset.mem_singleton] at hz
      exact Or.inl hz
  rw [grEnv₀_substGenMap ord ρ' ρi _ hsub]
  refine grEnv₀_congr ord (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  by_cases hyx : y ∈ idx.xs
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hyx
    rw [substVarTupleMap_get idx.nodup_xs, bindTuple_get idx.nodup_xs]
    rfl
  · rw [substVarTupleMap_of_not_mem _ hyx, GenTerm.eval_var, bindTuple_of_not_mem _ _ hyx]
    have hynot : y ∉ freshTupleVarsList idx.freshBase idx.xs.length n := by
      intro hm
      obtain ⟨i', j', heq⟩ := mem_freshTupleVarsList.1 hm
      have hyV : y ∈ idx.vs := (idx.freeGenVars_subset y hy).resolve_left hyx
      have hle : y ≤ (idx.formula.allGenVars ∪ idx.xs.toFinset ∪ idx.vs.toFinset).sup id :=
        Finset.le_sup (f := id) (Finset.mem_union_right _ (List.mem_toFinset.2 hyV))
      exact Nat.not_succ_le_self _ (Nat.le_trans (heq ▸ le_freshTupleVar _ _ _ _) hle)
    exact bindTuple_of_not_mem v ρg hynot

private theorem htSat_grEnv₀_tupleEqFormula [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {k : ℕ} (u v : Fin k → GenVar) :
    HTSat H T (grEnv₀ ord ρg ρi (tupleEqFormula u v)) ↔
      (fun j ↦ ρg (u j)) = (fun j ↦ ρg (v j)) := by
  simp only [tupleEqFormula, htSat_grEnv₀_conjList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, htSat_grEnv₀_cmp, evalCmp_eq, GenTerm.eval_var,
    funext_iff]

private theorem classicalSat_grEnv₀_tupleEqFormula [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {k : ℕ} (u v : Fin k → GenVar) :
    ClassicalSat T (grEnv₀ ord ρg ρi (tupleEqFormula u v)) ↔
      (fun j ↦ ρg (u j)) = (fun j ↦ ρg (v j)) := by
  rw [← htSat_self_iff_classicalSat]
  exact htSat_grEnv₀_tupleEqFormula ord T T ρg ρi u v

private theorem exists_inj_fin_iff_exists_finset_card {α : Type*} (P : α → Prop)
    (n : ℕ) :
    (∃ u : Fin n → α, Function.Injective u ∧ ∀ i, P (u i)) ↔
      ∃ Δ : Finset α, n ≤ Δ.card ∧ ∀ x ∈ Δ, P x := by
  classical
  constructor
  · rintro ⟨u, hinj, hP⟩
    refine ⟨Finset.univ.image u, ?_, fun x hx ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hP i
  · rintro ⟨Δ, hle, hP⟩
    obtain ⟨Δ', hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    let e : Δ' ≃ Fin n := Δ'.equivFinOfCardEq hcard
    refine ⟨fun i ↦ (e.symm i).1, fun i j h ↦ e.symm.injective (Subtype.ext h), fun i ↦
      hP _ (hsub (e.symm i).2)⟩

/-- HT-satisfaction characterization of `gr(∃_{≥ r} X F)` for any precomputed term `r`. -/
theorem htSat_grEnv₀_atleastFormula₀ [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    {H T : Set (PrecomputedAtom Sym)} (hHT : H ⊆ T)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (idx : AggPredIndex Sym) (r : PrecomputedTerm Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (atleastFormula₀ ord idx r)) ↔
      ∃ Δ : Finset (Fin idx.xs.length → PrecomputedTerm Sym),
        ord.le r (.num Δ.card) ∧
          ∀ u ∈ Δ, HTSat H T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula) := by
  let _ := ord.toLinearOrder
  have hpos : ∀ n : ℕ, HTSat H T (grEnv₀ ord ρg ρi (atleastPosFormula₀ idx n)) ↔
      ∃ Δ : Finset (Fin idx.xs.length → PrecomputedTerm Sym),
        n ≤ Δ.card ∧ ∀ u ∈ Δ, HTSat H T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula) := by
    intro n
    rw [← exists_inj_fin_iff_exists_finset_card]
    simp only [atleastPosFormula₀,
      htSat_grEnv₀_existsGenList _ _ _ _ _ (nodup_freshTupleVarsList _ _ _),
      grEnv₀_and, htSat_binAnd, htSat_grEnv₀_conjList, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, mem_ltPairs_iff]
    constructor
    · rintro ⟨v, hcopies, hneqs⟩
      refine ⟨fun i j ↦ bindTuple _ v ρg (freshTupleVar idx.freshBase idx.xs.length i.val j.val),
        fun i₁ i₂ heq ↦ ?_, fun i ↦ ?_⟩
      · by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h := hneqs _ (i₁, i₂) ⟨hlt, rfl⟩
          rw [grEnv₀_neg, htSat_neg_iff hHT, classicalSat_grEnv₀_tupleEqFormula] at h
          exact h heq
        · have h := hneqs _ (i₂, i₁) ⟨hgt, rfl⟩
          rw [grEnv₀_neg, htSat_neg_iff hHT, classicalSat_grEnv₀_tupleEqFormula] at h
          exact h heq.symm
      · simpa only [grEnv₀_subst_freshTuple] using hcopies i
    · rintro ⟨u, hinj, hP⟩
      obtain ⟨v, hv⟩ := bindTuple_freshTupleVarsList_exists idx.freshBase idx.xs.length n ρg u
      refine ⟨v, fun i ↦ ?_, ?_⟩
      · rw [grEnv₀_subst_freshTuple]
        have heq_u : (fun j ↦ bindTuple _ v ρg
            (freshTupleVar idx.freshBase idx.xs.length i.val j.val)) = u i :=
          funext fun j ↦ hv i j
        rw [heq_u]
        exact hP i
      · rintro _ p ⟨hp, rfl⟩
        rw [grEnv₀_neg, htSat_neg_iff hHT, classicalSat_grEnv₀_tupleEqFormula]
        intro heq
        have heq' : u p.1 = u p.2 := funext fun j ↦ by
          have hj := congrFun heq j
          rwa [hv p.1 j, hv p.2 j] at hj
        exact Nat.ne_of_lt hp (congrArg Fin.val (hinj heq'))
  unfold atleastFormula₀
  cases r with
  | num z =>
    dsimp only
    split_ifs with hz
    · rw [hpos z.toNat]
      refine exists_congr fun Δ ↦ and_congr_left fun _ ↦ ?_
      rw [ord.num_le_num_iff]
      omega
    · simp only [grEnv₀_top, htSat_top, true_iff]
      exact ⟨∅, (ord.num_le_num_iff z 0).2 (by omega),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | inf =>
    have hle0 : ord.le .inf (.num 0) := ord.inf_le _
    simp only [hle0, ↓reduceIte, grEnv₀_top, htSat_top, true_iff]
    exact ⟨∅, hle0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | sup =>
    have hnot : ¬ ord.le .sup (.num 0) := fun h ↦ by
      have h1 := le_antisymm h (ord.le_sup _)
      cases h1
    simp only [hnot, ↓reduceIte, grEnv₀_bot, htSat_bot, false_iff, not_exists, not_and]
    intro Δ hle _
    have h1 := le_antisymm hle (ord.le_sup _)
    cases h1
  | sym s =>
    dsimp only
    split_ifs with hle0
    · simp only [grEnv₀_top, htSat_top, true_iff]
      exact ⟨∅, hle0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    · simp only [grEnv₀_bot, htSat_bot, false_iff, not_exists, not_and]
      intro Δ hle _
      rcases ord.trichotomy (.sym s) with ⟨_, h⟩ | hlt | hgt
      · cases h
      · exact hle0 (le_of_lt (hlt 0))
      · exact not_lt_of_ge hle (hgt Δ.card)

/-- HT-satisfaction characterization of `gr(∃_{≤ r} X F)` for any precomputed term `r`. -/
theorem htSat_grEnv₀_atmostFormula₀ [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    {H T : Set (PrecomputedAtom Sym)} (hHT : H ⊆ T)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (idx : AggPredIndex Sym) (r : PrecomputedTerm Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (atmostFormula₀ ord idx r)) ↔
      ∀ Δ : Finset (Fin idx.xs.length → PrecomputedTerm Sym),
        ord.lt r (.num Δ.card) →
          ¬ ∀ u ∈ Δ, ClassicalSat T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula) := by
  let _ := ord.toLinearOrder
  have hnonneg : ∀ n : ℕ, HTSat H T (grEnv₀ ord ρg ρi (atmostNonnegFormula₀ idx n)) ↔
      ∀ Δ : Finset (Fin idx.xs.length → PrecomputedTerm Sym),
        n + 1 ≤ Δ.card →
          ¬ ∀ u ∈ Δ, ClassicalSat T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula) := by
    intro n
    have hiff : (∀ Δ : Finset (Fin idx.xs.length → PrecomputedTerm Sym),
        n + 1 ≤ Δ.card →
          ¬ ∀ u ∈ Δ, ClassicalSat T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula)) ↔
        ¬ ∃ u : Fin (n + 1) → Fin idx.xs.length → PrecomputedTerm Sym,
          Function.Injective u ∧
            ∀ i, ClassicalSat T (grEnv₀ ord (bindTuple idx.xs (u i) ρg) ρi idx.formula) := by
      rw [exists_inj_fin_iff_exists_finset_card
        (P := fun u ↦ ClassicalSat T (grEnv₀ ord (bindTuple idx.xs u ρg) ρi idx.formula))]
      simp
    rw [hiff]
    simp only [atmostNonnegFormula₀,
      htSat_grEnv₀_forallGenList _ _ _ _ _ (nodup_freshTupleVarsList _ _ _),
      grEnv₀_imp, htSat_imp, htSat_grEnv₀_conjList, htSat_grEnv₀_disjList,
      ← htSat_self_iff_classicalSat T, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, exists_exists_and_eq_and,
      htSat_grEnv₀_tupleEqFormula, mem_ltPairs_iff]
    constructor
    · rintro hall ⟨u, hinj, hP⟩
      obtain ⟨v, hv⟩ := bindTuple_freshTupleVarsList_exists idx.freshBase idx.xs.length (n + 1) ρg u
      have h2 := (hall v).2 fun i ↦ by
        rw [grEnv₀_subst_freshTuple]
        have heq_u : (fun j ↦ bindTuple _ v ρg
            (freshTupleVar idx.freshBase idx.xs.length i.val j.val)) = u i :=
          funext fun j ↦ hv i j
        rw [heq_u]
        exact hP i
      obtain ⟨p, hp, heq⟩ := h2
      have heq' : u p.1 = u p.2 := funext fun j ↦ by
        have hj := congrFun heq j
        rwa [hv p.1 j, hv p.2 j] at hj
      exact Nat.ne_of_lt hp (congrArg Fin.val (hinj heq'))
    · intro hno v
      have hT : (∀ i : Fin (n + 1), HTSat T T (grEnv₀ ord
            (bindTuple (freshTupleVarsList idx.freshBase idx.xs.length (n + 1)) v ρg) ρi
            (idx.formula.substGenMap (substVarTupleMap idx.xs
              (fun j ↦ freshTupleVar idx.freshBase idx.xs.length i.val j.val))))) →
          ∃ p : Fin (n + 1) × Fin (n + 1), p.1.val < p.2.val ∧
            (fun (j : Fin idx.xs.length) ↦
              bindTuple (freshTupleVarsList idx.freshBase idx.xs.length (n + 1)) v ρg
                (freshTupleVar idx.freshBase idx.xs.length p.1.val j.val)) =
            (fun (j : Fin idx.xs.length) ↦
              bindTuple (freshTupleVarsList idx.freshBase idx.xs.length (n + 1)) v ρg
                (freshTupleVar idx.freshBase idx.xs.length p.2.val j.val)) := by
        intro hc
        by_contra hnone
        push Not at hnone
        apply hno
        refine ⟨fun i j ↦ bindTuple _ v ρg (freshTupleVar idx.freshBase idx.xs.length i.val j.val),
          fun i₁ i₂ heq ↦ ?_, fun i ↦ ?_⟩
        · by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact hnone (i₁, i₂) hlt heq
          · exact hnone (i₂, i₁) hgt heq.symm
        · have hi := hc i
          rwa [grEnv₀_subst_freshTuple] at hi
      refine ⟨fun hH ↦ hT fun i ↦ (htSat_self_iff_classicalSat T _).2
        (htSat_imp_classicalSat hHT _ (hH i)), hT⟩
  unfold atmostFormula₀
  cases r with
  | num z =>
    dsimp only
    split_ifs with hz
    · rw [hnonneg z.toNat]
      refine forall_congr' fun Δ ↦ ?_
      rw [ord.num_lt_num_iff]
      have hiff : (z.toNat + 1 ≤ Δ.card) ↔ z < (Δ.card : ℤ) := by omega
      rw [hiff]
    · simp only [grEnv₀_bot, htSat_bot, false_iff]
      intro hall
      exact hall ∅ ((ord.num_lt_num_iff z 0).2 (by omega))
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  | inf =>
    have hlt0 : ord.lt .inf (.num 0) := lt_of_le_of_ne (ord.inf_le _) (by simp)
    simp only [hlt0, ↓reduceIte, grEnv₀_bot, htSat_bot, false_iff]
    intro hall
    exact hall ∅ hlt0 fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  | sup =>
    have hnot : ¬ ord.lt .sup (.num 0) := not_lt_of_ge (ord.le_sup _)
    simp only [hnot, ↓reduceIte, grEnv₀_top, htSat_top, true_iff]
    intro Δ hlt
    exact False.elim (not_lt_of_ge (ord.le_sup _) hlt)
  | sym s =>
    dsimp only
    split_ifs with hlt0
    · simp only [grEnv₀_bot, htSat_bot, false_iff]
      intro hall
      exact hall ∅ hlt0 fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    · simp only [grEnv₀_top, htSat_top, true_iff]
      intro Δ hlt
      rcases ord.trichotomy (.sym s) with ⟨_, h⟩ | hlt' | hgt
      · cases h
      · exact False.elim (hlt0 (hlt' 0))
      · exact False.elim (not_lt_of_ge (le_of_lt (hgt Δ.card)) hlt)

/-- Grounded defining equivalence for `Atleast^{X;V}_F` in `HT∞ + gr(Defs)`. -/
theorem equivHTInf_grDefs_atleast [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (idx : AggPredIndex Sym) (v : Fin idx.vs.length → PrecomputedTerm Sym)
    (r : PrecomputedTerm Sym) :
    EquivHTInf (grDefs ord)
      (.atom (.atleast idx v r))
      ((grEnv₀ ord (bindTuple idx.vs v (fun _ ↦ .inf)) (fun _ ↦ 0)
        (atleastFormula₀ ord idx r)).mapAtom ExtAtom.base) := by
  have hax : ProvableHTInf (grDefs ord) [] (gr₁ ord (defAtleastSentence ord idx r)) :=
    .extra ⟨_, ⟨idx, r, Or.inl rfl⟩, rfl⟩
  have hconj := ProvableHTInf.mp
    (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) (fun _ ↦ .inf) (fun _ ↦ 0) idx.nodup_vs _).mp
    hax
  have hinst := ProvableHTInf.conjE v hconj
  refine EquivHTInf.of_provable ?_
  simpa only [grEnv₁_iff, grEnv₁_atleast, grEnv₁_toFormula₁, GenTerm.eval_var,
    GenTerm.eval_precomp, bindTuple_get idx.nodup_vs] using hinst

/-- Grounded defining equivalence for `Atmost^{X;V}_F` in `HT∞ + gr(Defs)`. -/
theorem equivHTInf_grDefs_atmost [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (idx : AggPredIndex Sym) (v : Fin idx.vs.length → PrecomputedTerm Sym)
    (r : PrecomputedTerm Sym) :
    EquivHTInf (grDefs ord)
      (.atom (.atmost idx v r))
      ((grEnv₀ ord (bindTuple idx.vs v (fun _ ↦ .inf)) (fun _ ↦ 0)
        (atmostFormula₀ ord idx r)).mapAtom ExtAtom.base) := by
  have hax : ProvableHTInf (grDefs ord) [] (gr₁ ord (defAtmostSentence ord idx r)) :=
    .extra ⟨_, ⟨idx, r, Or.inr rfl⟩, rfl⟩
  have hconj := ProvableHTInf.mp
    (equivHTInf_grEnv₁_forallGenList ord (grDefs ord) (fun _ ↦ .inf) (fun _ ↦ 0) idx.nodup_vs _).mp
    hax
  have hinst := ProvableHTInf.conjE v hconj
  refine EquivHTInf.of_provable ?_
  simpa only [grEnv₁_iff, grEnv₁_atmost, grEnv₁_toFormula₁, GenTerm.eval_var,
    GenTerm.eval_precomp, bindTuple_get idx.nodup_vs] using hinst

/-- Body-level congruence lifting itemwise `HT∞ + gr(Defs)` equivalences to `tauStarBody`. -/
theorem equivHTInf_grEnv₁_tauStarBody [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (R : PureRule Sym) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (σp : GenVar → Option (PrecomputedTerm Sym))
    (hdom : ∀ x, σp x ≠ none → x ∈ R.rule.globalVars)
    (hbasic : ∀ b, BodyItem.basic b ∈ R.rule.body →
      EquivHTInf (grDefs ord)
        (grEnv₁ ord ρg ρi (tauB b).toFormula₁)
        ((tauBasicBodyItem ord (b.substPartial σp)).mapAtom ExtAtom.base))
    (hagg : ∀ a (ha : BodyItem.agg a ∈ R.rule.body),
      EquivHTInf (grDefs ord)
        (grEnv₁ ord ρg ρi (tauStarAggAtom R a ha))
        ((tauAggAtom ord (a.substPartial σp fun x hx ↦ by
          by_contra hne
          exact R.pure.not_mem_globalVars ha hx (hdom x hne))).mapAtom ExtAtom.base)) :
    EquivHTInf (grDefs ord)
      (grEnv₁ ord ρg ρi (tauStarBody R))
      ((tauBodyList ord (R.rule.substGlobal σp hdom R.pure).body).mapAtom ExtAtom.base) := by
  unfold tauStarBody
  rw [Rule.substGlobal_body]
  dsimp only
  suffices h : ∀ (l : List {item : BodyItem Sym // item ∈ R.rule.body}),
      EquivHTInf (grDefs ord)
        (grEnv₁ ord ρg ρi (l.foldr
          (fun p acc ↦ Formula₁.and (match p.1, p.2 with
            | .basic b, _ => (tauB b).toFormula₁
            | .agg a, ha => tauStarAggAtom R a ha) acc)
          .top))
        ((tauBodyList ord (l.map fun p ↦ match p.1, p.2 with
          | .basic b, _ => .basic (b.substPartial σp)
          | .agg a, ha => .agg (a.substPartial σp fun x hx ↦ by
              by_contra hne
              exact R.pure.not_mem_globalVars ha hx (hdom x hne)))).mapAtom ExtAtom.base) by
    convert h R.rule.body.attach using 2
    exact congrArg (tauBodyList ord)
      (List.map_congr_left fun ⟨item, _⟩ _ ↦ by cases item <;> rfl)
  intro l
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, grEnv₁_top, tauBodyList_nil, InfFormula.mapAtom_top]
    exact .refl .top
  | cons hd tl ih =>
    rcases hd with ⟨item, hitem⟩
    cases item with
    | basic b =>
      simp only [List.foldr_cons, List.map_cons, grEnv₁_and, tauBodyList_basic,
        InfFormula.mapAtom_binAnd]
      exact EquivHTInf.binAnd_congr (hbasic b hitem) ih
    | agg a =>
      simp only [List.foldr_cons, List.map_cons, grEnv₁_and, tauBodyList_agg,
        InfFormula.mapAtom_binAnd]
      exact EquivHTInf.binAnd_congr (hagg a hitem) ih


end CountingSemantics

end Papers.arxiv_2205_07783

end
