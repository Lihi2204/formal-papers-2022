module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Calculus
public import Papers.arxiv_2205_02749.Coloring

/-!
# Ordered-Nesting Search Sequents, Component Colorings, and Deterministic Rule Selection

Defines the canonical preorder subformula enumeration `Formula.subformulaList`, computable
antecedent reachability `reachInGammaBool`, uncolored ordered-nesting search sequents
`SearchSequent` with saturation and finite counter-model extraction, component-indexed conjunctive
colorings `ComponentColoring` / `FiniteColoring`, and the coloring-independent deterministic redex
selector `selectRawRule` and step function `nextSearchStep` underlying repaired bottom-up proof
search.

## Main declarations

- `Papers.arxiv_2205_02749.Formula.subformulaList`: canonical preorder list of subformula
  occurrences of length `φ.astSize`.
- `Papers.arxiv_2205_02749.reachInGammaBool`, `reachInGammaBool_eq_true_iff`: computable boolean
  decision procedure for $a \preceq^*_\Gamma b$ over a duplicate-free standpoint list.
- `Papers.arxiv_2205_02749.SearchSequent`, `SearchSequent.IsSaturated`,
  `SearchSequent.counterModel`: ordered-nesting search sequents, saturation conditions, and finite
  counter-model extraction.
- `Papers.arxiv_2205_02749.ComponentColoring`, `FiniteColoring`, `SearchRuleTag`, `RawSearchRule`,
  `SearchStep`, `selectRawRule`, `nextSearchStep`, `proofSearchAux`: component-indexed conjunctive
  colorings, rule tags (`IsLeftConjunctive`, `IsRightConjunctive`, `IsConjunctive`), and
  deterministic bottom-up proof-search transitions.

## Source correspondence

- `proof-search.tex` (Definition 8, lines 43--56, and Theorem 3,
  item 2, lines 243--282): `SearchSequent.IsSaturated`, `SearchSequent.counterModel`,
  `SearchSequent.counterModel_satisfiesAntecedent`, `SearchSequent.not_satisfies_counterModel`.
- `alg2.tex` (lines 1--42) and
  `alg3.tex` (lines 1--36): `RawSearchRule`, `SearchStep`, `selectRawRule`,
  `nextSearchStep`, `proofSearchAux`.
- `proof-search.tex` (Lemma 2 proof, lines 84--92):
  `SearchRuleTag.IsLeftConjunctive`, `SearchRuleTag.IsRightConjunctive`,
  `SearchRuleTag.IsConjunctive`.

## Formalization Notes

- Replaces syntax-tree colorings `Formula.pcs` with component-indexed conjunctive choices
  `ComponentColoring` (`FiniteColoring`) so conjunctive choices in distinct standpoint nestings are
  independent and saturation depends only on distinct uncolored subformulae per component.
-/

public section

namespace Papers.arxiv_2205_02749

universe u v

/-! ### Preorder Subformula Enumeration -/

namespace Formula

/-- Preorder list of all syntactic subformula occurrences of `φ`, of exact length `φ.astSize`. -/
def subformulaList {P : Type u} {S : Type v} : Formula P S → List (Formula P S)
  | atom p => [atom p]
  | negAtom p => [negAtom p]
  | or φ ψ => or φ ψ :: (φ.subformulaList ++ ψ.subformulaList)
  | and φ ψ => and φ ψ :: (φ.subformulaList ++ ψ.subformulaList)
  | box s φ => box s φ :: φ.subformulaList
  | dia s φ => dia s φ :: φ.subformulaList

lemma subformulaList_def {P : Type u} {S : Type v} (φ : Formula P S) :
    φ.subformulaList = match φ with
      | atom p => [atom p]
      | negAtom p => [negAtom p]
      | or a b => or a b :: (a.subformulaList ++ b.subformulaList)
      | and a b => and a b :: (a.subformulaList ++ b.subformulaList)
      | box s a => box s a :: a.subformulaList
      | dia s a => dia s a :: a.subformulaList := by
  cases φ <;> rfl

@[simp] lemma subformulaList_atom {P : Type u} {S : Type v} (p : P) :
    (atom p : Formula P S).subformulaList = [atom p] := by rfl
@[simp] lemma subformulaList_negAtom {P : Type u} {S : Type v} (p : P) :
    (negAtom p : Formula P S).subformulaList = [negAtom p] := by rfl
@[simp] lemma subformulaList_or {P : Type u} {S : Type v} (φ ψ : Formula P S) :
    (or φ ψ).subformulaList = or φ ψ :: (φ.subformulaList ++ ψ.subformulaList) := by rfl
@[simp] lemma subformulaList_and {P : Type u} {S : Type v} (φ ψ : Formula P S) :
    (and φ ψ).subformulaList = and φ ψ :: (φ.subformulaList ++ ψ.subformulaList) := by rfl
@[simp] lemma subformulaList_box {P : Type u} {S : Type v} (s : S) (φ : Formula P S) :
    (box s φ).subformulaList = box s φ :: φ.subformulaList := by rfl
@[simp] lemma subformulaList_dia {P : Type u} {S : Type v} (s : S) (φ : Formula P S) :
    (dia s φ).subformulaList = dia s φ :: φ.subformulaList := by rfl

@[simp]
theorem length_subformulaList {P : Type u} {S : Type v} (φ : Formula P S) :
    φ.subformulaList.length = φ.astSize := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ iha ihb =>
    simp only [subformulaList_or, List.length_cons, List.length_append, astSize_or, iha, ihb]
    omega
  | and _ _ iha ihb =>
    simp only [subformulaList_and, List.length_cons, List.length_append, astSize_and, iha, ihb]
    omega
  | box _ _ ih => simp only [subformulaList_box, List.length_cons, astSize_box, ih]; omega
  | dia _ _ ih => simp only [subformulaList_dia, List.length_cons, astSize_dia, ih]; omega

@[simp]
theorem mem_subformulaList_iff {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    (ψ φ : Formula P S) : ψ ∈ φ.subformulaList ↔ ψ ∈ φ.subformulas := by
  induction φ with
  | atom p => simp
  | negAtom p => simp
  | or a b iha ihb => simp [iha, ihb]
  | and a b iha ihb => simp [iha, ihb]
  | box s a ih => simp [ih]
  | dia s a ih => simp [ih]

@[simp]
theorem subformulaList_mapStandpoints {P : Type u} {S : Type v} {S' : Type*}
    (f : S → S') (φ : Formula P S) :
    (φ.mapStandpoints f).subformulaList = φ.subformulaList.map (mapStandpoints f) := by
  induction φ with
  | atom _ | negAtom _ => simp
  | or _ _ iha ihb => simp [iha, ihb]
  | and _ _ iha ihb => simp [iha, ihb]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

end Formula

/-! ### Computable Reachability in Antecedent Sharpening Sets -/

/-- One-step expansion of a list `R` of reached standpoints along `Γ` restricted to `sList`. -/
def reachStepList {S : Type v} [DecidableEq S] (sList : List S)
    (Γ : Finset (Sharpening S)) (R : List S) : List S :=
  R ++ sList.filter fun y ↦ decide (y ∉ R) && R.any fun x ↦ decide (⟨x, y⟩ ∈ Γ)

/-- Computable `sList.length`-step reachability test for $a \preceq^*_\Gamma b$ over `sList`. -/
def reachInGammaBool {S : Type v} [DecidableEq S] (sList : List S)
    (Γ : Finset (Sharpening S)) (a b : S) : Bool :=
  decide (b ∈ (reachStepList sList Γ)^[sList.length] [a])

section ReachBoolSpec
variable {S : Type v} [DecidableEq S]

private lemma subset_reachStepList (sList : List S) (Γ : Finset (Sharpening S)) (R : List S) :
    ∀ x ∈ R, x ∈ reachStepList sList Γ R := fun _ hx ↦ List.mem_append_left _ hx

private lemma mem_iterate_reachStepList_self (sList : List S) (Γ : Finset (Sharpening S)) (a : S) :
    ∀ k : ℕ, a ∈ (reachStepList sList Γ)^[k] [a]
  | 0 => List.mem_singleton_self a
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact subset_reachStepList sList Γ _ a (mem_iterate_reachStepList_self sList Γ a k)

private lemma reachInGamma_of_mem_iterate {sList : List S} {Γ : Finset (Sharpening S)} {a : S} :
    ∀ {k : ℕ} {y : S}, y ∈ (reachStepList sList Γ)^[k] [a] → ReachInGamma Γ a y
  | 0, y, hy => by rw [List.mem_singleton.mp hy]; exact .refl a
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    rcases List.mem_append.mp hy with hold | hnew
    · exact reachInGamma_of_mem_iterate hold
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hnew
      rcases hnew.2.2 with ⟨x, hx, hγ⟩
      exact (reachInGamma_of_mem_iterate hx).trans (.step hγ)

private lemma nodup_iterate_reachStepList {sList : List S} (hnd : sList.Nodup)
    (Γ : Finset (Sharpening S)) (a : S) :
    ∀ k : ℕ, ((reachStepList sList Γ)^[k] [a]).Nodup
  | 0 => List.nodup_singleton a
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    dsimp only [reachStepList]
    have ih := nodup_iterate_reachStepList hnd Γ a k
    refine List.nodup_append.mpr ⟨ih, hnd.filter _, fun x hxR y hyF ↦ ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hyF
    rintro rfl
    exact hyF.2.1 hxR

private lemma subset_sList_iterate {sList : List S} (Γ : Finset (Sharpening S)) {a : S}
    (ha : a ∈ sList) : ∀ {k : ℕ} {y : S}, y ∈ (reachStepList sList Γ)^[k] [a] → y ∈ sList
  | 0, y, hy => by rw [List.mem_singleton.mp hy]; exact ha
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    rcases List.mem_append.mp hy with hold | hnew
    · exact subset_sList_iterate Γ ha hold
    · exact (List.mem_filter.mp hnew).1

private lemma closed_of_eq_reachStepList {sList : List S} {Γ : Finset (Sharpening S)} {R : List S}
    (heq : reachStepList sList Γ R = R) {x y : S} (hx : x ∈ R) (hy : y ∈ sList)
    (hγ : (⟨x, y⟩ : Sharpening S) ∈ Γ) : y ∈ R := by
  by_contra hynot
  have hmem : y ∈ reachStepList sList Γ R := by
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨hy, ?_⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨hynot, ⟨x, hx, hγ⟩⟩
  rw [heq] at hmem
  exact hynot hmem

private lemma iterate_reachStepList_closed {sList : List S} (hnd : sList.Nodup)
    (Γ : Finset (Sharpening S)) {a : S} (ha : a ∈ sList) :
    ∀ {x y : S}, x ∈ (reachStepList sList Γ)^[sList.length] [a] → y ∈ sList →
      (⟨x, y⟩ : Sharpening S) ∈ Γ → y ∈ (reachStepList sList Γ)^[sList.length] [a] := by
  let F := reachStepList sList Γ
  suffices hstab : ∃ m ≤ sList.length, F (F^[m] [a]) = F^[m] [a] by
    rcases hstab with ⟨m, hm, hfix⟩
    have haux : ∀ d : ℕ, F^[m + d] [a] = F^[m] [a] := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    have heq_top : F^[sList.length] [a] = F^[m] [a] := by
      simpa [Nat.add_sub_of_le hm] using haux (sList.length - m)
    intro x y hx hy hγ
    rw [heq_top] at hx ⊢
    exact closed_of_eq_reachStepList hfix hx hy hγ
  by_contra hnostab
  push Not at hnostab
  have hlen : ∀ m ≤ sList.length, m + 1 ≤ (F^[m] [a]).length := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hne := hnostab m (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      let R := F^[m] [a]
      rcases hfilt : sList.filter (fun y ↦ decide (y ∉ R) && R.any fun x ↦ decide (⟨x, y⟩ ∈ Γ)) with
        _ | ⟨z, zs⟩
      · exfalso
        apply hne
        change R ++ sList.filter (fun y ↦ decide (y ∉ R) && R.any fun x ↦ decide (⟨x, y⟩ ∈ Γ)) = R
        rw [hfilt, List.append_nil]
      · change m + 2 ≤ (R ++ sList.filter
          (fun y ↦ decide (y ∉ R) && R.any fun x ↦ decide (⟨x, y⟩ ∈ Γ))).length
        have hRlen : R.length = (F^[m] [a]).length := rfl
        rw [hfilt, List.length_append, List.length_cons]
        omega
  have htop := hlen sList.length (Nat.le_refl _)
  have hub : (F^[sList.length] [a]).length ≤ sList.length :=
    ((nodup_iterate_reachStepList hnd Γ a sList.length).subperm
      (fun y hy ↦ subset_sList_iterate Γ ha hy)).length_le
  omega

/-- Exact equivalence between `reachInGammaBool sList Γ a b` and `ReachInGamma Γ a b` whenever
`sList` is a duplicate-free enumeration covering `S`. -/
theorem reachInGammaBool_eq_true_iff {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) (Γ : Finset (Sharpening S)) (a b : S) :
    reachInGammaBool sList Γ a b = true ↔ ReachInGamma Γ a b := by
  rw [reachInGammaBool, decide_eq_true_eq]
  constructor
  · exact reachInGamma_of_mem_iterate
  · intro hr
    induction hr with
    | refl x => exact mem_iterate_reachStepList_self sList Γ x sList.length
    | step hγ =>
      exact iterate_reachStepList_closed hnd Γ (hcov _)
        (mem_iterate_reachStepList_self sList Γ _ sList.length) (hcov _) hγ
    | @trans x y z _ h₂ ih₁ _ =>
      have htrans : ∀ {u v : S}, ReachInGamma Γ u v →
          u ∈ (reachStepList sList Γ)^[sList.length] [x] →
          v ∈ (reachStepList sList Γ)^[sList.length] [x] := by
        intro u v huv
        induction huv with
        | refl _ => exact id
        | step hγ => exact fun hu ↦ iterate_reachStepList_closed hnd Γ (hcov x) hu (hcov _) hγ
        | trans _ _ iha ihb => exact fun hu ↦ ihb (iha hu)
      exact htrans h₂ ih₁

end ReachBoolSpec

/-! ### Ordered-Nesting Search Sequents and Saturation -/

/-- An uncolored nested sequent with an ordered list of standpoint nestings, used as the state of
deterministic bottom-up proof search. -/
@[ext]
structure SearchSequent (P : Type u) (S : Type v) where
  /-- Antecedent sharpening set $\Gamma \subseteq \mathcal{L}_\preceq$. -/
  antecedent : Finset (Sharpening S)
  /-- Root component $\Sigma_0$. -/
  root : Multiset (Formula P S)
  /-- Ordered list of standpoint nestings $(s_1)[\Sigma_1]_{\pi_1}, \dots, (s_n)[\Sigma_n]_{\pi_n}$.
  -/
  nestings : List (Nesting P S)
  deriving DecidableEq

namespace SearchSequent

section Basic
variable {P : Type u} {S : Type v}

/-- Initial search sequent $\Gamma \vdash \varphi$ with empty nesting list. -/
def initial (Γ : Finset (Sharpening S)) (φ : Formula P S) : SearchSequent P S :=
  ⟨Γ, {φ}, []⟩

lemma initial_def (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    initial Γ φ = ⟨Γ, {φ}, []⟩ := by rfl

@[simp] lemma initial_antecedent (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    (initial Γ φ).antecedent = Γ := by rfl
@[simp] lemma initial_root (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    (initial Γ φ).root = {φ} := by rfl
@[simp] lemma initial_nestings (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    (initial Γ φ).nestings = [] := by rfl

/-- Underlying `NestedSequent` obtained by viewing `Φ.nestings` as a `Multiset`. -/
def toNestedSequent (Φ : SearchSequent P S) : NestedSequent P S :=
  ⟨Φ.antecedent, Φ.root, Multiset.ofList Φ.nestings⟩

lemma toNestedSequent_def (Φ : SearchSequent P S) :
    Φ.toNestedSequent = ⟨Φ.antecedent, Φ.root, Multiset.ofList Φ.nestings⟩ := by rfl

@[simp] lemma toNestedSequent_antecedent (Φ : SearchSequent P S) :
    Φ.toNestedSequent.antecedent = Φ.antecedent := by rfl

@[simp] lemma toNestedSequent_root (Φ : SearchSequent P S) :
    Φ.toNestedSequent.root = Φ.root := by rfl

@[simp] lemma toNestedSequent_nestings (Φ : SearchSequent P S) :
    Φ.toNestedSequent.nestings = Multiset.ofList Φ.nestings := by rfl

@[simp]
lemma toNestedSequent_initial (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    (initial Γ φ).toNestedSequent = NestedSequent.ofImplication ⟨Γ, φ⟩ := by
  ext <;> simp [toNestedSequent_def, initial_def]

/-- Component $\Sigma_i$ ($0 \le i \le n$) of `Φ`. -/
def component (Φ : SearchSequent P S) (i : Fin (Φ.nestings.length + 1)) :
    Multiset (Formula P S) :=
  Fin.cases Φ.root (fun j ↦ (Φ.nestings.get j).formulas) i

lemma component_def (Φ : SearchSequent P S) (i : Fin (Φ.nestings.length + 1)) :
    Φ.component i = Fin.cases Φ.root (fun j ↦ (Φ.nestings.get j).formulas) i := by rfl

@[simp] lemma component_zero (Φ : SearchSequent P S) : Φ.component 0 = Φ.root := by
  rw [component_def, Fin.cases_zero]

@[simp] lemma component_succ (Φ : SearchSequent P S) (j : Fin Φ.nestings.length) :
    Φ.component j.succ = (Φ.nestings.get j).formulas := by
  rw [component_def, Fin.cases_succ]

/-- Fresh positive-integer label strictly greater than all labels in `Φ.nestings`. -/
def freshLabel (Φ : SearchSequent P S) : ℕ+ :=
  ⟨(Φ.nestings.map fun N ↦ (N.label : ℕ)).foldr max 0 + 1, Nat.succ_pos _⟩

lemma freshLabel_def (Φ : SearchSequent P S) :
    Φ.freshLabel = ⟨(Φ.nestings.map fun N ↦ (N.label : ℕ)).foldr max 0 + 1, Nat.succ_pos _⟩ := by
  rfl

private lemma le_foldr_max_of_mem :
    ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x ≤ xs.foldr max 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left x (ys.foldr max 0)
    · exact (le_foldr_max_of_mem hm).trans (Nat.le_max_right y (ys.foldr max 0))

theorem isFresh_freshLabel (Φ : SearchSequent P S) : Φ.toNestedSequent.IsFresh Φ.freshLabel := by
  rw [NestedSequent.isFresh_iff]
  intro N hN heq
  rw [toNestedSequent_def, Multiset.mem_coe] at hN
  have hle : (N.label : ℕ) ≤ (Φ.nestings.map fun M ↦ (M.label : ℕ)).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map_of_mem hN)
  have hval : (N.label : ℕ) = (Φ.freshLabel : ℕ) := congrArg Subtype.val heq
  rw [freshLabel_def] at hval
  change (N.label : ℕ) = (Φ.nestings.map fun M ↦ (M.label : ℕ)).foldr max 0 + 1 at hval
  omega

/-- Adds a multiset `Δ` of formulae to component `i` of `Φ`. -/
def addFormulas (Φ : SearchSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (Formula P S)) : SearchSequent P S :=
  Fin.cases ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩
    (fun j ↦
      let N := Φ.nestings.get j
      ⟨Φ.antecedent, Φ.root, Φ.nestings.set j.1 ⟨N.standpoint, Δ + N.formulas, N.label⟩⟩) i

lemma addFormulas_def (Φ : SearchSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (Formula P S)) :
    Φ.addFormulas i Δ =
      Fin.cases ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩
        (fun j ↦
          let N := Φ.nestings.get j
          ⟨Φ.antecedent, Φ.root, Φ.nestings.set j.1 ⟨N.standpoint, Δ + N.formulas, N.label⟩⟩) i :=
  by rfl

@[simp] lemma addFormulas_zero (Φ : SearchSequent P S) (Δ : Multiset (Formula P S)) :
    Φ.addFormulas 0 Δ = ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩ := by
  rw [addFormulas_def, Fin.cases_zero]

@[simp] lemma addFormulas_succ (Φ : SearchSequent P S) (j : Fin Φ.nestings.length)
    (Δ : Multiset (Formula P S)) :
    Φ.addFormulas j.succ Δ =
      ⟨Φ.antecedent, Φ.root,
        Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩⟩ := by
  rw [addFormulas_def, Fin.cases_succ]

@[simp] lemma addFormulas_antecedent (Φ : SearchSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (Formula P S)) : (Φ.addFormulas i Δ).antecedent = Φ.antecedent := by
  refine Fin.cases ?_ ?_ i <;> simp

@[simp] lemma length_nestings_addFormulas (Φ : SearchSequent P S)
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S)) :
    (Φ.addFormulas i Δ).nestings.length = Φ.nestings.length := by
  refine Fin.cases ?_ ?_ i <;> simp

/-- Appends a nesting $(s)[\Delta]_{\pi'}$ at the end of `Φ.nestings`. -/
def appendNesting (Φ : SearchSequent P S) (s : S) (Δ : Multiset (Formula P S))
    (π' : ℕ+) : SearchSequent P S :=
  ⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩

lemma appendNesting_def (Φ : SearchSequent P S) (s : S) (Δ : Multiset (Formula P S)) (π' : ℕ+) :
    Φ.appendNesting s Δ π' = ⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩ := by rfl

@[simp] lemma appendNesting_antecedent (Φ : SearchSequent P S) (s : S)
    (Δ : Multiset (Formula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').antecedent = Φ.antecedent := by rfl
@[simp] lemma appendNesting_root (Φ : SearchSequent P S) (s : S)
    (Δ : Multiset (Formula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').root = Φ.root := by rfl
@[simp] lemma appendNesting_nestings (Φ : SearchSequent P S) (s : S)
    (Δ : Multiset (Formula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').nestings = Φ.nestings ++ [⟨s, Δ, π'⟩] := by rfl

/-- Total number of formula occurrences across the root and all nestings of `Φ`. -/
def formulaCount (Φ : SearchSequent P S) : ℕ :=
  Φ.root.card + (Φ.nestings.map fun N ↦ N.formulas.card).sum

lemma formulaCount_def (Φ : SearchSequent P S) :
    Φ.formulaCount = Φ.root.card + (Φ.nestings.map fun N ↦ N.formulas.card).sum := by rfl

@[simp]
lemma formulaCount_initial (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    (initial Γ φ).formulaCount = 1 := by
  simp [formulaCount_def, initial_def]

/-- Atomic clash condition ($p, \neg p \in \Sigma_i$ for some component $i$). -/
def HasClash (Φ : SearchSequent P S) : Prop :=
  ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
    Formula.atom p ∈ Φ.component i ∧ Formula.negAtom p ∈ Φ.component i

lemma hasClash_iff (Φ : SearchSequent P S) :
    Φ.HasClash ↔ ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
      Formula.atom p ∈ Φ.component i ∧ Formula.negAtom p ∈ Φ.component i := by rfl

/-- Boolean test for `Φ.HasClash`. -/
noncomputable def hasClashBool [DecidableEq P] [DecidableEq S] (Φ : SearchSequent P S) : Bool :=
  (List.finRange (Φ.nestings.length + 1)).any fun i ↦
    (Φ.component i).toList.any fun ψ ↦
      match ψ with
      | .atom p => decide (Formula.negAtom p ∈ Φ.component i)
      | _ => false

theorem hasClashBool_eq_true_iff [DecidableEq P] [DecidableEq S] (Φ : SearchSequent P S) :
    Φ.hasClashBool = true ↔ Φ.HasClash := by
  simp only [hasClashBool, List.any_eq_true, List.mem_finRange, true_and, Multiset.mem_toList,
    hasClash_iff]
  constructor
  · rintro ⟨i, ψ, hψ, hm⟩
    cases ψ with
    | atom p => exact ⟨i, p, hψ, of_decide_eq_true hm⟩
    | negAtom _ | or _ _ | and _ _ | box _ _ | dia _ _ => cases hm
  · rintro ⟨i, p, hp, hnp⟩
    exact ⟨i, .atom p, hp, decide_eq_true hnp⟩

/-- Saturation of an uncolored search sequent across all seven saturation conditions (`id`, `or`,
`and`, `dia`, `diaStar`, `box`, and `ns`). -/
def IsSaturated (star : S) (Φ : SearchSequent P S) : Prop :=
  (∀ (i : Fin (Φ.nestings.length + 1)) (p : P),
    Formula.atom p ∈ Φ.component i → Formula.negAtom p ∉ Φ.component i) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S),
    Formula.or φ ψ ∈ Φ.component i → φ ∈ Φ.component i ∧ ψ ∈ Φ.component i) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S),
    Formula.and φ ψ ∈ Φ.component i → φ ∈ Φ.component i ∨ ψ ∈ Φ.component i) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S) (j : Fin Φ.nestings.length),
    Formula.dia s φ ∈ Φ.component i →
      (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
        s = star ∨ ReachInGamma Φ.antecedent star s) →
      φ ∈ (Φ.nestings.get j).formulas) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φ : Formula P S),
    Formula.dia star φ ∈ Φ.component i → φ ∈ Φ.root) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S),
    Formula.box s φ ∈ Φ.component i →
      ∃ j : Fin Φ.nestings.length,
        (Φ.nestings.get j).standpoint = s ∧ φ ∈ (Φ.nestings.get j).formulas) ∧
  (∀ s : S, ∃ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint = s)

lemma isSaturated_def (star : S) (Φ : SearchSequent P S) :
    Φ.IsSaturated star =
      ((∀ (i : Fin (Φ.nestings.length + 1)) (p : P),
        Formula.atom p ∈ Φ.component i → Formula.negAtom p ∉ Φ.component i) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S),
        Formula.or φ ψ ∈ Φ.component i → φ ∈ Φ.component i ∧ ψ ∈ Φ.component i) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S),
        Formula.and φ ψ ∈ Φ.component i → φ ∈ Φ.component i ∨ ψ ∈ Φ.component i) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S) (j : Fin Φ.nestings.length),
        Formula.dia s φ ∈ Φ.component i →
          (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s) →
          φ ∈ (Φ.nestings.get j).formulas) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φ : Formula P S),
        Formula.dia star φ ∈ Φ.component i → φ ∈ Φ.root) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S),
        Formula.box s φ ∈ Φ.component i →
          ∃ j : Fin Φ.nestings.length,
            (Φ.nestings.get j).standpoint = s ∧ φ ∈ (Φ.nestings.get j).formulas) ∧
      (∀ s : S, ∃ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint = s)) := by rfl

private lemma preceqStar_trans {Γ : Finset (Sharpening S)} {star a b c : S}
    (h₁ : ReachInGamma Γ a b ∨ b = star ∨ ReachInGamma Γ star b)
    (h₂ : ReachInGamma Γ b c ∨ c = star ∨ ReachInGamma Γ star c) :
    ReachInGamma Γ a c ∨ c = star ∨ ReachInGamma Γ star c := by
  rcases h₁ with hab | rfl | hsb <;> rcases h₂ with hbc | rfl | hsc
  · exact Or.inl (hab.trans hbc)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hsc)
  · exact Or.inr (Or.inr hbc)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hsc)
  · exact Or.inr (Or.inr (hsb.trans hbc))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hsc)

/-- Finite standpoint counter-model $\mathcal{M} = \langle \Pi, \sigma, \delta \rangle$ over
`Fin (Φ.nestings.length + 1)` extracted from a saturated search sequent `Φ`. -/
def counterModel (star : S) (Φ : SearchSequent P S) (hsat : Φ.IsSaturated star) :
    StandpointModel P S star (Fin (Φ.nestings.length + 1)) where
  standpoints s :=
    {π | s = star ∨
      ∃ j : Fin Φ.nestings.length, π = j.succ ∧
        (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
          s = star ∨ ReachInGamma Φ.antecedent star s)}
  val p := {π | Formula.atom p ∉ Φ.component π}
  standpoints_nonempty s := by
    rcases ((isSaturated_def star Φ).mp hsat).2.2.2.2.2.2 s with ⟨j, hj⟩
    refine ⟨j.succ, Or.inr ⟨j, rfl, Or.inl ?_⟩⟩
    rw [hj]; exact .refl s
  universal_eq_univ := by ext π; simp

lemma counterModel_standpoints (star : S) (Φ : SearchSequent P S)
    (hsat : Φ.IsSaturated star) (s : S) :
    (Φ.counterModel star hsat).standpoints s =
      {π | s = star ∨
        ∃ j : Fin Φ.nestings.length, π = j.succ ∧
          (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s)} := by rfl

lemma counterModel_val (star : S) (Φ : SearchSequent P S)
    (hsat : Φ.IsSaturated star) (p : P) :
    (Φ.counterModel star hsat).val p = {π | Formula.atom p ∉ Φ.component π} := by rfl

/-- `Φ.counterModel` satisfies `Φ.antecedent` whenever no sharpening in `Φ.antecedent` maps `star`
to a non-`star` standpoint. -/
theorem counterModel_satisfiesAntecedent {star : S} {Φ : SearchSequent P S}
    (hsat : Φ.IsSaturated star) (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs = star → γ.rhs = star) :
    (Φ.counterModel star hsat).SatisfiesAntecedent Φ.antecedent := by
  intro γ hγ π hπ
  rw [counterModel_standpoints] at hπ ⊢
  rcases hπ with hstar | ⟨j, rfl, hrel⟩
  · exact Or.inl (hΓ γ hγ hstar)
  · exact Or.inr ⟨j, rfl, preceqStar_trans hrel (Or.inl (.step hγ))⟩

/-- Every formula occurring in component `i` of a saturated search sequent `Φ` is falsified at
precisification `i` of `Φ.counterModel`. -/
theorem not_satisfies_counterModel {star : S} {Φ : SearchSequent P S}
    (hsat : Φ.IsSaturated star) :
    ∀ (i : Fin (Φ.nestings.length + 1)) (ψ : Formula P S),
      ψ ∈ Φ.component i → ¬ ψ.Satisfies (Φ.counterModel star hsat) i := by
  rcases (isSaturated_def star Φ).mp hsat with ⟨hid, hor, hand, hdia, hdiaStar, hbox, _⟩
  intro i ψ
  induction ψ generalizing i with
  | atom p => intro hmem; simp [counterModel_val, hmem]
  | negAtom p =>
    intro hmem
    have hnot : Formula.atom p ∉ Φ.component i := fun hp ↦ hid i p hp hmem
    simp [counterModel_val, hnot]
  | or a b iha ihb =>
    intro hmem
    rcases hor i a b hmem with ⟨hma, hmb⟩
    simp only [Formula.satisfies_or, not_or]
    exact ⟨iha i hma, ihb i hmb⟩
  | and a b iha ihb =>
    intro hmem
    simp only [Formula.satisfies_and, not_and_or]
    rcases hand i a b hmem with hma | hmb
    · exact Or.inl (iha i hma)
    · exact Or.inr (ihb i hmb)
  | box s a ih =>
    intro hmem
    rcases hbox i s a hmem with ⟨j, hjs, hma⟩
    simp only [Formula.satisfies_box, not_forall]
    refine ⟨j.succ, ?_, ih j.succ (by simpa using hma)⟩
    rw [counterModel_standpoints]
    refine Or.inr ⟨j, rfl, Or.inl ?_⟩
    rw [hjs]; exact .refl s
  | dia s a ih =>
    intro hmem
    simp only [Formula.satisfies_dia]
    rintro ⟨π', hπ', hsatπ'⟩
    rw [counterModel_standpoints] at hπ'
    rcases hπ' with rfl | ⟨j, rfl, hrel⟩
    · refine Fin.cases ?_ ?_ π' hsatπ'
      · exact ih 0 (by simpa using hdiaStar i a hmem)
      · intro j; exact ih j.succ (by simpa using hdia i s a j hmem (Or.inr (Or.inl rfl)))
    · exact ih j.succ (by simpa using hdia i s a j hmem hrel) hsatπ'

end Basic

end SearchSequent

/-! ### Component-Indexed Colorings and Deterministic Rule Selection -/

/-- Component-indexed conjunctive coloring assigning a branch choice (`false` = left premise,
`true` = right premise) to each component index `k : ℕ` and conjunction formula. -/
abbrev ComponentColoring (P : Type u) (S : Type v) : Type (max u v) :=
  ℕ → Formula P S → Bool

/-- Finite canonical domain of component-indexed colorings over `K` components and subformula
universe `U`. -/
abbrev FiniteColoring {P : Type u} {S : Type v} (K : ℕ) (U : Finset (Formula P S)) :
    Type (max u v) :=
  Fin K × {ψ : Formula P S // ψ ∈ U} → Bool

/-- Extends a finite coloring `cf : FiniteColoring K U` by `false` outside `Fin K × U`. -/
def FiniteColoring.toComponentColoring {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    {K : ℕ} {U : Finset (Formula P S)} (cf : FiniteColoring K U) : ComponentColoring P S :=
  fun k ψ ↦ if hk : k < K then if hψ : ψ ∈ U then cf (⟨k, hk⟩, ⟨ψ, hψ⟩) else false else false

@[simp]
lemma FiniteColoring.toComponentColoring_apply {P : Type u} {S : Type v}
    [DecidableEq P] [DecidableEq S] {K : ℕ} {U : Finset (Formula P S)}
    (cf : FiniteColoring K U) (k : ℕ) (ψ : Formula P S) :
    cf.toComponentColoring k ψ =
      if hk : k < K then if hψ : ψ ∈ U then cf (⟨k, hk⟩, ⟨ψ, hψ⟩) else false else false := by rfl

/-- Rule tag recording which bottom-up rule of $\mathsf{NS}(\mathcal{V})$ fired at a step of a
proof thread, distinguishing left and right $\land_{\mathsf{r}}$ branches. -/
inductive SearchRuleTag : Type where
  | orRule : SearchRuleTag
  | andLeft : SearchRuleTag
  | andRight : SearchRuleTag
  | diaRule : SearchRuleTag
  | diaStarRule : SearchRuleTag
  | boxRule : SearchRuleTag
  | nestRule : SearchRuleTag
  deriving DecidableEq

/-- A step in a thread is left conjunctive when it applies $\land_{\mathsf{r}}$ yielding the left
premise. -/
def SearchRuleTag.IsLeftConjunctive (r : SearchRuleTag) : Prop := r = .andLeft

/-- A step in a thread is right conjunctive when it applies $\land_{\mathsf{r}}$ yielding the right
premise. -/
def SearchRuleTag.IsRightConjunctive (r : SearchRuleTag) : Prop := r = .andRight

/-- A step in a thread is conjunctive when it is either left or right conjunctive. -/
def SearchRuleTag.IsConjunctive (r : SearchRuleTag) : Prop :=
  r.IsLeftConjunctive ∨ r.IsRightConjunctive

@[simp] lemma SearchRuleTag.isConjunctive_iff (r : SearchRuleTag) :
    r.IsConjunctive ↔ r = .andLeft ∨ r = .andRight := by rfl

/-- Coloring-independent redex candidate selected deterministically on a search sequent `Φ`. -/
inductive RawSearchRule (P : Type u) (S : Type v) (Φ : SearchSequent P S) : Type (max u v) where
  | orCand (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S)
  | andCand (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S)
  | diaCand (i : Fin (Φ.nestings.length + 1)) (j : Fin Φ.nestings.length) (s : S) (φ : Formula P S)
  | diaStarCand (i : Fin (Φ.nestings.length + 1)) (φ : Formula P S)
  | boxCand (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S)
  | nestCand (s : S)

/-- Evaluates a selected `RawSearchRule` under component coloring `c` to obtain the next rule tag
and premise search sequent. Only `andCand` consults `c`. -/
def RawSearchRule.apply {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) : RawSearchRule P S Φ → SearchRuleTag × SearchSequent P S
  | .orCand i φ ψ => (.orRule, Φ.addFormulas i (φ ::ₘ {ψ}))
  | .andCand i φ ψ =>
    if c i.1 (.and φ ψ) then (.andRight, Φ.addFormulas i {ψ}) else (.andLeft, Φ.addFormulas i {φ})
  | .diaCand _ j _ φ => (.diaRule, Φ.addFormulas j.succ {φ})
  | .diaStarCand _ φ => (.diaStarRule, Φ.addFormulas 0 {φ})
  | .boxCand _ s φ => (.boxRule, Φ.appendNesting s {φ} Φ.freshLabel)
  | .nestCand s => (.nestRule, Φ.appendNesting s 0 Φ.freshLabel)

@[simp] lemma RawSearchRule.apply_orCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S) :
    (RawSearchRule.orCand i φ ψ).apply c = (.orRule, Φ.addFormulas i (φ ::ₘ {ψ})) := by rfl

@[simp] lemma RawSearchRule.apply_andCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (i : Fin (Φ.nestings.length + 1)) (φ ψ : Formula P S) :
    (RawSearchRule.andCand i φ ψ).apply c =
      if c i.1 (.and φ ψ) then (.andRight, Φ.addFormulas i {ψ})
      else (.andLeft, Φ.addFormulas i {φ}) := by rfl

@[simp] lemma RawSearchRule.apply_diaCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (i : Fin (Φ.nestings.length + 1)) (j : Fin Φ.nestings.length)
    (s : S) (φ : Formula P S) :
    (RawSearchRule.diaCand i j s φ).apply c = (.diaRule, Φ.addFormulas j.succ {φ}) := by rfl

@[simp] lemma RawSearchRule.apply_diaStarCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (i : Fin (Φ.nestings.length + 1)) (φ : Formula P S) :
    (RawSearchRule.diaStarCand i φ).apply c = (.diaStarRule, Φ.addFormulas 0 {φ}) := by rfl

@[simp] lemma RawSearchRule.apply_boxCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (i : Fin (Φ.nestings.length + 1)) (s : S) (φ : Formula P S) :
    (RawSearchRule.boxCand i s φ).apply c =
      (.boxRule, Φ.appendNesting s {φ} Φ.freshLabel) := by rfl

@[simp] lemma RawSearchRule.apply_nestCand {P : Type u} {S : Type v} {Φ : SearchSequent P S}
    (c : ComponentColoring P S) (s : S) :
    (RawSearchRule.nestCand (Φ := Φ) s).apply c =
      (.nestRule, Φ.appendNesting s 0 Φ.freshLabel) := by rfl

/-- Applicability predicate for a `RawSearchRule` candidate on `Φ`. -/
@[expose]
def RawSearchRule.Valid {P : Type u} {S : Type v} (star : S) {Φ : SearchSequent P S} :
    RawSearchRule P S Φ → Prop
  | .orCand i φ ψ =>
      Formula.or φ ψ ∈ Φ.component i ∧ ¬ (φ ∈ Φ.component i ∧ ψ ∈ Φ.component i)
  | .andCand i φ ψ =>
      Formula.and φ ψ ∈ Φ.component i ∧ φ ∉ Φ.component i ∧ ψ ∉ Φ.component i
  | .diaCand i j s φ =>
      Formula.dia s φ ∈ Φ.component i ∧
        (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
          s = star ∨ ReachInGamma Φ.antecedent star s) ∧
        φ ∉ (Φ.nestings.get j).formulas
  | .diaStarCand i φ =>
      Formula.dia star φ ∈ Φ.component i ∧ φ ∉ Φ.root
  | .boxCand i s φ =>
      Formula.box s φ ∈ Φ.component i ∧
        ∀ j : Fin Φ.nestings.length,
          (Φ.nestings.get j).standpoint = s → φ ∉ (Φ.nestings.get j).formulas
  | .nestCand s =>
      ∀ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint ≠ s

/-- Single bottom-up rule step on `SearchSequent P S` under component coloring `c`. -/
inductive SearchStep {P : Type u} {S : Type v} (star : S) (c : ComponentColoring P S) :
    SearchRuleTag → SearchSequent P S → SearchSequent P S → Prop where
  | orStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)} {φ ψ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.or φ ψ ∈ Φ.component i →
      ¬ (φ ∈ Φ.component i ∧ ψ ∈ Φ.component i) →
      SearchStep star c .orRule Φ (Φ.addFormulas i (φ ::ₘ {ψ}))
  | andLeftStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)} {φ ψ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.and φ ψ ∈ Φ.component i →
      φ ∉ Φ.component i →
      ψ ∉ Φ.component i →
      c i.1 (.and φ ψ) = false →
      SearchStep star c .andLeft Φ (Φ.addFormulas i {φ})
  | andRightStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)} {φ ψ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.and φ ψ ∈ Φ.component i →
      φ ∉ Φ.component i →
      ψ ∉ Φ.component i →
      c i.1 (.and φ ψ) = true →
      SearchStep star c .andRight Φ (Φ.addFormulas i {ψ})
  | diaStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)}
      {j : Fin Φ.nestings.length} {s : S} {φ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.dia s φ ∈ Φ.component i →
      (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
        s = star ∨ ReachInGamma Φ.antecedent star s) →
      φ ∉ (Φ.nestings.get j).formulas →
      SearchStep star c .diaRule Φ (Φ.addFormulas j.succ {φ})
  | diaStarStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)} {φ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.dia star φ ∈ Φ.component i →
      φ ∉ Φ.root →
      SearchStep star c .diaStarRule Φ (Φ.addFormulas 0 {φ})
  | boxStep {Φ : SearchSequent P S} {i : Fin (Φ.nestings.length + 1)} {s : S} {φ : Formula P S} :
      ¬ Φ.HasClash →
      Formula.box s φ ∈ Φ.component i →
      (∀ j : Fin Φ.nestings.length,
        (Φ.nestings.get j).standpoint = s → φ ∉ (Φ.nestings.get j).formulas) →
      SearchStep star c .boxRule Φ (Φ.appendNesting s {φ} Φ.freshLabel)
  | nestStep {Φ : SearchSequent P S} {s : S} :
      ¬ Φ.HasClash →
      (∀ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint ≠ s) →
      SearchStep star c .nestRule Φ (Φ.appendNesting s 0 Φ.freshLabel)

theorem RawSearchRule.Valid.toSearchStep {P : Type u} {S : Type v} {star : S}
    {Φ : SearchSequent P S} {cand : RawSearchRule P S Φ} (hnoclash : ¬ Φ.HasClash)
    (hv : cand.Valid star) (c : ComponentColoring P S) :
    SearchStep star c (cand.apply c).1 Φ (cand.apply c).2 := by
  cases cand with
  | orCand _ _ _ => exact .orStep hnoclash hv.1 hv.2
  | andCand i φ ψ =>
    dsimp only [RawSearchRule.apply]
    cases hc : c i.1 (.and φ ψ)
    · exact .andLeftStep hnoclash hv.1 hv.2.1 hv.2.2 hc
    · exact .andRightStep hnoclash hv.1 hv.2.1 hv.2.2 hc
  | diaCand _ _ _ _ => exact .diaStep hnoclash hv.1 hv.2.1 hv.2.2
  | diaStarCand _ _ => exact .diaStarStep hnoclash hv.1 hv.2
  | boxCand _ _ _ => exact .boxStep hnoclash hv.1 hv.2
  | nestCand _ => exact .nestStep hnoclash hv

section DeterministicStep
variable {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]

/-- Coloring-independent deterministic redex selector scanning components `0..n`, candidate
formulae in `uList`, target nestings `0..n-1`, and standpoints in `sList`. -/
@[expose]
def selectRawRule (star : S) (sList : List S) (uList : List (Formula P S))
    (Φ : SearchSequent P S) : Option (RawSearchRule P S Φ) :=
  let comps := List.finRange (Φ.nestings.length + 1)
  let nests := List.finRange Φ.nestings.length
  let stepOr := comps.findSome? fun i ↦
    uList.findSome? fun ψ ↦
      match ψ with
      | .or a b =>
        if decide (Formula.or a b ∈ Φ.component i) &&
            !decide (a ∈ Φ.component i ∧ b ∈ Φ.component i) then
          some (.orCand i a b)
        else none
      | _ => none
  match stepOr with
  | some cand => some cand
  | none =>
    let stepAnd := comps.findSome? fun i ↦
      uList.findSome? fun ψ ↦
        match ψ with
        | .and a b =>
          if decide (Formula.and a b ∈ Φ.component i) &&
              decide (a ∉ Φ.component i) && decide (b ∉ Φ.component i) then
            some (.andCand i a b)
          else none
        | _ => none
    match stepAnd with
    | some cand => some cand
    | none =>
      let stepDia := comps.findSome? fun i ↦
        uList.findSome? fun ψ ↦
          match ψ with
          | .dia s a =>
            if decide (Formula.dia s a ∈ Φ.component i) then
              nests.findSome? fun j ↦
                if (reachInGammaBool sList Φ.antecedent (Φ.nestings.get j).standpoint s ||
                    decide (s = star) || reachInGammaBool sList Φ.antecedent star s) &&
                    decide (a ∉ (Φ.nestings.get j).formulas) then
                  some (.diaCand i j s a)
                else none
            else none
          | _ => none
      match stepDia with
      | some cand => some cand
      | none =>
        let stepDiaStar := comps.findSome? fun i ↦
          uList.findSome? fun ψ ↦
            match ψ with
            | .dia s a =>
              if _ : s = star then
                if decide (Formula.dia star a ∈ Φ.component i) && decide (a ∉ Φ.root) then
                  some (.diaStarCand i a)
                else none
              else none
            | _ => none
        match stepDiaStar with
        | some cand => some cand
        | none =>
          let stepBox := comps.findSome? fun i ↦
            uList.findSome? fun ψ ↦
              match ψ with
              | .box s a =>
                if decide (Formula.box s a ∈ Φ.component i) &&
                    nests.all (fun j ↦
                      decide ((Φ.nestings.get j).standpoint = s →
                        a ∉ (Φ.nestings.get j).formulas)) then
                  some (.boxCand i s a)
                else none
              | _ => none
          match stepBox with
          | some cand => some cand
          | none =>
            sList.findSome? fun s ↦
              if nests.all (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ s)) then
                some (.nestCand s)
              else none

lemma selectRawRule_def (star : S) (sList : List S) (uList : List (Formula P S))
    (Φ : SearchSequent P S) :
    selectRawRule star sList uList Φ =
      let comps := List.finRange (Φ.nestings.length + 1)
      let nests := List.finRange Φ.nestings.length
      let stepOr := comps.findSome? fun i ↦
        uList.findSome? fun ψ ↦
          match ψ with
          | .or a b =>
            if decide (Formula.or a b ∈ Φ.component i) &&
                !decide (a ∈ Φ.component i ∧ b ∈ Φ.component i) then
              some (.orCand i a b)
            else none
          | _ => none
      match stepOr with
      | some cand => some cand
      | none =>
        let stepAnd := comps.findSome? fun i ↦
          uList.findSome? fun ψ ↦
            match ψ with
            | .and a b =>
              if decide (Formula.and a b ∈ Φ.component i) &&
                  decide (a ∉ Φ.component i) && decide (b ∉ Φ.component i) then
                some (.andCand i a b)
              else none
            | _ => none
        match stepAnd with
        | some cand => some cand
        | none =>
          let stepDia := comps.findSome? fun i ↦
            uList.findSome? fun ψ ↦
              match ψ with
              | .dia s a =>
                if decide (Formula.dia s a ∈ Φ.component i) then
                  nests.findSome? fun j ↦
                    if (reachInGammaBool sList Φ.antecedent (Φ.nestings.get j).standpoint s ||
                        decide (s = star) || reachInGammaBool sList Φ.antecedent star s) &&
                        decide (a ∉ (Φ.nestings.get j).formulas) then
                      some (.diaCand i j s a)
                    else none
                else none
              | _ => none
          match stepDia with
          | some cand => some cand
          | none =>
            let stepDiaStar := comps.findSome? fun i ↦
              uList.findSome? fun ψ ↦
                match ψ with
                | .dia s a =>
                  if _ : s = star then
                    if decide (Formula.dia star a ∈ Φ.component i) && decide (a ∉ Φ.root) then
                      some (.diaStarCand i a)
                    else none
                  else none
                | _ => none
            match stepDiaStar with
            | some cand => some cand
            | none =>
              let stepBox := comps.findSome? fun i ↦
                uList.findSome? fun ψ ↦
                  match ψ with
                  | .box s a =>
                    if decide (Formula.box s a ∈ Φ.component i) &&
                        nests.all (fun j ↦
                          decide ((Φ.nestings.get j).standpoint = s →
                            a ∉ (Φ.nestings.get j).formulas)) then
                      some (.boxCand i s a)
                    else none
                  | _ => none
              match stepBox with
              | some cand => some cand
              | none =>
                sList.findSome? fun s ↦
                  if nests.all (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ s)) then
                    some (.nestCand s)
                  else none := by
  rfl

/-- Computable deterministic transition step applying `RawSearchRule.apply c` to `selectRawRule`. -/
def nextSearchStep (star : S) (sList : List S) (uList : List (Formula P S))
    (c : ComponentColoring P S) (Φ : SearchSequent P S) :
    Option (SearchRuleTag × SearchSequent P S) :=
  (selectRawRule star sList uList Φ).map (RawSearchRule.apply c)

lemma nextSearchStep_def (star : S) (sList : List S) (uList : List (Formula P S))
    (c : ComponentColoring P S) (Φ : SearchSequent P S) :
    nextSearchStep star sList uList c Φ =
      (selectRawRule star sList uList Φ).map (RawSearchRule.apply c) := by rfl

/-- Fuel-bounded deterministic proof search returning `(accepted, finalSequent, steps, thread)`. -/
noncomputable def proofSearchAux (star : S) (sList : List S) (uList : List (Formula P S))
    (c : ComponentColoring P S) :
    ℕ → SearchSequent P S → Bool × SearchSequent P S × ℕ × List (SearchSequent P S)
  | 0, Φ => (Φ.hasClashBool, Φ, 0, [Φ])
  | fuel + 1, Φ =>
    if Φ.hasClashBool then
      (true, Φ, 0, [Φ])
    else
      match nextSearchStep star sList uList c Φ with
      | none => (false, Φ, 0, [Φ])
      | some (_, Φ') =>
        let res := proofSearchAux star sList uList c fuel Φ'
        (res.1, res.2.1, res.2.2.1 + 1, Φ :: res.2.2.2)

@[simp]
lemma proofSearchAux_zero (star : S) (sList : List S) (uList : List (Formula P S))
    (c : ComponentColoring P S) (Φ : SearchSequent P S) :
    proofSearchAux star sList uList c 0 Φ = (Φ.hasClashBool, Φ, 0, [Φ]) := by rfl

lemma proofSearchAux_succ (star : S) (sList : List S) (uList : List (Formula P S))
    (c : ComponentColoring P S) (fuel : ℕ) (Φ : SearchSequent P S) :
    proofSearchAux star sList uList c (fuel + 1) Φ =
      if Φ.hasClashBool then
        (true, Φ, 0, [Φ])
      else
        match nextSearchStep star sList uList c Φ with
        | none => (false, Φ, 0, [Φ])
        | some (_, Φ') =>
          let res := proofSearchAux star sList uList c fuel Φ'
          (res.1, res.2.1, res.2.2.1 + 1, Φ :: res.2.2.2) := by rfl

end DeterministicStep

section StepProperties
variable {P : Type u} {S : Type v}

theorem SearchStep.antecedent_eq {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ') : Φ'.antecedent = Φ.antecedent := by
  cases h <;> simp

theorem SearchStep.length_nestings_le {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ') :
    Φ'.nestings.length ≤ Φ.nestings.length + 1 := by
  cases h <;> simp

theorem SearchStep.length_nestings_ge {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ') :
    Φ.nestings.length ≤ Φ'.nestings.length := by
  cases h <;> simp

theorem SearchStep.component_mono {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ')
    {k : ℕ} (hk : k < Φ.nestings.length + 1)
    (hk' : k < Φ'.nestings.length + 1 := Nat.lt_of_lt_of_le hk (Nat.add_le_add_right
      h.length_nestings_ge 1))
    {ψ : Formula P S} (hm : ψ ∈ Φ.component ⟨k, hk⟩) :
    ψ ∈ Φ'.component ⟨k, hk'⟩ := by
  have hadd : ∀ (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S))
      (hk₂ : k < (Φ.addFormulas i Δ).nestings.length + 1),
      ψ ∈ (Φ.addFormulas i Δ).component ⟨k, hk₂⟩ := by
    intro i Δ
    refine Fin.cases ?_ ?_ i
    · rw [SearchSequent.addFormulas_zero]
      intro hk₀
      cases k with
      | zero =>
        change ψ ∈ (⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩ : SearchSequent P S).component 0
        rw [SearchSequent.component_zero]
        exact Multiset.mem_add.mpr (Or.inr (by simpa using hm))
      | succ m =>
        have hm_lt : m < Φ.nestings.length := Nat.lt_of_succ_lt_succ hk
        have hfin : (⟨m + 1, hk⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨m, hm_lt⟩ := rfl
        rw [hfin, SearchSequent.component_succ] at hm
        change ψ ∈ (⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩ : SearchSequent P S).component
          (Fin.succ ⟨m, hm_lt⟩)
        rw [SearchSequent.component_succ]
        exact hm
    · intro j
      rw [SearchSequent.addFormulas_succ]
      intro hkj
      cases k with
      | zero =>
        change ψ ∈ (⟨Φ.antecedent, Φ.root, _⟩ : SearchSequent P S).component 0
        rw [SearchSequent.component_zero]
        simpa using hm
      | succ m =>
        have hm_lt : m < Φ.nestings.length := Nat.lt_of_succ_lt_succ hk
        have hfin : (⟨m + 1, hk⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨m, hm_lt⟩ := rfl
        rw [hfin, SearchSequent.component_succ] at hm
        have hm_set : m < (Φ.nestings.set j.1
            ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
              (Φ.nestings.get j).label⟩).length := by simp [hm_lt]
        change ψ ∈ (⟨Φ.antecedent, Φ.root, _⟩ : SearchSequent P S).component (Fin.succ ⟨m, hm_set⟩)
        rw [SearchSequent.component_succ]
        simp only [List.get_eq_getElem, List.getElem_set] at hm ⊢
        classical
        split_ifs with heq
        · subst heq; exact Multiset.mem_add.mpr (Or.inr hm)
        · exact hm
  have happ : ∀ (s : S) (Δ : Multiset (Formula P S)) (π' : ℕ+)
      (hk₂ : k < (Φ.appendNesting s Δ π').nestings.length + 1),
      ψ ∈ (Φ.appendNesting s Δ π').component ⟨k, hk₂⟩ := by
    intro s Δ π'
    rw [SearchSequent.appendNesting_def]
    intro _
    cases k with
    | zero =>
      change ψ ∈ (⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩ :
        SearchSequent P S).component 0
      rw [SearchSequent.component_zero]
      simpa using hm
    | succ m =>
      have hm_lt : m < Φ.nestings.length := Nat.lt_of_succ_lt_succ hk
      have hfin : (⟨m + 1, hk⟩ : Fin (Φ.nestings.length + 1)) = Fin.succ ⟨m, hm_lt⟩ := rfl
      rw [hfin, SearchSequent.component_succ] at hm
      have hm_app : m < (Φ.nestings ++ [(⟨s, Δ, π'⟩ : Nesting P S)]).length := by
        simp [hm_lt, Nat.lt_succ_of_lt]
      change ψ ∈ (⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩ :
        SearchSequent P S).component (Fin.succ ⟨m, hm_app⟩)
      rw [SearchSequent.component_succ]
      simp only [List.get_eq_getElem, List.getElem_append_left hm_lt] at hm ⊢
      exact hm
  cases h with
  | orStep _ _ _ => exact hadd _ _ _
  | andLeftStep _ _ _ _ _ => exact hadd _ _ _
  | andRightStep _ _ _ _ _ => exact hadd _ _ _
  | diaStep _ _ _ _ => exact hadd _ _ _
  | diaStarStep _ _ _ => exact hadd _ _ _
  | boxStep _ _ _ => exact happ _ _ _ _
  | nestStep _ _ => exact happ _ _ _ _

theorem SearchStep.nesting_standpoint_eq {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ')
    {m : ℕ} (hm : m < Φ.nestings.length)
    (hm' : m < Φ'.nestings.length := Nat.lt_of_lt_of_le hm h.length_nestings_ge) :
    (Φ'.nestings[m]'hm').standpoint = (Φ.nestings[m]'hm).standpoint := by
  have hadd : ∀ (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S))
      (hm₂ : m < (Φ.addFormulas i Δ).nestings.length),
      ((Φ.addFormulas i Δ).nestings[m]'hm₂).standpoint = (Φ.nestings[m]'hm).standpoint := by
    intro i Δ
    refine Fin.cases ?_ ?_ i
    · intro _; rfl
    · intro j hm₂
      simp only [SearchSequent.addFormulas_succ, List.getElem_set]
      split_ifs with heq
      · subst heq; rfl
      · rfl
  have happ : ∀ (s : S) (Δ : Multiset (Formula P S)) (π' : ℕ+)
      (hm₂ : m < (Φ.appendNesting s Δ π').nestings.length),
      ((Φ.appendNesting s Δ π').nestings[m]'hm₂).standpoint = (Φ.nestings[m]'hm).standpoint := by
    intro s Δ π' hm₂
    simp only [SearchSequent.appendNesting_nestings, List.getElem_append_left hm]
  cases h with
  | orStep _ _ _ => exact hadd _ _ _
  | andLeftStep _ _ _ _ _ => exact hadd _ _ _
  | andRightStep _ _ _ _ _ => exact hadd _ _ _
  | diaStep _ _ _ _ => exact hadd _ _ _
  | diaStarStep _ _ _ => exact hadd _ _ _
  | boxStep _ _ _ => exact happ _ _ _ _
  | nestStep _ _ => exact happ _ _ _ _

theorem SearchStep.formulaCount_le {star : S} {c : ComponentColoring P S} {r : SearchRuleTag}
    {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ') :
    Φ'.formulaCount ≤ Φ.formulaCount + 2 := by
  have hsum_set : ∀ (ns : List (Nesting P S)) (k : ℕ) (hk : k < ns.length) (d : ℕ)
      (y : Nesting P S), y.formulas.card = ns[k].formulas.card + d →
      ((ns.set k y).map fun N ↦ N.formulas.card).sum =
        (ns.map fun N ↦ N.formulas.card).sum + d := by
    intro ns
    induction ns with
    | nil => intro _ hk; simp at hk
    | cons x xs ih =>
      intro k hk d y hy
      cases k with
      | zero => simp [hy]; omega
      | succ k =>
        have hrec := ih k (Nat.lt_of_succ_lt_succ hk) d y (by simpa using hy)
        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, hrec]; omega
  have hadd : ∀ (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S)),
      Δ.card ≤ 2 → (Φ.addFormulas i Δ).formulaCount ≤ Φ.formulaCount + 2 := by
    intro i Δ hΔ
    refine Fin.cases ?_ ?_ i
    · simp only [SearchSequent.formulaCount_def, SearchSequent.addFormulas_zero,
        Multiset.card_add]
      omega
    · intro j
      simp only [SearchSequent.formulaCount_def, SearchSequent.addFormulas_succ]
      have hset := hsum_set Φ.nestings j.1 j.2 Δ.card
        ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas, (Φ.nestings.get j).label⟩
        (by simp [List.get_eq_getElem, Nat.add_comm])
      omega
  cases h with
  | orStep _ _ _ => exact hadd _ _ (by simp)
  | andLeftStep _ _ _ _ _ => exact hadd _ _ (by simp)
  | andRightStep _ _ _ _ _ => exact hadd _ _ (by simp)
  | diaStep _ _ _ _ => exact hadd _ _ (by simp)
  | diaStarStep _ _ _ => exact hadd _ _ (by simp)
  | boxStep _ _ _ =>
    simp only [SearchSequent.formulaCount_def, SearchSequent.appendNesting_root,
      SearchSequent.appendNesting_nestings, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Multiset.card_singleton]
    omega
  | nestStep _ _ =>
    simp only [SearchSequent.formulaCount_def, SearchSequent.appendNesting_root,
      SearchSequent.appendNesting_nestings, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Multiset.card_zero]
    omega

end StepProperties

section SelectorSoundness
variable {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]

private lemma findSome_eq_some_iff {α β : Type*} {l : List α} {f : α → Option β} {b : β} :
    l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some y => intro h; cases h; exact ⟨x, List.mem_cons_self .., hx⟩
    | none => intro h; rcases ih h with ⟨a, ha, hfa⟩; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private lemma findSome_eq_none_iff {α β : Type*} {l : List α} {f : α → Option β} :
    l.findSome? f = none → ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro _ _ hm; cases hm
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some _ => intro h; cases h
    | none =>
      intro h a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hx
      · exact ih h a hmem

/-- Every candidate returned by `selectRawRule` satisfies `RawSearchRule.Valid`. -/
theorem selectRawRule_some_valid {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {Φ : SearchSequent P S}
    {cand : RawSearchRule P S Φ} (hsome : selectRawRule star sList uList Φ = some cand) :
    cand.Valid star := by
  dsimp only [selectRawRule] at hsome
  rcases hOr : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | c₁ <;>
    rw [hOr] at hsome
  · rcases hAnd : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | c₂ <;>
      rw [hAnd] at hsome
    · rcases hDia : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | c₃ <;>
        rw [hDia] at hsome
      · rcases hDiaS : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | c₄ <;>
          rw [hDiaS] at hsome
        · rcases hBox : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | c₅ <;>
            rw [hBox] at hsome
          · rcases findSome_eq_some_iff hsome with ⟨s, _, hs⟩
            split_ifs at hs with hall
            cases hs
            simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hall
            exact hall
          · cases hsome
            rcases findSome_eq_some_iff hBox with ⟨i, _, hi⟩
            rcases findSome_eq_some_iff hi with ⟨ψ, _, hψ⟩
            cases ψ with
            | box s a =>
              dsimp only at hψ
              split_ifs at hψ with hg
              cases hψ
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                List.mem_finRange, true_implies] at hg
              exact hg
            | _ => cases hψ
        · cases hsome
          rcases findSome_eq_some_iff hDiaS with ⟨i, _, hi⟩
          rcases findSome_eq_some_iff hi with ⟨ψ, _, hψ⟩
          cases ψ with
          | dia s a =>
            dsimp only at hψ
            split_ifs at hψ with hst hg
            cases hψ
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            exact hg
          | _ => cases hψ
      · cases hsome
        rcases findSome_eq_some_iff hDia with ⟨i, _, hi⟩
        rcases findSome_eq_some_iff hi with ⟨ψ, _, hψ⟩
        cases ψ with
        | dia s a =>
          dsimp only at hψ
          split_ifs at hψ with hmem
          rcases findSome_eq_some_iff hψ with ⟨j, _, hj⟩
          split_ifs at hj with hg
          cases hj
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            reachInGammaBool_eq_true_iff hnd hcov] at hg
          have hrel : ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
              s = star ∨ ReachInGamma Φ.antecedent star s := by
            rcases hg.1 with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          exact ⟨of_decide_eq_true hmem, hrel, hg.2⟩
        | _ => cases hψ
    · cases hsome
      rcases findSome_eq_some_iff hAnd with ⟨i, _, hi⟩
      rcases findSome_eq_some_iff hi with ⟨ψ, _, hψ⟩
      cases ψ with
      | and a b =>
        dsimp only at hψ
        split_ifs at hψ with hg
        cases hψ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        exact ⟨hg.1.1, hg.1.2, hg.2⟩
      | _ => cases hψ
  · cases hsome
    rcases findSome_eq_some_iff hOr with ⟨i, _, hi⟩
    rcases findSome_eq_some_iff hi with ⟨ψ, _, hψ⟩
    cases ψ with
    | or a b =>
      dsimp only at hψ
      split_ifs at hψ with hg
      cases hψ
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        at hg
      exact hg
    | _ => cases hψ

theorem nextSearchStep_some {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {c : ComponentColoring P S}
    {Φ Φ' : SearchSequent P S} {r : SearchRuleTag}
    (hnoclash : ¬ Φ.HasClash) (hsome : nextSearchStep star sList uList c Φ = some (r, Φ')) :
    SearchStep star c r Φ Φ' := by
  simp only [nextSearchStep, Option.map_eq_some_iff] at hsome
  rcases hsome with ⟨cand, hcand, happ⟩
  have hstep := (selectRawRule_some_valid hnd hcov hcand).toSearchStep hnoclash c
  rw [happ] at hstep
  exact hstep

theorem selectRawRule_none {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {Φ : SearchSequent P S}
    (hU : ∀ (i : Fin (Φ.nestings.length + 1)) (ψ : Formula P S), ψ ∈ Φ.component i → ψ ∈ uList)
    (hnoclash : ¬ Φ.HasClash) (hnone : selectRawRule star sList uList Φ = none) :
    Φ.IsSaturated star := by
  dsimp only [selectRawRule] at hnone
  rcases hOr : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | _ <;>
    rw [hOr] at hnone <;> try cases hnone
  rcases hAnd : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | _ <;>
    rw [hAnd] at hnone <;> try cases hnone
  rcases hDia : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | _ <;>
    rw [hDia] at hnone <;> try cases hnone
  rcases hDiaS : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | _ <;>
    rw [hDiaS] at hnone <;> try cases hnone
  rcases hBox : (List.finRange (Φ.nestings.length + 1)).findSome? _ with _ | _ <;>
    rw [hBox] at hnone <;> try cases hnone
  rw [SearchSequent.isSaturated_def]
  refine ⟨fun i p hp hnp ↦ hnoclash ⟨i, p, hp, hnp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b hm
    have hi := findSome_eq_none_iff hOr i (List.mem_finRange i)
    have hψ := findSome_eq_none_iff hi (.or a b) (hU i _ hm)
    by_contra hnot
    simp only [hm, hnot, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
      reduceCtorEq] at hψ
  · intro i a b hm
    have hi := findSome_eq_none_iff hAnd i (List.mem_finRange i)
    have hψ := findSome_eq_none_iff hi (.and a b) (hU i _ hm)
    by_contra hnot
    rw [not_or] at hnot
    simp only [hm, hnot.1, hnot.2, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
      reduceCtorEq] at hψ
  · intro i s a j hm hrel
    have hi := findSome_eq_none_iff hDia i (List.mem_finRange i)
    have hψ := findSome_eq_none_iff hi (.dia s a) (hU i _ hm)
    simp only [hm, decide_true, ↓reduceIte] at hψ
    have hj := findSome_eq_none_iff hψ j (List.mem_finRange j)
    by_contra hnot
    have hrb : (reachInGammaBool sList Φ.antecedent (Φ.nestings.get j).standpoint s ||
        decide (s = star) || reachInGammaBool sList Φ.antecedent star s) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, reachInGammaBool_eq_true_iff hnd hcov]
      tauto
    simp only [hrb, hnot, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
      reduceCtorEq] at hj
  · intro i a hm
    have hi := findSome_eq_none_iff hDiaS i (List.mem_finRange i)
    have hψ := findSome_eq_none_iff hi (.dia star a) (hU i _ hm)
    by_contra hnot
    simp only [↓reduceDIte, hm, hnot, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
      reduceCtorEq] at hψ
  · intro i s a hm
    have hi := findSome_eq_none_iff hBox i (List.mem_finRange i)
    have hψ := findSome_eq_none_iff hi (.box s a) (hU i _ hm)
    by_contra hnot
    push Not at hnot
    have hall : (List.finRange Φ.nestings.length).all
        (fun j ↦ decide ((Φ.nestings.get j).standpoint = s →
          a ∉ (Φ.nestings.get j).formulas)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
      exact hnot
    simp only [hm, decide_true, hall, Bool.and_self, ↓reduceIte, reduceCtorEq] at hψ
  · intro s
    have hs := findSome_eq_none_iff hnone s (hcov s)
    by_contra hnot
    push Not at hnot
    have hall : (List.finRange Φ.nestings.length).all
        (fun j ↦ decide ((Φ.nestings.get j).standpoint ≠ s)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
      exact hnot
    simp only [hall, ↓reduceIte, reduceCtorEq] at hs

theorem nextSearchStep_congr_of_agree {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)}
    {c₁ c₂ : ComponentColoring P S} {Φ : SearchSequent P S}
    (hagree : ∀ (i : Fin (Φ.nestings.length + 1)) (a b : Formula P S),
      Formula.and a b ∈ Φ.component i → a ∉ Φ.component i → b ∉ Φ.component i →
        c₁ i.1 (.and a b) = c₂ i.1 (.and a b)) :
    nextSearchStep star sList uList c₁ Φ = nextSearchStep star sList uList c₂ Φ := by
  simp only [nextSearchStep]
  cases hsel : selectRawRule star sList uList Φ with
  | none => rfl
  | some cand =>
    have hv := selectRawRule_some_valid hnd hcov hsel
    cases cand with
    | andCand i φ ψ =>
      simp only [Option.map_some, RawSearchRule.apply, hagree i φ ψ hv.1 hv.2.1 hv.2.2]
    | orCand _ _ _ | diaCand _ _ _ _ | diaStarCand _ _ | boxCand _ _ _ | nestCand _ => rfl

end SelectorSoundness

end Papers.arxiv_2205_02749
