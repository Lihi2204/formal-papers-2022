module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Group.HyperbolicCentralizers
public import PaperLib.GroupTheory.Equations.DiophantineProblem
public import PaperLib.GroupTheory.SubgroupGrowth.VerbalEllipticity
public import Papers.arxiv_2204_13946.Preliminaries

import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

/-!
# Positive-Existential Definability Lemmas for Subgroup Indices and Hyperbolic Groups

Formalizes the positive-existential (PE) definability preliminaries of Section 7 of
`main__1_.tex`, culminating in PE-definability of finite-index
subgroups of virtually polycyclic groups (via Segal's verbal ellipticity pillar), cyclic subgroups
with virtually infinite cyclic centralizers, and exponent-sum equality/cross-equality relations
`R_s` and `R_{s, t}` in `(G, ab)`.

## Main declarations

- **PE-definability algebra**: `wordOfElem`, `isPEDefinableIn_univ`,
  `isPEDefinableIn_singleton`, `isPEDefinableIn_iUnion_fin`,
  `isPEDefinableIn_iInter_fin`, `isPEDefinableIn_exists_tail`,
  `isPEDefinableIn_preimage_fin`, `isPEDefinableIn_leftMul`,
  `Set.IsPEDefinableIn.fin_prod_set`, `isPEDefinableIn_zpowers_of_isOfFinOrder`.
- **Finite-index subgroup closure (`\label{l: f_i_interpret}`)**:
  `isPEDefinableIn_of_finiteRelIndex`.
- **Virtually polycyclic finite-index subgroups (`\label{l: fi_PE}`)**:
  `isPEDefinableIn_of_isVirtuallyPolycyclic_finiteIndex`.
- **Powers of elements with virtually `ℤ` centralizer (`\label{l: PE-interpret_powers}`)**:
  `isVirtuallyPolycyclic_of_isVirtuallyCyclic`,
  `finiteIndex_zpowers_subgroupOf_centralizer`,
  `isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer`.
- **Exponent-sum relations (`\label{l: R1_R2}`, `\label{l: PE-define_relation}`)**:
  `isPEDefinableIn_rel_eq_hom_of_generators`,
  `isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic`,
  `isPEDefinableIn_rel_cross_hom_of_zpowers`,
  `isPEDefinableIn_rel_cross_hom_of_isWordHyperbolic`.

## Source correspondence

- `main__1_.tex`:
  - `\label{def:ap}`: `Group.IsAbelianPrimitive`,
    `Group.isAbelianPrimitive_iff_exists_hom_int` (from `Preliminaries.lean`).
  - `\label{l: f_i_interpret}`: `isPEDefinableIn_of_finiteRelIndex`.
  - `\label{l: fi_PE}`: `isPEDefinableIn_of_isVirtuallyPolycyclic_finiteIndex`.
  - `\label{l: PE-interpret_powers}`:
    `isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer`.
  - `\label{l: R1_R2}`: `isPEDefinableIn_rel_eq_hom_of_generators`,
    `isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic`.
  - `\label{l: PE-define_relation}`: `isPEDefinableIn_rel_cross_hom_of_zpowers`,
    `isPEDefinableIn_rel_cross_hom_of_isWordHyperbolic`.

## Formalization notes

None. Note that `\label{l: R1_R2}` in the source text assumes in its proof that generators in
`S \ {s}` lie in `ker |·|_s`; we formalize both that exact generator-aligned statement
(`isPEDefinableIn_rel_eq_hom_of_generators`) and an unconditional word-hyperbolic version
(`isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic`) that avoids any alignment assumption on `P`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13946.HyperbolicPE

open Papers.arxiv_2204_13946

section PEHelpers

/-- Noncomputable group word over generator constants representing a fixed element `g : G`. -/
noncomputable def wordOfElem {G ι : Type*} [Group G] (P : Group.Generators G ι) (g : G) :
    GroupEqWord ι :=
  FreeGroup.map Sum.inl (P.lift_surjective g).choose

/-- Evaluating `wordOfElem P g` under any valuation `σ` yields `g`. -/
@[simp]
theorem eval_wordOfElem {G ι : Type*} [Group G] (P : Group.Generators G ι) (σ : ℕ → G)
    (g : G) : GroupEqWord.eval P σ (wordOfElem P g) = g := by
  have hspec := (P.lift_surjective g).choose_spec
  rw [GroupEqWord.eval_def, wordOfElem]
  change ((FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map Sum.inl))
      (P.lift_surjective g).choose = g
  have hhom : (FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map Sum.inl) =
      FreeGroup.lift P.val := by
    apply FreeGroup.ext_hom; intro a; simp [FreeGroup.map.of]
  rw [hhom]
  exact hspec

/-- The universal set `Set.univ : Set (Fin m → G)` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_univ {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (m : ℕ) : Set.IsPEDefinableIn P R m Set.univ := by
  refine ⟨[⟨[], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_univ, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self,
    true_iff]
  exact ⟨fun v ↦ if hv : v < m then a ⟨v, hv⟩ else 1, ⟨fun i ↦ by simp [i.2], trivial⟩⟩

/-- A singleton equality `{a : Fin 1 → G | a 0 = g}` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_singleton {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (g : G) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 = g} := by
  classical
  refine ⟨[⟨[FreeGroup.of (.inr 0) * (wordOfElem P g)⁻¹], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
    eval_wordOfElem]
  constructor
  · intro ha
    refine ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, ?_⟩
    rw [ha, mul_inv_cancel]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    rw [h0] at hEq
    exact eq_of_mul_inv_eq_one hEq

/-- Indexed finite unions over `Fin n` of PE-definable sets are PE-definable. -/
theorem isPEDefinableIn_iUnion_fin {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {m n : ℕ} (S : Fin n → Set (Fin m → G))
    (hS : ∀ i : Fin n, Set.IsPEDefinableIn P R m (S i)) :
    Set.IsPEDefinableIn P R m (⋃ i : Fin n, S i) := by
  induction n with
  | zero =>
    refine ⟨[], fun a ↦ ?_⟩
    simp
  | succ k ih =>
    have hprev := ih (fun i : Fin k ↦ S i.castSucc) (fun i ↦ hS i.castSucc)
    have hlast := hS ⟨k, Nat.lt_succ_self k⟩
    have hunion : (⋃ i : Fin (k + 1), S i) =
        (⋃ i : Fin k, S i.castSucc) ∪ S ⟨k, Nat.lt_succ_self k⟩ := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
      rfl
    rw [hunion]
    exact hprev.union hlast

/-- Indexed finite intersections over `Fin n` of PE-definable sets are PE-definable. -/
theorem isPEDefinableIn_iInter_fin {G ι : Type*} [Group G] [Primcodable ι]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {m n : ℕ} (S : Fin n → Set (Fin m → G))
    (hS : ∀ i : Fin n, Set.IsPEDefinableIn P R m (S i)) :
    Set.IsPEDefinableIn P R m (⋂ i : Fin n, S i) := by
  induction n with
  | zero =>
    refine (isPEDefinableIn_univ P R m).congr ?_
    ext a; simp
  | succ k ih =>
    have hprev := ih (fun i : Fin k ↦ S i.castSucc) (fun i ↦ hS i.castSucc)
    have hlast := hS ⟨k, Nat.lt_succ_self k⟩
    have hinter : (⋂ i : Fin (k + 1), S i) =
        (⋂ i : Fin k, S i.castSucc) ∩ S ⟨k, Nat.lt_succ_self k⟩ := by
      ext a
      simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ']
      rfl
    rw [hinter]
    exact hprev.inter hlast

/-- Existential projection of the trailing `k` coordinates preserves PE-definability. -/
theorem isPEDefinableIn_exists_tail {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {m k : ℕ} {S : Set (Fin (m + k) → G)}
    (hS : Set.IsPEDefinableIn P R (m + k) S) :
    Set.IsPEDefinableIn P R m {a : Fin m → G | ∃ b : Fin k → G, Fin.append a b ∈ S} := by
  obtain ⟨Φ, hΦ⟩ := hS
  refine ⟨Φ, fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hΦ]
  constructor
  · rintro ⟨b, σ, hσ, hsat⟩
    refine ⟨σ, fun i ↦ ?_, hsat⟩
    have hi := hσ (Fin.castAdd k i)
    simpa [Fin.append_left] using hi
  · rintro ⟨σ, hσ, hsat⟩
    refine ⟨fun j : Fin k ↦ σ (m + j.1), σ, fun p ↦ ?_, hsat⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simpa [Fin.append_left] using hσ i
    · simp [Fin.append_right]

/-- Reindexing coordinates along any map `α : Fin m → Fin n` preserves PE-definability. -/
theorem isPEDefinableIn_preimage_fin {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {m n : ℕ} {S : Set (Fin m → G)}
    (hS : Set.IsPEDefinableIn P R m S) (α : Fin m → Fin n) :
    Set.IsPEDefinableIn P R n {a : Fin n → G | (fun i : Fin m ↦ a (α i)) ∈ S} := by
  obtain ⟨Φ, hΦ⟩ := hS
  let f : ℕ → ℕ := fun v ↦ if hv : v < m then (α ⟨v, hv⟩).1 else v + n
  refine ⟨Φ.renameVars f, fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hΦ, GroupEqFormula.satisfies_renameVars]
  constructor
  · rintro ⟨σ, hσ, hsat⟩
    refine ⟨fun v ↦ if hv : v < n then a ⟨v, hv⟩ else σ (v - n), fun j ↦ ?_, ?_⟩
    · simp [j.2]
    · have hcomp : (fun v ↦ if hv : v < n then a ⟨v, hv⟩ else σ (v - n)) ∘ f = σ := by
        ext v
        dsimp only [Function.comp_apply, f]
        by_cases hv : v < m
        · have hlt : (α ⟨v, hv⟩).1 < n := (α ⟨v, hv⟩).2
          simp only [hv, ↓reduceDIte, hlt]
          exact (hσ ⟨v, hv⟩).symm
        · have hge : ¬ (v + n < n) := by omega
          simp [hv, hge]
      rwa [hcomp]
  · rintro ⟨σ', hσ', hsat⟩
    refine ⟨σ' ∘ f, fun i ↦ ?_, hsat⟩
    simp only [Function.comp_apply, f, i.2, ↓reduceDIte]
    exact hσ' (α i)

/-- Preimage under left-multiplication by a constant `k : G` preserves PE-definability of unary
sets (so left cosets `k * H` of a PE-definable subgroup `H` are PE-definable). -/
theorem isPEDefinableIn_leftMul {G ι : Type*} [Group G] {P : Group.Generators G ι}
    {R : List (RelSpec G)} {S : Set (Fin 1 → G)}
    (hS : Set.IsPEDefinableIn P R 1 S) (k : G) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | (fun _ : Fin 1 ↦ k⁻¹ * a 0) ∈ S} := by
  classical
  obtain ⟨Φ, hΦ⟩ := hS
  let wk := wordOfElem P k
  let f : ℕ → ℕ := fun v ↦ v + 1
  let eqLeft : GroupEqWord ι := FreeGroup.of (.inr 0) * (wk * FreeGroup.of (.inr 1))⁻¹
  refine ⟨Φ.renameVars f |>.map fun c ↦ ⟨eqLeft :: c.eqs, c.atoms⟩, fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hΦ, GroupEqFormula.satisfies_def, List.mem_map,
    GroupEqFormula.renameVars_def, exists_exists_and_eq_and]
  constructor
  · rintro ⟨σ, hσ, c, hc, hsat⟩
    have hσ0 : σ 0 = k⁻¹ * a 0 := by simpa using hσ 0
    let σ' : ℕ → G := fun v ↦ match v with | 0 => a 0 | v + 1 => σ v
    have hcomp : σ' ∘ f = σ := funext fun _ ↦ rfl
    refine ⟨σ', fun i ↦ by fin_cases i; rfl, c, hc, fun w hw ↦ ?_, fun at' hat ↦ ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · simp only [eqLeft, wk, GroupEqWord.eval_mul, GroupEqWord.eval_inv,
          GroupEqWord.eval_of_inr, eval_wordOfElem, σ']
        rw [hσ0]
        simp
      · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
        simpa [GroupEqWord.eval_renameVars, hcomp] using hsat.1 w₀ hw₀
    · obtain ⟨at₀, hat₀, rfl⟩ := List.mem_map.mp hat
      simpa [GroupRelAtom.satisfies_renameVars, hcomp] using hsat.2 at₀ hat₀
  · rintro ⟨σ', hσ', c, hc, heqs, hatoms⟩
    have heq0 := heqs eqLeft List.mem_cons_self
    simp only [eqLeft, wk, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
      eval_wordOfElem] at heq0
    have h0 : σ' 0 = a 0 := by simpa using hσ' 0
    have hmul : a 0 = k * σ' 1 := by rw [← h0]; exact eq_of_mul_inv_eq_one heq0
    have h1 : σ' 1 = k⁻¹ * a 0 := eq_inv_mul_of_mul_eq hmul.symm
    refine ⟨σ' ∘ f, fun i ↦ by fin_cases i; exact h1, c, hc, fun w hw ↦ ?_, fun at' hat ↦ ?_⟩
    · simpa [GroupEqWord.eval_renameVars, f] using
        heqs (GroupEqWord.renameVars f w) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
    · simpa [GroupRelAtom.satisfies_renameVars, f] using
        hatoms (GroupRelAtom.renameVars f at') (List.mem_map.mpr ⟨at', hat, rfl⟩)

/-- Binary product relation `{a : Fin 3 → G | a 0 * a 1 = a 2}` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_mul_rel {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 3 {a : Fin 3 → G | a 0 * a 1 = a 2} := by
  refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
    fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
  constructor
  · intro h
    refine ⟨fun v ↦ match v with | 0 => a 0 | 1 => a 1 | _ => a 2, fun i ↦ by fin_cases i <;> rfl,
      ?_⟩
    simp [h]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := by simpa using hσ 0
    have h1 : σ 1 = a 1 := by simpa using hσ 1
    have h2 : σ 2 = a 2 := by simpa using hσ 2
    rw [h0, h1, h2] at hEq
    exact eq_of_mul_inv_eq_one hEq

/-- Binary equality relation `{a : Fin 2 → G | a 0 = a 1}` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_eq_rel {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 2 {a : Fin 2 → G | a 0 = a 1} := by
  refine ⟨[⟨[FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
  constructor
  · intro h
    refine ⟨fun v ↦ match v with | 0 => a 0 | _ => a 1, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    simp [h]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := by simpa using hσ 0
    have h1 : σ 1 = a 1 := by simpa using hσ 1
    rw [h0, h1] at hEq
    exact eq_of_mul_inv_eq_one hEq

/-- Product of two PE-definable subsets of `G` is PE-definable. -/
theorem isPEDefinableIn_mul_set {G ι : Type*} [Group G] [Primcodable ι]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {D₁ D₂ : Set G}
    (h₁ : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ D₁})
    (h₂ : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ D₂}) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | ∃ x ∈ D₁, ∃ y ∈ D₂, a 0 = x * y} := by
  let hD1 : Set.IsPEDefinableIn P R (1 + 2) {b : Fin 3 → G | b 1 ∈ D₁} :=
    isPEDefinableIn_preimage_fin h₁ (fun _ ↦ 1)
  let hD2 : Set.IsPEDefinableIn P R (1 + 2) {b : Fin 3 → G | b 2 ∈ D₂} :=
    isPEDefinableIn_preimage_fin h₂ (fun _ ↦ 2)
  let hmul : Set.IsPEDefinableIn P R (1 + 2) {b : Fin 3 → G | b 1 * b 2 = b 0} :=
    isPEDefinableIn_preimage_fin (isPEDefinableIn_mul_rel P R) ![1, 2, 0]
  have hinter := (hD1.inter hD2).inter hmul
  refine (isPEDefinableIn_exists_tail hinter).congr ?_
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨b, ⟨⟨hb1, hb2⟩, hbmul⟩⟩
    exact ⟨b 0, hb1, b 1, hb2, hbmul.symm⟩
  · rintro ⟨x, hx, y, hy, ha⟩
    exact ⟨![x, y], ⟨⟨hx, hy⟩, ha.symm⟩⟩

/-- Finite ordered product `{a : Fin 1 → G | ∃ y : Fin k → G, (∀ i, y i ∈ D i) ∧
a 0 = (List.ofFn y).prod}` of PE-definable sets is PE-definable. -/
theorem isPEDefinableIn_fin_prod_set {G ι : Type*} [Group G] [Primcodable ι]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {k : ℕ} (D : Fin k → Set G)
    (hD : ∀ i : Fin k, Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ D i}) :
    Set.IsPEDefinableIn P R 1
      {a : Fin 1 → G | ∃ y : Fin k → G, (∀ i : Fin k, y i ∈ D i) ∧ a 0 = (List.ofFn y).prod} := by
  induction k with
  | zero =>
    refine (isPEDefinableIn_singleton P R (1 : G)).congr ?_
    ext a
    simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and, List.ofFn_zero, List.prod_nil,
      exists_const]
  | succ k ih =>
    have hhead := hD 0
    let T : Set G := {x : G | ∃ y : Fin k → G, (∀ i : Fin k, y i ∈ D i.succ) ∧
      x = (List.ofFn y).prod}
    have htail : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ T} :=
      ih (fun i : Fin k ↦ D i.succ) (fun i ↦ hD i.succ)
    refine (isPEDefinableIn_mul_set hhead htail).congr ?_
    ext a
    simp only [Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨x, hx, y, ⟨z, hz, hyz⟩, ha⟩
      refine ⟨Fin.cons x z, Fin.cases hx hz, ?_⟩
      simpa [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hyz] using ha
    · rintro ⟨y, hy, ha⟩
      refine ⟨y 0, hy 0, (List.ofFn (Fin.tail y)).prod, ⟨Fin.tail y, fun i ↦ hy i.succ, rfl⟩, ?_⟩
      rw [List.ofFn_succ] at ha
      exact ha

/-- The abelianisation-equality atom `Abelianization.of (a 0) = Abelianization.of (a 1)` is
PE-definable in `(P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_abelianPred {G ι : Type*} [Group G] (P : Group.Generators G ι) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {a : Fin 2 → G | Group.Abelianization.of (a 0) = Group.Abelianization.of (a 1)} := by
  refine ⟨[⟨[], [⟨0, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)]⟩]⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_eq,
    true_and, GroupRelAtom.satisfies_def, abelianPredSpec_def, List.getElem?_cons_zero,
    List.length_cons, List.length_nil, exists_true_left, Fin.isValue, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr]
  constructor
  · intro h
    refine ⟨fun v ↦ match v with | 0 => a 0 | _ => a 1, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    exact h
  · rintro ⟨σ, hσ, hEq⟩
    rw [← hσ 0, ← hσ 1]
    exact hEq

/-- If `S : Set G` is PE-definable in `(P, abelianPredSpec G)`, then its saturation under
abelianisation equality `{a : Fin 1 → G | ∃ y ∈ S, Abelianization.of (a 0) = Abelianization.of y}`
is also PE-definable in `(P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_ab_eq_of_mem_set {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) {S : Set G}
    (hS : Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ S}) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | ∃ y ∈ S, Group.Abelianization.of (a 0) = Group.Abelianization.of y} := by
  let h1 : Set.IsPEDefinableIn P (abelianPredSpec G) (1 + 1) {b : Fin 2 → G | b 1 ∈ S} :=
    isPEDefinableIn_preimage_fin hS (fun _ ↦ 1)
  let h2 := isPEDefinableIn_abelianPred P
  exact (isPEDefinableIn_exists_tail (h1.inter h2)).congr <| by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨b 0, hb, hab⟩, fun ⟨y, hy, hay⟩ ↦ ⟨fun _ ↦ y, hy, hay⟩⟩

/-- Every cyclic subgroup generated by a finite-order element `g : G` is PE-definable in `(P, R)`
as a finite disjunction of powers `g ^ k`. -/
theorem isPEDefinableIn_zpowers_of_isOfFinOrder {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (R : List (RelSpec G)) {g : G} (hg : IsOfFinOrder g) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers g} := by
  have hord : 0 < orderOf g := orderOf_pos_iff.mpr hg
  refine (isPEDefinableIn_iUnion_fin (fun k : Fin (orderOf g) ↦
    {a : Fin 1 → G | a 0 = g ^ (k : ℕ)}) fun k ↦
      isPEDefinableIn_singleton P R (g ^ (k : ℕ))).congr ?_
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simpa using hk.symm⟩
  · rintro ⟨m, hm⟩
    have hm_nn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by omega)
    have hm_lt : (m % (orderOf g : ℤ)).toNat < orderOf g :=
      (Int.toNat_lt hm_nn).mpr (Int.emod_lt_of_pos m (by omega))
    refine ⟨⟨(m % (orderOf g : ℤ)).toNat, hm_lt⟩, ?_⟩
    dsimp only
    have hm_eq : g ^ (m % (orderOf g : ℤ)) = a 0 := by
      rw [← hm]
      calc g ^ (m % (orderOf g : ℤ))
          = (g ^ ((orderOf g : ℤ) * (m / (orderOf g : ℤ)))) * g ^ (m % (orderOf g : ℤ)) := by
              rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        _ = g ^ ((orderOf g : ℤ) * (m / (orderOf g : ℤ)) + m % (orderOf g : ℤ)) :=
            (zpow_add _ _ _).symm
        _ = g ^ m := by rw [Int.mul_ediv_add_emod]
    rw [← zpow_natCast, Int.toNat_of_nonneg hm_nn, hm_eq]

end PEHelpers

/-! ### Section 7.1: Subgroup Indices, Verbal Ellipticity, Centralizers, and Exponent-Sums -/

section Section7PE

/-- **Finite-Index Subgroup PE-Definability Closure (`\label{l: f_i_interpret}`)**: if
`H ≤ K ≤ G`, `H` has finite index in `K`, and `H` is PE-definable in `(G, P, R)`, then `K` is
PE-definable in `(G, P, R)`. -/
theorem isPEDefinableIn_of_finiteRelIndex {G ι : Type*} [Group G]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {H K : Subgroup G}
    (hH : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ (H : Set G)})
    (hHK : H ≤ K) (hfi : (H.subgroupOf K).FiniteIndex) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ (K : Set G)} := by
  have : (H.subgroupOf K).FiniteIndex := hfi
  have hfinQ : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K ⧸ H.subgroupOf K)
  let rep : Fin n → G := fun i ↦ (Quotient.out (e.symm i) : K).1
  refine (isPEDefinableIn_iUnion_fin (fun i : Fin n ↦
    {a : Fin 1 → G | (fun _ : Fin 1 ↦ (rep i)⁻¹ * a 0) ∈
      {b : Fin 1 → G | b 0 ∈ (H : Set G)}}) fun i ↦ isPEDefinableIn_leftMul hH (rep i)).congr ?_
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨i, hi⟩
    have hrepK : rep i ∈ K := (Quotient.out (e.symm i) : K).2
    have hmul : rep i * ((rep i)⁻¹ * a 0) ∈ K := K.mul_mem hrepK (hHK hi)
    simpa [mul_assoc] using hmul
  · intro haK
    let q : K ⧸ H.subgroupOf K := QuotientGroup.mk ⟨a 0, haK⟩
    refine ⟨e q, ?_⟩
    have hq : QuotientGroup.mk (s := H.subgroupOf K) (Quotient.out (e.symm (e q))) = q := by
      rw [Equiv.symm_apply_apply]
      exact Quotient.out_eq q
    have hmem : (Quotient.out (e.symm (e q)))⁻¹ * ⟨a 0, haK⟩ ∈ H.subgroupOf K :=
      QuotientGroup.eq.mp hq
    simpa [rep, Subgroup.mem_subgroupOf] using hmem

/-- **Finite-Index Subgroups of Virtually Polycyclic Groups (`\label{l: fi_PE}`)**: every
finite-index subgroup `H` of a virtually polycyclic group `G` is PE-definable in `(G, P, R)`. -/
theorem isPEDefinableIn_of_isVirtuallyPolycyclic_finiteIndex {G ι : Type*} [Group G]
    [Group.IsVirtuallyPolycyclic G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (H : Subgroup G) [H.FiniteIndex] :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ (H : Set G)} := by
  obtain ⟨hKH, hKfi, N, hN⟩ := Group.exists_finiteIndex_pow_width_le_subgroup H
  let s : ℕ := H.normalCore.index
  let K : Subgroup G := Group.verbalSubgroup G {FreeGroup.exponentWord s}
  have hK_def : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ (K : Set G)} := by
    let powWord : Fin N → GroupEqWord ι := fun i ↦ FreeGroup.of (.inr (i.1 + 1)) ^ s
    let prodWord : GroupEqWord ι := (List.ofFn powWord).prod
    have heval_prod (σ : ℕ → G) :
        GroupEqWord.eval P σ prodWord = (List.ofFn fun i : Fin N ↦ σ (i.1 + 1) ^ s).prod := by
      dsimp only [prodWord]
      rw [GroupEqWord.eval_def, map_list_prod, List.map_ofFn]
      congr 1
      refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
      simp [powWord]
    refine ⟨[⟨[FreeGroup.of (.inr 0) * prodWord⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, GroupEqFormula.satisfies_def,
      List.mem_singleton, exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv,
      GroupEqWord.eval_of_inr, heval_prod]
    rw [show a 0 ∈ K ↔ ∃ y : Fin N → G, a 0 = (List.ofFn fun i ↦ y i ^ s).prod from hN (a 0)]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun v ↦ match v with | 0 => a 0 | i + 1 => if hi : i < N then y ⟨i, hi⟩ else 1,
        fun i ↦ by fin_cases i; rfl, ?_⟩
      have hlist : (List.ofFn fun i : Fin N ↦
          (if hi : i.1 < N then y ⟨i.1, hi⟩ else 1) ^ s) =
          List.ofFn fun i : Fin N ↦ y i ^ s :=
        List.ofFn_inj.mpr (funext fun i ↦ by simp [i.2])
      rw [hlist, ← hy, mul_inv_cancel]
    · rintro ⟨σ, hσ, hEq⟩
      refine ⟨fun i : Fin N ↦ σ (i.1 + 1), ?_⟩
      have h0 : σ 0 = a 0 := by simpa using hσ 0
      rw [h0] at hEq
      exact eq_of_mul_inv_eq_one hEq
  have hKfi' : K.FiniteIndex := hKfi
  have hKsub_fi : (K.subgroupOf H).FiniteIndex := inferInstance
  exact isPEDefinableIn_of_finiteRelIndex hK_def hKH hKsub_fi

/-- Every virtually cyclic group is virtually polycyclic. -/
theorem isVirtuallyPolycyclic_of_isVirtuallyCyclic {V : Type*} [Group V]
    [Group.IsVirtuallyCyclic V] : Group.IsVirtuallyPolycyclic V := by
  obtain ⟨C, hC_cyc, hC_fi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex V
  exact ⟨⟨C, hC_fi, Group.instIsPolycyclicOfIsCyclic⟩⟩

private lemma finiteIndex_zpowers_of_isInfinite_cyclic {Z : Type*} [Group Z] [IsCyclic Z]
    (hZ_inf : Infinite Z) {L : Subgroup Z} (hL_ne : L ≠ ⊥) : L.FiniteIndex := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Z)
  have hz_inf : ¬ IsOfFinOrder z := fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hsurj : Function.Surjective (fun i : Fin n ↦ z ^ (i : ℕ)) := fun x ↦ by
      obtain ⟨k, rfl⟩ := hz x
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      refine ⟨⟨(k % (n : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos k (by omega))⟩, ?_⟩
      change z ^ (k % (n : ℤ)).toNat = z ^ k
      conv_rhs => rw [← Int.mul_ediv_add_emod k n, zpow_add, zpow_mul, zpow_natCast, hpow,
        one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    exact (not_finite_iff_infinite.mpr hZ_inf) (Finite.of_surjective _ hsurj)
  have hmem : ∃ m : ℕ, 0 < m ∧ z ^ (m : ℤ) ∈ L := by
    have hex : ∃ y ∈ L, y ≠ 1 := by
      by_contra! h
      exact hL_ne (eq_bot_iff.mpr fun y hy ↦ h y hy)
    obtain ⟨y, hyL, hy1⟩ := hex
    obtain ⟨k, rfl⟩ := hz y
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · refine ⟨(-k).toNat, by omega, ?_⟩
      have hinv : (z ^ k)⁻¹ ∈ L := L.inv_mem hyL
      rw [← zpow_neg] at hinv
      rwa [Int.toNat_of_nonneg (by omega)]
    · exact False.elim (hy1 (zpow_zero z))
    · refine ⟨k.toNat, by omega, ?_⟩
      rwa [Int.toNat_of_nonneg (by omega)]
  obtain ⟨m, hm_pos, hm_mem⟩ := hmem
  have hsurj : Function.Surjective (fun i : Fin m ↦ QuotientGroup.mk (s := L) (z ^ (i : ℕ))) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, rfl⟩ := hz x
    have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
    refine ⟨⟨(k % (m : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos k (by omega))⟩, ?_⟩
    apply QuotientGroup.eq.mpr
    have hdiv : (z ^ (k % (m : ℤ)).toNat)⁻¹ * z ^ k = (z ^ (m : ℤ)) ^ (k / (m : ℤ)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_neg, ← zpow_add, ← zpow_mul]
      congr 1
      have h := Int.mul_ediv_add_emod k m
      omega
    rw [hdiv]
    exact L.zpow_mem hm_mem _
  have : Finite (Z ⧸ L) := Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- If `g : G` has infinite order and `Subgroup.centralizer ({g} : Set G)` is virtually cyclic,
then `⟨g⟩` has finite index in `Subgroup.centralizer ({g} : Set G)`. -/
theorem finiteIndex_zpowers_subgroupOf_centralizer {G : Type*} [Group G] (g : G)
    (hg : ¬ IsOfFinOrder g) [Group.IsVirtuallyCyclic (Subgroup.centralizer ({g} : Set G))] :
    ((Subgroup.zpowers g).subgroupOf (Subgroup.centralizer ({g} : Set G))).FiniteIndex := by
  let C := Subgroup.centralizer ({g} : Set G)
  let L : Subgroup C := (Subgroup.zpowers g).subgroupOf C
  obtain ⟨Z, hZ_cyc, hZ_fi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex C
  have hgC : g ∈ C := Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx; subst hx; rfl
  have hL_inf : Infinite L := by
    refine Infinite.of_injective (fun n : ℤ ↦ ⟨⟨g ^ n, C.zpow_mem hgC n⟩,
      Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩)⟩) fun a b hab ↦ ?_
    have hcoe : g ^ a = g ^ b := congrArg (fun u : L ↦ (u.1 : G)) hab
    by_contra hne
    have hpow1 : g ^ (a - b) = 1 := by rw [zpow_sub, hcoe, mul_inv_cancel]
    have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hpow_nat : g ^ (a - b).natAbs = 1 := by
      cases Int.natAbs_eq (a - b) with
      | inl h =>
        rw [← zpow_natCast, ← h]
        exact hpow1
      | inr h =>
        have h' : g ^ (-(a - b).natAbs : ℤ) = 1 := by simpa [← h] using hpow1
        rw [zpow_neg, zpow_natCast, inv_eq_one] at h'
        exact h'
    exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨(a - b).natAbs, hpos, hpow_nat⟩)
  have hC_inf : Infinite C := Infinite.of_injective L.subtype L.subtype_injective
  have hZ_inf : Infinite Z := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact (not_finite_iff_infinite.mpr hC_inf)
      ((Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨hnot, hZ_fi⟩)
  have hZL_ne : Z.subgroupOf L ≠ ⊥ := by
    intro hbot
    have hsub_fin : Finite (Z.subgroupOf L) := by rw [hbot]; infer_instance
    have hfi_ZL : (Z.subgroupOf L).FiniteIndex := inferInstance
    exact (not_finite_iff_infinite.mpr hL_inf)
      ((Subgroup.finite_iff_finite_and_finiteIndex _).mpr ⟨hsub_fin, hfi_ZL⟩)
  have hLZ_ne : L.subgroupOf Z ≠ ⊥ := by
    intro hbot
    apply hZL_ne
    rw [eq_bot_iff]
    rintro ⟨u, huL⟩ huZ
    have hu_mem : (⟨u, huZ⟩ : Z) ∈ L.subgroupOf Z := huL
    rw [hbot, Subgroup.mem_bot] at hu_mem
    exact Subtype.ext (congrArg (Subtype.val : Z → C) hu_mem)
  have hLZ_fi : (L.subgroupOf Z).FiniteIndex :=
    finiteIndex_zpowers_of_isInfinite_cyclic hZ_inf hLZ_ne
  have hZL_map_fi : (Z ⊓ L).FiniteIndex := by
    have hmap : (L.subgroupOf Z).map Z.subtype = Z ⊓ L := by
      ext x
      simp [and_comm]
    rw [← hmap]
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hLZ_fi.index_ne_zero hZ_fi.index_ne_zero
  exact @Subgroup.finiteIndex_of_le _ _ (Z ⊓ L) L hZL_map_fi inf_le_right

/-- **PE-Definability of Infinite Cyclic Subgroups (`\label{l: PE-interpret_powers}`)**: if `g : G`
has infinite order and its centralizer `C_G(g)` is virtually cyclic, then `Subgroup.zpowers g` is
PE-definable in `(G, P, R)`. -/
theorem isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (R : List (RelSpec G)) (g : G) (hg : ¬ IsOfFinOrder g)
    (hC : Group.IsVirtuallyCyclic (Subgroup.centralizer ({g} : Set G))) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers g} := by
  classical
  let C := Subgroup.centralizer ({g} : Set G)
  have _ : Group.IsVirtuallyCyclic C := hC
  have _ : Group.IsVirtuallyPolycyclic C := isVirtuallyPolycyclic_of_isVirtuallyCyclic
  let L : Subgroup C := (Subgroup.zpowers g).subgroupOf C
  have _ : L.FiniteIndex := finiteIndex_zpowers_subgroupOf_centralizer g hg
  obtain ⟨hKL, hKfi, N, hN⟩ := Group.exists_finiteIndex_pow_width_le_subgroup L
  let s : ℕ := L.normalCore.index
  let K : Subgroup C := Group.verbalSubgroup C {FreeGroup.exponentWord s}
  let wg : GroupEqWord ι := wordOfElem P g
  let powWord : Fin N → GroupEqWord ι := fun i ↦ FreeGroup.of (.inr (i.1 + 1)) ^ s
  let prodWord : GroupEqWord ι := (List.ofFn powWord).prod
  let commEq : GroupEqWord ι → GroupEqWord ι := fun w ↦ w * wg * w⁻¹ * wg⁻¹
  let eqsList : List (GroupEqWord ι) :=
    (FreeGroup.of (.inr 0) * prodWord⁻¹) ::
      (commEq (FreeGroup.of (.inr 0))) ::
      List.ofFn (fun i : Fin N ↦ commEq (FreeGroup.of (.inr (i.1 + 1))))
  have heval_prod (σ : ℕ → G) :
      GroupEqWord.eval P σ prodWord = (List.ofFn fun i : Fin N ↦ σ (i.1 + 1) ^ s).prod := by
    dsimp only [prodWord]
    rw [GroupEqWord.eval_def, map_list_prod, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    simp [powWord]
  have heval_comm (σ : ℕ → G) (v : ℕ) :
      GroupEqWord.eval P σ (commEq (FreeGroup.of (.inr v))) = 1 ↔ σ v * g = g * σ v := by
    simp only [commEq, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h
      have h' : σ v * g * (σ v)⁻¹ * g⁻¹ = 1 := by
        simpa [wg, eval_wordOfElem] using h
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h')
    · intro h
      rw [show GroupEqWord.eval P σ wg = g from eval_wordOfElem P σ g]
      rw [h, mul_assoc g, mul_inv_cancel, mul_one, mul_inv_cancel]
  let KG : Subgroup G := K.map C.subtype
  have hKG_def : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ (KG : Set G)} := by
    refine ⟨[⟨eqsList, []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_map, Subgroup.coe_subtype,
      Subtype.exists, KG, GroupEqFormula.satisfies_def, GroupEqClause.satisfies_def]
    constructor
    · rintro ⟨x, hxC, hxK, rfl⟩
      obtain ⟨y, hy⟩ := (hN ⟨a 0, hxC⟩).mp hxK
      have hcomm0 : a 0 * g = g * a 0 :=
        (Subgroup.mem_centralizer_iff.mp hxC g (Set.mem_singleton g)).symm
      have hcomm_y : ∀ i : Fin N, (y i : G) * g = g * (y i : G) := fun i ↦
        (Subgroup.mem_centralizer_iff.mp (y i).2 g (Set.mem_singleton g)).symm
      refine ⟨fun v ↦ match v with | 0 => a 0 | i + 1 => if hi : i < N then (y ⟨i, hi⟩ : G) else 1,
        fun i ↦ by fin_cases i; rfl, ⟨⟨eqsList, []⟩, List.mem_singleton_self _, fun w hw ↦ ?_,
        fun _ hat ↦ False.elim (List.not_mem_nil hat)⟩⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr, heval_prod]
        have hprod_coe : (List.ofFn fun i : Fin N ↦
            (if hi : i.1 < N then (y ⟨i.1, hi⟩ : G) else 1) ^ s).prod = a 0 := by
          have h1 := congrArg C.subtype hy
          change a 0 = C.subtype (List.ofFn fun i : Fin N ↦ y i ^ s).prod at h1
          rw [map_list_prod, List.map_ofFn] at h1
          have h2 : (List.ofFn fun i : Fin N ↦
              (if hi : i.1 < N then (y ⟨i.1, hi⟩ : G) else 1) ^ s) =
              List.ofFn fun i : Fin N ↦ C.subtype (y i ^ s) :=
            List.ofFn_inj.mpr (funext fun i ↦ by simp [i.2])
          rw [h2]
          exact h1.symm
        rw [hprod_coe, mul_inv_cancel]
      · rcases List.mem_cons.mp hw' with rfl | hw''
        · exact (heval_comm _ 0).mpr hcomm0
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw''
          refine (heval_comm _ (i.1 + 1)).mpr ?_
          simpa [i.2] using hcomm_y i
    · rintro ⟨σ, hσ, _, hc, hEqs, _⟩
      simp only [List.mem_singleton] at hc
      subst hc
      have h0 : σ 0 = a 0 := by simpa using hσ 0
      have hprod : GroupEqWord.eval P σ (FreeGroup.of (.inr 0) * prodWord⁻¹) = 1 :=
        hEqs _ List.mem_cons_self
      have hcomm0 : σ 0 * g = g * σ 0 := (heval_comm σ 0).mp
        (hEqs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hcomm_i : ∀ i : Fin N, σ (i.1 + 1) * g = g * σ (i.1 + 1) := fun i ↦
        (heval_comm σ (i.1 + 1)).mp (hEqs _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
      have hxC : a 0 ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
        rw [Set.mem_singleton_iff] at hz; subst hz; rw [← h0]; exact hcomm0.symm
      have hyC : ∀ i : Fin N, σ (i.1 + 1) ∈ C := fun i ↦
        Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
          rw [Set.mem_singleton_iff] at hz; subst hz; exact (hcomm_i i).symm
      refine ⟨a 0, hxC, (hN ⟨a 0, hxC⟩).mpr ⟨fun i ↦ ⟨σ (i.1 + 1), hyC i⟩, Subtype.ext ?_⟩, rfl⟩
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr, heval_prod]
        at hprod
      have hσ0 : σ 0 = (List.ofFn fun i : Fin N ↦ σ (i.1 + 1) ^ s).prod :=
        eq_of_mul_inv_eq_one hprod
      change a 0 = C.subtype (List.ofFn fun i : Fin N ↦ (⟨σ (i.1 + 1), hyC i⟩ : C) ^ s).prod
      rw [map_list_prod, List.map_ofFn, ← h0]
      exact hσ0
  have hK_le : KG ≤ Subgroup.zpowers g := by
    rintro x ⟨c, hcK, rfl⟩
    have hcL : c ∈ L := hKL hcK
    simpa [L, Subgroup.mem_subgroupOf] using hcL
  have hK_sub_fi : (KG.subgroupOf (Subgroup.zpowers g)).FiniteIndex := by
    have hL_map : L.map C.subtype = Subgroup.zpowers g := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists, L,
        Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨u, _, hu, rfl⟩; exact hu
      · intro hx
        have hxC : x ∈ C := Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
          rw [Set.mem_singleton_iff] at hz; subst hz
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact (Commute.zpow_left rfl k).symm
        exact ⟨x, hxC, hx, rfl⟩
    have hK_le_L : (K.subgroupOf L).FiniteIndex := by
      have : K.FiniteIndex := hKfi
      exact inferInstance
    have heq_sub : (KG.subgroupOf (Subgroup.zpowers g)) =
        (K.subgroupOf L).map ((L.equivMapOfInjective C.subtype C.subtype_injective).trans
          (MulEquiv.subgroupCongr hL_map)).toMonoidHom := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, KG, L]
      constructor
      · rintro ⟨c, hcK, hcx⟩
        have hcL : c ∈ L := hKL hcK
        refine ⟨⟨c, hcL⟩, hcK, Subtype.ext hcx⟩
      · rintro ⟨⟨c, hcL⟩, hcK, hcx⟩
        exact ⟨c, hcK, congrArg Subtype.val hcx⟩
    rw [heq_sub]
    exact Subgroup.FiniteIndex.map_of_surjective _ (MulEquiv.surjective _)
  exact isPEDefinableIn_of_finiteRelIndex hKG_def hK_le hK_sub_fi

end Section7PE

/-! ### Exponent-Sum Relations (`\label{l: R1_R2}`, `\label{l: PE-define_relation}`) -/

section ExponentSumRelations

private lemma peDefinable_eq_hom_of_ker {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (φ : G →* Multiplicative ℤ)
    (hker : Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ φ.ker}) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φ (a 0) = φ (a 1)} := by
  let hker3 : Set.IsPEDefinableIn P (abelianPredSpec G) (2 + 1)
      {b : Fin 3 → G | b 2 ∈ φ.ker} := isPEDefinableIn_preimage_fin hker (fun _ ↦ 2)
  let hmul : Set.IsPEDefinableIn P (abelianPredSpec G) (2 + 1)
      {b : Fin 3 → G | b 2 * b 1 = b 0} :=
    isPEDefinableIn_preimage_fin (isPEDefinableIn_mul_rel P (abelianPredSpec G)) ![2, 1, 0]
  refine (isPEDefinableIn_exists_tail (hker3.inter hmul)).congr ?_
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MonoidHom.mem_ker]
  constructor
  · rintro ⟨b, hbk, hbmul⟩
    have hbk' : φ (b 0) = 1 := hbk
    have hbmul' : b 0 * a 1 = a 0 := hbmul
    have hφ := congrArg φ hbmul'
    rw [map_mul, hbk', one_mul] at hφ
    exact hφ.symm
  · intro hφ
    refine ⟨fun _ ↦ a 0 * (a 1)⁻¹, ?_, ?_⟩
    · change φ (a 0 * (a 1)⁻¹) = 1
      rw [map_mul, map_inv, hφ, mul_inv_cancel]
    · change (a 0 * (a 1)⁻¹) * a 1 = a 0
      rw [inv_mul_cancel_right]

private lemma abelianization_mem_closure_of_gens {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (s : G) (φ : G →* Multiplicative ℤ)
    (hφs : φ s = Multiplicative.ofAdd 1) :
    ∀ x ∈ φ.ker, Group.Abelianization.of x ∈
      Subgroup.closure (Set.range fun i : ι ↦
        Group.Abelianization.of (P.val i * s ^ (-Multiplicative.toAdd (φ (P.val i))))) := by
  let t : ι → G := fun i ↦ P.val i * s ^ (-Multiplicative.toAdd (φ (P.val i)))
  let H : Subgroup (Group.Abelianization G) :=
    Subgroup.closure (Set.range fun i : ι ↦ Group.Abelianization.of (t i))
  have hdecomp : ∀ x : G, ∃ y ∈ H, ∃ k : ℤ, Group.Abelianization.of x =
    y * Group.Abelianization.of s ^ k := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range P.val) := by
      rw [P.closure_eq_top]; trivial
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      refine ⟨Group.Abelianization.of (t i), Subgroup.subset_closure ⟨i, rfl⟩,
        Multiplicative.toAdd (φ (P.val i)), ?_⟩
      dsimp only [t]
      rw [map_mul, map_zpow, zpow_neg, inv_mul_cancel_right]
    | one => exact ⟨1, H.one_mem, 0, by simp⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨yu, hyu, ku, hu⟩ := ihu
      obtain ⟨yv, hyv, kv, hv⟩ := ihv
      refine ⟨yu * yv, H.mul_mem hyu hyv, ku + kv, ?_⟩
      rw [map_mul, hu, hv, zpow_add]
      rw [mul_assoc yu, mul_left_comm (Group.Abelianization.of s ^ ku) yv, ← mul_assoc]
    | inv u _ ihu =>
      obtain ⟨yu, hyu, ku, hu⟩ := ihu
      refine ⟨yu⁻¹, H.inv_mem hyu, -ku, ?_⟩
      rw [map_inv, hu, mul_inv_rev, zpow_neg, mul_comm]
  intro x hxker
  obtain ⟨y, hyH, k, hxy⟩ := hdecomp x
  have hφt : ∀ i : ι, φ (t i) = 1 := fun i ↦ by
    dsimp only [t]
    rw [map_mul, map_zpow, hφs, zpow_neg, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd,
      mul_inv_cancel]
  let φab : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift φ
  have hy_ker : φab y = 1 := by
    have hle : H ≤ φab.ker := Subgroup.closure_le _ |>.mpr <| by
      rintro _ ⟨i, rfl⟩
      simp [φab, hφt i]
    exact hle hyH
  have hxk : φ x = Multiplicative.ofAdd k := by
    calc φ x = φab (Group.Abelianization.of x) := by simp [φab]
      _ = φab (y * Group.Abelianization.of s ^ k) := by rw [hxy]
      _ = φab y * (φab (Group.Abelianization.of s)) ^ k := by rw [map_mul, map_zpow]
      _ = 1 * (Multiplicative.ofAdd 1) ^ k := by simp [φab, hφs, hy_ker]
      _ = Multiplicative.ofAdd k := by
          rw [one_mul, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  rw [MonoidHom.mem_ker] at hxker
  rw [hxker] at hxk
  have hk0 : k = 0 := by
    simpa using (congrArg Multiplicative.toAdd hxk).symm
  rw [hk0, zpow_zero, mul_one] at hxy
  exact hxy ▸ hyH

private lemma abelianization_list_prod_mul {G : Type*} [Group G] (k : ℕ) (z₁ z₂ : Fin k → G) :
    Group.Abelianization.of (List.ofFn fun j : Fin k ↦ z₁ j * z₂ j).prod =
      Group.Abelianization.of (List.ofFn z₁).prod *
        Group.Abelianization.of (List.ofFn z₂).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, map_mul]
    rw [ih (fun j ↦ z₁ j.succ) (fun j ↦ z₂ j.succ)]
    rw [mul_assoc (Group.Abelianization.of (z₁ 0)), mul_left_comm (Group.Abelianization.of (z₂ 0)),
      ← mul_assoc]

private lemma abelianization_list_prod_inv {G : Type*} [Group G] (k : ℕ) (z : Fin k → G) :
    Group.Abelianization.of (List.ofFn fun j : Fin k ↦ (z j)⁻¹).prod =
      (Group.Abelianization.of (List.ofFn z).prod)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, map_mul, map_inv, mul_inv_rev]
    rw [ih (fun j ↦ z j.succ), mul_comm]

private lemma list_prod_ofFn_single {G : Type*} [Group G] (m : ℕ) (a₀ : Fin m) (v : G) :
    (List.ofFn fun j : Fin m ↦ if j = a₀ then v else 1).prod = v := by
  induction m with
  | zero => exact Fin.elim0 a₀
  | succ m ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun b ↦ ?_) a₀
    · have htail : (List.ofFn fun j : Fin m ↦
          if j.succ = (0 : Fin (m + 1)) then v else 1).prod = 1 := by
        refine List.prod_eq_one fun u hu ↦ ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
        simp [Fin.succ_ne_zero]
      simp
    · have h0 : ((0 : Fin (m + 1)) = b.succ) ↔ False :=
        ⟨fun h ↦ Fin.succ_ne_zero b h.symm, False.elim⟩
      simp [h0, Fin.succ_inj, ih b]

private lemma peDefinable_ker_of_zpowers_family {G ι : Type*} [Group G] [Finite ι] [Primcodable ι]
    (P : Group.Generators G ι) (φ : G →* Multiplicative ℤ)
    (t : ι → G) (ht_ker : ∀ i : ι, φ (t i) = 1)
    (hgen : ∀ x ∈ φ.ker, Group.Abelianization.of x ∈
      Subgroup.closure (Set.range fun i : ι ↦ Group.Abelianization.of (t i)))
    (hPE : ∀ i : ι, Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers (t i)}) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ φ.ker} := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let D : Fin k → Set G := fun j ↦ (Subgroup.zpowers (t (e.symm j)) : Set G)
  have hD : ∀ j : Fin k, Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ D j} := fun j ↦ hPE (e.symm j)
  let S : Set G := {x : G | ∃ y : Fin k → G, (∀ j : Fin k, y j ∈ D j) ∧ x = (List.ofFn y).prod}
  have hS : Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ S} :=
    isPEDefinableIn_fin_prod_set D hD
  refine (isPEDefinableIn_ab_eq_of_mem_set P hS).congr ?_
  ext a
  simp only [Set.mem_ofPred_eq, MonoidHom.mem_ker, S, D]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hab⟩
    let φab : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift φ
    have hprod_ker : (List.ofFn z).prod ∈ φ.ker := by
      refine Subgroup.list_prod_mem φ.ker fun u hu ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz j)
      rw [← hm]
      exact φ.ker.zpow_mem (ht_ker (e.symm j)) m
    have hfa := congrArg φab hab
    simp only [φab] at hfa
    change φ (a 0) = φ (List.ofFn z).prod at hfa
    rw [hfa]
    exact hprod_ker
  · intro ha
    have hmem := hgen (a 0) ha
    let Q : Set (Group.Abelianization G) :=
      {u | ∃ z : Fin k → G, (∀ j : Fin k, z j ∈ Subgroup.zpowers (t (e.symm j))) ∧
        u = Group.Abelianization.of (List.ofFn z).prod}
    have hQ_sub : Subgroup.closure (Set.range fun i : ι ↦ Group.Abelianization.of (t i)) ≤
        { carrier := Q
          one_mem' := ⟨fun _ ↦ 1, fun _ ↦ Subgroup.one_mem _, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
            exact ⟨fun j ↦ z₁ j * z₂ j, fun j ↦ Subgroup.mul_mem _ (hz₁ j) (hz₂ j),
              (abelianization_list_prod_mul k z₁ z₂).symm⟩
          inv_mem' := by
            rintro _ ⟨z, hz, rfl⟩
            exact ⟨fun j ↦ (z j)⁻¹, fun j ↦ Subgroup.inv_mem _ (hz j),
              (abelianization_list_prod_inv k z).symm⟩ } := by
      refine Subgroup.closure_le _ |>.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨fun j ↦ if j = e i then t i else 1, fun j ↦ ?_, ?_⟩
      · by_cases hj : j = e i
        · subst hj; simp
        · simp [hj]
      · rw [list_prod_ofFn_single k (e i) (t i)]
    obtain ⟨z, hz, hz_eq⟩ := hQ_sub hmem
    exact ⟨(List.ofFn z).prod, ⟨z, hz, rfl⟩, hz_eq⟩

/-- **PE-Definability of `R_s` (`\label{l: R1_R2}`, generator-aligned case)**: if all generators in
`P` have infinite order and virtually cyclic centralizers, and every generator distinct from `s`
lies in `φ.ker` (i.e. `H = ⟨ab(S \ {s})⟩`), then `R_s := {(g, h) | φ g = φ h}` is PE-definable in
`(G, P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_rel_eq_hom_of_generators {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (P : Group.Generators G ι) (s : G) (φ : G →* Multiplicative ℤ)
    (hφs : φ s = Multiplicative.ofAdd 1)
    (hgen : ∀ i : ι, P.val i = s ∨ φ (P.val i) = 1)
    (hinf : ∀ i : ι,
      ¬ IsOfFinOrder (P.val i) ∧
        Group.IsVirtuallyCyclic (Subgroup.centralizer ({P.val i} : Set G))) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φ (a 0) = φ (a 1)} := by
  let t : ι → G := fun i ↦ if φ (P.val i) = 1 then P.val i else 1
  have ht_ker : ∀ i : ι, φ (t i) = 1 := fun i ↦ by
    dsimp only [t]; split_ifs with h <;> simp [h]
  have hclosure : ∀ x ∈ φ.ker, Group.Abelianization.of x ∈
      Subgroup.closure (Set.range fun i : ι ↦ Group.Abelianization.of (t i)) := by
    intro x hx
    have h1 := abelianization_mem_closure_of_gens P s φ hφs x hx
    refine (Subgroup.closure_le _).mpr ?_ h1
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hgen i with his | hi1
    · have hti1 : P.val i * s ^ (-Multiplicative.toAdd (φ (P.val i))) = 1 := by
        rw [his, hφs, toAdd_ofAdd, zpow_neg, zpow_one, mul_inv_cancel]
      rw [hti1, map_one]
      exact Subgroup.one_mem _
    · have hti : P.val i * s ^ (-Multiplicative.toAdd (φ (P.val i))) = t i := by
        simp [t, hi1]
      rw [hti]
      exact Subgroup.subset_closure ⟨i, rfl⟩
  have hPE : ∀ i : ι, Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers (t i)} := fun i ↦ by
    dsimp only [t]
    split_ifs with hi
    · exact isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer P (abelianPredSpec G)
        (P.val i) (hinf i).1 (hinf i).2
    · exact isPEDefinableIn_zpowers_of_isOfFinOrder P (abelianPredSpec G) IsOfFinOrder.one
  exact peDefinable_eq_hom_of_ker P φ
    (peDefinable_ker_of_zpowers_family P φ t ht_ker hclosure hPE)

/-- **PE-Definability of `R_s` in Word-Hyperbolic Groups (`\label{l: R1_R2}`, unconditional)**:
in any word-hyperbolic group `G` with any finite generating family `P`, for any retraction
`φ : G →* Multiplicative ℤ` onto a `ℤ`-factor (`φ s = Multiplicative.ofAdd 1`), the exponent-sum
equality relation `R_s := {(g, h) | φ g = φ h}` is PE-definable in `(G, P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι) (s : G)
    (φ : G →* Multiplicative ℤ) (hφs : φ s = Multiplicative.ofAdd 1) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φ (a 0) = φ (a 1)} := by
  let t : ι → G := fun i ↦ P.val i * s ^ (-Multiplicative.toAdd (φ (P.val i)))
  have ht_ker : ∀ i : ι, φ (t i) = 1 := fun i ↦ by
    dsimp only [t]
    rw [map_mul, map_zpow, hφs, zpow_neg, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd,
      mul_inv_cancel]
  have hPE : ∀ i : ι, Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers (t i)} := fun i ↦ by
    by_cases hfin : IsOfFinOrder (t i)
    · exact isPEDefinableIn_zpowers_of_isOfFinOrder P (abelianPredSpec G) hfin
    · have hvc : Group.IsVirtuallyCyclic (Subgroup.centralizer ({t i} : Set G)) :=
        hG.isVirtuallyCyclic_centralizer hfin
      exact isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer P (abelianPredSpec G)
        (t i) hfin hvc
  exact peDefinable_eq_hom_of_ker P φ
    (peDefinable_ker_of_zpowers_family P φ t ht_ker
      (abelianization_mem_closure_of_gens P s φ hφs) hPE)

/-- **PE-Definability of `R_{s, t}` (`\label{l: PE-define_relation}`)**: given independent
abelian-primitive retractions `(s, φs)` and `(t, φt)` with `φs s = 1`, `φs t = 0`, `φt s = 0`,
`φt t = 1` (additive notation) and virtually cyclic centralizer `C_G(s * t)`, the cross-equality
relation `R_{s, t} := {(g, h) | φs g = φt h}` is PE-definable in `(G, P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_rel_cross_hom_of_zpowers {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (s t : G) (φs φt : G →* Multiplicative ℤ)
    (hss : φs s = Multiplicative.ofAdd 1) (hst : φs t = 1)
    (hts : φt s = 1) (htt : φt t = Multiplicative.ofAdd 1)
    (hRs : Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φs (a 0) = φs (a 1)})
    (hRt : Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φt (a 0) = φt (a 1)})
    (hVC : Group.IsVirtuallyCyclic (Subgroup.centralizer ({s * t} : Set G))) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φs (a 0) = φt (a 1)} := by
  have hst_inf : ¬ IsOfFinOrder (s * t) := fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 := by
      have hst_val : φs (s * t) = Multiplicative.ofAdd 1 := by
        rw [map_mul, hss, hst, mul_one]
      rw [← hst_val, ← map_pow, hpow, map_one]
    have h2 : (n : ℤ) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
    omega
  have hzpow : Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ Subgroup.zpowers (s * t)} :=
    isPEDefinableIn_zpowers_of_isVirtuallyCyclic_centralizer P (abelianPredSpec G)
      (s * t) hst_inf hVC
  let h1 : Set.IsPEDefinableIn P (abelianPredSpec G) (2 + 1)
      {b : Fin 3 → G | b 2 ∈ Subgroup.zpowers (s * t)} :=
    isPEDefinableIn_preimage_fin hzpow (fun _ ↦ 2)
  let h2 : Set.IsPEDefinableIn P (abelianPredSpec G) (2 + 1)
      {b : Fin 3 → G | φs (b 0) = φs (b 2)} := isPEDefinableIn_preimage_fin hRs ![0, 2]
  let h3 : Set.IsPEDefinableIn P (abelianPredSpec G) (2 + 1)
      {b : Fin 3 → G | φt (b 1) = φt (b 2)} := isPEDefinableIn_preimage_fin hRt ![1, 2]
  refine (isPEDefinableIn_exists_tail ((h1.inter h2).inter h3)).congr ?_
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨b, ⟨⟨⟨k, hbk⟩, h2'⟩, h3'⟩⟩
    have h2'' : φs (a 0) = φs (b 0) := h2'
    have h3'' : φt (a 1) = φt (b 0) := h3'
    have hbk' : (s * t) ^ k = b 0 := hbk
    have hs_b : φs (b 0) = Multiplicative.ofAdd k := by
      rw [← hbk', map_zpow, map_mul, hss, hst, mul_one, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    have ht_b : φt (b 0) = Multiplicative.ofAdd k := by
      rw [← hbk', map_zpow, map_mul, hts, htt, one_mul, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    rw [h2'', hs_b, ← ht_b, ← h3'']
  · intro hEq
    let k : ℤ := Multiplicative.toAdd (φs (a 0))
    refine ⟨fun _ ↦ (s * t) ^ k, ⟨⟨⟨k, rfl⟩, ?_⟩, ?_⟩⟩
    · change φs (a 0) = φs ((s * t) ^ k)
      rw [map_zpow, map_mul, hss, hst, mul_one, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
      exact (ofAdd_toAdd (φs (a 0))).symm
    · change φt (a 1) = φt ((s * t) ^ k)
      rw [map_zpow, map_mul, hts, htt, one_mul, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ← hEq]
      exact (ofAdd_toAdd (φs (a 0))).symm

/-- Word-hyperbolic specialization of `\label{l: PE-define_relation}`. -/
theorem isPEDefinableIn_rel_cross_hom_of_isWordHyperbolic {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι)
    (s t : G) (φs φt : G →* Multiplicative ℤ)
    (hss : φs s = Multiplicative.ofAdd 1) (hst : φs t = 1)
    (hts : φt s = 1) (htt : φt t = Multiplicative.ofAdd 1) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2 {a : Fin 2 → G | φs (a 0) = φt (a 1)} := by
  have hst_inf : ¬ IsOfFinOrder (s * t) := fun hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 := by
      have hst_val : φs (s * t) = Multiplicative.ofAdd 1 := by
        rw [map_mul, hss, hst, mul_one]
      rw [← hst_val, ← map_pow, hpow, map_one]
    have h2 : (n : ℤ) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
    omega
  exact isPEDefinableIn_rel_cross_hom_of_zpowers P s t φs φt hss hst hts htt
    (isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic hG P s φs hss)
    (isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic hG P t φt htt)
    (hG.isVirtuallyCyclic_centralizer hst_inf)

end ExponentSumRelations

end Papers.arxiv_2204_13946.HyperbolicPE
