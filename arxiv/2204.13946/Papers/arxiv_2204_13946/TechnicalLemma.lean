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

public import PaperLib.GroupTheory.Equations.RingReduction
public import Mathlib.GroupTheory.Commutator.Basic
public import Papers.arxiv_2204_13946.Preliminaries

/-!
# General Technical Lemma for Undecidability of `DP(G, ab)`

Formalizes Section 5 of Ciobanu--Garreta (`arxiv:2204.13946`): exponent-sum relations (`relSet`,
`relElem`, `relPair`, `relDiag`), the kernel subgroup `KSubgroup` and its normal factorization, and
the general technical lemma (`isPEInterpretableRing_int_of_technical`, `technical_lemma`) together
with its subgroup-relative generalization (`isPEInterpretableRing_int_of_technical_subgroup`,
`not_isDecidableDP_of_technical_subgroup`) used for `G_{diag, S₁, S₂}` in RAAGs.

## Main declarations

- `Papers.arxiv_2204_13946.Technical.zpow_injective_of_isAbelianPrimitive`.
- `Papers.arxiv_2204_13946.Technical.relSet`, `Papers.arxiv_2204_13946.Technical.relElem`,
  `Papers.arxiv_2204_13946.Technical.relPair`, `Papers.arxiv_2204_13946.Technical.relDiag`.
- `Papers.arxiv_2204_13946.Technical.KSubgroup`,
  `Papers.arxiv_2204_13946.Technical.kSubgroup_normal`,
  `Papers.arxiv_2204_13946.Technical.commutator_le_kSubgroup`,
  `Papers.arxiv_2204_13946.Technical.exists_kSubgroup_mul_prod_eq`.
- `Papers.arxiv_2204_13946.Technical.isPEDefinableIn_exists_conjuncts`,
  `Papers.arxiv_2204_13946.Technical.isPEDefinableIn_eq`,
  `Papers.arxiv_2204_13946.Technical.isPEDefinableIn_abelian_eq`,
  `Papers.arxiv_2204_13946.Technical.isPEDefinableIn_relAtom`.
- `Papers.arxiv_2204_13946.Technical.isPEInterpretableRing_int_of_technical_subgroup`,
  `Papers.arxiv_2204_13946.Technical.not_isDecidableDP_of_technical_subgroup`,
  `Papers.arxiv_2204_13946.Technical.isPEInterpretableRing_int_of_technical`,
  `Papers.arxiv_2204_13946.Technical.technical_lemma`,
  `Papers.arxiv_2204_13946.Technical.not_biorthogonal_int_counterexample`.

## Source correspondence

- `main__1_.tex`:
  - Definition 2.2 / Lemma 2.6 / Lemma 2.7:
    `Papers.arxiv_2204_13946.IsAbelianPrimitive`,
    `Papers.arxiv_2204_13946.isAbelianPrimitive_iff_exists_hom_int` (from
    `Preliminaries.lean`), `zpow_injective_of_isAbelianPrimitive`.
  - Definition 5.1: `relSet`, `relElem`, `relPair`, `relDiag`.
  - Lemma 5.2: `KSubgroup`, `kSubgroup_normal`, `commutator_le_kSubgroup`,
    `exists_kSubgroup_mul_prod_eq`.
  - Lemma 5.3: `isPEInterpretableRing_int_of_technical`, `technical_lemma`,
    `isPEInterpretableRing_int_of_technical_subgroup`, `not_isDecidableDP_of_technical_subgroup`.

## Formalization notes

In Lemmas 5.2 and 5.3, the source implicitly requires the exponent-sum
homomorphisms `|·|_{s_i}` to be biorthogonal (`|s_j|_{s_i} = δ_{ij}`), which does not follow from
`s₁ ≠ s₂` and individual abelian-primitivity alone (see `not_biorthogonal_int_counterexample` on
`Multiplicative ℤ` with `s₁ = ofAdd 1` and `s₂ = ofAdd (-1)`). We make biorthogonality explicit
via homomorphisms `φ : Fin t → G →* Multiplicative ℤ` (resp. `φ₁, φ₂`).
-/

public section

namespace Papers.arxiv_2204_13946.Technical

open Papers.arxiv_2204_13946

/-! ### 1. Infinite Order of Abelian-Primitive Elements -/

/-- Every abelian-primitive element has infinite order in `G`. -/
theorem zpow_injective_of_isAbelianPrimitive {G : Type*} [Group G] {s : G}
    (hs : IsAbelianPrimitive s) : Function.Injective (fun n : ℤ ↦ s ^ n) := by
  intro m n hmn
  exact hs.choose_spec.2 (by simpa [map_zpow] using congrArg Group.Abelianization.of hmn)

/-! ### 2. Exponent-Sum Relations (Definition 5.1 and `R_{diag, X}`) -/

/-- Binary relation `R_X`: pairs `(g, h)` whose exponent sums agree on all `x ∈ X`. -/
@[expose]
def relSet {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) (X : Set ι) :
    Set (Fin 2 → G) :=
  {a | ∀ x ∈ X, φ x (a 0) = φ x (a 1)}

/-- Definitional unfolding of `relSet`. -/
theorem relSet_def {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) (X : Set ι) :
    relSet φ X = {a | ∀ x ∈ X, φ x (a 0) = φ x (a 1)} := rfl

@[simp, grind =] theorem mem_relSet_iff {G ι : Type*} [Group G]
    (φ : ι → G →* Multiplicative ℤ) (X : Set ι) (a : Fin 2 → G) :
    a ∈ relSet φ X ↔ ∀ x ∈ X, φ x (a 0) = φ x (a 1) := Iff.rfl

/-- Binary relation `R_s`: pairs `(g, h)` with equal exponent sum along `φ`. -/
@[expose]
def relElem {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) : Set (Fin 2 → G) :=
  {a | φ (a 0) = φ (a 1)}

/-- Definitional unfolding of `relElem`. -/
theorem relElem_def {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) :
    relElem φ = {a | φ (a 0) = φ (a 1)} := rfl

@[simp, grind =] theorem mem_relElem_iff {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (a : Fin 2 → G) :
    a ∈ relElem φ ↔ φ (a 0) = φ (a 1) := Iff.rfl

/-- Binary relation `R_{s, t}`: pairs `(g, h)` with `φ₁ g = φ₂ h`. -/
@[expose]
def relPair {G : Type*} [Group G] (φ₁ φ₂ : G →* Multiplicative ℤ) : Set (Fin 2 → G) :=
  {a | φ₁ (a 0) = φ₂ (a 1)}

/-- Definitional unfolding of `relPair`. -/
theorem relPair_def {G : Type*} [Group G] (φ₁ φ₂ : G →* Multiplicative ℤ) :
    relPair φ₁ φ₂ = {a | φ₁ (a 0) = φ₂ (a 1)} := rfl

@[simp, grind =] theorem mem_relPair_iff {G : Type*} [Group G]
    (φ₁ φ₂ : G →* Multiplicative ℤ) (a : Fin 2 → G) :
    a ∈ relPair φ₁ φ₂ ↔ φ₁ (a 0) = φ₂ (a 1) := Iff.rfl

/-- Unary relation `R_{diag, X}`: elements whose exponent sums coincide across all pairs in `X`. -/
@[expose]
def relDiag {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) (X : Set ι) :
    Set (Fin 1 → G) :=
  {a | ∀ u ∈ X, ∀ v ∈ X, φ u (a 0) = φ v (a 0)}

/-- Definitional unfolding of `relDiag`. -/
theorem relDiag_def {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) (X : Set ι) :
    relDiag φ X = {a | ∀ u ∈ X, ∀ v ∈ X, φ u (a 0) = φ v (a 0)} := rfl

@[simp, grind =] theorem mem_relDiag_iff {G ι : Type*} [Group G]
    (φ : ι → G →* Multiplicative ℤ) (X : Set ι) (a : Fin 1 → G) :
    a ∈ relDiag φ X ↔ ∀ u ∈ X, ∀ v ∈ X, φ u (a 0) = φ v (a 0) := Iff.rfl

/-! ### 3. The Kernel Subgroup `K_{s_1, ..., s_t}` (Lemma 5.2) -/

/-- Joint kernel subgroup `K_{s_1, ..., s_t}` of a family of exponent-sum homomorphisms. -/
@[expose]
def KSubgroup {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) : Subgroup G :=
  ⨅ i, (φ i).ker

/-- Definitional unfolding of `KSubgroup`. -/
theorem kSubgroup_def {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) :
    KSubgroup φ = ⨅ i, (φ i).ker := rfl

@[simp, grind =] theorem mem_kSubgroup_iff {G ι : Type*} [Group G]
    (φ : ι → G →* Multiplicative ℤ) (g : G) :
    g ∈ KSubgroup φ ↔ ∀ i, φ i g = 1 := by
  simp [KSubgroup]

/-- `KSubgroup φ` is a normal subgroup of `G` (Lemma 5.2). -/
theorem kSubgroup_normal {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) :
    (KSubgroup φ).Normal :=
  ⟨fun n hn g ↦ by
    rw [mem_kSubgroup_iff] at hn ⊢
    intro i
    simp [hn i]⟩

/-- The commutator subgroup `G'` is contained in `KSubgroup φ`. -/
theorem commutator_le_kSubgroup {G ι : Type*} [Group G] (φ : ι → G →* Multiplicative ℤ) :
    commutator G ≤ KSubgroup φ := by
  rw [KSubgroup, le_iInf_iff]
  intro i
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def]
  apply Multiplicative.toAdd.injective
  simp

private lemma hom_list_prod_biorthogonal {G : Type*} [Group G] {t : ℕ}
    (s : Fin t → G) (φ : Fin t → G →* Multiplicative ℤ)
    (hbiorth : ∀ i j, φ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (g : G) (L : List (Fin t)) (hL : L.Nodup) (j : Fin t) :
    φ j ((L.map fun i ↦ s i ^ Multiplicative.toAdd (φ i g)).prod) =
      if j ∈ L then φ j g else 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨haL, hnd⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.prod_cons, map_mul, map_zpow, hbiorth, ih hnd, List.mem_cons]
    by_cases hja : j = a
    · subst hja
      simp [haL, ← ofAdd_zsmul]
    · simp [hja]

/-- Normal-form factorization modulo `K_{s_1, ..., s_t}` (Lemma 5.2): for every `g : G`,
there exists `k ∈ KSubgroup φ` with `g = k * ∏ i, s i ^ (φ i g).toAdd`. -/
theorem exists_kSubgroup_mul_prod_eq {G : Type*} [Group G] {t : ℕ}
    (s : Fin t → G) (φ : Fin t → G →* Multiplicative ℤ)
    (hbiorth : ∀ i j, φ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (g : G) :
    ∃ k ∈ KSubgroup φ,
      g = k * ((List.finRange t).map fun i ↦ s i ^ Multiplicative.toAdd (φ i g)).prod := by
  let p : G := ((List.finRange t).map fun i ↦ s i ^ Multiplicative.toAdd (φ i g)).prod
  refine ⟨g * p⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [mem_kSubgroup_iff]
  intro j
  have hp := hom_list_prod_biorthogonal s φ hbiorth g (List.finRange t) (List.nodup_finRange t) j
  simp only [List.mem_finRange, ↓reduceIte] at hp
  simp [p, hp]

/-! ### 4. Positive-Existential Definability Combinators -/

/-- Existential quantification and conjunction of PE-definable predicates via `compileConjuncts`. -/
theorem isPEDefinableIn_exists_conjuncts {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) (m B : ℕ) (hm : m ≤ B)
    (conj : List (List ℕ × GroupEqFormula ι)) (hb : ∀ p ∈ conj, ∀ u ∈ p.1, u < B)
    {T : Set (Fin m → G)}
    (hT : ∀ a : Fin m → G, a ∈ T ↔
      ∃ σ : ℕ → G, (∀ i : Fin m, σ i.1 = a i) ∧ ConjSat P R 1 σ conj) :
    Set.IsPEDefinableIn P R m T := by
  refine ⟨compileConjuncts 1 B conj, fun a ↦ ?_⟩
  rw [hT a]
  constructor
  · rintro ⟨σ, hσ, hsat⟩
    obtain ⟨σ', hσ'_eq, hσ'_sat⟩ := satisfies_compileConjuncts_backward P R (n := 1) (base := B)
      (fun p hp u hu ↦ by simpa using hb p hp u hu) hsat
    exact ⟨σ', fun i ↦ (hσ'_eq i.1 (lt_of_lt_of_le i.2 hm)).trans (hσ i), hσ'_sat⟩
  · rintro ⟨σ, hσ, hsat⟩
    exact ⟨σ, hσ, satisfies_compileConjuncts_forward P R hsat⟩

/-- Equality `x = y` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_eq {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 2 {a : Fin 2 → G | a 0 = a 1} := by
  refine ⟨[⟨[FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
  constructor
  · intro h
    refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    simp [h]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    have h1 : σ 1 = a 1 := hσ 1
    rw [h0, h1] at hEq
    exact eq_of_mul_inv_eq_one hEq

/-- The abelianization-equality predicate `Abelianization.of (a 0) = Abelianization.of (a 1)`
is PE-definable in `(P, abelianPredSpec G)`. -/
theorem isPEDefinableIn_abelian_eq {G ι : Type*} [Group G] (P : Group.Generators G ι) :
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
    refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, h⟩
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    have h1 : σ 1 = a 1 := hσ 1
    rwa [← h0, ← h1]

/-- Any relation spec listed in `R` is PE-definable in `(P, R)`. -/
theorem isPEDefinableIn_relAtom {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (idx : ℕ) {n : ℕ} {S : (Fin n → G) → Prop}
    (hidx : R[idx]? = some ⟨n, S⟩) :
    Set.IsPEDefinableIn P R n {a : Fin n → G | S a} := by
  refine ⟨[⟨[], [⟨idx, (List.finRange n).map fun i ↦ FreeGroup.of (.inr i.1)⟩]⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_eq,
    true_and, GroupRelAtom.satisfies_def, hidx, List.length_map, List.length_finRange,
    exists_true_left, List.getElem_map, List.getElem_finRange, GroupEqWord.eval_of_inr]
  constructor
  · intro ha
    refine ⟨fun i ↦ if hi : i < n then a ⟨i, hi⟩ else 1, fun i ↦ by simp [i.2], ?_⟩
    convert ha using 1
    ext i
    simp [i.2]
  · rintro ⟨σ, hσ, hS⟩
    convert hS using 1
    ext i
    exact (hσ i).symm

/-- Helper for `ConjSat` on an empty conjunct list. -/
theorem conjSat_nil {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (n : ℕ) (σ : ℕ → G) : ConjSat P R n σ [] ↔ True :=
  ⟨fun _ ↦ trivial, fun _ _ hp ↦ by cases hp⟩

/-- Helper for `ConjSat` on a cons conjunct list. -/
theorem conjSat_cons {G ι : Type*} [Group G] (P : Group.Generators G ι) (R : List (RelSpec G))
    (n : ℕ) (σ : ℕ → G) (p : List ℕ × GroupEqFormula ι)
    (ps : List (List ℕ × GroupEqFormula ι)) :
    ConjSat P R n σ (p :: ps) ↔
      (∃ τ : ℕ → G, (∀ v < p.1.length * n, τ v = σ (varMap n p.1.length p.1 0 v)) ∧
        p.2.Satisfies P R τ) ∧ ConjSat P R n σ ps :=
  ⟨fun h ↦ ⟨h p List.mem_cons_self, fun q hq ↦ h q (List.mem_cons_of_mem _ hq)⟩,
   fun ⟨hp, hps⟩ q hq ↦ by
     rcases List.mem_cons.mp hq with rfl | hq'
     · exact hp
     · exact hps q hq'⟩

/-- Predicate evaluation helper for `ConjSat` on a `k`-ary PE-definable set. -/
theorem conjSat_singleton_pred {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) {k : ℕ} {S : Set (Fin k → G)} {Φ : GroupEqFormula ι}
    (hΦ : ∀ a : Fin k → G, a ∈ S ↔
      ∃ σ : ℕ → G, (∀ i : Fin k, σ i.1 = a i) ∧ Φ.Satisfies P R σ)
    (args : List ℕ) (hlen : args.length = k) (σ : ℕ → G) :
    (∃ τ : ℕ → G, (∀ v < args.length * 1, τ v = σ (varMap 1 args.length args 0 v)) ∧
        Φ.Satisfies P R τ) ↔
      (fun i : Fin k ↦ σ (args[i.1]'(hlen ▸ i.2))) ∈ S := by
  rw [hΦ]
  refine exists_congr fun τ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h i
    have hlt : i.1 < args.length := by omega
    have h1 := h i.1 (by omega)
    rw [varMap_def] at h1
    simpa [hlt, mul_one, Nat.mod_one, zero_add, Nat.div_one,
      List.getElem?_eq_getElem hlt] using h1
  · intro h v hv
    have hlt : v < args.length := by omega
    have hv' : v < k := by omega
    have h1 := h ⟨v, hv'⟩
    rw [varMap_def]
    simpa [hlt, mul_one, Nat.mod_one, zero_add, Nat.div_one,
      List.getElem?_eq_getElem hlt] using h1

/-! ### 5. General Technical Lemma (Lemma 5.3) -/

private lemma peDefinable_mul_three {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 3 {a : Fin 3 → G | a 0 * a 1 = a 2} := by
  refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
    fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
  constructor
  · intro h
    refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    simp [h]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    have h1 : σ 1 = a 1 := hσ 1
    have h2 : σ 2 = a 2 := hσ 2
    rw [h0, h1, h2] at hEq
    exact eq_of_mul_inv_eq_one hEq

private lemma peDefinable_isOne {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) :
    Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 = 1} := by
  refine ⟨[⟨[FreeGroup.of (.inr 0)], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GroupEqWord.eval_of_inr]
  constructor
  · intro h; exact ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, h⟩
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    rwa [← h0]

/-- Subgroup-ambient version of the general technical lemma (Lemma 5.3):
if `H ≤ G` is normal and PE-definable in `(G, P, R)`, `s₁, s₂ ∈ H` admit biorthogonal
homomorphisms `φ₁, φ₂ : G →* Multiplicative ℤ` whose restrictions `R_{s₁}, R_{s₂}, R_{s₁, s₂}` to
`H` are PE-definable in `(G, P, R)`, and Condition `(2)` holds on `H ∩ ker φ₁` via a formula `Φ`
over `(G, P, R)`, then the ring `ℤ` is PE-interpretable in `(G, P, R)`. -/
theorem isPEInterpretableRing_int_of_technical_subgroup {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G))
    (H : Subgroup G) (hH_norm : H.Normal)
    (s₁ s₂ : G) (hs₁ : s₁ ∈ H) (hs₂ : s₂ ∈ H)
    (φ₁ φ₂ : G →* Multiplicative ℤ)
    (hφ₁₁ : φ₁ s₁ = Multiplicative.ofAdd 1) (hφ₁₂ : φ₁ s₂ = 1)
    (hφ₂₁ : φ₂ s₁ = 1) (hφ₂₂ : φ₂ s₂ = Multiplicative.ofAdd 1)
    (hH_def : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ H})
    (hR₁ : Set.IsPEDefinableIn P R 2
      {a : Fin 2 → G | a 0 ∈ H ∧ a 1 ∈ H ∧ φ₁ (a 0) = φ₁ (a 1)})
    (hR₁₂ : Set.IsPEDefinableIn P R 2
      {a : Fin 2 → G | a 0 ∈ H ∧ a 1 ∈ H ∧ φ₁ (a 0) = φ₂ (a 1)})
    (hcond2 : ∃ Φ : GroupEqFormula ι, ∀ g : G, g ∈ H → φ₁ g = 1 → ∃ h_g : G, ∀ x : G,
      (∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P R σ) ↔
        x ∈ H ∧ ∃ t : ℤ, ∃ k ∈ H, φ₁ k = 1 ∧ φ₂ k = 1 ∧
          x = h_g⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k * h_g) :
    IsPEInterpretableRing ℤ [] P R := by
  obtain ⟨Φ_H, hΦ_H⟩ := hH_def
  obtain ⟨Φ_one, hΦ_one⟩ := hR₁
  obtain ⟨Φ_onetwo, hΦ_onetwo⟩ := hR₁₂
  obtain ⟨Φ_cond, hΦ_cond⟩ := hcond2
  obtain ⟨Φ_mul, hΦ_mul⟩ := peDefinable_mul_three P R
  obtain ⟨Φ_id, hΦ_id⟩ := peDefinable_isOne P R
  let D : Set G := (H : Set G)
  let interp : D → ℤ := fun g ↦ Multiplicative.toAdd (φ₁ g.1)
  have hsurj : Function.Surjective interp := fun n ↦ by
    refine ⟨⟨s₁ ^ n, H.zpow_mem hs₁ n⟩, ?_⟩
    simp [interp, hφ₁₁, ← ofAdd_zsmul]
  have heq : Set.IsPEDefinableIn P R 2
      {a : Fin 2 → G | ∃ h : ∀ i, a i ∈ D, interp ⟨a 0, h 0⟩ = interp ⟨a 1, h 1⟩} := by
    refine ⟨Φ_one, fun a ↦ ?_⟩
    rw [← hΦ_one a]
    simp only [Set.mem_ofPred_eq, D, SetLike.mem_coe, interp, Fin.forall_fin_two,
      Multiplicative.toAdd.injective.eq_iff]
    exact ⟨fun ⟨⟨h0, h1⟩, hEq⟩ ↦ ⟨h0, h1, hEq⟩, fun ⟨h0, h1, hEq⟩ ↦ ⟨⟨h0, h1⟩, hEq⟩⟩
  have hadd : Set.IsPEDefinableIn P R 3
      {a : Fin 3 → G | ∃ h : ∀ i, a i ∈ D,
        interp ⟨a 0, h 0⟩ + interp ⟨a 1, h 1⟩ = interp ⟨a 2, h 2⟩} := by
    let conjAdd : List (List ℕ × GroupEqFormula ι) :=
      [([0], Φ_H), ([1], Φ_H), ([0, 1, 3], Φ_mul), ([3, 2], Φ_one)]
    refine isPEDefinableIn_exists_conjuncts P R 3 4 (by omega) conjAdd ?_ fun a ↦ ?_
    · intro p hp u hu
      simp only [conjAdd, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
    · simp only [conjAdd, conjSat_cons, conjSat_nil, and_true,
        conjSat_singleton_pred P R hΦ_H [0] rfl,
        conjSat_singleton_pred P R hΦ_H [1] rfl,
        conjSat_singleton_pred P R hΦ_mul [0, 1, 3] rfl,
        conjSat_singleton_pred P R hΦ_one [3, 2] rfl]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
        List.getElem_cons_succ, Set.mem_ofPred_eq, D, SetLike.mem_coe, interp]
      constructor
      · rintro ⟨hmem, hsum⟩
        have ha0 := hmem 0
        have ha1 := hmem 1
        have ha2 := hmem 2
        refine ⟨fun v ↦ match v with | 0 => a 0 | 1 => a 1 | 2 => a 2 | _ => a 0 * a 1,
          fun i ↦ by fin_cases i <;> rfl, ha0, ha1, rfl, H.mul_mem ha0 ha1, ha2, ?_⟩
        apply Multiplicative.toAdd.injective
        simpa [map_mul, toAdd_mul] using hsum
      · rintro ⟨σ, hσ, ha0, ha1, hmul, -, ha2, hφ⟩
        have h0 : σ 0 = a 0 := hσ 0
        have h1 : σ 1 = a 1 := hσ 1
        have h2 : σ 2 = a 2 := hσ 2
        rw [h0] at ha0 hmul
        rw [h1] at ha1 hmul
        rw [h2] at ha2 hφ
        rw [← hmul] at hφ
        refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
        have h1' := congrArg Multiplicative.toAdd hφ
        simpa [map_mul, toAdd_mul] using h1'
  have hmul : Set.IsPEDefinableIn P R 3
      {a : Fin 3 → G | ∃ h : ∀ i, a i ∈ D,
        interp ⟨a 0, h 0⟩ * interp ⟨a 1, h 1⟩ = interp ⟨a 2, h 2⟩} := by
    let S_cond : Set (Fin 2 → G) :=
      {p | ∃ σ : ℕ → G, σ 0 = p 0 ∧ σ 1 = p 1 ∧ Φ_cond.Satisfies P R σ}
    have hS_cond : ∀ p : Fin 2 → G, p ∈ S_cond ↔
        ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = p i) ∧ Φ_cond.Satisfies P R σ := fun p ↦ by
      simp only [S_cond, Set.mem_ofPred_eq, Fin.forall_fin_two]
      exact ⟨fun ⟨σ, h0, h1, hs⟩ ↦ ⟨σ, ⟨h0, h1⟩, hs⟩, fun ⟨σ, ⟨h0, h1⟩, hs⟩ ↦ ⟨σ, h0, h1, hs⟩⟩
    let conjMul : List (List ℕ × GroupEqFormula ι) :=
      [([3, 4], Φ_cond), ([0, 3], Φ_onetwo), ([3, 5], Φ_one), ([5], Φ_id),
        ([1, 4], Φ_one), ([2, 4], Φ_onetwo)]
    refine isPEDefinableIn_exists_conjuncts P R 3 6 (by omega) conjMul ?_ fun a ↦ ?_
    · intro p hp u hu
      simp only [conjMul, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
    · simp only [conjMul, conjSat_cons, conjSat_nil, and_true,
        conjSat_singleton_pred P R hS_cond [3, 4] rfl,
        conjSat_singleton_pred P R hΦ_onetwo [0, 3] rfl,
        conjSat_singleton_pred P R hΦ_one [3, 5] rfl,
        conjSat_singleton_pred P R hΦ_id [5] rfl,
        conjSat_singleton_pred P R hΦ_one [1, 4] rfl,
        conjSat_singleton_pred P R hΦ_onetwo [2, 4] rfl]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ, S_cond, Set.mem_ofPred_eq, D, SetLike.mem_coe, interp]
      constructor
      · rintro ⟨hmem, hprod⟩
        have ha0 := hmem 0
        have ha1 := hmem 1
        have ha2 := hmem 2
        let t₀ : ℤ := Multiplicative.toAdd (φ₁ (a 0))
        let t₁ : ℤ := Multiplicative.toAdd (φ₁ (a 1))
        let t₂ : ℤ := Multiplicative.toAdd (φ₁ (a 2))
        let b : G := s₂ ^ t₀
        have hbH : b ∈ H := H.zpow_mem hs₂ t₀
        have hbφ₁ : φ₁ b = 1 := by simp [b, hφ₁₂]
        have hbφ₂ : φ₂ b = φ₁ (a 0) := by
          simp [b, hφ₂₂, ← ofAdd_zsmul, t₀]
        obtain ⟨h_b, hh_b⟩ := hΦ_cond b hbH hbφ₁
        let c : G := h_b⁻¹ * (s₁ * b) ^ t₁ * h_b
        have hcH : c ∈ H := by
          have hpow : (s₁ * b) ^ t₁ ∈ H := H.zpow_mem (H.mul_mem hs₁ hbH) t₁
          simpa [c, mul_assoc] using hH_norm.conj_mem' ((s₁ * b) ^ t₁) hpow h_b
        have hcond_c : ∃ τ : ℕ → G, τ 0 = b ∧ τ 1 = c ∧ Φ_cond.Satisfies P R τ := by
          refine (hh_b c).mpr ⟨hcH, t₁, 1, H.one_mem, map_one _, map_one _, ?_⟩
          have hb_pow : s₂ ^ Multiplicative.toAdd (φ₂ b) = b := by
            simp [b, hbφ₂, t₀]
          simp [c, hb_pow]
        have hcφ₁ : φ₁ c = φ₁ (a 1) := by
          simp [c, map_mul, map_inv, map_zpow, hφ₁₁, hbφ₁, ← ofAdd_zsmul, t₁]
        have hcφ₂ : φ₂ c = Multiplicative.ofAdd (t₀ * t₁) := by
          apply Multiplicative.toAdd.injective
          simp [c, hbφ₂, hφ₂₁, t₀, mul_comm]
        have hprod' : t₀ * t₁ = t₂ := hprod
        have hcφ₂' : φ₁ (a 2) = φ₂ c := by
          rw [hcφ₂, hprod']
          simp [t₂]
        exact ⟨fun v ↦ match v with
            | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => b | 4 => c | _ => 1,
          fun i ↦ by fin_cases i <;> rfl,
          hcond_c,
          ⟨ha0, hbH, hbφ₂.symm⟩,
          ⟨hbH, H.one_mem, by simp [hbφ₁]⟩,
          rfl,
          ⟨ha1, hcH, hcφ₁.symm⟩,
          ⟨ha2, hcH, hcφ₂'⟩⟩
      · rintro ⟨σ, hσ, hcond, ⟨ha0, hbH, h0b⟩, ⟨-, -, hb1⟩, h5, ⟨ha1, hcH, h1c⟩, ⟨ha2, -, h2c⟩⟩
        have h0 : σ 0 = a 0 := hσ 0
        have h1 : σ 1 = a 1 := hσ 1
        have h2 : σ 2 = a 2 := hσ 2
        rw [h0] at ha0 h0b
        rw [h1] at ha1 h1c
        rw [h2] at ha2 h2c
        have h5' : σ 5 = 1 := h5
        rw [h5', map_one] at hb1
        obtain ⟨h_b, hh_b⟩ := hΦ_cond (σ 3) hbH hb1
        obtain ⟨-, t, k, -, hk₁, hk₂, hc_eq⟩ := (hh_b (σ 4)).mp hcond
        have hφ₁_c : φ₁ (σ 4) = Multiplicative.ofAdd t := by
          apply Multiplicative.toAdd.injective
          simp [hc_eq, hφ₁₁, hφ₁₂, hk₁]
        have ht : t = Multiplicative.toAdd (φ₁ (a 1)) := by
          have hEq : φ₁ (a 1) = Multiplicative.ofAdd t := h1c.trans hφ₁_c
          simpa using (congrArg Multiplicative.toAdd hEq).symm
        have hφ₂_c : φ₂ (σ 4) =
            Multiplicative.ofAdd (Multiplicative.toAdd (φ₂ (σ 3)) * t) := by
          apply Multiplicative.toAdd.injective
          simp [hc_eq, hφ₂₁, hφ₂₂, hk₂, mul_comm]
        have hφ₂_3 : Multiplicative.toAdd (φ₂ (σ 3)) = Multiplicative.toAdd (φ₁ (a 0)) := by
          rw [← h0b]
        refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
        have h2c' := congrArg Multiplicative.toAdd (h2c.trans hφ₂_c)
        simpa [hφ₂_3, ht] using h2c'.symm
  exact .of_dimOne ℤ [] P R D interp hsurj ⟨Φ_H, hΦ_H⟩ hadd hmul heq fun _ h ↦ by cases h

/-- Subgroup-ambient undecidability conclusion of the general technical lemma (Lemma 5.3). -/
theorem not_isDecidableDP_of_technical_subgroup {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G))
    (H : Subgroup G) (hH_norm : H.Normal)
    (s₁ s₂ : G) (hs₁ : s₁ ∈ H) (hs₂ : s₂ ∈ H)
    (φ₁ φ₂ : G →* Multiplicative ℤ)
    (hφ₁₁ : φ₁ s₁ = Multiplicative.ofAdd 1) (hφ₁₂ : φ₁ s₂ = 1)
    (hφ₂₁ : φ₂ s₁ = 1) (hφ₂₂ : φ₂ s₂ = Multiplicative.ofAdd 1)
    (hH_def : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 ∈ H})
    (hR₁ : Set.IsPEDefinableIn P R 2
      {a : Fin 2 → G | a 0 ∈ H ∧ a 1 ∈ H ∧ φ₁ (a 0) = φ₁ (a 1)})
    (hR₁₂ : Set.IsPEDefinableIn P R 2
      {a : Fin 2 → G | a 0 ∈ H ∧ a 1 ∈ H ∧ φ₁ (a 0) = φ₂ (a 1)})
    (hcond2 : ∃ Φ : GroupEqFormula ι, ∀ g : G, g ∈ H → φ₁ g = 1 → ∃ h_g : G, ∀ x : G,
      (∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P R σ) ↔
        x ∈ H ∧ ∃ t : ℤ, ∃ k ∈ H, φ₁ k = 1 ∧ φ₂ k = 1 ∧
          x = h_g⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k * h_g) :
    ¬ IsDecidableDP P R :=
  not_isDecidableDP_of_isPEInterpretableRing_int P R
    (isPEInterpretableRing_int_of_technical_subgroup P R H hH_norm s₁ s₂ hs₁ hs₂ φ₁ φ₂
      hφ₁₁ hφ₁₂ hφ₂₁ hφ₂₂ hH_def hR₁ hR₁₂ hcond2)

/-- **General Technical Lemma (Ring Interpretation)** (Lemma 5.3):
if `s₁, s₂ : G` admit biorthogonal homomorphisms `φ₁, φ₂ : G →* Multiplicative ℤ` such that
`relElem φ₁`, `relElem φ₂`, and `relPair φ₁ φ₂` are PE-definable in `(G, ab)` and Condition `(2)`
holds on `KSubgroup ![φ₁]` (`ker φ₁`), then `ℤ` is PE-interpretable in `(G, P, abelianPredSpec G)`.
-/
theorem isPEInterpretableRing_int_of_technical {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (s₁ s₂ : G)
    (φ₁ φ₂ : G →* Multiplicative ℤ)
    (hφ₁₁ : φ₁ s₁ = Multiplicative.ofAdd 1) (hφ₁₂ : φ₁ s₂ = 1)
    (hφ₂₁ : φ₂ s₁ = 1) (hφ₂₂ : φ₂ s₂ = Multiplicative.ofAdd 1)
    (hR₁ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relElem φ₁))
    (_hR₂ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relElem φ₂))
    (hR₁₂ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relPair φ₁ φ₂))
    (hcond2 : ∃ Φ : GroupEqFormula ι, ∀ g ∈ KSubgroup ![φ₁], ∃ h_g : G, ∀ x : G,
      (∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P (abelianPredSpec G) σ) ↔
        ∃ t : ℤ, ∃ k ∈ KSubgroup ![φ₁, φ₂],
          x = h_g⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k * h_g) :
    IsPEInterpretableRing ℤ [] P (abelianPredSpec G) := by
  have htop_def : Set.IsPEDefinableIn P (abelianPredSpec G) 1
      {a : Fin 1 → G | a 0 ∈ (⊤ : Subgroup G)} :=
    ⟨[⟨[], []⟩], fun a ↦ by
      simp only [Set.mem_ofPred_eq, Subgroup.mem_top, GroupEqFormula.satisfies_def,
        List.mem_singleton, exists_eq_left, GroupEqClause.satisfies_def, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_self, true_iff]
      exact ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, trivial⟩⟩
  have hR₁' : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {a : Fin 2 → G | a 0 ∈ (⊤ : Subgroup G) ∧ a 1 ∈ (⊤ : Subgroup G) ∧ φ₁ (a 0) = φ₁ (a 1)} :=
    Set.IsPEDefinableIn.congr (Set.ext fun a ↦ by simp [relElem]) hR₁
  have hR₁₂' : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {a : Fin 2 → G | a 0 ∈ (⊤ : Subgroup G) ∧ a 1 ∈ (⊤ : Subgroup G) ∧ φ₁ (a 0) = φ₂ (a 1)} :=
    Set.IsPEDefinableIn.congr (Set.ext fun a ↦ by simp [relPair]) hR₁₂
  refine isPEInterpretableRing_int_of_technical_subgroup P (abelianPredSpec G) ⊤ inferInstance
    s₁ s₂ trivial trivial φ₁ φ₂ hφ₁₁ hφ₁₂ hφ₂₁ hφ₂₂ htop_def hR₁' hR₁₂' ?_
  obtain ⟨Φ, hΦ⟩ := hcond2
  refine ⟨Φ, fun g _ hg1 ↦ ?_⟩
  have hgK : g ∈ KSubgroup ![φ₁] := by
    rw [mem_kSubgroup_iff]
    intro i; fin_cases i; exact hg1
  obtain ⟨h_g, hh_g⟩ := hΦ g hgK
  refine ⟨h_g, fun x ↦ (hh_g x).trans ?_⟩
  simp only [Subgroup.mem_top, true_and, mem_kSubgroup_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨t, k, ⟨hk1, hk2⟩, hx⟩ ↦ ⟨t, k, hk1, hk2, hx⟩,
    fun ⟨t, k, hk1, hk2, hx⟩ ↦ ⟨t, k, ⟨hk1, hk2⟩, hx⟩⟩

/-- **General Technical Lemma (Undecidability)** (Lemma 5.3):
under the hypotheses of `isPEInterpretableRing_int_of_technical`, `DP(G, ab)` is undecidable. -/
theorem technical_lemma {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (s₁ s₂ : G)
    (φ₁ φ₂ : G →* Multiplicative ℤ)
    (hφ₁₁ : φ₁ s₁ = Multiplicative.ofAdd 1) (hφ₁₂ : φ₁ s₂ = 1)
    (hφ₂₁ : φ₂ s₁ = 1) (hφ₂₂ : φ₂ s₂ = Multiplicative.ofAdd 1)
    (hR₁ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relElem φ₁))
    (hR₂ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relElem φ₂))
    (hR₁₂ : Set.IsPEDefinableIn P (abelianPredSpec G) 2 (relPair φ₁ φ₂))
    (hcond2 : ∃ Φ : GroupEqFormula ι, ∀ g ∈ KSubgroup ![φ₁], ∃ h_g : G, ∀ x : G,
      (∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P (abelianPredSpec G) σ) ↔
        ∃ t : ℤ, ∃ k ∈ KSubgroup ![φ₁, φ₂],
          x = h_g⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k * h_g) :
    ¬ IsDecidableDPAb P :=
  not_isDecidableDP_of_isPEInterpretableRing_int P (abelianPredSpec G)
    (isPEInterpretableRing_int_of_technical P s₁ s₂ φ₁ φ₂ hφ₁₁ hφ₁₂ hφ₂₁ hφ₂₂
      hR₁ hR₂ hR₁₂ hcond2)

/-- Necessity of biorthogonality (`φ₁ s₂ = 1`): in `Multiplicative ℤ`, `s₁ = ofAdd 1` and
`s₂ = ofAdd (-1)` are distinct abelian-primitive elements satisfying `R₁`, `R₂`, `R₁₂`, and
Condition `(2)` with respect to `φ₁ = id` and `φ₂ = (·)⁻¹`, yet `φ₁ s₂ ≠ 1`. -/
theorem not_biorthogonal_int_counterexample
    (P : Group.Generators (Multiplicative ℤ) Unit) :
    let s₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let s₂ : Multiplicative ℤ := Multiplicative.ofAdd (-1)
    let φ₁ : Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.id _
    let φ₂ : Multiplicative ℤ →* Multiplicative ℤ :=
      { toFun := fun x ↦ x⁻¹, map_one' := inv_one,
        map_mul' := fun x y ↦ mul_comm x⁻¹ y⁻¹ ▸ mul_inv x y }
    s₁ ≠ s₂ ∧ IsAbelianPrimitive s₁ ∧ IsAbelianPrimitive s₂ ∧
      φ₁ s₁ = Multiplicative.ofAdd 1 ∧ φ₂ s₂ = Multiplicative.ofAdd 1 ∧
      Set.IsPEDefinableIn P (abelianPredSpec (Multiplicative ℤ)) 2 (relElem φ₁) ∧
      Set.IsPEDefinableIn P (abelianPredSpec (Multiplicative ℤ)) 2 (relElem φ₂) ∧
      Set.IsPEDefinableIn P (abelianPredSpec (Multiplicative ℤ)) 2 (relPair φ₁ φ₂) ∧
      (∃ Φ : GroupEqFormula Unit, ∀ g ∈ KSubgroup ![φ₁], ∃ h_g : Multiplicative ℤ,
        ∀ x : Multiplicative ℤ,
          (∃ σ : ℕ → Multiplicative ℤ, σ 0 = g ∧ σ 1 = x ∧
            Φ.Satisfies P (abelianPredSpec (Multiplicative ℤ)) σ) ↔
          ∃ t : ℤ, ∃ k ∈ KSubgroup ![φ₁, φ₂],
            x = h_g⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k * h_g) ∧
      φ₁ s₂ ≠ 1 := by
  intro s₁ s₂ φ₁ φ₂
  refine ⟨by decide, (isAbelianPrimitive_iff_exists_hom_int s₁).mpr ⟨φ₁, rfl⟩,
    (isAbelianPrimitive_iff_exists_hom_int s₂).mpr ⟨φ₂, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_,
    by decide⟩
  · exact Set.IsPEDefinableIn.congr (Set.ext fun a ↦ by simp [relElem, φ₁])
      (isPEDefinableIn_eq P (abelianPredSpec (Multiplicative ℤ)))
  · exact Set.IsPEDefinableIn.congr (Set.ext fun a ↦ by simp [relElem, φ₂, inv_inj])
      (isPEDefinableIn_eq P (abelianPredSpec (Multiplicative ℤ)))
  · refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1)], []⟩], fun a ↦ ?_⟩
    simp only [relPair, Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton,
      exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, GroupEqWord.eval_mul, GroupEqWord.eval_of_inr, φ₁, φ₂,
      MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h
      refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      simp [h]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      rw [h0, h1] at hEq
      exact eq_inv_of_mul_eq_one_left hEq
  · refine ⟨[⟨[], []⟩], fun g hg ↦ ⟨1, fun x ↦ ?_⟩⟩
    have hg1 : g = 1 := by
      have := (mem_kSubgroup_iff ![φ₁] g).mp hg 0
      simpa [φ₁] using this
    subst hg1
    simp only [GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self,
      inv_one, one_mul, mul_one, map_one, toAdd_one, zpow_zero, mem_kSubgroup_iff,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, φ₁, φ₂,
      MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, inv_eq_one]
    constructor
    · intro _
      exact ⟨Multiplicative.toAdd x, Multiplicative.toAdd.injective (by simp [s₁])⟩
    · rintro -
      exact ⟨fun i ↦ match i with | 0 => 1 | _ => x, rfl, rfl, trivial⟩

end Papers.arxiv_2204_13946.Technical
