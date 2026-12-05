module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00654.StdConstantModels
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed Relation Families, Non-Standard Square R-Models, and Strong Soundness

Formalizes under standard Lean axioms the second half of Section 2 of Stepan L. Kuznetsov,
*Relational Models for the Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1`
(LMCS 19(4:32), 2023): $\mathcal{A}$-unit and $\mathcal{A}$-zero algebras (`Df:Aunit`), refutation
and sharp repair of the naive $W \times \mathrm{Fin}\, 2$ product family (`Erratum 1`), algebraic
laws for $\mathcal{A}$-zeros and $\mathcal{A}$-units (Lemmas 2.3 and 2.4), non-standard square
R-models $\mathcal{M}^{\mathcal{A}}$ (`Df:RmodNS`), strong soundness of
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (`Prop:sound`), non-derivability of the
Andréka–Mikulás 2011 counterexamples, and a non-vacuity witness over $\mathbb{Q}$.

## Main declarations

- `IsRelClosed`, `IsFamilyUnit`, `IsFamilyZero`, `isFamilyUnit_unique`, `isFamilyZero_unique`:
  closed families of binary relations and uniqueness of $\mathcal{A}$-units and
  $\mathcal{A}$-zeros.
- `naiveLiftRel`, `naiveFamily`, `not_isRelClosed_naiveFamily`, `monotoneRelFamily`: Erratum 1
  refutation of closure under $\backslash, /$ for the naive $W \times \mathrm{Fin}\, 2$ lifting and
  its sharp antitone/monotone repair.
- `familyZero_comp_eq`, `comp_familyZero_eq`, `sqRdiv_familyUnit`, `sqLdiv_familyUnit`,
  `familyUnit_subset_iff_id_subset`, `id_subset_familyUnit`: algebraic laws for
  $\mathcal{A}$-zeros and $\mathcal{A}$-units (Lemmas 2.3 and 2.4).
- `NonstdSquareRModel`, `NonstdSquareRModel.toSquareRModel`, `LEwuzDeriv.sound`,
  `lewuz_isStronglySound`: non-standard square R-models, constant-free reduct, and strong
  soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `not_lewuzDeriv_andrekaMikulas`, `andrekaMikulas_counterexample`,
  `andrekaMikulas_contraction_counterexample`: Andréka–Mikulás 2011 counterexamples.
- `exists_nonstdSquareRModel_nontrivial`: concrete non-vacuity witness over $\mathbb{Q}$ with
  $U_{\mathcal{A}} \neq \delta$, $Z_{\mathcal{A}} \neq \varnothing$, and
  $Z_{\mathcal{A}} \neq U_{\mathcal{A}}$.

## Source correspondence

- Section 2 (`Rmod_unit_jour.tex` lines 385–450): Definition 2.2 (`Df:Aunit`), Lemmas 2.3
  (`Lm:zerozero`) and 2.4 (`Lm:deltaunit`), Definition 2.5 (`Df:RmodNS`), and Proposition 2.6
  (`Prop:sound`).

## Formalization Notes

- **Erratum 1 (`Rmod_unit_jour.tex:397`)**: The example defining $\mathcal{A}$ as the range of
  $R \mapsto R'$ on $W \times \{1, 2\}$ via $(x, i) R' (y, j) \iff xRy \wedge i \le j$ is not
  closed under $\backslash$ or $/$ for any non-empty $W$, because $\varnothing' \backslash
  \varnothing' = \varnothing' / \varnothing' = (W \times \{1,2\})^2 \notin \mathcal{A}$.
  Refuted unconditionally (`not_isRelClosed_naiveFamily`) and repaired via `monotoneRelFamily`,
  consisting of relations antitone in the first coordinate and monotone in the second.
-/

public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Closed Relation Families, $\mathcal{A}$-Units, $\mathcal{A}$-Zeros, and Erratum 1 -/

/-- A family $\mathcal{A} \subseteq \mathcal{P}(W \times W)$ closed under
$\circ$, $\backslash$, $/$, and $\cap$. -/
structure IsRelClosed {W : Type w} (F : Set (SetRel W W)) : Prop where
  comp_mem : ∀ {R S : SetRel W W}, R ∈ F → S ∈ F → SetRel.comp R S ∈ F
  sqLdiv_mem : ∀ {R S : SetRel W W}, R ∈ F → S ∈ F → sqLdiv R S ∈ F
  sqRdiv_mem : ∀ {S R : SetRel W W}, S ∈ F → R ∈ F → sqRdiv S R ∈ F
  inter_mem : ∀ {R S : SetRel W W}, R ∈ F → S ∈ F → R ∩ S ∈ F

lemma isRelClosed_iff {W : Type w} (F : Set (SetRel W W)) :
    IsRelClosed F ↔
      (∀ {R S : SetRel W W}, R ∈ F → S ∈ F → SetRel.comp R S ∈ F) ∧
      (∀ {R S : SetRel W W}, R ∈ F → S ∈ F → sqLdiv R S ∈ F) ∧
      (∀ {S R : SetRel W W}, S ∈ F → R ∈ F → sqRdiv S R ∈ F) ∧
      (∀ {R S : SetRel W W}, R ∈ F → S ∈ F → R ∩ S ∈ F) :=
  ⟨fun h => ⟨h.comp_mem, h.sqLdiv_mem, h.sqRdiv_mem, h.inter_mem⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Predicate stating that `UA` is an $\mathcal{A}$-unit of `F`: `UA ∈ F` and
$U_{\mathcal{A}} \circ R = R = R \circ U_{\mathcal{A}}$ for all $R \in \mathcal{A}$. -/
structure IsFamilyUnit {W : Type w} (F : Set (SetRel W W)) (UA : SetRel W W) : Prop where
  mem : UA ∈ F
  comp_left : ∀ {R : SetRel W W}, R ∈ F → SetRel.comp UA R = R
  comp_right : ∀ {R : SetRel W W}, R ∈ F → SetRel.comp R UA = R

lemma isFamilyUnit_iff {W : Type w} (F : Set (SetRel W W)) (UA : SetRel W W) :
    IsFamilyUnit F UA ↔ UA ∈ F ∧
      (∀ {R : SetRel W W}, R ∈ F → SetRel.comp UA R = R) ∧
      (∀ {R : SetRel W W}, R ∈ F → SetRel.comp R UA = R) :=
  ⟨fun h => ⟨h.mem, h.comp_left, h.comp_right⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Predicate stating that `ZA` is an $\mathcal{A}$-zero of `F`: `ZA ∈ F` and
$Z_{\mathcal{A}} \subseteq R$ for all $R \in \mathcal{A}$. -/
structure IsFamilyZero {W : Type w} (F : Set (SetRel W W)) (ZA : SetRel W W) : Prop where
  mem : ZA ∈ F
  subset_mem : ∀ {R : SetRel W W}, R ∈ F → ZA ⊆ R

lemma isFamilyZero_iff {W : Type w} (F : Set (SetRel W W)) (ZA : SetRel W W) :
    IsFamilyZero F ZA ↔ ZA ∈ F ∧ ∀ {R : SetRel W W}, R ∈ F → ZA ⊆ R :=
  ⟨fun h => ⟨h.mem, h.subset_mem⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Uniqueness of the $\mathcal{A}$-unit. -/
theorem isFamilyUnit_unique {W : Type w} {F : Set (SetRel W W)} {UA UA' : SetRel W W}
    (h : IsFamilyUnit F UA) (h' : IsFamilyUnit F UA') : UA = UA' :=
  (h'.comp_left h.mem).symm.trans (h.comp_right h'.mem)

/-- Uniqueness of the $\mathcal{A}$-zero. -/
theorem isFamilyZero_unique {W : Type w} {F : Set (SetRel W W)} {ZA ZA' : SetRel W W}
    (h : IsFamilyZero F ZA) (h' : IsFamilyZero F ZA') : ZA = ZA' :=
  Set.Subset.antisymm (h.subset_mem h'.mem) (h'.subset_mem h.mem)

/-- Any $\mathcal{A}$-zero equals $\bigcap \mathcal{A}$. -/
theorem isFamilyZero_eq_sInter {W : Type w} {F : Set (SetRel W W)} {ZA : SetRel W W}
    (h : IsFamilyZero F ZA) : ZA = ⋂₀ F := by
  ext p; exact ⟨fun hp R hR => h.subset_mem hR hp, fun hp => hp ZA h.mem⟩

/-- Naive lifting $R \mapsto R'$ on $W \times \mathrm{Fin}\, 2$ defined by
$((x, i), (y, j)) \in R' \iff (x, y) \in R \wedge i \le j$. -/
def naiveLiftRel {W : Type w} (R : SetRel W W) : SetRel (W × Fin 2) (W × Fin 2) :=
  { p | (p.1.1, p.2.1) ∈ R ∧ p.1.2 ≤ p.2.2 }

lemma naiveLiftRel_def {W : Type w} (R : SetRel W W) :
    naiveLiftRel R = { p : (W × Fin 2) × (W × Fin 2) | (p.1.1, p.2.1) ∈ R ∧ p.1.2 ≤ p.2.2 } := by
  rw [naiveLiftRel]

@[simp, grind =] lemma mem_naiveLiftRel {W : Type w} (R : SetRel W W)
    (x y : W) (i j : Fin 2) : ((x, i), (y, j)) ∈ naiveLiftRel R ↔ (x, y) ∈ R ∧ i ≤ j := by
  rw [naiveLiftRel]; rfl

@[simp] lemma naiveLiftRel_empty {W : Type w} : naiveLiftRel (∅ : SetRel W W) = ∅ := by
  ext ⟨⟨x, i⟩, ⟨y, j⟩⟩; simp

/-- Family of all relations of the form `naiveLiftRel R` on $W \times \mathrm{Fin}\, 2$. -/
def naiveFamily (W : Type w) : Set (SetRel (W × Fin 2) (W × Fin 2)) := Set.range naiveLiftRel

lemma naiveFamily_def (W : Type w) : naiveFamily W = Set.range naiveLiftRel := by rw [naiveFamily]

@[simp, grind =] lemma mem_naiveFamily {W : Type w} (S : SetRel (W × Fin 2) (W × Fin 2)) :
    S ∈ naiveFamily W ↔ ∃ R : SetRel W W, naiveLiftRel R = S := by rw [naiveFamily]; rfl

private lemma univ_not_mem_naiveFamily {W : Type w} [Nonempty W] :
    (Set.univ : SetRel (W × Fin 2) (W × Fin 2)) ∉ naiveFamily W := by
  intro hmem; rw [mem_naiveFamily] at hmem; rcases hmem with ⟨R, hR⟩
  let w : W := Classical.arbitrary W
  have h10 : ((w, (1 : Fin 2)), (w, (0 : Fin 2))) ∈ naiveLiftRel R := by rw [hR]; trivial
  rw [mem_naiveLiftRel] at h10; exact absurd h10.2 (by decide)

/-- Erratum 1 (`sqLdiv` counterexample): $\varnothing' \backslash \varnothing' = W'^2$ does not
belong to `naiveFamily W` for any non-empty `W`. -/
theorem sqLdiv_naiveLiftRel_empty_not_mem {W : Type w} [Nonempty W] :
    sqLdiv (naiveLiftRel (∅ : SetRel W W)) (naiveLiftRel ∅) ∉ naiveFamily W := by
  have hEq : sqLdiv (naiveLiftRel (∅ : SetRel W W)) (naiveLiftRel ∅) = Set.univ := by
    ext ⟨⟨x, i⟩, ⟨y, j⟩⟩
    rw [sqLdiv_def, relLdiv_def]
    simp
  rw [hEq]; exact univ_not_mem_naiveFamily

/-- Erratum 1 (`sqRdiv` counterexample): $\varnothing' / \varnothing' = W'^2$ does not
belong to `naiveFamily W` for any non-empty `W`. -/
theorem sqRdiv_naiveLiftRel_empty_not_mem {W : Type w} [Nonempty W] :
    sqRdiv (naiveLiftRel (∅ : SetRel W W)) (naiveLiftRel ∅) ∉ naiveFamily W := by
  have hEq : sqRdiv (naiveLiftRel (∅ : SetRel W W)) (naiveLiftRel ∅) = Set.univ := by
    ext ⟨⟨x, i⟩, ⟨y, j⟩⟩
    rw [sqRdiv_def, relRdiv_def]
    simp
  rw [hEq]; exact univ_not_mem_naiveFamily

/-- Erratum 1 disproof: for every non-empty `W`, `naiveFamily W` is NOT closed under $\backslash$
and $/$. -/
theorem not_isRelClosed_naiveFamily {W : Type w} [Nonempty W] : ¬ IsRelClosed (naiveFamily W) := by
  intro hClosed
  have hEmpty : naiveLiftRel (∅ : SetRel W W) ∈ naiveFamily W := (mem_naiveFamily _).mpr ⟨∅, rfl⟩
  exact sqLdiv_naiveLiftRel_empty_not_mem (hClosed.sqLdiv_mem hEmpty hEmpty)

/-- The diagonal relation `SetRel.id` on $W \times \mathrm{Fin}\, 2$ does not belong to
`naiveFamily W` when `W` is non-empty. -/
theorem id_not_mem_naiveFamily {W : Type w} [Nonempty W] :
    (SetRel.id : SetRel (W × Fin 2) (W × Fin 2)) ∉ naiveFamily W := by
  intro hmem; rw [mem_naiveFamily] at hmem; rcases hmem with ⟨R, hR⟩
  let w : W := Classical.arbitrary W
  have h00 : ((w, (0 : Fin 2)), (w, (0 : Fin 2))) ∈ naiveLiftRel R := by rw [hR]; rfl
  have h01 : ((w, (0 : Fin 2)), (w, (1 : Fin 2))) ∈ naiveLiftRel R :=
    (mem_naiveLiftRel R w w 0 1).mpr ⟨((mem_naiveLiftRel R w w 0 0).mp h00).1, by decide⟩
  rw [hR] at h01
  have hEq : (0 : Fin 2) = 1 := by
    simpa using congrArg Prod.snd (show (w, (0 : Fin 2)) = (w, 1) from h01)
  exact absurd hEq (by decide)

/-- Sharp repair of `naiveFamily W`: relations on $W \times \mathrm{Fin}\, 2$ antitone in the first
$\mathrm{Fin}\, 2$ coordinate and monotone in the second $\mathrm{Fin}\, 2$ coordinate. -/
def monotoneRelFamily (W : Type w) : Set (SetRel (W × Fin 2) (W × Fin 2)) :=
  { S | ∀ ⦃x y : W⦄ ⦃i i' j j' : Fin 2⦄,
    ((x, i), (y, j)) ∈ S → i' ≤ i → j ≤ j' → ((x, i'), (y, j')) ∈ S }

lemma monotoneRelFamily_def (W : Type w) : monotoneRelFamily W =
    { S : SetRel (W × Fin 2) (W × Fin 2) | ∀ ⦃x y : W⦄ ⦃i i' j j' : Fin 2⦄,
      ((x, i), (y, j)) ∈ S → i' ≤ i → j ≤ j' → ((x, i'), (y, j')) ∈ S } := by
  rw [monotoneRelFamily]

@[simp, grind =] lemma mem_monotoneRelFamily {W : Type w}
    (S : SetRel (W × Fin 2) (W × Fin 2)) :
    S ∈ monotoneRelFamily W ↔ ∀ ⦃x y : W⦄ ⦃i i' j j' : Fin 2⦄,
      ((x, i), (y, j)) ∈ S → i' ≤ i → j ≤ j' → ((x, i'), (y, j')) ∈ S := by
  rw [monotoneRelFamily]; rfl

/-- Every naive lifting `naiveLiftRel R` belongs to `monotoneRelFamily W`. -/
theorem naiveLiftRel_mem_monotoneRelFamily {W : Type w} (R : SetRel W W) :
    naiveLiftRel R ∈ monotoneRelFamily W := by
  rw [mem_monotoneRelFamily]; intro x y i i' j j' hmem hi hj
  rw [mem_naiveLiftRel] at hmem ⊢; exact ⟨hmem.1, hi.trans (hmem.2.trans hj)⟩

/-- Every element of `naiveFamily W` belongs to `monotoneRelFamily W`. -/
theorem naiveFamily_subset_monotoneRelFamily (W : Type w) :
    naiveFamily W ⊆ monotoneRelFamily W := by
  intro _ hmem; rw [mem_naiveFamily] at hmem; rcases hmem with ⟨R, rfl⟩
  exact naiveLiftRel_mem_monotoneRelFamily R

/-- The repaired family `monotoneRelFamily W` is closed under $\circ$, $\backslash$, $/$, and
$\cap$. -/
theorem isRelClosed_monotoneRelFamily (W : Type w) : IsRelClosed (monotoneRelFamily W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S hR hS; rw [mem_monotoneRelFamily] at hR hS ⊢
    intro x y i i' j j' hComp hi hj; rcases hComp with ⟨⟨z, k⟩, hxz, hzy⟩
    exact ⟨(z, k), hR hxz hi le_rfl, hS hzy le_rfl hj⟩
  · intro R S hR hS; rw [mem_monotoneRelFamily] at hR hS ⊢
    intro x y i i' j j' hLdiv hi hj
    exact ⟨trivial, fun ⟨w, k⟩ hw => hS (hLdiv.2 (w, k) (hR hw le_rfl hi)) le_rfl hj⟩
  · intro S R hS hR; rw [mem_monotoneRelFamily] at hS hR ⊢
    intro x y i i' j j' hRdiv hi hj
    exact ⟨trivial, fun ⟨w, k⟩ hw => hS (hRdiv.2 (w, k) (hR hw hj le_rfl)) hi le_rfl⟩
  · intro R S hR hS; rw [mem_monotoneRelFamily] at hR hS ⊢
    intro x y i i' j j' hInter hi hj; exact ⟨hR hInter.1 hi hj, hS hInter.2 hi hj⟩

/-- Non-diagonal unit relation $\delta' = \{((x, i), (x, j)) \mid i \le j\}$ on
$W \times \mathrm{Fin}\, 2$. -/
def deltaLift (W : Type w) : SetRel (W × Fin 2) (W × Fin 2) :=
  naiveLiftRel (SetRel.id : SetRel W W)

lemma deltaLift_def (W : Type w) : deltaLift W = naiveLiftRel (SetRel.id : SetRel W W) := by
  rw [deltaLift]

@[simp, grind =] lemma mem_deltaLift {W : Type w} (x y : W) (i j : Fin 2) :
    ((x, i), (y, j)) ∈ deltaLift W ↔ x = y ∧ i ≤ j := by
  rw [deltaLift, mem_naiveLiftRel]; rfl

/-- `deltaLift W` is the $\mathcal{A}$-unit of `monotoneRelFamily W`. -/
theorem isFamilyUnit_monotoneRelFamily (W : Type w) :
    IsFamilyUnit (monotoneRelFamily W) (deltaLift W) := by
  refine ⟨by rw [deltaLift]; exact naiveLiftRel_mem_monotoneRelFamily SetRel.id, ?_, ?_⟩
  · intro R hR; rw [mem_monotoneRelFamily] at hR; ext ⟨⟨x, i⟩, ⟨y, j⟩⟩; constructor
    · rintro ⟨⟨z, k⟩, hxz, hky⟩; rw [mem_deltaLift] at hxz; rcases hxz with ⟨rfl, hik⟩
      exact hR hky hik le_rfl
    · intro hxy; exact ⟨(x, i), (mem_deltaLift x x i i).mpr ⟨rfl, le_rfl⟩, hxy⟩
  · intro R hR; rw [mem_monotoneRelFamily] at hR; ext ⟨⟨x, i⟩, ⟨y, j⟩⟩; constructor
    · rintro ⟨⟨z, k⟩, hxz, hky⟩; rw [mem_deltaLift] at hky; rcases hky with ⟨rfl, hkj⟩
      exact hR hxz le_rfl hkj
    · intro hxy; exact ⟨(y, j), hxy, (mem_deltaLift y y j j).mpr ⟨rfl, le_rfl⟩⟩

/-- When `W` is non-empty, `deltaLift W` differs from the diagonal `SetRel.id`. -/
theorem deltaLift_ne_id {W : Type w} [Nonempty W] :
    deltaLift W ≠ (SetRel.id : SetRel (W × Fin 2) (W × Fin 2)) := by
  intro hEq; let w : W := Classical.arbitrary W
  have hmem : ((w, (0 : Fin 2)), (w, (1 : Fin 2))) ∈ deltaLift W :=
    (mem_deltaLift w w 0 1).mpr ⟨rfl, by decide⟩
  rw [hEq] at hmem
  have h01 : (0 : Fin 2) = 1 := by
    simpa using congrArg Prod.snd (show (w, (0 : Fin 2)) = (w, 1) from hmem)
  exact absurd h01 (by decide)

/-- The empty relation is the $\mathcal{A}$-zero of `monotoneRelFamily W`. -/
theorem isFamilyZero_monotoneRelFamily (W : Type w) : IsFamilyZero (monotoneRelFamily W) ∅ :=
  ⟨(mem_monotoneRelFamily _).mpr fun _ _ _ _ _ _ h => False.elim h, fun _ => Set.empty_subset _⟩

/-! ### Algebraic Laws for $\mathcal{A}$-Zeros and $\mathcal{A}$-Units (Lemmas 2.3 and 2.4) -/

/-- Lemma 2.3 (`Lm:zerozero`, left): $Z_{\mathcal{A}} \circ R = Z_{\mathcal{A}}$ for all
$R \in \mathcal{A}$. -/
theorem familyZero_comp_eq {W : Type w} {F : Set (SetRel W W)} {ZA R : SetRel W W}
    (hF : IsRelClosed F) (hZ : IsFamilyZero F ZA) (hR : R ∈ F) : SetRel.comp ZA R = ZA :=
  Set.Subset.antisymm (comp_subset_iff_subset_sqRdiv.mpr (hZ.subset_mem (hF.sqRdiv_mem hZ.mem hR)))
    (hZ.subset_mem (hF.comp_mem hZ.mem hR))

/-- Lemma 2.3 (`Lm:zerozero`, right): $R \circ Z_{\mathcal{A}} = Z_{\mathcal{A}}$ for all
$R \in \mathcal{A}$. -/
theorem comp_familyZero_eq {W : Type w} {F : Set (SetRel W W)} {ZA R : SetRel W W}
    (hF : IsRelClosed F) (hZ : IsFamilyZero F ZA) (hR : R ∈ F) : SetRel.comp R ZA = ZA :=
  Set.Subset.antisymm (comp_subset_iff_subset_sqLdiv.mpr (hZ.subset_mem (hF.sqLdiv_mem hR hZ.mem)))
    (hZ.subset_mem (hF.comp_mem hR hZ.mem))

/-- Auxiliary step in Lemma 2.4: $R / U_{\mathcal{A}} = R$ for $R \in \mathcal{A}$. -/
theorem sqRdiv_familyUnit {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) : sqRdiv R UA = R := by
  refine Set.Subset.antisymm ?_ (comp_subset_iff_subset_sqRdiv.mp (hU.comp_right hR).subset)
  rw [← hU.comp_right (hF.sqRdiv_mem hR hU.mem)]; exact sqRdiv_comp_subset R UA

/-- Symmetric division law for the $\mathcal{A}$-unit: $U_{\mathcal{A}} \backslash R = R$ for
$R \in \mathcal{A}$. -/
theorem sqLdiv_familyUnit {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) : sqLdiv UA R = R := by
  refine Set.Subset.antisymm ?_ (comp_subset_iff_subset_sqLdiv.mp (hU.comp_left hR).subset)
  rw [← hU.comp_left (hF.sqLdiv_mem hU.mem hR)]; exact comp_sqLdiv_subset UA R

theorem familyUnit_eq_sqRdiv_unit {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) : R = sqRdiv R UA :=
  (sqRdiv_familyUnit hF hU hR).symm

theorem familyUnit_eq_sqLdiv_unit {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) : R = sqLdiv UA R :=
  (sqLdiv_familyUnit hF hU hR).symm

/-- Lemma 2.4 (`Lm:deltaunit`): for $R \in \mathcal{A}$, $U_{\mathcal{A}} \subseteq R$ iff
$\delta \subseteq R$. -/
theorem familyUnit_subset_iff_id_subset {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) : UA ⊆ R ↔ SetRel.id ⊆ R := by
  rw [← SetRel.id_comp UA, comp_subset_iff_subset_sqRdiv, sqRdiv_familyUnit hF hU hR]

/-- Corollary of Lemma 2.4: $\delta \subseteq U_{\mathcal{A}}$. -/
theorem id_subset_familyUnit {W : Type w} {F : Set (SetRel W W)} {UA : SetRel W W}
    (hF : IsRelClosed F) (hU : IsFamilyUnit F UA) : SetRel.id ⊆ UA :=
  (familyUnit_subset_iff_id_subset hF hU hU.mem).mp Set.Subset.rfl

/-! ### Non-Standard Square R-Models and Strong Soundness (Definition 2.5 & Prop 2.6) -/

/-- A non-standard square R-model
$\mathcal{M}^{\mathcal{A}} = (W, \mathcal{A}, U_{\mathcal{A}}, Z_{\mathcal{A}}, v)$. -/
structure NonstdSquareRModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/
  nonempty : Nonempty W
  /-- Closed family $\mathcal{A} \subseteq \mathcal{P}(W \times W)$. -/
  family : Set (SetRel W W)
  relClosed : IsRelClosed family
  /-- Distinguished $\mathcal{A}$-unit $U_{\mathcal{A}} \in \mathcal{A}$. -/
  unitRel : SetRel W W
  unitRel_isUnit : IsFamilyUnit family unitRel
  /-- Distinguished $\mathcal{A}$-zero $Z_{\mathcal{A}} \in \mathcal{A}$. -/
  zeroRel : SetRel W W
  zeroRel_isZero : IsFamilyZero family zeroRel
  /-- Formula valuation $v : \mathrm{Fm} \to \mathcal{A}$. -/
  val : Formula α → SetRel W W
  val_mem : ∀ A : Formula α, val A ∈ family
  val_mul : ∀ A B : Formula α, val (.mul A B) = SetRel.comp (val A) (val B)
  val_ldiv : ∀ A B : Formula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  val_rdiv : ∀ B A : Formula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  val_inter : ∀ A B : Formula α, val (.inter A B) = val A ∩ val B
  val_one : val .one = unitRel
  val_zero : val .zero = zeroRel

namespace NonstdSquareRModel

attribute [scoped simp, scoped grind =] val_mul val_ldiv val_rdiv val_inter val_one val_zero

@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : NonstdSquareRModel α W}
    (hF : M₁.family = M₂.family) (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  have hU : M₁.unitRel = M₂.unitRel := by rw [← M₁.val_one, ← M₂.val_one, hval]
  have hZ : M₁.zeroRel = M₂.zeroRel := by rw [← M₁.val_zero, ← M₂.val_zero, hval]
  cases M₁; cases M₂; simp only [] at hF hU hZ hval; subst hF hU hZ hval; rfl

lemma ext_var {α : Type u} {W : Type w} {M₁ M₂ : NonstdSquareRModel α W}
    (hF : M₁.family = M₂.family) (hU : M₁.unitRel = M₂.unitRel)
    (hZ : M₁.zeroRel = M₂.zeroRel) (hvar : ∀ a : α, M₁.val (.var a) = M₂.val (.var a)) :
    M₁ = M₂ := by
  refine ext hF (funext fun A => ?_)
  induction A <;> simp [*]

/-- Recursive evaluation of `Formula α` into a closed family from `UA`, `ZA`, and `v₀`. -/
def evalNonstdAtom {α : Type u} {W : Type w} (UA ZA : SetRel W W) (v₀ : α → SetRel W W) :
    Formula α → SetRel W W
  | .var a => v₀ a | .zero => ZA | .one => UA
  | .mul A B => SetRel.comp (evalNonstdAtom UA ZA v₀ A) (evalNonstdAtom UA ZA v₀ B)
  | .ldiv A B => sqLdiv (evalNonstdAtom UA ZA v₀ A) (evalNonstdAtom UA ZA v₀ B)
  | .rdiv B A => sqRdiv (evalNonstdAtom UA ZA v₀ B) (evalNonstdAtom UA ZA v₀ A)
  | .inter A B => evalNonstdAtom UA ZA v₀ A ∩ evalNonstdAtom UA ZA v₀ B

@[simp, grind =] lemma evalNonstdAtom_var {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (a : α) : evalNonstdAtom UA ZA v₀ (.var a) = v₀ a := by
  rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_zero {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) : evalNonstdAtom UA ZA v₀ .zero = ZA := by rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_one {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) : evalNonstdAtom UA ZA v₀ .one = UA := by rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_mul {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : Formula α) : evalNonstdAtom UA ZA v₀ (.mul A B) =
      SetRel.comp (evalNonstdAtom UA ZA v₀ A) (evalNonstdAtom UA ZA v₀ B) := by
  rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_ldiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : Formula α) : evalNonstdAtom UA ZA v₀ (.ldiv A B) =
      sqLdiv (evalNonstdAtom UA ZA v₀ A) (evalNonstdAtom UA ZA v₀ B) := by rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_rdiv {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (B A : Formula α) : evalNonstdAtom UA ZA v₀ (.rdiv B A) =
      sqRdiv (evalNonstdAtom UA ZA v₀ B) (evalNonstdAtom UA ZA v₀ A) := by rw [evalNonstdAtom]
@[simp, grind =] lemma evalNonstdAtom_inter {α : Type u} {W : Type w} (UA ZA : SetRel W W)
    (v₀ : α → SetRel W W) (A B : Formula α) : evalNonstdAtom UA ZA v₀ (.inter A B) =
      evalNonstdAtom UA ZA v₀ A ∩ evalNonstdAtom UA ZA v₀ B := by rw [evalNonstdAtom]

lemma evalNonstdAtom_mem {α : Type u} {W : Type w} {F : Set (SetRel W W)}
    (hF : IsRelClosed F) {UA ZA : SetRel W W} (hU : UA ∈ F) (hZ : ZA ∈ F)
    {v₀ : α → SetRel W W} (hv₀ : ∀ a : α, v₀ a ∈ F) :
    ∀ A : Formula α, evalNonstdAtom UA ZA v₀ A ∈ F
  | .var a => hv₀ a | .zero => hZ | .one => hU
  | .mul A B => hF.comp_mem (evalNonstdAtom_mem hF hU hZ hv₀ A)
      (evalNonstdAtom_mem hF hU hZ hv₀ B)
  | .ldiv A B => hF.sqLdiv_mem (evalNonstdAtom_mem hF hU hZ hv₀ A)
      (evalNonstdAtom_mem hF hU hZ hv₀ B)
  | .rdiv B A => hF.sqRdiv_mem (evalNonstdAtom_mem hF hU hZ hv₀ B)
      (evalNonstdAtom_mem hF hU hZ hv₀ A)
  | .inter A B => hF.inter_mem (evalNonstdAtom_mem hF hU hZ hv₀ A)
      (evalNonstdAtom_mem hF hU hZ hv₀ B)

/-- Non-standard square R-model generated by an atomic valuation `v₀` into a closed family `F`. -/
def ofAtomVal {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F) (UA : SetRel W W) (hU : IsFamilyUnit F UA)
    (ZA : SetRel W W) (hZ : IsFamilyZero F ZA)
    (v₀ : α → SetRel W W) (hv₀ : ∀ a : α, v₀ a ∈ F) : NonstdSquareRModel α W where
  nonempty := inferInstance
  family := F
  relClosed := hF
  unitRel := UA
  unitRel_isUnit := hU
  zeroRel := ZA
  zeroRel_isZero := hZ
  val := evalNonstdAtom UA ZA v₀
  val_mem := evalNonstdAtom_mem hF hU.mem hZ.mem hv₀
  val_mul _ _ := by simp
  val_ldiv _ _ := by simp
  val_rdiv _ _ := by simp
  val_inter _ _ := by simp
  val_one := by simp
  val_zero := by simp

@[simp, grind =] lemma ofAtomVal_family {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F) (UA : SetRel W W) (hU : IsFamilyUnit F UA)
    (ZA : SetRel W W) (hZ : IsFamilyZero F ZA) (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F) :
    (ofAtomVal F hF UA hU ZA hZ v₀ hv₀).family = F := by rw [ofAtomVal]

@[simp, grind =] lemma ofAtomVal_unitRel {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F) (UA : SetRel W W) (hU : IsFamilyUnit F UA)
    (ZA : SetRel W W) (hZ : IsFamilyZero F ZA) (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F) :
    (ofAtomVal F hF UA hU ZA hZ v₀ hv₀).unitRel = UA := by rw [ofAtomVal]

@[simp, grind =] lemma ofAtomVal_zeroRel {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F) (UA : SetRel W W) (hU : IsFamilyUnit F UA)
    (ZA : SetRel W W) (hZ : IsFamilyZero F ZA) (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F) :
    (ofAtomVal F hF UA hU ZA hZ v₀ hv₀).zeroRel = ZA := by rw [ofAtomVal]

@[simp, grind =] lemma ofAtomVal_val_var {α : Type u} {W : Type w} [Nonempty W]
    (F : Set (SetRel W W)) (hF : IsRelClosed F) (UA : SetRel W W) (hU : IsFamilyUnit F UA)
    (ZA : SetRel W W) (hZ : IsFamilyZero F ZA) (v₀ : α → SetRel W W) (hv₀ : ∀ a, v₀ a ∈ F)
    (a : α) : (ofAtomVal F hF UA hU ZA hZ v₀ hv₀).val (.var a) = v₀ a := by rw [ofAtomVal]; simp

/-- Views a `NonstdSquareRModel` as a `FullFormulaSquareModel` by forgetting family constraints. -/
def toFullFormulaSquareModel {α : Type u} {W : Type w} (M : NonstdSquareRModel α W) :
    FullFormulaSquareModel α W where
  nonempty := M.nonempty; val := M.val; val_mul := M.val_mul; val_ldiv := M.val_ldiv
  val_rdiv := M.val_rdiv; val_inter := M.val_inter

@[simp, grind =] lemma toFullFormulaSquareModel_val {α : Type u} {W : Type w}
    (M : NonstdSquareRModel α W) : M.toFullFormulaSquareModel.val = M.val := by
  rw [toFullFormulaSquareModel]

/-- Reduct of a `NonstdSquareRModel` to a `SquareRModel` on constant-free formulas. -/
def toSquareRModel {α : Type u} {W : Type w} (M : NonstdSquareRModel α W) : SquareRModel α W where
  nonempty := M.nonempty
  val A := M.val A.toFormula
  val_mul A B := by simp [M.val_mul]
  val_ldiv A B := by simp [M.val_ldiv]
  val_rdiv B A := by simp [M.val_rdiv]
  val_inter A B := by simp [M.val_inter]

@[simp, grind =] lemma toSquareRModel_val {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (A : ConstFreeFormula α) : M.toSquareRModel.val A = M.val A.toFormula := by
  rw [toSquareRModel]

/-- Truth of a sequent $\Phi \to B$ in a `NonstdSquareRModel α W`. -/
def SatisfiesSequent {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (s : Sequent (Formula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent

lemma satisfiesSequent_def {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (s : Sequent (Formula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

@[simp, grind =] lemma satisfiesSequent_iff {α : Type u} {W : Type w}
    (M : NonstdSquareRModel α W) (s : Sequent (Formula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent := Iff.rfl

lemma satisfiesSequent_empty {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (B : Formula α) : M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := by
  rw [satisfiesSequent_iff, evalAntecedentSquare_nil]

lemma satisfiesSequent_toFullFormulaSquareModel_iff {α : Type u} {W : Type w}
    (M : NonstdSquareRModel α W) (s : Sequent (Formula α)) :
    M.toFullFormulaSquareModel.SatisfiesSequent s ↔ M.SatisfiesSequent s := by simp

lemma satisfiesSequent_toSquareRModel_iff {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (s : Sequent (ConstFreeFormula α)) :
    M.toSquareRModel.SatisfiesSequent s ↔
      M.SatisfiesSequent (s.map ConstFreeFormula.toFormula) := by
  simp only [SquareRModel.satisfiesSequent_iff, satisfiesSequent_iff, Sequent.map_antecedent,
    Sequent.map_succedent, evalAntecedentSquare_map]
  have hFun : M.toSquareRModel.val = M.val ∘ ConstFreeFormula.toFormula :=
    funext fun A => M.toSquareRModel_val A
  rw [hFun]; rfl

theorem satisfiesSequent_curryLeft_iff {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (Φ : List (Formula α)) (B : Formula α) :
    M.SatisfiesSequent ⟨Φ, B⟩ ↔ M.SatisfiesSequent ⟨[], Sequent.curryLeft Φ B⟩ := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [Sequent.curryLeft_cons, ← ih]
    simp only [satisfiesSequent_iff, evalAntecedentSquare_cons, M.val_ldiv,
      comp_subset_iff_subset_sqLdiv]

lemma evalAntecedentSquare_mem {α : Type u} {W : Type w} (M : NonstdSquareRModel α W) :
    ∀ {Φ : List (Formula α)}, Φ ≠ [] → evalAntecedentSquare M.val Φ ∈ M.family
  | [], hne => absurd rfl hne
  | [A], _ => by rw [evalAntecedentSquare_singleton]; exact M.val_mem A
  | A :: B :: Φ, _ => by
    rw [evalAntecedentSquare_cons]
    exact M.relClosed.comp_mem (M.val_mem A) (evalAntecedentSquare_mem M (List.cons_ne_nil B Φ))

lemma evalAntecedentSquare_append_zero {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (Γ Δ : List (Formula α)) : evalAntecedentSquare M.val (Γ ++ .zero :: Δ) = M.zeroRel := by
  rw [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_zero]
  have hRight : SetRel.comp M.zeroRel (evalAntecedentSquare M.val Δ) = M.zeroRel := by
    by_cases hΔ : Δ = []
    · subst hΔ; rw [evalAntecedentSquare_nil, SetRel.comp_id]
    · exact familyZero_comp_eq M.relClosed M.zeroRel_isZero (M.evalAntecedentSquare_mem hΔ)
  rw [hRight]
  by_cases hΓ : Γ = []
  · subst hΓ; rw [evalAntecedentSquare_nil, SetRel.id_comp]
  · exact comp_familyZero_eq M.relClosed M.zeroRel_isZero (M.evalAntecedentSquare_mem hΓ)

lemma evalAntecedentSquare_append_one_of_ne {α : Type u} {W : Type w}
    (M : NonstdSquareRModel α W) {Γ Δ : List (Formula α)} (hne : Γ ≠ [] ∨ Δ ≠ []) :
    evalAntecedentSquare M.val (Γ ++ .one :: Δ) = evalAntecedentSquare M.val (Γ ++ Δ) := by
  rw [evalAntecedentSquare_append, evalAntecedentSquare_append, evalAntecedentSquare_cons,
    M.val_one]
  rcases hne with hΓ | hΔ
  · by_cases hΔ : Δ = []
    · subst hΔ; rw [evalAntecedentSquare_nil, SetRel.comp_id, SetRel.comp_id,
        M.unitRel_isUnit.comp_right (M.evalAntecedentSquare_mem hΓ)]
    · rw [M.unitRel_isUnit.comp_left (M.evalAntecedentSquare_mem hΔ)]
  · rw [M.unitRel_isUnit.comp_left (M.evalAntecedentSquare_mem hΔ)]

end NonstdSquareRModel

/-- Semantic entailment for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ over all non-standard
square R-models. -/
def NonstdSemanticallyEntails {α : Type u}
    (H : Set (Sequent (Formula α))) (s : Sequent (Formula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) H s

lemma nonstdSemanticallyEntails_def {α : Type u} (H : Set (Sequent (Formula α)))
    (s : Sequent (Formula α)) : NonstdSemanticallyEntails H s ↔
      SemanticallyEntails (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
        (fun M t => M.2.SatisfiesSequent t) H s := Iff.rfl

@[simp, grind =] lemma nonstdSemanticallyEntails_iff {α : Type u} (H : Set (Sequent (Formula α)))
    (s : Sequent (Formula α)) : NonstdSemanticallyEntails H s ↔
      ∀ (W : Type u) (M : NonstdSquareRModel α W),
        (∀ h ∈ H, M.SatisfiesSequent h) → M.SatisfiesSequent s := by
  rw [nonstdSemanticallyEntails_def, semanticallyEntails_iff, Sigma.forall]; simp

/-- Strong soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t. non-standard
square R-models. -/
def NonstdLEwuzIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent)

lemma nonstdLEwuzIsStronglySound_def (α : Type u) : NonstdLEwuzIsStronglySound α ↔
    IsStronglySound (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
      (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent) :=
  Iff.rfl

@[simp, grind =] lemma nonstdLEwuzIsStronglySound_iff (α : Type u) :
    NonstdLEwuzIsStronglySound α ↔ ∀ (H : Set (Sequent (Formula α))) (s : Sequent (Formula α)),
      LEwuzDeriv H s.antecedent s.succedent → NonstdSemanticallyEntails H s := by
  rw [nonstdLEwuzIsStronglySound_def, isStronglySound_def]; rfl

/-- Strong completeness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t. non-standard
square R-models. -/
def NonstdLEwuzIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent)

lemma nonstdLEwuzIsStronglyComplete_def (α : Type u) : NonstdLEwuzIsStronglyComplete α ↔
    IsStronglyComplete (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
      (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent) :=
  Iff.rfl

@[simp, grind =] lemma nonstdLEwuzIsStronglyComplete_iff (α : Type u) :
    NonstdLEwuzIsStronglyComplete α ↔ ∀ (H : Set (Sequent (Formula α))) (s : Sequent (Formula α)),
      NonstdSemanticallyEntails H s → LEwuzDeriv H s.antecedent s.succedent := by
  rw [nonstdLEwuzIsStronglyComplete_def, isStronglyComplete_def]; rfl

/-- Weak soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t. non-standard
square R-models. -/
def NonstdLEwuzIsWeaklySound (α : Type u) : Prop :=
  IsWeaklySound (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent)

lemma nonstdLEwuzIsWeaklySound_def (α : Type u) : NonstdLEwuzIsWeaklySound α ↔
    IsWeaklySound (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
      (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent) :=
  Iff.rfl

@[simp, grind =] lemma nonstdLEwuzIsWeaklySound_iff (α : Type u) :
    NonstdLEwuzIsWeaklySound α ↔ ∀ (s : Sequent (Formula α)),
      LEwuzDeriv ∅ s.antecedent s.succedent → ∀ (W : Type u) (M : NonstdSquareRModel α W),
        M.SatisfiesSequent s := by
  simp only [nonstdLEwuzIsWeaklySound_def, isWeaklySound_iff, Set.mem_univ, forall_true_left,
    Sigma.forall]

/-- Weak completeness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t. non-standard
square R-models. -/
def NonstdLEwuzIsWeaklyComplete (α : Type u) : Prop :=
  IsWeaklyComplete (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent)

lemma nonstdLEwuzIsWeaklyComplete_def (α : Type u) : NonstdLEwuzIsWeaklyComplete α ↔
    IsWeaklyComplete (Mod := Σ W : Type u, NonstdSquareRModel α W) Set.univ
      (fun M t => M.2.SatisfiesSequent t) (fun H s => LEwuzDeriv H s.antecedent s.succedent) :=
  Iff.rfl

@[simp, grind =] lemma nonstdLEwuzIsWeaklyComplete_iff (α : Type u) :
    NonstdLEwuzIsWeaklyComplete α ↔ ∀ (s : Sequent (Formula α)),
      (∀ (W : Type u) (M : NonstdSquareRModel α W), M.SatisfiesSequent s) →
      LEwuzDeriv ∅ s.antecedent s.succedent := by
  simp only [nonstdLEwuzIsWeaklyComplete_def, isWeaklyComplete_iff, Set.mem_univ, forall_true_left,
    Sigma.forall]

/-- Universe-polymorphic strong soundness of `LEwuzDeriv` for any non-standard square R-model
`M`. -/
theorem LEwuzDeriv.sound {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    {H : Set (Sequent (Formula α))} (hSat : ∀ s ∈ H, M.SatisfiesSequent s)
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ := by
  rw [NonstdSquareRModel.satisfiesSequent_iff]
  induction hd with
  | hyp hs => exact hSat _ hs
  | axId A => simp [evalAntecedentSquare_singleton]
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_left ih₁).trans (comp_sqLdiv_subset (M.val A) (M.val B)))).trans
      ih₂
  | ldivR _ ih =>
    simp only [evalAntecedentSquare_cons] at ih; rw [M.val_ldiv]
    exact comp_subset_iff_subset_sqLdiv.mp ih
  | mulL _ ih =>
    simpa only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_mul,
      SetRel.comp_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right <| by
      rw [← SetRel.comp_assoc]
      exact SetRel.comp_subset_comp_left
        ((SetRel.comp_subset_comp_right ih₁).trans (sqRdiv_comp_subset (M.val B) (M.val A)))).trans
      ih₂
  | rdivR _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_singleton] at ih
    rw [M.val_rdiv]; exact comp_subset_iff_subset_sqRdiv.mp ih
  | mulR _ _ ih₁ ih₂ =>
    simpa only [evalAntecedentSquare_append, M.val_mul] using SetRel.comp_subset_comp ih₁ ih₂
  | interL1 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans
      ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => simpa only [M.val_inter] using Set.subset_inter ih₁ ih₂
  | @zeroL Γ Δ C =>
    rw [M.evalAntecedentSquare_append_zero Γ Δ]
    exact M.zeroRel_isZero.subset_mem (M.val_mem C)
  | @oneL Γ Δ C _ ih =>
    by_cases hne : Γ ≠ [] ∨ Δ ≠ []
    · rw [M.evalAntecedentSquare_append_one_of_ne hne]; exact ih
    · push Not at hne; rcases hne with ⟨rfl, rfl⟩
      simp only [List.nil_append, evalAntecedentSquare_cons, evalAntecedentSquare_nil,
        M.val_one, SetRel.comp_id] at ih ⊢
      exact (familyUnit_subset_iff_id_subset M.relClosed M.unitRel_isUnit (M.val_mem C)).mpr ih
  | oneR =>
    simp only [evalAntecedentSquare_nil, M.val_one]
    exact id_subset_familyUnit M.relClosed M.unitRel_isUnit

/-- Proposition 2.6 (`Prop:sound`): $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ is strongly
sound w.r.t. the class of non-standard square R-models. -/
theorem lewuz_isStronglySound (α : Type u) : NonstdLEwuzIsStronglySound α := by
  rw [nonstdLEwuzIsStronglySound_iff]; intro H s hd
  rw [nonstdSemanticallyEntails_iff]; intro W M hSat; exact hd.sound M hSat

/-- Weak soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t. non-standard square
R-models. -/
theorem lewuz_isWeaklySound (α : Type u) : NonstdLEwuzIsWeaklySound α :=
  (lewuz_isStronglySound α).isWeaklySound

/-! ### Non-Derivability of the Andréka–Mikulás Counterexamples via `monotoneRelFamily` -/

private def unitStepRel : SetRel (Unit × Fin 2) (Unit × Fin 2) :=
  { p | p.1.2 = 0 ∧ p.2.2 = 1 }

private lemma unitStepRel_mem : unitStepRel ∈ monotoneRelFamily Unit := by
  rw [mem_monotoneRelFamily]; intro _ _ i i' j j' hmem hi hj; rcases hmem with ⟨rfl, rfl⟩
  exact ⟨Fin.ext (Nat.le_zero.mp hi), Fin.ext (le_antisymm (Nat.lt_succ_iff.mp j'.isLt) hj)⟩

private def andrekaMikulasCountermodel (α : Type u) : NonstdSquareRModel α (Unit × Fin 2) :=
  NonstdSquareRModel.ofAtomVal (monotoneRelFamily Unit) (isRelClosed_monotoneRelFamily Unit)
    (deltaLift Unit) (isFamilyUnit_monotoneRelFamily Unit)
    ∅ (isFamilyZero_monotoneRelFamily Unit)
    (fun _ => unitStepRel) (fun _ => unitStepRel_mem)

private lemma not_andrekaMikulas_mul {α : Type u} (p q : α) :
    (((), (0 : Fin 2)), ((), (1 : Fin 2))) ∉
      (andrekaMikulasCountermodel α).val (.mul (.inter .one (.var p)) (.inter .one (.var q))) := by
  simp only [NonstdSquareRModel.val_mul, NonstdSquareRModel.val_inter,
    NonstdSquareRModel.val_one, SetRel.mem_comp]
  rintro ⟨⟨_, k⟩, ⟨_, hp⟩, ⟨_, hq⟩⟩
  simp only [andrekaMikulasCountermodel, NonstdSquareRModel.ofAtomVal_val_var,
    unitStepRel, Set.mem_ofPred_eq] at hp hq
  exact absurd (hp.2.symm.trans hq.1) (by decide)

open NonstdSquareRModel in
/-- Non-derivability of the Andréka–Mikulás sequent in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem not_lewuzDeriv_andrekaMikulas {α : Type u} (p q : α) :
    ¬ LEwuzDeriv ∅ (andrekaMikulasSequent p q).antecedent
      (andrekaMikulasSequent p q).succedent := by
  intro hd
  have hSat := hd.sound (andrekaMikulasCountermodel α) (by simp)
  rw [NonstdSquareRModel.satisfiesSequent_iff, andrekaMikulasSequent_def] at hSat
  exact not_andrekaMikulas_mul p q (hSat (by
    simp [evalAntecedentSquare_singleton, andrekaMikulasCountermodel, unitStepRel]))

open NonstdSquareRModel in
/-- Non-derivability of the Andréka–Mikulás contraction sequent in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem not_lewuzDeriv_andrekaMikulas_contraction {α : Type u} (p : α) :
    ¬ LEwuzDeriv ∅ (andrekaMikulasContractionSequent p).antecedent
      (andrekaMikulasContractionSequent p).succedent := by
  intro hd
  have hSat := hd.sound (andrekaMikulasCountermodel α) (by simp)
  rw [NonstdSquareRModel.satisfiesSequent_iff, andrekaMikulasContractionSequent_def] at hSat
  exact not_andrekaMikulas_mul p p (hSat (by
    simp [evalAntecedentSquare_singleton, andrekaMikulasCountermodel, unitStepRel]))

/-- Andréka–Mikulás 2011 counterexample to weak completeness under standard $\mathbf{1}$. -/
theorem andrekaMikulas_counterexample {α : Type u} (p q : α) :
    (∀ (W : Type w) (M : FullFormulaSquareModel α W), M.IsStdOne →
      M.SatisfiesSequent (andrekaMikulasSequent p q)) ∧
    ¬ LEwuzDeriv ∅ (andrekaMikulasSequent p q).antecedent
      (andrekaMikulasSequent p q).succedent :=
  ⟨fun _ M hOne => andrekaMikulasSequent_satisfied M hOne p q,
   not_lewuzDeriv_andrekaMikulas p q⟩

/-- Andréka–Mikulás 2011 contraction counterexample to weak completeness under standard
$\mathbf{1}$. -/
theorem andrekaMikulas_contraction_counterexample {α : Type u} (p : α) :
    (∀ (W : Type w) (M : FullFormulaSquareModel α W), M.IsStdOne →
      M.SatisfiesSequent (andrekaMikulasContractionSequent p)) ∧
    ¬ LEwuzDeriv ∅ (andrekaMikulasContractionSequent p).antecedent
      (andrekaMikulasContractionSequent p).succedent :=
  ⟨fun _ M hOne => andrekaMikulasContractionSequent_satisfied M hOne p,
   not_lewuzDeriv_andrekaMikulas_contraction p⟩

/-! ### Non-Vacuity Witness: $U_{\mathcal{A}} \neq \delta$ and
$Z_{\mathcal{A}} \neq \varnothing$ -/

private def ratLtRel : SetRel ℚ ℚ := { p | p.1 < p.2 }
private def ratLeRel : SetRel ℚ ℚ := { p | p.1 ≤ p.2 }
private def ratOrderFamily : Set (SetRel ℚ ℚ) := {ratLtRel, ratLeRel}

private lemma mem_ratLtRel (x y : ℚ) : (x, y) ∈ ratLtRel ↔ x < y := by rw [ratLtRel]; rfl
private lemma mem_ratLeRel (x y : ℚ) : (x, y) ∈ ratLeRel ↔ x ≤ y := by rw [ratLeRel]; rfl

private lemma rat_between {x z : ℚ} (h : x < z) : ∃ y : ℚ, x < y ∧ y < z :=
  ⟨(x + z) / 2, by linarith, by linarith⟩

private lemma ratLtRel_comp_ratLeRel : SetRel.comp ratLtRel ratLeRel = ratLtRel := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_ratLtRel, mem_ratLeRel]
  exact ⟨fun ⟨_, h1, h2⟩ => lt_of_lt_of_le h1 h2, fun h => ⟨z, h, le_rfl⟩⟩

private lemma ratLeRel_comp_ratLtRel : SetRel.comp ratLeRel ratLtRel = ratLtRel := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_ratLtRel, mem_ratLeRel]
  exact ⟨fun ⟨_, h1, h2⟩ => lt_of_le_of_lt h1 h2, fun h => ⟨x, le_rfl, h⟩⟩

private lemma ratLeRel_comp_ratLeRel : SetRel.comp ratLeRel ratLeRel = ratLeRel := by
  ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_ratLeRel]
  exact ⟨fun ⟨_, h1, h2⟩ => le_trans h1 h2, fun h => ⟨x, le_rfl, h⟩⟩

private lemma isRelClosed_ratOrderFamily : IsRelClosed ratOrderFamily := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro R S hR hS <;>
    rcases hR with rfl | rfl <;> rcases hS with rfl | rfl
  · have hEq : SetRel.comp ratLtRel ratLtRel = ratLtRel := by
      ext ⟨x, z⟩; simp only [SetRel.mem_comp, mem_ratLtRel]
      exact ⟨fun ⟨_, h1, h2⟩ => lt_trans h1 h2, fun h => rat_between h⟩
    rw [hEq]; exact Or.inl rfl
  · rw [ratLtRel_comp_ratLeRel]; exact Or.inl rfl
  · rw [ratLeRel_comp_ratLtRel]; exact Or.inl rfl
  · rw [ratLeRel_comp_ratLeRel]; exact Or.inr rfl
  · have hEq : sqLdiv ratLtRel ratLtRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => le_of_not_gt fun hzy => lt_irrefl z (h.2 z ((mem_ratLtRel z y).mpr hzy)))
      (comp_subset_iff_subset_sqLdiv.mp ratLtRel_comp_ratLeRel.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqLdiv ratLtRel ratLeRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => le_of_not_gt fun hzy => let ⟨x, hzx, hxy⟩ := rat_between hzy
        not_le_of_gt hzx (h.2 x ((mem_ratLtRel x y).mpr hxy)))
      (comp_subset_iff_subset_sqLdiv.mp (ratLtRel_comp_ratLeRel.subset.trans
        (fun _ h => (mem_ratLeRel _ _).mpr (le_of_lt ((mem_ratLtRel _ _).mp h)))))
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqLdiv ratLeRel ratLtRel = ratLtRel := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => h.2 y ((mem_ratLeRel y y).mpr le_rfl))
      (comp_subset_iff_subset_sqLdiv.mp ratLeRel_comp_ratLtRel.subset)
    rw [hEq]; exact Or.inl rfl
  · have hEq : sqLdiv ratLeRel ratLeRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨y, z⟩ h => h.2 y ((mem_ratLeRel y y).mpr le_rfl))
      (comp_subset_iff_subset_sqLdiv.mp ratLeRel_comp_ratLeRel.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv ratLtRel ratLtRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => le_of_not_gt fun hyx => lt_irrefl x (h.2 x ((mem_ratLtRel y x).mpr hyx)))
      (comp_subset_iff_subset_sqRdiv.mp ratLeRel_comp_ratLtRel.subset)
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv ratLtRel ratLeRel = ratLtRel := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => h.2 y ((mem_ratLeRel y y).mpr le_rfl))
      (comp_subset_iff_subset_sqRdiv.mp ratLtRel_comp_ratLeRel.subset)
    rw [hEq]; exact Or.inl rfl
  · have hEq : sqRdiv ratLeRel ratLtRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => le_of_not_gt fun hyx => let ⟨z, hyz, hzx⟩ := rat_between hyx
        not_le_of_gt hzx (h.2 z ((mem_ratLtRel y z).mpr hyz)))
      (comp_subset_iff_subset_sqRdiv.mp (ratLeRel_comp_ratLtRel.subset.trans
        (fun _ h => (mem_ratLeRel _ _).mpr (le_of_lt ((mem_ratLtRel _ _).mp h)))))
    rw [hEq]; exact Or.inr rfl
  · have hEq : sqRdiv ratLeRel ratLeRel = ratLeRel := Set.Subset.antisymm
      (fun ⟨x, y⟩ h => h.2 y ((mem_ratLeRel y y).mpr le_rfl))
      (comp_subset_iff_subset_sqRdiv.mp ratLeRel_comp_ratLeRel.subset)
    rw [hEq]; exact Or.inr rfl
  · rw [Set.inter_self]; exact Or.inl rfl
  · rw [Set.inter_eq_left.mpr fun _ h => (mem_ratLeRel _ _).mpr (le_of_lt h)]; exact Or.inl rfl
  · rw [Set.inter_eq_right.mpr fun _ h => (mem_ratLeRel _ _).mpr (le_of_lt h)]; exact Or.inl rfl
  · rw [Set.inter_self]; exact Or.inr rfl

private lemma isFamilyUnit_ratOrderFamily : IsFamilyUnit ratOrderFamily ratLeRel := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro R hR; rcases hR with rfl | rfl
    · exact ratLeRel_comp_ratLtRel
    · exact ratLeRel_comp_ratLeRel
  · intro R hR; rcases hR with rfl | rfl
    · exact ratLtRel_comp_ratLeRel
    · exact ratLeRel_comp_ratLeRel

private lemma isFamilyZero_ratOrderFamily : IsFamilyZero ratOrderFamily ratLtRel := by
  refine ⟨Or.inl rfl, ?_⟩
  intro R hR; rcases hR with rfl | rfl
  · exact Set.Subset.rfl
  · exact fun ⟨x, y⟩ h => (mem_ratLeRel x y).mpr (le_of_lt ((mem_ratLtRel x y).mp h))

/-- Non-vacuity witness for `NonstdSquareRModel`: on $W = \mathbb{Q}$ with $\mathcal{A} =
\{(<), (\le)\}$, $U_{\mathcal{A}} = (\le) \neq \delta$, $Z_{\mathcal{A}} = (<) \neq \varnothing$,
and $Z_{\mathcal{A}} \neq U_{\mathcal{A}}$. -/
theorem exists_nonstdSquareRModel_nontrivial (α : Type u) :
    ∃ (W : Type) (M : NonstdSquareRModel α W),
      M.unitRel ≠ SetRel.id ∧ M.zeroRel ≠ ∅ ∧ M.zeroRel ≠ M.unitRel := by
  have hv₀ : ∀ _ : α, ratLtRel ∈ ratOrderFamily := fun _ => Or.inl rfl
  refine ⟨ℚ, NonstdSquareRModel.ofAtomVal ratOrderFamily isRelClosed_ratOrderFamily
    ratLeRel isFamilyUnit_ratOrderFamily ratLtRel isFamilyZero_ratOrderFamily
    (fun _ => ratLtRel) hv₀, ?_, ?_, ?_⟩
  · intro hEq; rw [NonstdSquareRModel.ofAtomVal_unitRel] at hEq
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ ratLeRel := (mem_ratLeRel 0 1).mpr (by norm_num)
    rw [hEq, SetRel.mem_id] at h01; exact absurd h01 (by norm_num)
  · intro hEq; rw [NonstdSquareRModel.ofAtomVal_zeroRel] at hEq
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ ratLtRel := (mem_ratLtRel 0 1).mpr (by norm_num)
    rw [hEq] at h01; exact h01
  · intro hEq
    rw [NonstdSquareRModel.ofAtomVal_zeroRel, NonstdSquareRModel.ofAtomVal_unitRel] at hEq
    have h00 : ((0 : ℚ), (0 : ℚ)) ∈ ratLeRel := (mem_ratLeRel 0 0).mpr (by norm_num)
    rw [← hEq, mem_ratLtRel] at h00; exact lt_irrefl (0 : ℚ) h00

end Papers.arxiv_2210_00654
