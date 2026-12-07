module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bert Lindenhovius, Thomas Vetterlein, "A
   characterisation of orthomodular spaces by Sasaki maps", arXiv:2207.09148,
   https://arxiv.org/abs/2207.09148, DOI: https://doi.org/10.1007/s10773-022-05261-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09148.SasakiExamples

import Mathlib.Order.Zorn

/-!
# Dacey Spaces, the $\perp$-Set Reduction, and Counterexamples

Formalizes Sections 3.1–3.6 of Bert Lindenhovius and Thomas Vetterlein, *A characterisation of
orthomodular spaces by Sasaki maps* (`arXiv:2207.09148`, *Int J Theor Phys* 62, 59 (2023),
DOI `10.1007/s10773-022-05261-0`):

- Dacey spaces (`IsDaceySpace`, `IsDaceySpace.toCompleteOrthomodularLattice`), `perpClosed`,
  maximal `⊥`-sets `IsMaxPerpSetIn` with Zorn extension.
- Reduction of the Sasaki-space property to `⊥`-sets (`maxPerpSet_closure_eq_of_exists_isSasakiMap`,
  Lemma 3.1; `isSasakiSpace_iff_forall_isPerpSet_perpClosed`, Proposition 3.2).
- The 4-path graph orthoset `Path4` (Example 3.3), whose orthoclosed lattice is
  isomorphic to `BenzeneO6` (`path4OrthoClosedIsoBenzeneO6`) and therefore fails to be a Dacey or
  Sasaki space.
- Dacey's criterion (`dacey_criterion`, Lemma 3.4) and the theorem that every Sasaki space
  is a Dacey space (`sasakiSpace_isDaceySpace`, Theorem 3.5).
- The 10-element horizontal sum `HorizSumB4B8` of `B_4` and `B_8` and its 5-atom orthoset
  `HorizSumAtoms` (Example 3.6), witnessing a Dacey space whose orthoclosed lattice lacks the
  covering property and which fails to be a Sasaki space.
-/

public section

namespace Papers.arxiv_2207_09148

open MulOpposite Order Order.Orthoset OrthomodularSpace TauCeti
open scoped Order.Orthoset

/-! ### Dacey Spaces, `perpClosed`, and Maximal `⊥`-Sets -/

section DaceyAndMaxPerpSet

/-- An orthoset `X` is a *Dacey space* if `OrthoClosed X` satisfies Husimi's orthomodular law. -/
@[expose] def IsDaceySpace (X : Type*) [Orthoset X] : Prop :=
  ∀ ⦃A B : OrthoClosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ)

variable {X : Type*} [Orthoset X]

lemma isDaceySpace_def :
    IsDaceySpace X = (∀ ⦃A B : OrthoClosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ)) := rfl

@[grind =] theorem isDaceySpace_iff :
    IsDaceySpace X ↔ ∀ ⦃A B : OrthoClosed X⦄, A ≤ B → B = A ⊔ (B ⊓ Aᶜ) := Iff.rfl

/-- Every Dacey space endows `OrthoClosed X` with a `CompleteOrthomodularLattice` structure. -/
@[expose, instance_reducible] def IsDaceySpace.toCompleteOrthomodularLattice (h : IsDaceySpace X) :
    CompleteOrthomodularLattice (OrthoClosed X) where
  __ := OrthoClosed.instCompleteOrtholattice
  orthomodular hAB := h hAB

theorem isDaceySpace_of_orthoEquiv {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y)
    (hX : IsDaceySpace X) : IsDaceySpace Y := fun _ _ hle ↦
  @OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso _
    (IsDaceySpace.toCompleteOrthomodularLattice hX).toComplOrthomodularLattice _ _
    (OrthoClosed.congr e).symm _ _ hle

theorem isDaceySpace_iff_of_orthoEquiv {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y) :
    IsDaceySpace X ↔ IsDaceySpace Y :=
  ⟨isDaceySpace_of_orthoEquiv e, isDaceySpace_of_orthoEquiv e.symm⟩

/-- The orthoclosed subset `S^⊥` associated to any subset `S : Set X`. -/
@[expose] def perpClosed (S : Set X) : OrthoClosed X := ⟨perpSet S, isOrthoClosed_perpSet S⟩

lemma perpClosed_def (S : Set X) : perpClosed S = ⟨perpSet S, isOrthoClosed_perpSet S⟩ := rfl
@[simp] theorem coe_perpClosed (S : Set X) : ((perpClosed S : OrthoClosed X) : Set X) = perpSet S :=
  rfl
@[simp, grind =] theorem mem_perpClosed_iff {S : Set X} {x : X} :
    x ∈ perpClosed S ↔ ∀ s ∈ S, x ⊥ₒ s := Iff.rfl

theorem perpClosed_eq_compl_closure (S : Set X) : perpClosed S = (closure S)ᶜ :=
  SetLike.coe_injective (perpSet_perpSet_perpSet S).symm

/-- `D` is a maximal `⊥`-set contained in `A` if `D ⊆ A` is a `⊥`-set that cannot be properly
enlarged inside `A`. -/
@[expose] def IsMaxPerpSetIn (D A : Set X) : Prop :=
  D ⊆ A ∧ IsPerpSet D ∧ ∀ ⦃E : Set X⦄, E ⊆ A → IsPerpSet E → D ⊆ E → E = D

lemma isMaxPerpSetIn_def (D A : Set X) : IsMaxPerpSetIn D A =
    (D ⊆ A ∧ IsPerpSet D ∧ ∀ ⦃E : Set X⦄, E ⊆ A → IsPerpSet E → D ⊆ E → E = D) := rfl

@[grind =] theorem isMaxPerpSetIn_iff {D A : Set X} : IsMaxPerpSetIn D A ↔
    D ⊆ A ∧ IsPerpSet D ∧ ∀ ⦃E : Set X⦄, E ⊆ A → IsPerpSet E → D ⊆ E → E = D := Iff.rfl

theorem IsMaxPerpSetIn.subset {D A : Set X} (h : IsMaxPerpSetIn D A) : D ⊆ A := h.1
theorem IsMaxPerpSetIn.isPerpSet {D A : Set X} (h : IsMaxPerpSetIn D A) : IsPerpSet D := h.2.1

theorem IsMaxPerpSetIn.eq_empty_inter_perpSet {D A : Set X} (h : IsMaxPerpSetIn D A) :
    A ∩ perpSet D = ∅ := by
  ext x; simp only [Set.mem_inter_iff, mem_perpSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxA, hxD⟩
  have heq : insert x D = D := h.2.2 (Set.insert_subset hxA h.subset)
    (isPerpSet_insert_iff.mpr ⟨h.isPerpSet, fun y hy _ ↦ hxD y hy⟩) (Set.subset_insert _ _)
  exact not_perp_self x (hxD x (heq ▸ Set.mem_insert x D))

/-- Every `⊥`-set `D₀ ⊆ A` extends to a maximal `⊥`-set contained in `A`. -/
theorem exists_isMaxPerpSetIn_supset {D₀ A : Set X} (hsub : D₀ ⊆ A) (hD₀ : IsPerpSet D₀) :
    ∃ D : Set X, D₀ ⊆ D ∧ IsMaxPerpSetIn D A := by
  let S : Set (Set X) := {E : Set X | E ⊆ A ∧ IsPerpSet E}
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ E ∈ C, E ⊆ ub :=
    fun C hCS hC _ ↦ ⟨⋃₀ C, ⟨Set.sUnion_subset fun E hEC ↦ (hCS hEC).1, by
      rintro x ⟨E₁, hE₁C, hx₁⟩ y ⟨E₂, hE₂C, hy₂⟩ hne
      rcases hC.total hE₁C hE₂C with h12 | h21
      · exact (hCS hE₂C).2 (h12 hx₁) hy₂ hne
      · exact (hCS hE₁C).2 hx₁ (h21 hy₂) hne⟩, fun _ hEC ↦ Set.subset_sUnion_of_mem hEC⟩
  obtain ⟨D, hD₀D, ⟨hDA, hDperp⟩, hmax⟩ := zorn_subset_nonempty S hchain D₀ ⟨hsub, hD₀⟩
  exact ⟨D, hD₀D, hDA, hDperp, fun E hEA hEperp hDE ↦
    Set.Subset.antisymm (hmax ⟨hEA, hEperp⟩ hDE) hDE⟩

/-- Every subset `A ⊆ X` contains a maximal `⊥`-set. -/
theorem exists_isMaxPerpSetIn (A : Set X) : ∃ D : Set X, IsMaxPerpSetIn D A :=
  let ⟨D, _, hD⟩ := exists_isMaxPerpSetIn_supset (Set.empty_subset A) isPerpSet_empty
  ⟨D, hD⟩

end DaceyAndMaxPerpSet

/-! ### Reduction to `⊥`-Sets (Lemma 3.1 & Proposition 3.2) -/

section PerpSetReduction

/-- Lemma 3.1: if `D` is a maximal `⊥`-set contained in an orthoclosed subset `A` and `D^⊥`
admits a Sasaki map, then `A = D^⊥⊥`. -/
theorem maxPerpSet_closure_eq_of_exists_isSasakiMap {X : Type*} [Orthoset X]
    {A : OrthoClosed X} {D : Set X} (hmax : IsMaxPerpSetIn D (A : Set X))
    (hsas : ∃ φ : NonPerp (perpClosed D) → perpClosed D, IsSasakiMap (perpClosed D) φ) :
    A = closure D := by
  refine le_antisymm ?_ (closure_le_iff.mpr hmax.subset)
  obtain ⟨φ, hφ⟩ := hsas; intro e heA; change e ∈ (closure D : Set X); by_contra henot
  have henp : e ∈ NonPerp (perpClosed D) := by
    rwa [mem_nonPerp_iff, perpClosed_eq_compl_closure, Ortholattice.compl_compl]
  have hphi_in_A : (φ ⟨e, henp⟩ : X) ∈ A := by
    change (φ ⟨e, henp⟩ : X) ∈ (A : Set X); rw [← A.perpSet_perpSet, mem_perpSet_iff]
    intro x hx
    have hxD : x ∈ perpClosed D := perpSet_anti hmax.subset hx
    have hxnp : x ∈ NonPerp (perpClosed D) := mem_nonPerp_of_mem hxD
    have hepx : e ⊥ₒ (φ ⟨x, hxnp⟩ : X) := by
      rw [hφ.apply_of_mem hxD]; exact Orthoset.perp_symm (hx e heA)
    exact (hφ.perp_iff ⟨e, henp⟩ ⟨x, hxnp⟩).mpr hepx
  have hmem : (φ ⟨e, henp⟩ : X) ∈ (A : Set X) ∩ perpSet D := ⟨hphi_in_A, (φ ⟨e, henp⟩).2⟩
  rw [hmax.eq_empty_inter_perpSet] at hmem; exact hmem

/-- Proposition 3.2: an orthoset `X` is a Sasaki space if and only if `D^⊥` admits a Sasaki map
for every `⊥`-set `D ⊆ X`. -/
theorem isSasakiSpace_iff_forall_isPerpSet_perpClosed (X : Type*) [Orthoset X] :
    IsSasakiSpace X ↔
      ∀ D : Set X, IsPerpSet D →
        ∃ φ : NonPerp (perpClosed D) → perpClosed D, IsSasakiMap (perpClosed D) φ := by
  refine ⟨fun hX D _ ↦ hX (perpClosed D), fun hperp A ↦ ?_⟩
  obtain ⟨D, hmax⟩ := exists_isMaxPerpSetIn ((Aᶜ : OrthoClosed X) : Set X)
  have hAc : (Aᶜ : OrthoClosed X) = closure D :=
    maxPerpSet_closure_eq_of_exists_isSasakiMap hmax (hperp D hmax.isPerpSet)
  have hA : perpClosed D = A := by
    rw [perpClosed_eq_compl_closure, ← hAc, Ortholattice.compl_compl]
  exact hA ▸ hperp D hmax.isPerpSet

end PerpSetReduction

/-! ### Example 3.3 (`Path4`), Dacey's Criterion (3.4), and Sasaki-is-Dacey (3.5) -/

section Path4Example

/-- Four-element carrier `{a, b, c, d}` for the 4-path graph orthoset `a ⊥ b ⊥ c ⊥ d`. -/
inductive Path4 : Type
  /-- Endpoint `a` (`a ⊥ b`). -/ | a
  /-- Interior vertex `b` (`a ⊥ b ⊥ c`). -/ | b
  /-- Interior vertex `c` (`b ⊥ c ⊥ d`). -/ | c
  /-- Endpoint `d` (`c ⊥ d`). -/ | d
  deriving DecidableEq

namespace Path4

/-- Adjacency predicate of the undirected 4-path `a ⊥ b ⊥ c ⊥ d`. -/
@[expose] def adj : Path4 → Path4 → Bool
  | .a, .b | .b, .a => true | .b, .c | .c, .b => true | .c, .d | .d, .c => true | _, _ => false

instance instFintype : Fintype Path4 where
  elems := ⟨([.a, .b, .c, .d] : List Path4), by decide⟩; complete x := by cases x <;> decide

instance instOrthoset : Orthoset Path4 where
  perp x y := adj x y = true; perp_symm {x y} := by cases x <;> cases y <;> decide
  perp_irrefl x := by cases x <;> decide

@[simp] theorem perp_iff {x y : Path4} : x ⊥ₒ y ↔ adj x y = true := Iff.rfl

private lemma perpSet_b :
    perpSet ({Path4.b} : Set Path4) = {x : Path4 | x = .a ∨ x = .c} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq,
    perp_iff]; cases y <;> decide

private lemma perpSet_c :
    perpSet ({Path4.c} : Set Path4) = {x : Path4 | x = .b ∨ x = .d} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq,
    perp_iff]; cases y <;> decide

private lemma perpSet_ac :
    perpSet ({x : Path4 | x = .a ∨ x = .c} : Set Path4) = {Path4.b} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, perp_iff]
  cases y <;> decide

private lemma perpSet_bd :
    perpSet ({x : Path4 | x = .b ∨ x = .d} : Set Path4) = {Path4.c} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, perp_iff]
  cases y <;> decide

/-- Orthoclosed singleton `{b}` in `Path4`. -/
@[expose] def closedB : OrthoClosed Path4 where
  carrier := {Path4.b}; isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_b, perpSet_ac]

/-- Orthoclosed singleton `{c}` in `Path4`. -/
@[expose] def closedC : OrthoClosed Path4 where
  carrier := {Path4.c}; isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_c, perpSet_bd]

/-- Orthoclosed pair `{a, c}` in `Path4` (`{b}^⊥`). -/
@[expose] def closedAC : OrthoClosed Path4 where
  carrier := {x : Path4 | x = .a ∨ x = .c}
  isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_ac, perpSet_b]

/-- Orthoclosed pair `{b, d}` in `Path4` (`{c}^⊥`). -/
@[expose] def closedBD : OrthoClosed Path4 where
  carrier := {x : Path4 | x = .b ∨ x = .d}
  isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_bd, perpSet_c]

@[simp] theorem mem_closedB_iff {x : Path4} : x ∈ closedB ↔ x = .b := Iff.rfl
@[simp] theorem mem_closedC_iff {x : Path4} : x ∈ closedC ↔ x = .c := Iff.rfl
@[simp] theorem mem_closedAC_iff {x : Path4} : x ∈ closedAC ↔ x = .a ∨ x = .c := Iff.rfl
@[simp] theorem mem_closedBD_iff {x : Path4} : x ∈ closedBD ↔ x = .b ∨ x = .d := Iff.rfl

private lemma mem_c_of_mem_a {A : OrthoClosed Path4} (ha : Path4.a ∈ A) : Path4.c ∈ A := by
  change Path4.c ∈ (A : Set Path4); rw [← A.perpSet_perpSet, mem_perpSet_iff]; intro y hy
  have hya : y ⊥ₒ .a := hy .a ha; cases y <;> simp_all [perp_iff, adj]

private lemma mem_b_of_mem_d {A : OrthoClosed Path4} (hd : Path4.d ∈ A) : Path4.b ∈ A := by
  change Path4.b ∈ (A : Set Path4); rw [← A.perpSet_perpSet, mem_perpSet_iff]; intro y hy
  have hyd : y ⊥ₒ .d := hy .d hd; cases y <;> simp_all [perp_iff, adj]

private lemma eq_top_of_mem_b_c {A : OrthoClosed Path4} (hb : Path4.b ∈ A)
    (hc : Path4.c ∈ A) : A = ⊤ := by
  refine OrthoClosed.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change x ∈ (A : Set Path4); rw [← A.perpSet_perpSet, mem_perpSet_iff]; intro y hy; exfalso
  have hyb : y ⊥ₒ .b := hy .b hb; have hyc : y ⊥ₒ .c := hy .c hc
  cases y <;> simp_all [perp_iff, adj]

/-- Exact 6-element classification of `OrthoClosed Path4`. -/
theorem orthoClosed_classification (A : OrthoClosed Path4) :
    A = ⊥ ∨ A = closedB ∨ A = closedC ∨ A = closedBD ∨ A = closedAC ∨ A = ⊤ := by
  by_cases hb : Path4.b ∈ A <;> by_cases hc : Path4.c ∈ A
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_top_of_mem_b_c hb hc)))))
  · have ha : Path4.a ∉ A := fun hmem ↦ hc (mem_c_of_mem_a hmem)
    by_cases hd : Path4.d ∈ A
    · refine Or.inr (Or.inr (Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_))))
      cases x <;> simp [ha, hb, hc, hd]
    · refine Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_)); cases x <;> simp [ha, hb, hc, hd]
  · have hd : Path4.d ∉ A := fun hmem ↦ hb (mem_b_of_mem_d hmem)
    by_cases ha : Path4.a ∈ A
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_)))))
      cases x <;> simp [ha, hb, hc, hd]
    · refine Or.inr (Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_)))
      cases x <;> simp [ha, hb, hc, hd]
  · have ha : Path4.a ∉ A := fun hmem ↦ hc (mem_c_of_mem_a hmem)
    have hd : Path4.d ∉ A := fun hmem ↦ hb (mem_b_of_mem_d hmem)
    refine Or.inl (OrthoClosed.ext fun x ↦ ?_); cases x <;> simp [ha, hb, hc, hd]

end Path4

/-- Forward map sending an orthoclosed subset of `Path4` to `BenzeneO6`. -/
noncomputable def path4ToBenzene (A : OrthoClosed Path4) : BenzeneO6 := by
  classical
  exact if Path4.b ∈ A then
    if Path4.c ∈ A then .top else if Path4.d ∈ A then .bCompl else .a
  else
    if Path4.c ∈ A then (if Path4.a ∈ A then .aCompl else .b) else .bot

/-- Inverse map sending each element of `BenzeneO6` to an orthoclosed subset of `Path4`. -/
def benzeneToPath4 : BenzeneO6 → OrthoClosed Path4
  | .bot => ⊥ | .a => Path4.closedB | .b => Path4.closedC
  | .bCompl => Path4.closedBD | .aCompl => Path4.closedAC | .top => ⊤

private lemma path4_le_iff_forall (A B : OrthoClosed Path4) :
    A ≤ B ↔ ∀ z : Path4, z ∈ A → z ∈ B := Iff.rfl

private lemma path4ToBenzene_bot : path4ToBenzene ⊥ = .bot := by simp [path4ToBenzene]
private lemma path4ToBenzene_b : path4ToBenzene Path4.closedB = .a := by simp [path4ToBenzene]
private lemma path4ToBenzene_c : path4ToBenzene Path4.closedC = .b := by simp [path4ToBenzene]
private lemma path4ToBenzene_bd : path4ToBenzene Path4.closedBD = .bCompl := by
  simp [path4ToBenzene]
private lemma path4ToBenzene_ac : path4ToBenzene Path4.closedAC = .aCompl := by
  simp [path4ToBenzene]
private lemma path4ToBenzene_top : path4ToBenzene ⊤ = .top := by simp [path4ToBenzene]

private lemma path4_iso_map_rel_iff (A B : OrthoClosed Path4) :
    path4ToBenzene A ≤ path4ToBenzene B ↔ A ≤ B := by
  rcases Path4.orthoClosed_classification A with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases Path4.orthoClosed_classification B with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [path4ToBenzene_bot, path4ToBenzene_b, path4ToBenzene_c, path4ToBenzene_bd,
      path4ToBenzene_ac, path4ToBenzene_top, BenzeneO6.le_iff_leBool_eq_true,
      path4_le_iff_forall, Path4.mem_closedB_iff, Path4.mem_closedC_iff,
      Path4.mem_closedBD_iff, Path4.mem_closedAC_iff, OrthoClosed.mem_bot_iff,
      OrthoClosed.mem_top_iff] <;> decide

/-- Explicit ortholattice isomorphism `OrthoClosed Path4 ≃ₒ⊥ BenzeneO6`. -/
noncomputable def path4OrthoClosedIsoBenzeneO6 : OrthoClosed Path4 ≃ₒ⊥ BenzeneO6 where
  toFun := path4ToBenzene; invFun := benzeneToPath4
  left_inv A := by
    rcases Path4.orthoClosed_classification A with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [path4ToBenzene, benzeneToPath4]
  right_inv x := by cases x <;> simp [path4ToBenzene, benzeneToPath4]
  map_rel_iff' {A B} := by exact path4_iso_map_rel_iff A B
  map_compl' A := by
    have hcb : (Path4.closedB : OrthoClosed Path4)ᶜ = Path4.closedAC := by
      ext x; change x ∈ perpSet ({Path4.b} : Set Path4) ↔ _; rw [Path4.perpSet_b]; rfl
    have hcc : (Path4.closedC : OrthoClosed Path4)ᶜ = Path4.closedBD := by
      ext x; change x ∈ perpSet ({Path4.c} : Set Path4) ↔ _; rw [Path4.perpSet_c]; rfl
    have hcbd : (Path4.closedBD : OrthoClosed Path4)ᶜ = Path4.closedC := by
      rw [← hcc, Ortholattice.compl_compl]
    have hcac : (Path4.closedAC : OrthoClosed Path4)ᶜ = Path4.closedB := by
      rw [← hcb, Ortholattice.compl_compl]
    rcases Path4.orthoClosed_classification A with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hcb, hcc, hcbd, hcac, path4ToBenzene] <;> rfl

/-- `Path4` is not a Dacey space because `OrthoClosed Path4` is isomorphic to `BenzeneO6`. -/
theorem path4_not_isDaceySpace : ¬ IsDaceySpace Path4 := fun hD ↦
  Ortholattice.not_orthomodular_benzeneO6 fun _ _ hxy ↦
    @OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso _
      (IsDaceySpace.toCompleteOrthomodularLattice hD).toComplOrthomodularLattice _ _
      path4OrthoClosedIsoBenzeneO6.symm _ _ hxy

end Path4Example

section DaceyCriterion

/-- **Lemma 3.4 (Dacey's criterion)**: `X` is a Dacey space (`OrthoClosed X` is orthomodular)
if and only if every maximal `⊥`-set `D` in an orthoclosed subset `A` satisfies `A = D^⊥⊥`. -/
theorem dacey_criterion (X : Type*) [Orthoset X] :
    IsDaceySpace X ↔ ∀ (A : OrthoClosed X) (D : Set X), IsMaxPerpSetIn D A → A = closure D := by
  refine ⟨fun hD A D hmax ↦ le_antisymm ?_ (closure_le_iff.mpr hmax.subset), fun hmax A B hAB ↦ ?_⟩
  · have hbot : A ⊓ (closure D)ᶜ = ⊥ := by
      ext x; simp only [OrthoClosed.mem_inf_iff, OrthoClosed.mem_bot_iff, iff_false]
      rintro ⟨hxA, hxDc⟩; rw [← perpClosed_eq_compl_closure] at hxDc
      have hmem : x ∈ (A : Set X) ∩ perpSet D := ⟨hxA, hxDc⟩
      rw [hmax.eq_empty_inter_perpSet] at hmem; exact hmem
    rw [hD (closure_le_iff.mpr hmax.subset), hbot, sup_bot_eq]
  · refine le_antisymm ?_ (sup_le hAB inf_le_left)
    obtain ⟨D₁, hD₁⟩ := exists_isMaxPerpSetIn (A : Set X)
    obtain ⟨D₂, hD₂⟩ := exists_isMaxPerpSetIn ((B ⊓ Aᶜ : OrthoClosed X) : Set X)
    have hAc_eq : (Aᶜ : OrthoClosed X) = perpClosed D₁ := by
      rw [hmax A D₁ hD₁, perpClosed_eq_compl_closure]
    have hDperp : IsPerpSet (D₁ ∪ D₂) := by
      rintro x hx y hy hne
      rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
      · exact hD₁.isPerpSet hx₁ hy₁ hne
      · have hyAc : y ∈ perpClosed D₁ := hAc_eq ▸ (hD₂.subset hy₂).2
        exact Orthoset.perp_symm (hyAc x hx₁)
      · have hxAc : x ∈ perpClosed D₁ := hAc_eq ▸ (hD₂.subset hx₂).2
        exact hxAc y hy₁
      · exact hD₂.isPerpSet hx₂ hy₂ hne
    have hDmax : IsMaxPerpSetIn (D₁ ∪ D₂) B := by
      refine ⟨Set.union_subset (hD₁.subset.trans hAB) (hD₂.subset.trans inf_le_left), hDperp,
        fun E hEB hEperp hDE ↦ Set.Subset.antisymm (fun x hxE ↦ ?_) hDE⟩
      by_contra hxD
      have hx_perp : x ∈ perpSet (D₁ ∪ D₂) := fun d hd ↦
        hEperp hxE (hDE hd) (fun hEq ↦ hxD (hEq ▸ hd))
      have hmem : x ∈ ((B ⊓ Aᶜ : OrthoClosed X) : Set X) ∩ perpSet D₂ :=
        ⟨⟨hEB hxE, hAc_eq.symm ▸ fun d hd ↦ hx_perp d (Or.inl hd)⟩,
          fun d hd ↦ hx_perp d (Or.inr hd)⟩
      rw [hD₂.eq_empty_inter_perpSet] at hmem; exact hmem
    calc B = closure (D₁ ∪ D₂) := hmax B (D₁ ∪ D₂) hDmax
      _ = closure D₁ ⊔ closure D₂ := closure_union D₁ D₂
      _ ≤ A ⊔ (B ⊓ Aᶜ) :=
          sup_le_sup (closure_le_iff.mpr hD₁.subset) (closure_le_iff.mpr hD₂.subset)

/-- **Theorem 3.5**: every Sasaki space is a Dacey space. -/
theorem sasakiSpace_isDaceySpace {X : Type*} [Orthoset X] (hX : IsSasakiSpace X) :
    IsDaceySpace X :=
  (dacey_criterion X).mpr fun _ D hmax ↦
    maxPerpSet_closure_eq_of_exists_isSasakiMap hmax (hX (perpClosed D))

/-- Consequently, `Path4` is not a Sasaki space. -/
theorem path4_not_isSasakiSpace : ¬ IsSasakiSpace Path4 :=
  fun hS ↦ path4_not_isDaceySpace (sasakiSpace_isDaceySpace hS)

end DaceyCriterion

/-! ### Example 3.6: Horizontal Sum `B_4 + B_8` (`HorizSumB4B8`, `HorizSumAtoms`) -/

section HorizSumExample

/-- Ten-element horizontal sum `B_4 + B_8` of a 4-element Boolean algebra `{0, a, aᶜ, 1}` and
an 8-element Boolean algebra `{0, b, c, d, bᶜ, cᶜ, dᶜ, 1}`. -/
inductive HorizSumB4B8 : Type
  /-- Common bottom `0`. -/ | bot
  /-- Atom `a` of `B_4`. -/ | a
  /-- Complement `a^\perp` in `B_4`. -/ | aCompl
  /-- Atom `b` of `B_8`. -/ | b
  /-- Atom `c` of `B_8`. -/ | c
  /-- Atom `d` of `B_8`. -/ | d
  /-- Coatom `b^\perp = c \vee d`. -/ | bCompl
  /-- Coatom `c^\perp = b \vee d`. -/ | cCompl
  /-- Coatom `d^\perp = b \vee c`. -/ | dCompl
  /-- Common top `1`. -/ | top
  deriving DecidableEq

namespace HorizSumB4B8

instance instFintype : Fintype HorizSumB4B8 where
  elems := ⟨([.bot, .a, .aCompl, .b, .c, .d, .bCompl, .cCompl, .dCompl, .top] :
    List HorizSumB4B8), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `HorizSumB4B8`. -/
def leBool : HorizSumB4B8 → HorizSumB4B8 → Bool
  | .bot, _ => true | _, .top => true | .a, .a | .aCompl, .aCompl => true
  | .b, .b | .b, .cCompl | .b, .dCompl => true
  | .c, .c | .c, .bCompl | .c, .dCompl => true
  | .d, .d | .d, .bCompl | .d, .cCompl => true
  | .bCompl, .bCompl | .cCompl, .cCompl | .dCompl, .dCompl => true
  | _, _ => false

/-- Lattice join operation on `HorizSumB4B8`. -/
def supOp (x y : HorizSumB4B8) : HorizSumB4B8 :=
  if leBool x y then y else if leBool y x then x else match x, y with
    | .b, .c | .c, .b => .dCompl | .b, .d | .d, .b => .cCompl
    | .c, .d | .d, .c => .bCompl | _, _ => .top

/-- Lattice meet operation on `HorizSumB4B8`. -/
def infOp (x y : HorizSumB4B8) : HorizSumB4B8 :=
  if leBool x y then x else if leBool y x then y else match x, y with
    | .bCompl, .cCompl | .cCompl, .bCompl => .d
    | .bCompl, .dCompl | .dCompl, .bCompl => .c
    | .cCompl, .dCompl | .dCompl, .cCompl => .b
    | _, _ => .bot

/-- Orthocomplementation on `HorizSumB4B8`. -/
def complOp : HorizSumB4B8 → HorizSumB4B8
  | .bot => .top | .a => .aCompl | .aCompl => .a | .b => .bCompl | .c => .cCompl
  | .d => .dCompl | .bCompl => .b | .cCompl => .c | .dCompl => .d | .top => .bot

/-- Lattice operations and order axioms on `HorizSumB4B8`. -/
@[expose, instance_reducible] def latticeInst : Lattice HorizSumB4B8 where
  le x y := leBool x y = true; lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup := supOp; inf := infOp
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by revert y; cases x <;> decide
  le_sup_left x y := by revert y; cases x <;> decide
  le_sup_right x y := by revert y; cases x <;> decide
  sup_le x y z := by revert y z; cases x <;> decide
  inf_le_left x y := by revert y; cases x <;> decide
  inf_le_right x y := by revert y; cases x <;> decide
  le_inf x y z := by revert y z; cases x <;> decide

theorem compl_anti_aux (x y : HorizSumB4B8) :
    leBool x y = true → leBool (complOp y) (complOp x) = true := by revert y; cases x <;> decide

theorem orthomodular_aux (x y : HorizSumB4B8) :
    leBool x y = true → y = supOp x (infOp y (complOp x)) := by revert y; cases x <;> decide

noncomputable instance instCompleteOrthomodularLattice :
    CompleteOrthomodularLattice HorizSumB4B8 where
  toLattice := latticeInst; top := .top; bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  compl := complOp
  sSup S := by
    classical
    let _ : LE HorizSumB4B8 := latticeInst.toLE
    let _ : SemilatticeSup HorizSumB4B8 := latticeInst.toSemilatticeSup
    let _ : OrderBot HorizSumB4B8 := { bot := .bot, bot_le := fun x ↦ by cases x <;> rfl }
    exact (Finset.univ.filter (· ∈ S)).sup id
  sInf S := by
    classical
    let _ : LE HorizSumB4B8 := latticeInst.toLE
    let _ : SemilatticeInf HorizSumB4B8 := latticeInst.toSemilatticeInf
    let _ : OrderTop HorizSumB4B8 := { top := .top, le_top := fun x ↦ by cases x <;> rfl }
    exact (Finset.univ.filter (· ∈ S)).inf id
  isLUB_sSup S := by
    classical
    let _ : LE HorizSumB4B8 := latticeInst.toLE
    let _ : SemilatticeSup HorizSumB4B8 := latticeInst.toSemilatticeSup
    let _ : OrderBot HorizSumB4B8 := { bot := .bot, bot_le := fun x ↦ by cases x <;> rfl }
    exact ⟨fun z hz ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩),
      fun u hu ↦ Finset.sup_le fun x hx ↦ hu (Finset.mem_filter.mp hx).2⟩
  isGLB_sInf S := by
    classical
    let _ : LE HorizSumB4B8 := latticeInst.toLE
    let _ : SemilatticeInf HorizSumB4B8 := latticeInst.toSemilatticeInf
    let _ : OrderTop HorizSumB4B8 := { top := .top, le_top := fun x ↦ by cases x <;> rfl }
    exact ⟨fun z hz ↦ Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩),
      fun u hu ↦ Finset.le_inf fun x hx ↦ hu (Finset.mem_filter.mp hx).2⟩
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := compl_anti_aux x y
  inf_compl_eq_bot x := by cases x <;> rfl
  sup_compl_eq_top x := by cases x <;> rfl
  orthomodular {x y} := orthomodular_aux x y

instance instDecidableLE : DecidableRel (· ≤ · : HorizSumB4B8 → HorizSumB4B8 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

instance instDecidableLT : DecidableRel (· < · : HorizSumB4B8 → HorizSumB4B8 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true ∧ ¬ leBool y x = true))

@[simp] theorem le_iff_leBool_eq_true {x y : HorizSumB4B8} : x ≤ y ↔ leBool x y = true := Iff.rfl
@[simp] theorem compl_eq_complOp (x : HorizSumB4B8) : xᶜ = complOp x := rfl
@[simp] theorem sup_eq_supOp (x y : HorizSumB4B8) : x ⊔ y = supOp x y := rfl

end HorizSumB4B8

/-- `HorizSumB4B8` does not have the covering property: `b < cᶜ < b ⊔ a = ⊤`. -/
theorem horizSumB4B8_not_hasCoveringProperty : ¬ HasCoveringProperty HorizSumB4B8 := by
  intro hcov
  have ha : IsAtom HorizSumB4B8.a :=
    ⟨by decide, fun z hz ↦ by
      cases z
      · rfl
      all_goals exact False.elim (by revert hz; decide)⟩
  have hcb : HorizSumB4B8.b ⋖ HorizSumB4B8.b ⊔ HorizSumB4B8.a :=
    hcov.covBy_sup_of_isAtom_not_le ha (by decide)
  have hsup : HorizSumB4B8.b ⊔ HorizSumB4B8.a = .top := by
    simp only [HorizSumB4B8.sup_eq_supOp]; decide
  exact hcb.2 (by decide : HorizSumB4B8.b < .cCompl) (by rw [hsup]; decide)

/-- Five-element orthoset of atoms `{a, aᶜ, b, c, d}` of `HorizSumB4B8`. -/
inductive HorizSumAtoms : Type
  /-- Atom `a` from `B_4`. -/ | a
  /-- Atom `a^\perp` from `B_4`. -/ | aCompl
  /-- Atom `b` from `B_8`. -/ | b
  /-- Atom `c` from `B_8`. -/ | c
  /-- Atom `d` from `B_8`. -/ | d
  deriving DecidableEq

namespace HorizSumAtoms

instance instFintype : Fintype HorizSumAtoms where
  elems := ⟨([.a, .aCompl, .b, .c, .d] : List HorizSumAtoms), by decide⟩
  complete x := by cases x <;> decide

/-- Adjacency predicate of `HorizSumAtoms`: edge `(a, aᶜ)` and triangle `(b, c, d)`. -/
def adj : HorizSumAtoms → HorizSumAtoms → Bool
  | .a, .aCompl | .aCompl, .a => true | .b, .c | .c, .b => true
  | .b, .d | .d, .b => true | .c, .d | .d, .c => true | _, _ => false

instance instOrthoset : Orthoset HorizSumAtoms where
  perp x y := adj x y = true; perp_symm {x y} := by cases x <;> cases y <;> decide
  perp_irrefl x := by cases x <;> decide

@[simp] theorem perp_iff {x y : HorizSumAtoms} : x ⊥ₒ y ↔ adj x y = true := Iff.rfl

/-- Embedding of `HorizSumAtoms` into `HorizSumB4B8`. -/
def toAtomVal : HorizSumAtoms → HorizSumB4B8
  | .a => .a | .aCompl => .aCompl | .b => .b | .c => .c | .d => .d

/-- Every element of `HorizSumAtoms` maps to an atom of `HorizSumB4B8`. -/
theorem isAtom_toAtomVal (x : HorizSumAtoms) : IsAtom (toAtomVal x) := by
  cases x <;> refine ⟨by decide, fun z hz ↦ ?_⟩ <;>
    cases z <;> first | rfl | exact False.elim (by revert hz; decide)

end HorizSumAtoms

/-- `HorizSumAtoms` is isomorphic to `AtomOrthoset HorizSumB4B8`. -/
def horizSumAtomsIsoAtomOrthoset : HorizSumAtoms ≃⊥ₒ AtomOrthoset HorizSumB4B8 where
  toFun x := ⟨HorizSumAtoms.toAtomVal x, HorizSumAtoms.isAtom_toAtomVal x⟩
  invFun u := match h : u.val with
    | .a => .a | .aCompl => .aCompl | .b => .b | .c => .c | .d => .d
    | .bot => False.elim (u.isAtom.1 h)
    | .bCompl => False.elim (absurd (u.isAtom.2 _ (h ▸ (by decide :
        HorizSumB4B8.c < HorizSumB4B8.bCompl))) (by decide))
    | .cCompl => False.elim (absurd (u.isAtom.2 _ (h ▸ (by decide :
        HorizSumB4B8.b < HorizSumB4B8.cCompl))) (by decide))
    | .dCompl => False.elim (absurd (u.isAtom.2 _ (h ▸ (by decide :
        HorizSumB4B8.b < HorizSumB4B8.dCompl))) (by decide))
    | .top => False.elim (absurd (u.isAtom.2 _ (h ▸ (by decide :
        HorizSumB4B8.a < HorizSumB4B8.top))) (by decide))
  left_inv x := by cases x <;> rfl
  right_inv u := by
    rcases u with ⟨v, hv⟩; cases v
    · exact False.elim (hv.1 rfl)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (absurd (hv.2 .c (by decide)) (by decide))
    · exact False.elim (absurd (hv.2 .b (by decide)) (by decide))
    · exact False.elim (absurd (hv.2 .b (by decide)) (by decide))
    · exact False.elim (absurd (hv.2 .a (by decide)) (by decide))
  map_perp_iff' {x y} := by
    change HorizSumAtoms.toAtomVal x ≤ (HorizSumAtoms.toAtomVal y)ᶜ ↔ _
    cases x <;> cases y <;>
      simp only [HorizSumAtoms.toAtomVal, HorizSumB4B8.compl_eq_complOp, HorizSumB4B8.complOp,
        HorizSumB4B8.le_iff_leBool_eq_true, HorizSumAtoms.perp_iff, HorizSumAtoms.adj] <;> decide

private lemma horizSumAtoms_eq_top_of_bad_pair (A : OrthoClosed HorizSumAtoms)
    (hbad : ∀ z : HorizSumAtoms, ¬ ∀ w ∈ A, z ⊥ₒ w) : A = ⊤ := by
  refine OrthoClosed.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change x ∈ (A : Set HorizSumAtoms); rw [← A.perpSet_perpSet, mem_perpSet_iff]
  exact fun z hz ↦ False.elim (hbad z fun w hw ↦ hz w hw)

/-- Downward atom subset of `HorizSumAtoms` below `p : HorizSumB4B8`. -/
def horizSumSubset (p : HorizSumB4B8) : Set HorizSumAtoms :=
  {x : HorizSumAtoms | HorizSumAtoms.toAtomVal x ≤ p}

/-- Every downward subset `horizSumSubset p` is orthoclosed in `HorizSumAtoms`. -/
theorem isOrthoClosed_horizSumSubset (p : HorizSumB4B8) : IsOrthoClosed (horizSumSubset p) := by
  ext x; rw [mem_perpSet_iff]; cases p <;> cases x <;>
    simp only [horizSumSubset, Set.mem_ofPred_eq, HorizSumAtoms.toAtomVal,
      HorizSumB4B8.le_iff_leBool_eq_true, mem_perpSet_iff, HorizSumAtoms.perp_iff] <;> decide

/-- Orthoclosed subset of `HorizSumAtoms` corresponding to `p : HorizSumB4B8`. -/
def horizSumToOrthoClosed (p : HorizSumB4B8) : OrthoClosed HorizSumAtoms :=
  ⟨horizSumSubset p, isOrthoClosed_horizSumSubset p⟩

private lemma horizSumToOrthoClosed_top : horizSumToOrthoClosed .top = ⊤ :=
  OrthoClosed.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ (le_top : HorizSumAtoms.toAtomVal x ≤ .top)⟩

private lemma horizSumAtoms_eq_top_of_a_and_other (A : OrthoClosed HorizSumAtoms)
    (ha : HorizSumAtoms.a ∈ A) {w : HorizSumAtoms} (hw : w ∈ A) (hne : w ≠ .a) : A = ⊤ := by
  refine horizSumAtoms_eq_top_of_bad_pair A fun z hz ↦ ?_
  have hza := hz .a ha; have hzw := hz w hw; cases z <;> cases w <;> simp_all [HorizSumAtoms.adj]

private lemma horizSumAtoms_eq_top_of_ac_and_other (A : OrthoClosed HorizSumAtoms)
    (hac : HorizSumAtoms.aCompl ∈ A) {w : HorizSumAtoms} (hw : w ∈ A) (hne : w ≠ .aCompl) :
    A = ⊤ := by
  refine horizSumAtoms_eq_top_of_bad_pair A fun z hz ↦ ?_
  have hzac := hz .aCompl hac; have hzw := hz w hw
  cases z <;> cases w <;> simp_all [HorizSumAtoms.adj]

private lemma horizSumAtoms_eq_top_of_bcd (A : OrthoClosed HorizSumAtoms)
    (hb : HorizSumAtoms.b ∈ A) (hc : HorizSumAtoms.c ∈ A) (hd : HorizSumAtoms.d ∈ A) :
    A = ⊤ := by
  refine horizSumAtoms_eq_top_of_bad_pair A fun z hz ↦ ?_
  have hzb := hz .b hb; have hzc := hz .c hc; have hzd := hz .d hd
  cases z <;> simp_all [HorizSumAtoms.adj]

private lemma horizSumAtoms_classification (A : OrthoClosed HorizSumAtoms) :
    ∃ p : HorizSumB4B8, A = horizSumToOrthoClosed p := by
  by_cases ha : HorizSumAtoms.a ∈ A
  · by_cases ho : HorizSumAtoms.aCompl ∈ A ∨ HorizSumAtoms.b ∈ A ∨
        HorizSumAtoms.c ∈ A ∨ HorizSumAtoms.d ∈ A
    · rcases ho with h | h | h | h <;> exact ⟨.top,
        (horizSumAtoms_eq_top_of_a_and_other A ha h (by decide)).trans
          horizSumToOrthoClosed_top.symm⟩
    · push Not at ho; refine ⟨.a, OrthoClosed.ext fun x ↦ ?_⟩
      change _ ↔ x ∈ horizSumSubset .a
      cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
        ha, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]
  · by_cases hac : HorizSumAtoms.aCompl ∈ A
    · by_cases ho : HorizSumAtoms.b ∈ A ∨ HorizSumAtoms.c ∈ A ∨ HorizSumAtoms.d ∈ A
      · rcases ho with h | h | h <;> exact ⟨.top,
          (horizSumAtoms_eq_top_of_ac_and_other A hac h (by decide)).trans
            horizSumToOrthoClosed_top.symm⟩
      · push Not at ho; refine ⟨.aCompl, OrthoClosed.ext fun x ↦ ?_⟩
        change _ ↔ x ∈ horizSumSubset .aCompl
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, ho.1, ho.2.1, ho.2.2]
    · by_cases hb : HorizSumAtoms.b ∈ A <;> by_cases hc : HorizSumAtoms.c ∈ A <;>
        by_cases hd : HorizSumAtoms.d ∈ A
      · exact ⟨.top, (horizSumAtoms_eq_top_of_bcd A hb hc hd).trans
          horizSumToOrthoClosed_top.symm⟩
      · refine ⟨.dCompl, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .dCompl
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.cCompl, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .cCompl
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.b, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .b
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.bCompl, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .bCompl
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.c, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .c
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.d, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .d
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]
      · refine ⟨.bot, OrthoClosed.ext fun x ↦ ?_⟩; change _ ↔ x ∈ horizSumSubset .bot
        cases x <;> simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool,
          ha, hac, hb, hc, hd]

/-- Order reflection and preservation for `horizSumToOrthoClosed`. -/
theorem horizSumToOrthoClosed_le_iff (p q : HorizSumB4B8) :
    horizSumToOrthoClosed p ≤ horizSumToOrthoClosed q ↔ p ≤ q := by
  change (∀ x : HorizSumAtoms, x ∈ horizSumSubset p → x ∈ horizSumSubset q) ↔ p ≤ q
  simp only [horizSumSubset, Set.mem_ofPred_eq, HorizSumAtoms.toAtomVal,
    HorizSumB4B8.le_iff_leBool_eq_true]
  cases p <;> cases q <;> decide

@[simp] private lemma mem_horizSumToOrthoClosed_iff {x : HorizSumAtoms} {p : HorizSumB4B8} :
    x ∈ horizSumToOrthoClosed p ↔ (HorizSumAtoms.toAtomVal x).leBool p = true := Iff.rfl

/-- Explicit ortholattice isomorphism `HorizSumB4B8 ≃ₒ⊥ OrthoClosed HorizSumAtoms`. -/
noncomputable def horizSumB4B8IsoOrthoClosed : HorizSumB4B8 ≃ₒ⊥ OrthoClosed HorizSumAtoms where
  toFun := horizSumToOrthoClosed
  invFun A := by
    classical
    exact if HorizSumAtoms.a ∈ A then
      if HorizSumAtoms.aCompl ∈ A ∨ HorizSumAtoms.b ∈ A ∨ HorizSumAtoms.c ∈ A ∨
          HorizSumAtoms.d ∈ A then .top else .a
    else if HorizSumAtoms.aCompl ∈ A then
      if HorizSumAtoms.b ∈ A ∨ HorizSumAtoms.c ∈ A ∨ HorizSumAtoms.d ∈ A then .top else .aCompl
    else if HorizSumAtoms.b ∈ A then
      if HorizSumAtoms.c ∈ A then (if HorizSumAtoms.d ∈ A then .top else .dCompl)
      else if HorizSumAtoms.d ∈ A then .cCompl else .b
    else if HorizSumAtoms.c ∈ A then
      if HorizSumAtoms.d ∈ A then .bCompl else .c
    else if HorizSumAtoms.d ∈ A then .d else .bot
  left_inv p := by cases p <;> simp [HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool]
  right_inv A := by
    obtain ⟨p, rfl⟩ := horizSumAtoms_classification A
    cases p <;> simp [HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool]
  map_rel_iff' {p q} := by exact horizSumToOrthoClosed_le_iff p q
  map_compl' p := by
    ext x; change x ∈ horizSumSubset pᶜ ↔ x ∈ perpSet (horizSumSubset p); rw [mem_perpSet_iff]
    cases p <;> cases x <;>
      simp only [horizSumSubset, Set.mem_ofPred_eq, HorizSumAtoms.toAtomVal,
        HorizSumB4B8.compl_eq_complOp, HorizSumB4B8.complOp, HorizSumB4B8.le_iff_leBool_eq_true,
        HorizSumAtoms.perp_iff] <;> decide

/-- `HorizSumAtoms` is a Dacey space because `OrthoClosed HorizSumAtoms ≃ₒ⊥ HorizSumB4B8` is
orthomodular. -/
theorem horizSumAtoms_isDaceySpace : IsDaceySpace HorizSumAtoms := fun _ _ hAB ↦
  OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso horizSumB4B8IsoOrthoClosed.symm hAB

/-- `HorizSumAtoms` is not a Sasaki space: `A = {c, d}` admits no Sasaki map. -/
theorem horizSumAtoms_not_isSasakiSpace : ¬ IsSasakiSpace HorizSumAtoms := by
  intro hS; let A : OrthoClosed HorizSumAtoms := horizSumB4B8IsoOrthoClosed .bCompl
  obtain ⟨φ, hφ⟩ := hS A
  have hcA : HorizSumAtoms.c ∈ A := by
    change HorizSumAtoms.c ∈ horizSumSubset .bCompl
    simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool]
  have hdA : HorizSumAtoms.d ∈ A := by
    change HorizSumAtoms.d ∈ horizSumSubset .bCompl
    simp [horizSumSubset, HorizSumAtoms.toAtomVal, HorizSumB4B8.leBool]
  have ha_np : HorizSumAtoms.a ∈ NonPerp A := by
    rw [mem_nonPerp_iff_exists]
    exact ⟨.c, hcA, by simp [HorizSumAtoms.perp_iff, HorizSumAtoms.adj]⟩
  have hmemA := (φ ⟨.a, ha_np⟩).2
  have hcd : (φ ⟨.a, ha_np⟩ : HorizSumAtoms) = .c ∨ (φ ⟨.a, ha_np⟩ : HorizSumAtoms) = .d := by
    change (φ ⟨.a, ha_np⟩ : HorizSumAtoms) ∈ horizSumSubset .bCompl at hmemA
    simp only [horizSumSubset, Set.mem_ofPred_eq, HorizSumAtoms.toAtomVal,
      HorizSumB4B8.le_iff_leBool_eq_true] at hmemA
    cases hval : (φ ⟨.a, ha_np⟩ : HorizSumAtoms) <;> simp_all [HorizSumB4B8.leBool]
  rcases hcd with hval | hval
  · have hperp : (φ ⟨.a, ha_np⟩ : HorizSumAtoms) ⊥ₒ (⟨.d, mem_nonPerp_of_mem hdA⟩ : NonPerp A) :=
      by rw [hval]; simp [HorizSumAtoms.perp_iff, HorizSumAtoms.adj]
    have hperp' := (hφ.perp_iff ⟨.a, ha_np⟩ ⟨.d, mem_nonPerp_of_mem hdA⟩).mp hperp
    rw [hφ.apply_of_mem hdA] at hperp'
    exact absurd hperp' (by simp [HorizSumAtoms.perp_iff, HorizSumAtoms.adj])
  · have hperp : (φ ⟨.a, ha_np⟩ : HorizSumAtoms) ⊥ₒ (⟨.c, mem_nonPerp_of_mem hcA⟩ : NonPerp A) :=
      by rw [hval]; simp [HorizSumAtoms.perp_iff, HorizSumAtoms.adj]
    have hperp' := (hφ.perp_iff ⟨.a, ha_np⟩ ⟨.c, mem_nonPerp_of_mem hcA⟩).mp hperp
    rw [hφ.apply_of_mem hcA] at hperp'
    exact absurd hperp' (by simp [HorizSumAtoms.perp_iff, HorizSumAtoms.adj])

end HorizSumExample

end Papers.arxiv_2207_09148
