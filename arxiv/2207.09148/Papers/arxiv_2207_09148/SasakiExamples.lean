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

public import PaperLib.LinearAlgebra.SesquilinearForm.OrthomodularSpace

import Mathlib.Data.Set.Card

/-!
# Orthosets, Projective Examples, Sasaki Maps, and Elementary Sasaki Spaces

Formalizes Sections 1 and 2 of Bert Lindenhovius and Thomas Vetterlein, *A characterisation of
orthomodular spaces by Sasaki maps* (`arXiv:2207.09148`, *Int J Theor Phys* 62, 59 (2023),
DOI `10.1007/s10773-022-05261-0`):

- Section 1: orthoset rank (`orthoset_rank_char`, `orthoset_rank_eq_iSup_enatCard`), projective
  orthosets `Projective h han` (Example 1.2), punctured orthoposets
  `NonZero P` (Example 1.3), Vetterlein's correspondence
  (Lemma 1.4), graph-theoretic irreducibility
  (`isIrreducible_iff_isNonPerpConnected`, Lemma 1.7), and the core definitions `NonPerp`,
  `IsSasakiMap`, `IsSasakiSpace` (Definition 1.5) together with orthoset isomorphism invariance.
- Section 2: projective Sasaki spaces of orthomodular spaces via orthogonal projections
  (Proposition 2.1), sufficient Sasaki-map existence criteria (Lemma 2.2), `CompleteGraph α`
  (Example 2.3), `Cycle4` (Example 2.4), `TwoEdges4` (Example 2.5), Foulis's Sasaki projection
  facts (Definition 2.6, Lemma 2.7), and complete orthomodular lattices on `NonZero L`
  (Proposition 2.8).
-/

public section

namespace Papers.arxiv_2207_09148

open MulOpposite Order Order.Orthoset OrthomodularSpace TauCeti
open scoped Order.Orthoset

/-! ### Section 1: Orthosets, Guiding Examples, and Vetterlein Correspondence -/

section Section1Examples

/-- Orthoset rank characterization: orthogonality is symmetric and irreflexive, and
`(n : ℕ∞) ≤ rank X` holds iff `X` contains an `n`-element `⊥`-set. -/
theorem orthoset_rank_char (X : Type*) [Orthoset X] :
    (∀ x y : X, x ⊥ₒ y → y ⊥ₒ x) ∧
    (∀ x : X, ¬ x ⊥ₒ x) ∧
    (∀ n : ℕ, (n : ℕ∞) ≤ Order.Orthoset.rank X ↔
      ∃ s : Finset X, s.card = n ∧ IsPerpSet (s : Set X)) :=
  ⟨fun _ _ h ↦ Orthoset.perp_symm h, Orthoset.not_perp_self, fun _ ↦ coe_nat_le_rank_iff⟩

/-- Equivalence of `Order.Orthoset.rank X` with the supremum of cardinalities `ENat.card D`
over all (possibly infinite) `⊥`-sets `D ⊆ X`. -/
theorem orthoset_rank_eq_iSup_enatCard (X : Type*) [Orthoset X] :
    Order.Orthoset.rank X = ⨆ (D : Set X) (_ : IsPerpSet D), ENat.card D := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s hs ↦ ?_
    have hcard : (s.card : ℕ∞) = ENat.card (s : Set X) := by
      rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    rw [hcard]
    exact le_iSup₂ (f := fun (D : Set X) (_ : IsPerpSet D) ↦ ENat.card D) (s : Set X) hs
  · refine iSup₂_le fun D hD ↦ ?_
    rw [ENat.card_coe_set_eq]
    by_cases hfin : D.Finite
    · obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact card_le_rank hD
    · rw [Set.Infinite.encard_eq hfin]
      refine le_of_forall_lt fun c hc ↦ ?_
      cases c with
      | top => exact absurd hc (lt_irrefl _)
      | coe n =>
        have hinf : ((n + 1 : ℕ) : ℕ∞) ≤ D.encard := by
          rw [Set.Infinite.encard_eq hfin]; exact le_top
        obtain ⟨t, htD, htcard⟩ := Set.exists_subset_encard_eq hinf
        obtain ⟨s, rfl⟩ := (Set.finite_of_encard_eq_coe htcard).exists_finset_coe
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at htcard
        have hle := card_le_rank (hD.mono htD)
        rw [htcard, Nat.cast_add, Nat.cast_one] at hle
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hle

/-- For any anisotropic `*`-Hermitian space `(K, H, h)` over a division `*`-ring `K`,
`Projective h han` is an orthoset with `[x] ⊥ₒ [y] ↔ h x y = 0`. -/
theorem projective_orthoset_of_hermitian {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] (h : StarHermitianForm K H) (han : IsAnisotropic h) :
    (∀ (x y : H) (hx : x ≠ 0) (hy : y ≠ 0),
      Projective.mk h han x hx ⊥ₒ Projective.mk h han y hy ↔ h x y = 0) ∧
    (∀ p q : Projective h han, p ⊥ₒ q → q ⊥ₒ p) ∧
    (∀ p : Projective h han, ¬ p ⊥ₒ p) :=
  ⟨fun _ _ hx hy ↦ Projective.perp_mk_iff hx hy,
    fun _ _ hpq ↦ Orthoset.perp_symm hpq, Orthoset.not_perp_self⟩

/-- The punctured subset `P \ {⊥}` of a bounded poset `P`. -/
@[ext] structure NonZero (P : Type*) [Bot P] where
  /-- Underlying element of `P`. -/ val : P
  /-- Nonzero condition. -/ ne_bot : val ≠ ⊥

/-- Punctured orthoposet `P \ {⊥}` equipped with `x ⊥ₒ y ↔ x.val ≤ y.valᶜ`. -/
instance instOrthosetNonZero {P : Type*} [OrthoPoset P] : Orthoset (NonZero P) where
  perp x y := x.val ≤ y.valᶜ
  perp_symm {_ _} h := OrthoPoset.le_compl_iff_le_compl.mp h
  perp_irrefl x h := x.ne_bot (OrthoPoset.eq_bot_of_le_of_le_compl le_rfl h)

@[simp] theorem nonZero_perp_iff {P : Type*} [OrthoPoset P] {x y : NonZero P} :
    x ⊥ₒ y ↔ x.val ≤ y.valᶜ := Iff.rfl

/-- For any orthocomplemented poset `P`, `NonZero P` forms an orthoset under `x ≤ yᶜ`. -/
theorem nonZero_orthoset_of_orthoPoset (P : Type*) [OrthoPoset P] :
    (∀ x y : NonZero P, x ⊥ₒ y ↔ x.val ≤ y.valᶜ) ∧
    (∀ x y : NonZero P, x ⊥ₒ y → y ⊥ₒ x) ∧
    (∀ x : NonZero P, ¬ x ⊥ₒ x) :=
  ⟨fun _ _ ↦ nonZero_perp_iff, fun _ _ h ↦ Orthoset.perp_symm h, Orthoset.not_perp_self⟩

/-- If `X` is point-closed, then `OrthoClosed X` is a complete atomistic ortholattice and
`x ↦ {x}` gives `X ≃⊥ₒ AtomOrthoset (OrthoClosed X)`. -/
theorem pointClosed_to_atomistic_correspondence {X : Type*} [Orthoset X] (hpc : IsPointClosed X) :
    IsAtomistic (OrthoClosed X) ∧
    Nonempty (X ≃⊥ₒ AtomOrthoset (OrthoClosed X)) ∧
    ∀ x : X, (orthoEquivAtomOrthoset hpc x).val = singletonClosed hpc x :=
  ⟨isAtomistic_orthoClosed hpc, ⟨orthoEquivAtomOrthoset hpc⟩,
    fun x ↦ orthoEquivAtomOrthoset_apply hpc x⟩

/-- Conversely, for any complete atomistic ortholattice `L`, `AtomOrthoset L` is point-closed and
`p ↦ {a ∈ At(L) | a ≤ p}` is an ortholattice isomorphism `L ≃ₒ⊥ OrthoClosed (AtomOrthoset L)`. -/
theorem atomistic_to_pointClosed_correspondence (L : Type*) [CompleteOrtholattice L]
    [IsAtomistic L] :
    IsPointClosed (AtomOrthoset L) ∧
    Nonempty (L ≃ₒ⊥ OrthoClosed (AtomOrthoset L)) ∧
    ∀ (p : L) (x : AtomOrthoset L),
      x ∈ orthoLatticeIsoOrthoClosedAtomOrthoset p ↔ x.val ≤ p :=
  ⟨isPointClosed_atomOrthoset, ⟨orthoLatticeIsoOrthoClosedAtomOrthoset⟩,
    fun p x ↦ mem_orthoLatticeIsoOrthoClosedAtomOrthoset_iff p x⟩

/-- A finite path in the non-orthogonality graph `(X, ¬⊥)` from `x` to `y`. -/
@[expose] def HasNonPerpPath {X : Type*} [Orthoset X] (x y : X) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → X),
    v 0 = x ∧ v (Fin.last n) = y ∧ ∀ i : Fin n, ¬ v i.castSucc ⊥ₒ v i.succ

/-- The non-orthogonality graph `(X, ¬⊥)` is connected if every pair of elements of `X` is
joined by a finite path in `(X, ¬⊥)`. -/
@[expose] def IsNonPerpConnected (X : Type*) [Orthoset X] : Prop :=
  ∀ x y : X, HasNonPerpPath x y

/-- **Lemma 1.7**: an orthoset `(X, ⊥)` is irreducible if and only if its non-orthogonality
graph `(X, ¬⊥)` is connected. -/
theorem isIrreducible_iff_isNonPerpConnected (X : Type*) [Orthoset X] :
    IsIrreducible X ↔ IsNonPerpConnected X := by
  refine ⟨fun hirr x y ↦ ?_, fun hconn ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, huniv, hdisj, hperp⟩ ↦ ?_⟩
  · by_contra hy
    let A : Set X := {z : X | HasNonPerpPath x z}
    refine hirr ⟨A, Aᶜ, ⟨x, 0, fun _ ↦ x, rfl, rfl, fun i ↦ i.elim0⟩, ⟨y, hy⟩,
      Set.union_compl_self A, disjoint_compl_right, fun a ha b hb ↦ by
        by_contra hnot
        obtain ⟨n, v, hv0, hvn, hvstep⟩ := ha
        let w : Fin (n + 2) → X := fun i ↦
          if hi : i.1 ≤ n then v ⟨i.1, Nat.lt_succ_of_le hi⟩ else b
        refine hb ⟨n + 1, w, ?_, ?_, fun i ↦ ?_⟩
        · simp only [w, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
          exact hv0
        · change (if hi : (Fin.last (n + 1)).1 ≤ n then _ else b) = b
          rw [dite_eq_right (by simp)]
        · have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
          simp only [w, Fin.val_castSucc, hi_le, ↓reduceDIte]
          by_cases hlt : i.1 < n
          · have hsucc_le : i.1 + 1 ≤ n := hlt
            simp only [Fin.val_succ, hsucc_le, ↓reduceDIte]
            exact hvstep ⟨i.1, hlt⟩
          · have heq : i.1 = n := Nat.le_antisymm hi_le (Nat.not_lt.mp hlt)
            have hnot_le : ¬ i.1 + 1 ≤ n := by omega
            simp only [Fin.val_succ, hnot_le, ↓reduceDIte]
            have hi_last : (⟨i.1, Nat.lt_succ_of_le hi_le⟩ : Fin (n + 1)) = Fin.last n :=
              Fin.ext heq
            rw [hi_last, hvn]
            exact hnot⟩
  · obtain ⟨n, v, hv0, hvn, hvstep⟩ := hconn a b
    have hmemA : ∀ (k : ℕ) (hk : k ≤ n), v ⟨k, Nat.lt_succ_of_le hk⟩ ∈ A := by
      intro k
      induction k with
      | zero =>
        intro hk
        change v 0 ∈ A
        rwa [hv0]
      | succ k ih =>
        intro hk
        have hprev : v ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ∈ A :=
          ih (Nat.le_of_succ_le hk)
        have hmem_univ : v ⟨k + 1, Nat.lt_succ_of_le hk⟩ ∈ A ∪ B := by
          rw [huniv]; trivial
        rcases hmem_univ with hA | hB
        · exact hA
        · exact False.elim (hvstep ⟨k, hk⟩ (hperp _ hprev _ hB))
    have hbA : b ∈ A := by
      rw [← hvn]
      exact hmemA n le_rfl
    exact Set.disjoint_left.mp hdisj hbA hb

end Section1Examples

/-! ### Sasaki Maps, Sasaki Spaces, and Isomorphism Invariance -/

section SasakiDefinitions

variable {X : Type*} [Orthoset X]

/-- Domain `∁ A^⊥` of any Sasaki map to `A : OrthoClosed X`. -/
@[expose] def NonPerp (A : OrthoClosed X) : Set X := ((Aᶜ : OrthoClosed X) : Set X)ᶜ

lemma nonPerp_def (A : OrthoClosed X) : NonPerp A = ((Aᶜ : OrthoClosed X) : Set X)ᶜ := rfl
@[simp, grind =] theorem mem_nonPerp_iff {A : OrthoClosed X} {x : X} :
    x ∈ NonPerp A ↔ x ∉ Aᶜ := Iff.rfl

theorem mem_nonPerp_iff_exists {A : OrthoClosed X} {x : X} :
    x ∈ NonPerp A ↔ ∃ a ∈ A, ¬ x ⊥ₒ a := by
  simp only [mem_nonPerp_iff, OrthoClosed.mem_compl_iff, not_forall, exists_prop]

theorem subset_nonPerp (A : OrthoClosed X) : (A : Set X) ⊆ NonPerp A := fun a ha hac ↦
  not_perp_self a (hac a ha)

theorem mem_nonPerp_of_mem {A : OrthoClosed X} {a : X} (ha : a ∈ A) : a ∈ NonPerp A :=
  subset_nonPerp A ha

@[simp] theorem nonPerp_bot : NonPerp (⊥ : OrthoClosed X) = ∅ := by
  ext x; simp [Ortholattice.compl_bot]

@[simp] theorem nonPerp_top : NonPerp (⊤ : OrthoClosed X) = Set.univ := by
  ext x; simp [Ortholattice.compl_top]

/-- A map `φ : NonPerp A → A` is a *Sasaki map* to `A` if it fixes `A` pointwise (`(S1)`) and is
self-adjoint with respect to `⊥ₒ` (`(S2)`). -/
@[expose] def IsSasakiMap (A : OrthoClosed X) (φ : NonPerp A → A) : Prop :=
  (∀ e : NonPerp A, (e : X) ∈ A → (φ e : X) = e) ∧
  (∀ e f : NonPerp A, (φ e : X) ⊥ₒ (f : X) ↔ (e : X) ⊥ₒ (φ f : X))

lemma isSasakiMap_def (A : OrthoClosed X) (φ : NonPerp A → A) :
    IsSasakiMap A φ = ((∀ e : NonPerp A, (e : X) ∈ A → (φ e : X) = e) ∧
      (∀ e f : NonPerp A, (φ e : X) ⊥ₒ (f : X) ↔ (e : X) ⊥ₒ (φ f : X))) := rfl

@[grind =] theorem isSasakiMap_iff {A : OrthoClosed X} {φ : NonPerp A → A} :
    IsSasakiMap A φ ↔ (∀ e : NonPerp A, (e : X) ∈ A → (φ e : X) = e) ∧
      (∀ e f : NonPerp A, (φ e : X) ⊥ₒ (f : X) ↔ (e : X) ⊥ₒ (φ f : X)) := Iff.rfl

theorem IsSasakiMap.apply_of_mem {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) {e : NonPerp A} (he : (e : X) ∈ A) : (φ e : X) = e := hφ.1 e he

theorem IsSasakiMap.apply_mk_of_mem {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) {a : X} (ha : a ∈ A) :
    (φ ⟨a, mem_nonPerp_of_mem ha⟩ : X) = a := hφ.1 ⟨a, mem_nonPerp_of_mem ha⟩ ha

theorem IsSasakiMap.perp_iff {A : OrthoClosed X} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) (e f : NonPerp A) :
    (φ e : X) ⊥ₒ (f : X) ↔ (e : X) ⊥ₒ (φ f : X) := hφ.2 e f

end SasakiDefinitions

/-- An orthoset `X` is a *Sasaki space* if every orthoclosed subset admits a Sasaki map. -/
@[expose] def IsSasakiSpace (X : Type*) [Orthoset X] : Prop :=
  ∀ A : OrthoClosed X, ∃ φ : NonPerp A → A, IsSasakiMap A φ

lemma isSasakiSpace_def {X : Type*} [Orthoset X] :
    IsSasakiSpace X = (∀ A : OrthoClosed X, ∃ φ : NonPerp A → A, IsSasakiMap A φ) := rfl

@[simp, grind =] theorem isSasakiSpace_iff {X : Type*} [Orthoset X] :
    IsSasakiSpace X ↔ ∀ A : OrthoClosed X, ∃ φ : NonPerp A → A, IsSasakiMap A φ := Iff.rfl

section SasakiInvariance

variable {X Y : Type*} [Orthoset X] [Orthoset Y]

theorem mem_nonPerp_congr_iff (e : X ≃⊥ₒ Y) {A : OrthoClosed X} {y : Y} :
    y ∈ NonPerp (OrthoClosed.congr e A) ↔ e.symm y ∈ NonPerp A := by
  rw [mem_nonPerp_iff, mem_nonPerp_iff, ← (OrthoClosed.congr e).map_compl A,
    OrthoClosed.mem_congr_iff]

/-- Transport a Sasaki map across an orthoset isomorphism `e : X ≃⊥ₒ Y`. -/
@[expose] def mapSasakiMap (e : X ≃⊥ₒ Y) {A : OrthoClosed X} (φ : NonPerp A → A) :
    NonPerp (OrthoClosed.congr e A) → ↥(OrthoClosed.congr e A) := fun y ↦
  ⟨e (φ ⟨e.symm y.1, (mem_nonPerp_congr_iff e).mp y.2⟩), by
    rw [OrthoClosed.mem_congr_iff, e.symm_apply_apply]
    exact (φ ⟨e.symm y.1, (mem_nonPerp_congr_iff e).mp y.2⟩).2⟩

lemma mapSasakiMap_def (e : X ≃⊥ₒ Y) {A : OrthoClosed X} (φ : NonPerp A → A)
    (y : NonPerp (OrthoClosed.congr e A)) :
    (mapSasakiMap e φ y : Y) = e (φ ⟨e.symm y.1, (mem_nonPerp_congr_iff e).mp y.2⟩) := rfl

theorem isSasakiMap_mapSasakiMap (e : X ≃⊥ₒ Y) {A : OrthoClosed X}
    {φ : NonPerp A → A} (hφ : IsSasakiMap A φ) :
    IsSasakiMap (OrthoClosed.congr e A) (mapSasakiMap e φ) := by
  refine ⟨fun y hy ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · have hyA : e.symm y.1 ∈ A := (OrthoClosed.mem_congr_iff e).mp hy
    change e (φ ⟨e.symm y.1, _⟩) = y.1; rw [hφ.apply_of_mem hyA, e.apply_symm_apply]
  · let x₁ : NonPerp A := ⟨e.symm y₁.1, (mem_nonPerp_congr_iff e).mp y₁.2⟩
    let x₂ : NonPerp A := ⟨e.symm y₂.1, (mem_nonPerp_congr_iff e).mp y₂.2⟩
    change e (φ x₁) ⊥ₒ y₂.1 ↔ y₁.1 ⊥ₒ e (φ x₂)
    calc e (φ x₁) ⊥ₒ y₂.1
      _ ↔ e (φ x₁) ⊥ₒ e x₂.1 := by rw [e.apply_symm_apply]
      _ ↔ (φ x₁ : X) ⊥ₒ x₂.1 := e.map_perp_iff
      _ ↔ (x₁ : X) ⊥ₒ (φ x₂ : X) := hφ.perp_iff x₁ x₂
      _ ↔ e x₁.1 ⊥ₒ e (φ x₂) := e.map_perp_iff.symm
      _ ↔ y₁.1 ⊥ₒ e (φ x₂) := by rw [e.apply_symm_apply]

theorem isSasakiSpace_of_orthoEquiv (e : X ≃⊥ₒ Y) (hX : IsSasakiSpace X) : IsSasakiSpace Y := by
  intro B; obtain ⟨φ, hφ⟩ := hX ((OrthoClosed.congr e).symm B)
  have hB : OrthoClosed.congr e ((OrthoClosed.congr e).symm B) = B :=
    (OrthoClosed.congr e).apply_symm_apply B
  exact hB ▸ ⟨mapSasakiMap e φ, isSasakiMap_mapSasakiMap e hφ⟩

theorem isSasakiSpace_iff_of_orthoEquiv (e : X ≃⊥ₒ Y) : IsSasakiSpace X ↔ IsSasakiSpace Y :=
  ⟨isSasakiSpace_of_orthoEquiv e, isSasakiSpace_of_orthoEquiv e.symm⟩

end SasakiInvariance

/-! ### Section 2: Projective Sasaki Spaces and Sufficient Existence Criteria -/

section Proposition21

variable {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

/-- Projective Sasaki map `φ : NonPerp A → A` induced by orthogonal projection onto
`M = closedSubspaceOrderIsoOrthoClosed.symm A`. -/
noncomputable def projSasakiMap {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (A : OrthoClosed (Projective h hom.isAnisotropic)) : NonPerp A → A := fun p ↦
  let e := Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic
  let M : ClosedSubspace h hom.isAnisotropic := e.symm A
  have hA : e M = A := e.apply_symm_apply A
  have hrep_nc : p.1.pt.rep ∉ Mᶜ := fun hmem ↦ p.2 <| by
    have hAc : (Aᶜ : OrthoClosed (Projective h hom.isAnisotropic)) = e Mᶜ := by
      rw [← hA, e.map_compl M]
    have hmemAc : p.1 ∈ e Mᶜ := by
      rw [Projective.mem_closedSubspaceOrderIsoOrthoClosed_iff, Projectivization.submodule_eq]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    rwa [← hAc] at hmemAc
  have hproj_ne : hom.orthoProj M p.1.pt.rep ≠ 0 :=
    fun h0 ↦ hrep_nc ((hom.orthoProj_eq_zero_iff M).mp h0)
  have hmemA : Projective.mk h hom.isAnisotropic (hom.orthoProj M p.1.pt.rep) hproj_ne ∈ A := by
    have hmemM : Projective.mk h hom.isAnisotropic (hom.orthoProj M p.1.pt.rep) hproj_ne ∈ e M := by
      rw [Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff]; exact hom.orthoProj_mem M _
    rwa [hA] at hmemM
  ⟨Projective.mk h hom.isAnisotropic (hom.orthoProj M p.1.pt.rep) hproj_ne, hmemA⟩

lemma projSasakiMap_def {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (A : OrthoClosed (Projective h hom.isAnisotropic)) (p : NonPerp A) :
    (projSasakiMap hom A p : Projective h hom.isAnisotropic).pt.submodule =
      Kᵐᵒᵖ ∙ hom.orthoProj ((Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm
        A) p.1.pt.rep := by
  dsimp only [projSasakiMap]; rw [Projective.submodule_mk]

theorem projSasakiMap_mk {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic) {x : H} (hx : x ≠ 0) (hxnp : x ∉ Mᶜ) :
    have hpx : Projective.mk h hom.isAnisotropic x hx ∈
        NonPerp (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic M) := by
      rw [mem_nonPerp_iff,
        ← (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).map_compl M,
        Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff]
      exact hxnp
    have hproj_ne : hom.orthoProj M x ≠ 0 := fun h0 ↦
      hxnp ((hom.orthoProj_eq_zero_iff M).mp h0)
    ((projSasakiMap hom (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic M)
      ⟨Projective.mk h hom.isAnisotropic x hx, hpx⟩ :
        Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic M) :
          Projective h hom.isAnisotropic) =
      Projective.mk h hom.isAnisotropic (hom.orthoProj M x) hproj_ne := by
  intro hpx hproj_ne; dsimp only [projSasakiMap]
  have hsymm :=
    (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm_apply_apply M
  have hmk := Projective.mk_rep (Projective.mk h hom.isAnisotropic x hx)
  obtain ⟨a, ha⟩ := (Projective.mk_eq_mk_iff
    (Projective.mk h hom.isAnisotropic x hx).pt.rep_ne_zero hx).mp hmk
  have hM_eq : hom.orthoProj
      ((Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm
        (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic M)) =
      hom.orthoProj M := by rw [hsymm]
  refine (Projective.mk_eq_mk_iff _ hproj_ne).mpr ⟨a, ?_⟩
  rw [← (hom.orthoProj M).map_smul (op a) x, ha]
  exact congrArg (fun f ↦ f (Projective.mk h hom.isAnisotropic x hx).pt.rep) hM_eq.symm

theorem isSasakiMap_projSasakiMap {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (A : OrthoClosed (Projective h hom.isAnisotropic)) :
    IsSasakiMap A (projSasakiMap hom A) := by
  let e := Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic
  let M : ClosedSubspace h hom.isAnisotropic := e.symm A
  have hA : e M = A := e.apply_symm_apply A
  have hmk_aux : ∀ {z : H} {hz : z ≠ 0} (hznp : z ∉ Mᶜ) (hzp : hom.orthoProj M z ≠ 0)
      {B : OrthoClosed (Projective h hom.isAnisotropic)} (_hB : e M = B)
      (hzB : Projective.mk h hom.isAnisotropic z hz ∈ NonPerp B),
      ((projSasakiMap hom B ⟨Projective.mk h hom.isAnisotropic z hz, hzB⟩ : B) :
        Projective h hom.isAnisotropic) =
      Projective.mk h hom.isAnisotropic (hom.orthoProj M z) hzp := by
    rintro z hz hznp hzp _ rfl hzB; exact projSasakiMap_mk hom M hz hznp
  have hnp_of : ∀ {z : H} {hz : z ≠ 0}, Projective.mk h hom.isAnisotropic z hz ∈ NonPerp A →
      z ∉ Mᶜ := fun {z} {hz} hzn hzc ↦ hzn <| by
    have hAc : (Aᶜ : OrthoClosed (Projective h hom.isAnisotropic)) = e Mᶜ := by
      rw [← hA, e.map_compl M]
    change Projective.mk h hom.isAnisotropic z hz ∈
      (Aᶜ : OrthoClosed (Projective h hom.isAnisotropic))
    rw [hAc]; dsimp only [e]
    rw [Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff]; exact hzc
  refine ⟨fun p hpA ↦ ?_, fun p q ↦ ?_⟩
  · rcases p with ⟨p, hp⟩; induction p using Projective.ind with | H0 x hx =>
    have hxM : x ∈ M := (Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff h
      hom.isAnisotropic M x hx).mp (by dsimp only [e] at hA; simpa only [hA] using hpA)
    have hxnp : x ∉ Mᶜ := fun hxc ↦ hx (hom.isAnisotropic x (hxc x hxM))
    have hproj_ne : hom.orthoProj M x ≠ 0 := fun h0 ↦ hxnp ((hom.orthoProj_eq_zero_iff M).mp h0)
    rw [hmk_aux hxnp hproj_ne hA hp]
    exact (Projective.mk_eq_mk_iff hproj_ne hx).mpr
      ⟨1, by rw [op_one, one_smul, hom.orthoProj_apply_of_mem M hxM]⟩
  · rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    induction p using Projective.ind with | H0 x hx =>
    induction q using Projective.ind with | H0 y hy =>
    have hxnp := hnp_of hp; have hynp := hnp_of hq
    have hpx_ne : hom.orthoProj M x ≠ 0 := fun h0 ↦ hxnp ((hom.orthoProj_eq_zero_iff M).mp h0)
    have hqy_ne : hom.orthoProj M y ≠ 0 := fun h0 ↦ hynp ((hom.orthoProj_eq_zero_iff M).mp h0)
    rw [hmk_aux hxnp hpx_ne hA hp, hmk_aux hynp hqy_ne hA hq, Projective.perp_mk_iff,
      Projective.perp_mk_iff]
    exact hom.orthoProj_perp_iff M x y

/-- **Proposition 2.1**: For any orthomodular space `(K, H, h)`, `Projective h hom.isAnisotropic`
is a Sasaki space with Sasaki maps `projSasakiMap hom A`. -/
theorem projective_isSasakiSpace_of_isOrthomodular {h : StarHermitianForm K H}
    (hom : IsOrthomodular h) :
    IsSasakiSpace (Projective h hom.isAnisotropic) ∧
    ∀ A : OrthoClosed (Projective h hom.isAnisotropic),
      IsSasakiMap A (projSasakiMap hom A) :=
  ⟨fun A ↦ ⟨projSasakiMap hom A, isSasakiMap_projSasakiMap hom A⟩,
    fun A ↦ isSasakiMap_projSasakiMap hom A⟩

end Proposition21

section Lemma22AndCompleteGraph

theorem exists_isSasakiMap_of_perpSet_eq_compl {X : Type*} [Orthoset X] {A : OrthoClosed X}
    (h : perpSet (A : Set X) = (A : Set X)ᶜ) : ∃ φ : NonPerp A → A, IsSasakiMap A φ := by
  have hmem : ∀ e : NonPerp A, (e : X) ∈ A := fun e ↦ by
    by_contra heA; exact e.2 (h.symm.subset heA)
  exact ⟨fun e ↦ ⟨e.1, hmem e⟩, ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩⟩

theorem perpSet_eq_compl_of_isPerpSet_nonPerp {X : Type*} [Orthoset X] {A : OrthoClosed X}
    (h : IsPerpSet (NonPerp A)) : perpSet (A : Set X) = (A : Set X)ᶜ := by
  refine Set.Subset.antisymm (fun x hx hxA ↦ not_perp_self x (hx x hxA)) fun x hxA ↦ ?_
  by_contra hxperp; apply hxperp; intro a ha
  exact h hxperp (subset_nonPerp A ha) (fun hEq ↦ hxA (hEq ▸ ha))

theorem exists_isSasakiMap_of_isPerpSet_nonPerp {X : Type*} [Orthoset X] {A : OrthoClosed X}
    (h : IsPerpSet (NonPerp A)) : ∃ φ : NonPerp A → A, IsSasakiMap A φ :=
  exists_isSasakiMap_of_perpSet_eq_compl (perpSet_eq_compl_of_isPerpSet_nonPerp h)

theorem exists_isSasakiMap_of_singleton {X : Type*} [Orthoset X] {A : OrthoClosed X} {a : X}
    (hA : (A : Set X) = {a}) : ∃ φ : NonPerp A → A, IsSasakiMap A φ := by
  have haA : a ∈ A := by change a ∈ (A : Set X); rw [hA]; exact Set.mem_singleton a
  refine ⟨fun _ ↦ ⟨a, haA⟩, ⟨fun e he ↦ ?_, fun e f ↦ ?_⟩⟩
  · exact (Set.mem_singleton_iff.mp (hA ▸ he : (e : X) ∈ ({a} : Set X))).symm
  · have hea : ¬ (e : X) ⊥ₒ a := fun hea ↦ e.2 fun b hb ↦
      (Set.mem_singleton_iff.mp (hA ▸ hb : b ∈ ({a} : Set X))) ▸ hea
    have hfa : ¬ a ⊥ₒ (f : X) := fun hfa ↦ f.2 fun b hb ↦
      (Set.mem_singleton_iff.mp (hA ▸ hb : b ∈ ({a} : Set X))) ▸ Orthoset.perp_symm hfa
    exact ⟨fun haf ↦ absurd haf hfa, fun hef ↦ absurd hef hea⟩

theorem sasakiMap_eq_of_singleton {X : Type*} [Orthoset X] {A : OrthoClosed X} {a : X}
    (hA : (A : Set X) = {a}) (φ : NonPerp A → A) (e : NonPerp A) : (φ e : X) = a :=
  Set.mem_singleton_iff.mp (hA ▸ (φ e).2 : (φ e : X) ∈ ({a} : Set X))

/-- Lemma 2.2: three sufficient conditions for `A : OrthoClosed X` to admit a Sasaki map. -/
theorem exists_isSasakiMap_of_sufficient {X : Type*} [Orthoset X] (A : OrthoClosed X) :
    (perpSet (A : Set X) = (A : Set X)ᶜ → ∃ φ : NonPerp A → A, IsSasakiMap A φ) ∧
    (IsPerpSet (NonPerp A) → ∃ φ : NonPerp A → A, IsSasakiMap A φ) ∧
    (∀ a : X, (A : Set X) = {a} →
      (∃ φ : NonPerp A → A, IsSasakiMap A φ) ∧
      ∀ (φ : NonPerp A → A) (e : NonPerp A), (φ e : X) = a) :=
  ⟨exists_isSasakiMap_of_perpSet_eq_compl, exists_isSasakiMap_of_isPerpSet_nonPerp,
    fun _ hA ↦ ⟨exists_isSasakiMap_of_singleton hA, sasakiMap_eq_of_singleton hA⟩⟩

/-- Complete-graph orthoset on `α`, where `x ⊥ₒ y ↔ x ≠ y`. -/
@[ext] structure CompleteGraph (α : Type*) where
  /-- Underlying point of `α`. -/ val : α

instance instOrthosetCompleteGraph {α : Type*} : Orthoset (CompleteGraph α) where
  perp x y := x.val ≠ y.val; perp_symm h := h.symm; perp_irrefl _ h := h rfl

@[simp] theorem completeGraph_perp_iff {α : Type*} {x y : CompleteGraph α} :
    x ⊥ₒ y ↔ x.val ≠ y.val := Iff.rfl

theorem perpSet_completeGraph {α : Type*} (A : Set (CompleteGraph α)) : perpSet A = Aᶜ := by
  ext x; simp only [mem_perpSet_iff, completeGraph_perp_iff, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h x hx rfl, fun hx a ha hEq ↦ hx (CompleteGraph.ext hEq ▸ ha)⟩

theorem isOrthoClosed_completeGraph {α : Type*} (A : Set (CompleteGraph α)) : IsOrthoClosed A := by
  rw [isOrthoClosed_iff, perpSet_completeGraph, perpSet_completeGraph, compl_compl]

theorem isPointClosed_completeGraph (α : Type*) : IsPointClosed (CompleteGraph α) :=
  fun x ↦ isOrthoClosed_completeGraph {x}

/-- `OrthoClosed (CompleteGraph α) ≃ₒ⊥ Set α`. -/
def orthoClosedCompleteGraphEquivSet (α : Type*) : OrthoClosed (CompleteGraph α) ≃ₒ⊥ Set α where
  toFun A := CompleteGraph.val '' (A : Set (CompleteGraph α))
  invFun S := ⟨CompleteGraph.val ⁻¹' S, isOrthoClosed_completeGraph _⟩
  left_inv A := by
    ext x; change CompleteGraph.val x ∈ CompleteGraph.val '' (A : Set (CompleteGraph α)) ↔ x ∈ A
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ CompleteGraph.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv S := by
    ext a; simp only [Set.mem_image, OrthoClosed.coe_mk, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨⟨a⟩, ha, rfl⟩⟩
  map_rel_iff' {A B} := by
    change CompleteGraph.val '' (A : Set (CompleteGraph α)) ⊆
        CompleteGraph.val '' (B : Set (CompleteGraph α)) ↔ (A : Set (CompleteGraph α)) ⊆ B
    exact Set.image_subset_image_iff fun x y h ↦ by ext; exact h
  map_compl' A := by
    ext a; simp only [OrthoClosed.coe_compl, perpSet_completeGraph, Set.mem_image,
      Set.mem_compl_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxa⟩ ⟨y, hy, hyx⟩ ↦ hx ((by ext; exact hyx.trans hxa.symm : y = x) ▸ hy),
      fun ha ↦ ⟨⟨a⟩, fun hx ↦ ha ⟨⟨a⟩, hx, rfl⟩, rfl⟩⟩

theorem isSasakiSpace_completeGraph (α : Type*) : IsSasakiSpace (CompleteGraph α) :=
  fun A ↦ exists_isSasakiMap_of_perpSet_eq_compl (perpSet_completeGraph (A : Set (CompleteGraph α)))

/-- Example 2.3: for any `α`, `OrthoClosed (CompleteGraph α) ≃ₒ⊥ Set α`, `A^⊥ = Aᶜ`, and
`CompleteGraph α` is a Sasaki space. -/
theorem completeGraph_isSasakiSpace (α : Type*) :
    Nonempty (OrthoClosed (CompleteGraph α) ≃ₒ⊥ Set α) ∧
    (∀ A : OrthoClosed (CompleteGraph α),
      perpSet (A : Set (CompleteGraph α)) = (A : Set (CompleteGraph α))ᶜ) ∧
    IsSasakiSpace (CompleteGraph α) :=
  ⟨⟨orthoClosedCompleteGraphEquivSet α⟩, fun A ↦ perpSet_completeGraph (A : Set (CompleteGraph α)),
    isSasakiSpace_completeGraph α⟩

end Lemma22AndCompleteGraph

/-! ### Example 2.4 (`Cycle4`) and Example 2.5 (`TwoEdges4`) -/

section Cycle4AndTwoEdges4

/-- Four-element carrier `{a, b, c, d}` for the 4-cycle graph orthoset. -/
inductive Cycle4 : Type
  /-- First vertex `a`. -/ | a
  /-- Second vertex `b`. -/ | b
  /-- Third vertex `c`. -/ | c
  /-- Fourth vertex `d`. -/ | d
  deriving DecidableEq

namespace Cycle4

/-- Adjacency predicate of the undirected 4-cycle `a ⊥ b ⊥ c ⊥ d ⊥ a`. -/
def adj : Cycle4 → Cycle4 → Bool
  | .a, .b | .b, .a => true | .b, .c | .c, .b => true
  | .c, .d | .d, .c => true | .d, .a | .a, .d => true
  | _, _ => false

instance instFintype : Fintype Cycle4 where
  elems := ⟨([.a, .b, .c, .d] : List Cycle4), by decide⟩; complete x := by cases x <;> decide

instance instOrthoset : Orthoset Cycle4 where
  perp x y := adj x y = true; perp_symm {x y} := by cases x <;> cases y <;> decide
  perp_irrefl x := by cases x <;> decide

@[simp] theorem perp_iff {x y : Cycle4} : x ⊥ₒ y ↔ adj x y = true := Iff.rfl

private lemma perpSet_ac :
    perpSet ({x : Cycle4 | x = .a ∨ x = .c} : Set Cycle4) = {x : Cycle4 | x = .b ∨ x = .d} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_ofPred_eq, perp_iff]; cases y <;> decide

private lemma perpSet_bd :
    perpSet ({x : Cycle4 | x = .b ∨ x = .d} : Set Cycle4) = {x : Cycle4 | x = .a ∨ x = .c} := by
  ext y; simp only [mem_perpSet_iff, Set.mem_ofPred_eq, perp_iff]; cases y <;> decide

/-- The orthoclosed subset `{a, c}` of `Cycle4`. -/
@[expose] def acClosed : OrthoClosed Cycle4 where
  carrier := {x : Cycle4 | x = .a ∨ x = .c}
  isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_ac, perpSet_bd]

/-- The orthoclosed subset `{b, d}` of `Cycle4`. -/
@[expose] def bdClosed : OrthoClosed Cycle4 where
  carrier := {x : Cycle4 | x = .b ∨ x = .d}
  isOrthoClosed' := by rw [isOrthoClosed_iff, perpSet_bd, perpSet_ac]

@[simp] theorem mem_acClosed_iff {x : Cycle4} : x ∈ acClosed ↔ x = .a ∨ x = .c := Iff.rfl
@[simp] theorem mem_bdClosed_iff {x : Cycle4} : x ∈ bdClosed ↔ x = .b ∨ x = .d := Iff.rfl
@[simp] theorem coe_acClosed : (acClosed : Set Cycle4) = {x : Cycle4 | x = .a ∨ x = .c} := rfl
@[simp] theorem coe_bdClosed : (bdClosed : Set Cycle4) = {x : Cycle4 | x = .b ∨ x = .d} := rfl

@[simp] theorem compl_acClosed : acClosedᶜ = bdClosed := by
  ext x; change x ∈ perpSet ({y : Cycle4 | y = .a ∨ y = .c} : Set Cycle4) ↔ x ∈ bdClosed
  rw [perpSet_ac]; rfl

@[simp] theorem compl_bdClosed : bdClosedᶜ = acClosed := by
  ext x; change x ∈ perpSet ({y : Cycle4 | y = .b ∨ y = .d} : Set Cycle4) ↔ x ∈ acClosed
  rw [perpSet_bd]; rfl

private lemma mem_pair_of {A : OrthoClosed Cycle4} {u v : Cycle4} (hu : u ∈ A)
    (hperp : ∀ y : Cycle4, y ⊥ₒ u → y ⊥ₒ v) : v ∈ A := by
  change v ∈ (A : Set Cycle4); rw [← A.perpSet_perpSet, mem_perpSet_iff]
  exact fun y hy ↦ Orthoset.perp_symm (hperp y (hy u hu))

private lemma mem_c_of_mem_a {A : OrthoClosed Cycle4} (ha : Cycle4.a ∈ A) : Cycle4.c ∈ A :=
  mem_pair_of ha fun y hy ↦ by rw [perp_iff] at hy ⊢; cases y <;> simp_all [adj]

private lemma mem_a_of_mem_c {A : OrthoClosed Cycle4} (hc : Cycle4.c ∈ A) : Cycle4.a ∈ A :=
  mem_pair_of hc fun y hy ↦ by rw [perp_iff] at hy ⊢; cases y <;> simp_all [adj]

private lemma mem_d_of_mem_b {A : OrthoClosed Cycle4} (hb : Cycle4.b ∈ A) : Cycle4.d ∈ A :=
  mem_pair_of hb fun y hy ↦ by rw [perp_iff] at hy ⊢; cases y <;> simp_all [adj]

private lemma mem_b_of_mem_d {A : OrthoClosed Cycle4} (hd : Cycle4.d ∈ A) : Cycle4.b ∈ A :=
  mem_pair_of hd fun y hy ↦ by rw [perp_iff] at hy ⊢; cases y <;> simp_all [adj]

end Cycle4

/-- Classification of orthoclosed subsets of `Cycle4`: `⊥`, `{a, c}`, `{b, d}`, and `⊤`. -/
theorem cycle4_orthoClosed_classification (A : OrthoClosed Cycle4) :
    A = ⊥ ∨ A = Cycle4.acClosed ∨ A = Cycle4.bdClosed ∨ A = ⊤ := by
  by_cases ha : Cycle4.a ∈ A <;> by_cases hb : Cycle4.b ∈ A
  · refine Or.inr (Or.inr (Or.inr (OrthoClosed.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)))
    change x ∈ (A : Set Cycle4); rw [← A.perpSet_perpSet, mem_perpSet_iff]; intro y hy
    have hya : y ⊥ₒ .a := hy .a ha; have hyb : y ⊥ₒ .b := hy .b hb
    cases y <;> simp_all [Cycle4.perp_iff, Cycle4.adj]
  · refine Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_))
    have hc := Cycle4.mem_c_of_mem_a ha
    have hd : Cycle4.d ∉ A := fun h ↦ hb (Cycle4.mem_b_of_mem_d h)
    cases x <;> simp [ha, hb, hc, hd]
  · refine Or.inr (Or.inr (Or.inl (OrthoClosed.ext fun x ↦ ?_)))
    have hd := Cycle4.mem_d_of_mem_b hb
    have hc : Cycle4.c ∉ A := fun h ↦ ha (Cycle4.mem_a_of_mem_c h)
    cases x <;> simp [ha, hb, hc, hd]
  · refine Or.inl (OrthoClosed.ext fun x ↦ ?_)
    have hc : Cycle4.c ∉ A := fun h ↦ ha (Cycle4.mem_a_of_mem_c h)
    have hd : Cycle4.d ∉ A := fun h ↦ hb (Cycle4.mem_b_of_mem_d h)
    cases x <;> simp [ha, hb, hc, hd]

/-- `Cycle4` is not point-closed (`{a}^⊥⊥ = {a, c}`). -/
theorem cycle4_not_isPointClosed : ¬ IsPointClosed Cycle4 := by
  intro hpc
  have hc : Cycle4.c ∈ perpSet (perpSet ({Cycle4.a} : Set Cycle4)) := fun y hy ↦ by
    have hya : y ⊥ₒ .a := hy .a rfl; cases y <;> simp_all [Cycle4.perp_iff, Cycle4.adj]
  rw [hpc .a] at hc; exact absurd hc (by decide)

/-- Every orthoclosed subset of `Cycle4` satisfies `A^⊥ = Aᶜ`, making `Cycle4` a Sasaki space. -/
theorem cycle4_isSasakiSpace :
    (∀ A : OrthoClosed Cycle4, perpSet (A : Set Cycle4) = (A : Set Cycle4)ᶜ) ∧
    IsSasakiSpace Cycle4 := by
  have hcomp : ∀ A : OrthoClosed Cycle4, perpSet (A : Set Cycle4) = (A : Set Cycle4)ᶜ := fun A ↦ by
    rcases cycle4_orthoClosed_classification A with rfl | rfl | rfl | rfl
    · simp
    · rw [Cycle4.coe_acClosed, Cycle4.perpSet_ac]; ext x; cases x <;> simp
    · rw [Cycle4.coe_bdClosed, Cycle4.perpSet_bd]; ext x; cases x <;> simp
    · simp
  exact ⟨hcomp, fun A ↦ exists_isSasakiMap_of_perpSet_eq_compl (hcomp A)⟩

/-- Four-element carrier `{a, b, c, d}` for the two-disjoint-edge graph orthoset. -/
inductive TwoEdges4 : Type
  /-- First endpoint of edge `(a, b)`. -/ | a
  /-- Second endpoint of edge `(a, b)`. -/ | b
  /-- First endpoint of edge `(c, d)`. -/ | c
  /-- Second endpoint of edge `(c, d)`. -/ | d
  deriving DecidableEq

namespace TwoEdges4

/-- Adjacency predicate of the graph with edges `a ⊥ b` and `c ⊥ d`. -/
def adj : TwoEdges4 → TwoEdges4 → Bool
  | .a, .b | .b, .a => true | .c, .d | .d, .c => true | _, _ => false

instance instFintype : Fintype TwoEdges4 where
  elems := ⟨([.a, .b, .c, .d] : List TwoEdges4), by decide⟩; complete x := by cases x <;> decide

instance instOrthoset : Orthoset TwoEdges4 where
  perp x y := adj x y = true; perp_symm {x y} := by cases x <;> cases y <;> decide
  perp_irrefl x := by cases x <;> decide

@[simp] theorem perp_iff {x y : TwoEdges4} : x ⊥ₒ y ↔ adj x y = true := Iff.rfl

theorem perpSet_singleton (x : TwoEdges4) :
    (perpSet ({TwoEdges4.a} : Set TwoEdges4) = {TwoEdges4.b}) ∧
    (perpSet ({TwoEdges4.c} : Set TwoEdges4) = {TwoEdges4.d}) ∧
    (perpSet (perpSet ({x} : Set TwoEdges4)) = {x}) :=
  ⟨by ext y; simp only [mem_perpSet_iff, Set.mem_singleton_iff, forall_eq, perp_iff]
      cases y <;> decide,
   by ext y; simp only [mem_perpSet_iff, Set.mem_singleton_iff, forall_eq, perp_iff]
      cases y <;> decide,
   by ext y; simp only [mem_perpSet_iff, Set.mem_singleton_iff, perp_iff]
      cases x <;> cases y <;> decide⟩

end TwoEdges4

/-- `TwoEdges4` is point-closed. -/
theorem twoEdges4_isPointClosed : IsPointClosed TwoEdges4 :=
  fun x ↦ (TwoEdges4.perpSet_singleton x).2.2

theorem twoEdges4_perpSet_eq_empty_of_two_mem {S : Set TwoEdges4} {x y : TwoEdges4}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : perpSet S = ∅ := by
  ext z; simp only [mem_perpSet_iff, Set.mem_empty_iff_false, iff_false]; intro hz
  have hzx : z ⊥ₒ x := hz x hx; have hzy : z ⊥ₒ y := hz y hy
  cases x <;> cases y <;> cases z <;> simp_all [TwoEdges4.perp_iff, TwoEdges4.adj]

theorem twoEdges4_orthoClosed_classification (A : OrthoClosed TwoEdges4) :
    A = ⊥ ∨ A = ⊤ ∨ ∃ x : TwoEdges4, A = singletonClosed twoEdges4_isPointClosed x := by
  by_cases hem : (A : Set TwoEdges4) = ∅
  · exact Or.inl (SetLike.coe_injective hem)
  · rw [← Ne, ← Set.nonempty_iff_ne_empty] at hem; obtain ⟨x, hx⟩ := hem
    by_cases hother : ∃ y ∈ A, y ≠ x
    · obtain ⟨y, hy, hne⟩ := hother
      refine Or.inr (Or.inl (SetLike.coe_injective ?_))
      rw [← A.perpSet_perpSet, twoEdges4_perpSet_eq_empty_of_two_mem hx hy hne.symm,
        perpSet_empty, OrthoClosed.coe_top]
    · push Not at hother
      exact Or.inr (Or.inr ⟨x, OrthoClosed.ext fun z ↦ ⟨fun hz ↦ hother z hz, fun hz ↦ hz ▸ hx⟩⟩)

/-- `TwoEdges4` is a Sasaki space. -/
theorem twoEdges4_isSasakiSpace : IsSasakiSpace TwoEdges4 := fun A ↦ by
  rcases twoEdges4_orthoClosed_classification A with rfl | rfl | ⟨x, rfl⟩
  · exact exists_isSasakiMap_of_perpSet_eq_compl (by simp)
  · exact exists_isSasakiMap_of_perpSet_eq_compl (by simp)
  · exact exists_isSasakiMap_of_singleton (coe_singletonClosed twoEdges4_isPointClosed x)

end Cycle4AndTwoEdges4

/-! ### Sasaki Projection Calculus (Lemma 2.7) and Complete OMLs (Proposition 2.8) -/

section SasakiProjAndNonZeroOML

@[simp] theorem sasakiProj_eq_self_iff {L : Type*} [ComplOrthomodularLattice L] {x y : L} :
    Ortholattice.sasakiProj x y = y ↔ y ≤ x :=
  ⟨fun h ↦ h ▸ Ortholattice.sasakiProj_le x y, fun h ↦ by
    rw [Ortholattice.sasakiProj_def, sup_comm]
    exact (ComplOrthomodularLattice.orthomodular_dual h).symm⟩

theorem sasakiProj_eq_of_le {L : Type*} [ComplOrthomodularLattice L] {x y : L} (h : y ≤ x) :
    Ortholattice.sasakiProj x y = y := sasakiProj_eq_self_iff.mpr h

theorem sasakiProj_compl_sasakiProj_compl_le {L : Type*} [ComplOrthomodularLattice L]
    (x y : L) : Ortholattice.sasakiProj x (Ortholattice.sasakiProj x yᶜ)ᶜ ≤ y := by
  simpa only [Ortholattice.compl_sasakiProj_compl] using
    (Ortholattice.gc_sasakiProj_sasakiHook x).l_u_le y

@[simp] theorem sasakiProj_eq_bot_iff {L : Type*} [ComplOrthomodularLattice L] {x y : L} :
    Ortholattice.sasakiProj x y = ⊥ ↔ y ≤ xᶜ := by
  rw [← le_bot_iff, Ortholattice.sasakiProj_le_iff, Ortholattice.sasakiHook_bot]

theorem sasakiProj_le_compl_iff {L : Type*} [ComplOrthomodularLattice L] {x y z : L} :
    Ortholattice.sasakiProj x y ≤ zᶜ ↔ y ≤ (Ortholattice.sasakiProj x z)ᶜ := by
  rw [Ortholattice.sasakiProj_le_iff, ← Ortholattice.compl_sasakiProj_compl,
    Ortholattice.compl_compl]

/-- Lemma 2.7: four fundamental properties of Sasaki projections on an orthomodular lattice. -/
theorem sasakiProj_facts {L : Type*} [ComplOrthomodularLattice L] (x y z : L) :
    (y ≤ x ↔ Ortholattice.sasakiProj x y = y) ∧
    Ortholattice.sasakiProj x (Ortholattice.sasakiProj x yᶜ)ᶜ ≤ y ∧
    (Ortholattice.sasakiProj x y = ⊥ ↔ y ≤ xᶜ) ∧
    (Ortholattice.sasakiProj x y ≤ zᶜ ↔ y ≤ (Ortholattice.sasakiProj x z)ᶜ) :=
  ⟨sasakiProj_eq_self_iff.symm, sasakiProj_compl_sasakiProj_compl_le x y,
    sasakiProj_eq_bot_iff, sasakiProj_le_compl_iff⟩

section NonZeroOML

variable {L : Type*} [CompleteOrtholattice L]

theorem mem_perpSet_downNonZero {p : L} {y : NonZero L} :
    y ∈ perpSet ({x : NonZero L | x.val ≤ p} : Set (NonZero L)) ↔ y.val ≤ pᶜ := by
  simp only [mem_perpSet_iff, Set.mem_ofPred_eq, nonZero_perp_iff]
  refine ⟨fun hy ↦ Ortholattice.le_compl_iff_le_compl.mp ?_, fun hy _ hx ↦
    Ortholattice.le_compl_iff_le_compl.mp (hx.trans (Ortholattice.le_compl_iff_le_compl.mp hy))⟩
  by_cases hp : p = ⊥
  · rw [hp]; exact bot_le
  · exact Ortholattice.le_compl_iff_le_compl.mp (hy ⟨p, hp⟩ le_rfl)

theorem isOrthoClosed_downNonZero (p : L) :
    IsOrthoClosed ({x : NonZero L | x.val ≤ p} : Set (NonZero L)) := by
  ext x; simp only [Set.mem_ofPred_eq, mem_perpSet_iff]
  refine ⟨fun hx ↦ Ortholattice.compl_le_compl_iff.mp ?_, fun hxp _ hy ↦
    hxp.trans (Ortholattice.le_compl_iff_le_compl.mp (mem_perpSet_downNonZero.mp hy))⟩
  by_cases hpc : pᶜ = ⊥
  · have hp : p = ⊤ := by
      simpa only [Ortholattice.compl_bot, Ortholattice.compl_compl] using congrArg Compl.compl hpc
    rw [hp, Ortholattice.compl_top]; exact bot_le
  · exact Ortholattice.compl_le_compl_iff.mpr <|
      (hx ⟨pᶜ, hpc⟩ (mem_perpSet_downNonZero.mpr le_rfl)).trans
        (by rw [Ortholattice.compl_compl])

/-- Ortholattice isomorphism `L ≃ₒ⊥ OrthoClosed (NonZero L)` via `p ↦ ↓p ∩ NonZero L`. -/
def orthoLatticeIsoOrthoClosedNonZero : L ≃ₒ⊥ OrthoClosed (NonZero L) where
  toFun p := ⟨{x : NonZero L | x.val ≤ p}, isOrthoClosed_downNonZero p⟩
  invFun A := sSup (NonZero.val '' (A : Set (NonZero L)))
  left_inv p := by
    change sSup (NonZero.val '' ({x : NonZero L | x.val ≤ p} : Set (NonZero L))) = p
    refine le_antisymm (sSup_le fun _ ⟨_, hxp, hEq⟩ ↦ hEq ▸ hxp) ?_
    by_cases hp : p = ⊥; · rw [hp]; exact bot_le
    · exact le_sSup ⟨⟨p, hp⟩, le_rfl, rfl⟩
  right_inv A := by
    ext x; change x.val ≤ sSup (NonZero.val '' (A : Set (NonZero L))) ↔ x ∈ A
    refine ⟨fun hle ↦ ?_, fun hxA ↦ le_sSup ⟨x, hxA, rfl⟩⟩
    change x ∈ (A : Set (NonZero L)); rw [← A.perpSet_perpSet]
    exact fun y hy ↦ hle.trans (sSup_le fun _ ⟨z, hzA, hEq⟩ ↦
      hEq ▸ Ortholattice.le_compl_iff_le_compl.mp (hy z hzA))
  map_rel_iff' {p q} := by
    change ({x : NonZero L | x.val ≤ p} : Set (NonZero L)) ⊆ {x | x.val ≤ q} ↔ p ≤ q
    refine ⟨fun h ↦ ?_, fun hpq _ hx ↦ hx.trans hpq⟩
    by_cases hp : p = ⊥; · rw [hp]; exact bot_le
    · exact @h ⟨p, hp⟩ le_rfl
  map_compl' p := by
    ext x; change x.val ≤ pᶜ ↔ x ∈ perpSet ({y : NonZero L | y.val ≤ p} : Set (NonZero L))
    exact mem_perpSet_downNonZero.symm

@[simp] theorem mem_orthoLatticeIsoOrthoClosedNonZero_iff (p : L) (x : NonZero L) :
    x ∈ (orthoLatticeIsoOrthoClosedNonZero : L ≃ₒ⊥ OrthoClosed (NonZero L)) p ↔ x.val ≤ p :=
  Iff.rfl

end NonZeroOML

theorem isSasakiMap_nonZero_sasakiProj {L : Type*} [CompleteOrthomodularLattice L] (x : L) :
    IsSasakiMap (orthoLatticeIsoOrthoClosedNonZero x) (fun e ↦
      ⟨⟨Ortholattice.sasakiProj x e.1.val, fun hbot ↦ by
        apply e.2; change e.1 ∈ (orthoLatticeIsoOrthoClosedNonZero x)ᶜ
        rw [← (orthoLatticeIsoOrthoClosedNonZero (L := L)).map_compl x,
          mem_orthoLatticeIsoOrthoClosedNonZero_iff]
        exact sasakiProj_eq_bot_iff.mp hbot⟩,
        (mem_orthoLatticeIsoOrthoClosedNonZero_iff x _).mpr
          (Ortholattice.sasakiProj_le x e.1.val)⟩) := by
  refine ⟨fun e he ↦ ?_, fun e f ↦ ?_⟩
  · rw [mem_orthoLatticeIsoOrthoClosedNonZero_iff] at he
    ext1; exact sasakiProj_eq_of_le he
  · change Ortholattice.sasakiProj x e.1.val ≤ f.1.valᶜ ↔
      e.1.val ≤ (Ortholattice.sasakiProj x f.1.val)ᶜ
    exact sasakiProj_le_compl_iff

/-- Proposition 2.8: for any complete orthomodular lattice `L`, `NonZero L` is a Sasaki space with
`L ≃ₒ⊥ OrthoClosed (NonZero L)` and Sasaki maps given by restricted `Ortholattice.sasakiProj`. -/
theorem completeOML_nonZero_isSasakiSpace (L : Type*) [CompleteOrthomodularLattice L] :
    IsSasakiSpace (NonZero L) ∧
    Nonempty (L ≃ₒ⊥ OrthoClosed (NonZero L)) ∧
    ∀ p : L, IsSasakiMap (orthoLatticeIsoOrthoClosedNonZero p) (fun e ↦
      ⟨⟨Ortholattice.sasakiProj p e.1.val, fun hbot ↦ by
        apply e.2; change e.1 ∈ (orthoLatticeIsoOrthoClosedNonZero p)ᶜ
        rw [← (orthoLatticeIsoOrthoClosedNonZero (L := L)).map_compl p,
          mem_orthoLatticeIsoOrthoClosedNonZero_iff]
        exact sasakiProj_eq_bot_iff.mp hbot⟩,
        (mem_orthoLatticeIsoOrthoClosedNonZero_iff p _).mpr
          (Ortholattice.sasakiProj_le p e.1.val)⟩) :=
  ⟨fun A ↦ by
    let x : L := (orthoLatticeIsoOrthoClosedNonZero (L := L)).symm A
    have hA : orthoLatticeIsoOrthoClosedNonZero x = A :=
      (orthoLatticeIsoOrthoClosedNonZero (L := L)).apply_symm_apply A
    exact hA ▸ ⟨_, isSasakiMap_nonZero_sasakiProj x⟩,
    ⟨orthoLatticeIsoOrthoClosedNonZero⟩, fun p ↦ isSasakiMap_nonZero_sasakiProj p⟩

end SasakiProjAndNonZeroOML

end Papers.arxiv_2207_09148
