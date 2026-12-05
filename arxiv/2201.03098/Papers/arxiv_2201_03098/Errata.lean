module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.ChromaticAlgebra
public import Papers.arxiv_2201_03098.Trichromatic
public import Papers.arxiv_2201_03098.LinearSpaceGeometry
public import Papers.arxiv_2201_03098.LyndonAlgebra

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases

/-!
# Errata Counterexamples (`arxiv-2201.03098`)

Genuine-carrier formalizations under standard Lean axioms verifying the mathematical
counterexamples to claims in `arXiv:2201.03098`:

1. **Lemma `lem:finiterep`**: `Counter14Atom` (`14` atoms) defines a Peircean atom structure
   `counter14AtomStructure` whose complex algebra is qualitatively representable on `192` points
   (`isQualitativelyRepresentable_counter14`) while every qualitative representation requires at
   least `64 > 42 = 3 * |At(A)|` points (`counter14_qualRep_enatCard_ge`,
   `counter14_qualRep_card_ge`, `not_exists_qualRep_le_three_mul_atoms_counter14`).
2. **Lemma `q-rep-char`**: `nonInjCounterMap` satisfies Boolean/identity/converse homomorphism and
   `(F2)` without injectivity (`not_isFeebleRep_nonInjCounterMap`); `intGroupAtomStructure` with
   `nonCoveringHerdMap` (using a nonprincipal ultrafilter extending `Filter.cofinite` on `ℤ`)
   satisfies `IsHerdMap`, `(R2)`, `(Q2)`, and `(F2)` while failing `(F1)`, `(Q1)`, and `(R1)`
   (`not_isFeebleRep_nonCoveringHerdMap`, `not_isQualRep_nonCoveringHerdMap`,
   `not_isStrongSquareRep_nonCoveringHerdMap`).
3. **Theorem `thm:trichromatic` (`n = 1`)**: `counterexample_trichromatic_one` records that
   `ChromaticAlg (Fin 1) {3}` is strongly and qualitatively representable on `K_2` despite
   `¬ (3 ≤ 1 ∧ Odd 1)` and `1 ≠ 3`.
4. **Theorem `thm:drop` (`n = 3, k = 1`)**: `(PuncturedZMod3Point, PuncturedZMod3Line,
   puncturedZMod3Parallel)` forms a linear space with parallelism obtained by dropping `1 ≤ 3 - 2`
   point from the affine plane of order `3`, yet fails `(LS4)` (`counterexample_drop_three_one`).
5. **Corollary `cor:notstrLyndon` and Summary Table**: `counterexample_lyndon_three` (`n = 3` for
   `{1, 3}`), `counterexample_lyndon_one` (`n = 1` for `{1, 3}`), and finite strong
   representations of `ChromaticAlg (Fin 1) {1, 2}` on `Fin 3` and `ChromaticAlg (Fin 2) {1, 2}`
   on `ZMod 13` via `paley13Coloring`.
6. **Section 8 `L_∞` presentation (`main.tex` L1399, L1425–1431)**:
   `not_linearSpace_adjoined_nearPencil3` and `not_linearSpace_adjoined_dropped_f4` verify that
   adjoining parallel classes and `L_∞` yields a linear space iff the parallelism is resolving
   (`IsResolvingParallelism`), failing even on an `AffineLyndonGeometry` (`thm:drop` at order `4`,
   `k = 1` over `GaloisField 2 2`).
-/

namespace Papers.arxiv_2201_03098

public section

open scoped RelationAlgebra SetRel

/-! ### 1. Counterexample to Lemma `lem:finiterep` (`|At(A)| = 14`, minimum base `64 > 42`) -/

section FiniteRepCounterexample

/-- The `14` atoms of the counterexample to the `3 |At(A)|` finite representation bound: `id`,
background atom `bg`, and four atoms each of `left`, `right`, and `top`. -/
inductive Counter14Atom : Type where
  | id : Counter14Atom
  | bg : Counter14Atom
  | left (i : Fin 4) : Counter14Atom
  | right (j : Fin 4) : Counter14Atom
  | top (k : Fin 4) : Counter14Atom
  deriving DecidableEq

/-- Explicit equivalence between `Counter14Atom` and `Unit ⊕ Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4`. -/
@[expose] def counter14AtomEquiv :
    Counter14Atom ≃ Unit ⊕ Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 where
  toFun
    | .id => Sum.inl ()
    | .bg => Sum.inr (Sum.inl ())
    | .left i => Sum.inr (Sum.inr (Sum.inl i))
    | .right j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .top k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl () => .id
    | Sum.inr (Sum.inl ()) => .bg
    | Sum.inr (Sum.inr (Sum.inl i)) => .left i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .right j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .top k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | i | j | k <;> rfl

/-- Finite enumeration of `Counter14Atom`. -/
instance instFintypeCounter14Atom : Fintype Counter14Atom :=
  Fintype.ofEquiv _ counter14AtomEquiv.symm

/-- `Counter14Atom` has exactly `14` atoms. -/
lemma card_counter14Atom : Fintype.card Counter14Atom = 14 := by
  rw [Fintype.card_congr counter14AtomEquiv]
  decide

/-- `Nat.card Counter14Atom = 14`. -/
lemma natCard_counter14Atom : Nat.card Counter14Atom = 14 := by
  rw [Nat.card_eq_fintype_card, card_counter14Atom]

private def counter14Triple (a b c : Counter14Atom) : Prop :=
  (a = .id ∧ b = c) ∨ (b = .id ∧ a = c) ∨ (c = .id ∧ a = b) ∨
  (a = .bg ∧ b = .bg ∧ c ≠ .id) ∨ (a = .bg ∧ c = .bg ∧ b ≠ .id) ∨
  (b = .bg ∧ c = .bg ∧ a ≠ .id) ∨
  (∃ i j k : Fin 4,
    (a = .left i ∧ b = .right j ∧ c = .top k) ∨
    (a = .left i ∧ b = .top k ∧ c = .right j) ∨
    (a = .right j ∧ b = .left i ∧ c = .top k) ∨
    (a = .right j ∧ b = .top k ∧ c = .left i) ∨
    (a = .top k ∧ b = .left i ∧ c = .right j) ∨
    (a = .top k ∧ b = .right j ∧ c = .left i))

private lemma counter14Triple_rot₁ {a b c : Counter14Atom} (h : counter14Triple a b c) :
    counter14Triple c a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨i, j, k, h⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, k, by tauto⟩)))))

private lemma counter14Triple_rot₂ {a b c : Counter14Atom} (h : counter14Triple a b c) :
    counter14Triple b a c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨i, j, k, h⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, k, by tauto⟩)))))

/-- Symmetric `14`-atom structure refuting the `3 |At(A)|` bound in Lemma `lem:finiterep`. -/
noncomputable def counter14AtomStructure : RelationAlgebra.AtomStructure Counter14Atom where
  conv := id
  idAtoms := {.id}
  triples := {t | counter14Triple t.1 t.2.1 t.2.2}

/-- Converse on `counter14AtomStructure` is the identity. -/
@[simp] lemma counter14AtomStructure_conv (a : Counter14Atom) :
    counter14AtomStructure.conv a = a := by
  unfold counter14AtomStructure; rfl

/-- Membership in `counter14AtomStructure.idAtoms`. -/
@[simp] lemma mem_counter14AtomStructure_idAtoms {a : Counter14Atom} :
    a ∈ counter14AtomStructure.idAtoms ↔ a = .id := by
  unfold counter14AtomStructure; rfl

private lemma mem_counter14AtomStructure_triples_iff (a b c : Counter14Atom) :
    (a, b, c) ∈ counter14AtomStructure.triples ↔ counter14Triple a b c := by
  unfold counter14AtomStructure; rfl

/-- `counter14AtomStructure` is a Peircean atom structure. -/
theorem counter14AtomStructure_isPeircean : counter14AtomStructure.IsPeircean where
  conv_conv _ := rfl
  id_iff b c := by
    simp only [mem_counter14AtomStructure_idAtoms, exists_eq_left,
      mem_counter14AtomStructure_triples_iff]
    constructor
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    · intro h
      rcases h with ⟨_, hbc⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨_, _, h3⟩ | ⟨_, _, _, h⟩
      · exact hbc
      · exact h2.trans h3
      · exact (h2.trans h3).symm
      · cases h1
      · cases h1
      · exact absurd rfl h3
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  peirce_rot₁ h := counter14Triple_rot₁ h
  peirce_rot₂ h := counter14Triple_rot₂ h

/-- Canonical `NonAssocRelAlg` instance on `ComplexAlgebra counter14AtomStructure`. -/
noncomputable instance instNonAssocRelAlgCounter14 :
    RelationAlgebra.NonAssocRelAlg (RelationAlgebra.ComplexAlgebra counter14AtomStructure) :=
  RelationAlgebra.ComplexAlgebra.nonAssocRelAlg counter14AtomStructure_isPeircean

private lemma counter14_atom_comp_inf_ne_bot_iff (a b c : Counter14Atom) :
    (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure a ;ᵣ
      RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure b) ⊓
      RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure c ≠ ⊥ ↔
      counter14Triple a b c := by
  rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp]
  constructor
  · intro hne
    by_contra hnot
    apply hne
    ext t
    simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_inf, RelationAlgebra.ComplexAlgebra.mem_relComp,
      RelationAlgebra.ComplexAlgebra.mem_singleton, RelationAlgebra.ComplexAlgebra.mem_bot,
      iff_false, not_and]
    rintro ⟨a', rfl, b', rfl, htri⟩ rfl
    exact hnot htri
  · intro htri hbot
    have hc : c ∈ (⊥ : RelationAlgebra.ComplexAlgebra counter14AtomStructure) :=
      hbot ▸ RelationAlgebra.ComplexAlgebra.mem_inf.mpr
        ⟨RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
          ⟨a, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl,
           b, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, htri⟩,
         RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl⟩
    exact RelationAlgebra.ComplexAlgebra.mem_bot.mp hc

private lemma counter14_left_comp_le {i₁ i₂ : Fin 4} :
    RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.left i₁) ;ᵣ
      RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.left i₂) ≤
      if i₁ = i₂ then RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure .id
      else ⊥ := by
  intro u hu
  rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] at hu
  rcases hu with ⟨a, ha, b, hb, htri⟩
  rw [RelationAlgebra.ComplexAlgebra.mem_singleton] at ha hb
  subst ha; subst hb
  have hid : u = .id ∧ i₁ = i₂ := by
    rcases htri with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨rfl, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ |
      ⟨i, j, k, h⟩
    · cases h1
    · cases h2
    · exact ⟨rfl, Counter14Atom.left.inj h3⟩
    · cases h1
    · cases h1
    · cases h2
    · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp at h1 h2
  rcases hid with ⟨rfl, rfl⟩
  simp [RelationAlgebra.ComplexAlgebra.mem_singleton]

private lemma counter14_right_comp_le {j₁ j₂ : Fin 4} :
    RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.right j₁) ;ᵣ
      RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.right j₂) ≤
      if j₁ = j₂ then RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure .id
      else ⊥ := by
  intro u hu
  rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp] at hu
  rcases hu with ⟨a, ha, b, hb, htri⟩
  rw [RelationAlgebra.ComplexAlgebra.mem_singleton] at ha hb
  subst ha; subst hb
  have hid : u = .id ∧ j₁ = j₂ := by
    rcases htri with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨rfl, h3⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ |
      ⟨i, j, k, h⟩
    · cases h1
    · cases h2
    · exact ⟨rfl, Counter14Atom.right.inj h3⟩
    · cases h1
    · cases h1
    · cases h2
    · rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp at h1 h2
  rcases hid with ⟨rfl, rfl⟩
  simp [RelationAlgebra.ComplexAlgebra.mem_singleton]

private def counter14Color (u v : (Fin 4 × Fin 4 × Fin 4) × Fin 3) : Counter14Atom :=
  if u.1 = v.1 then
    match u.2, v.2 with
    | 0, 1 => .left u.1.1
    | 1, 0 => .left u.1.1
    | 1, 2 => .right u.1.2.1
    | 2, 1 => .right u.1.2.1
    | 0, 2 => .top u.1.2.2
    | 2, 0 => .top u.1.2.2
    | _, _ => .id
  else .bg

private lemma counter14Color_symm (u v : (Fin 4 × Fin 4 × Fin 4) × Fin 3) :
    counter14Color u v = counter14Color v u := by
  by_cases h : u.1 = v.1
  · rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    dsimp only at h; subst h
    unfold counter14Color
    simp only [↓reduceIte]
    fin_cases u2 <;> fin_cases v2 <;> rfl
  · have h' : v.1 ≠ u.1 := fun heq ↦ h heq.symm
    simp [counter14Color, h, h']

private lemma counter14Color_eq_id_iff (u v : (Fin 4 × Fin 4 × Fin 4) × Fin 3) :
    counter14Color u v = .id ↔ u = v := by
  constructor
  · intro hc
    by_cases h : u.1 = v.1
    · simp only [counter14Color, h, ↓reduceIte] at hc
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at h hc; subst h
      fin_cases u2 <;> fin_cases v2 <;> first | rfl | cases hc
    · simp [counter14Color, h] at hc
  · rintro rfl
    rcases u with ⟨u1, u2⟩
    simp only [counter14Color, ↓reduceIte]

private lemma counter14Color_surj (a : Counter14Atom) :
    ∃ u v : (Fin 4 × Fin 4 × Fin 4) × Fin 3, counter14Color u v = a := by
  cases a with
  | id => exact ⟨((0, 0, 0), 0), ((0, 0, 0), 0), rfl⟩
  | bg => exact ⟨((0, 0, 0), 0), ((1, 0, 0), 0), by decide⟩
  | left i => exact ⟨((i, 0, 0), 0), ((i, 0, 0), 1), by simp [counter14Color]⟩
  | right j => exact ⟨((0, j, 0), 1), ((0, j, 0), 2), by simp [counter14Color]⟩
  | top k => exact ⟨((0, 0, k), 0), ((0, 0, k), 2), by simp [counter14Color]⟩

/-- Explicit qualitative representation of `ComplexAlgebra counter14AtomStructure` on `192`
vertices `(Fin 4 × Fin 4 × Fin 4) × Fin 3`. -/
noncomputable def counter14Rep
    (X : RelationAlgebra.ComplexAlgebra counter14AtomStructure) :
    SetRel ((Fin 4 × Fin 4 × Fin 4) × Fin 3) ((Fin 4 × Fin 4 × Fin 4) × Fin 3) :=
  {p | counter14Color p.1 p.2 ∈ X}

private lemma mem_counter14Rep {X : RelationAlgebra.ComplexAlgebra counter14AtomStructure}
    {u v : (Fin 4 × Fin 4 × Fin 4) × Fin 3} :
    (u, v) ∈ counter14Rep X ↔ counter14Color u v ∈ X := Iff.rfl

private lemma counter14Rep_isHerdMap : RelationAlgebra.IsHerdMap counter14Rep where
  injective A B hAB := by
    ext a
    obtain ⟨u, v, huv⟩ := counter14Color_surj a
    have hm := congrArg (fun R : SetRel _ _ ↦ (u, v) ∈ R) hAB
    simpa [mem_counter14Rep, huv] using hm
  map_bot := by ext ⟨u, v⟩; simp [mem_counter14Rep]
  map_top := by ext ⟨u, v⟩; simp [mem_counter14Rep]
  map_relId := by
    ext ⟨u, v⟩
    simp only [mem_counter14Rep, RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId,
      RelationAlgebra.ComplexAlgebra.mem_relId, mem_counter14AtomStructure_idAtoms,
      SetRel.mem_id]
    exact counter14Color_eq_id_iff u v
  map_sup A B := by ext ⟨u, v⟩; simp [mem_counter14Rep]
  map_inf A B := by ext ⟨u, v⟩; simp [mem_counter14Rep]
  map_compl A := by ext ⟨u, v⟩; simp [mem_counter14Rep]
  map_conv A := by
    ext ⟨u, v⟩
    simp only [mem_counter14Rep, RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv,
      RelationAlgebra.ComplexAlgebra.mem_conv, counter14AtomStructure_conv, exists_eq_right,
      SetRel.mem_inv]
    rw [counter14Color_symm]

private lemma counter14Rep_isAtomCovering : RelationAlgebra.IsAtomCovering counter14Rep := by
  rw [RelationAlgebra.isAtomCovering_iff]
  rintro ⟨u, v⟩
  refine ⟨⟨RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (counter14Color u v),
    RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨_, rfl⟩⟩, ?_⟩
  simp [mem_counter14Rep, RelationAlgebra.ComplexAlgebra.mem_singleton]

private lemma counter14Color_triangle (u w v : (Fin 4 × Fin 4 × Fin 4) × Fin 3) :
    counter14Triple (counter14Color u w) (counter14Color w v) (counter14Color u v) := by
  by_cases huw : u = w
  · subst huw
    rw [(counter14Color_eq_id_iff u u).mpr rfl]
    exact Or.inl ⟨rfl, rfl⟩
  by_cases hwv : w = v
  · subst hwv
    rw [(counter14Color_eq_id_iff w w).mpr rfl]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases huv : u = v
  · subst huv
    rw [(counter14Color_eq_id_iff u u).mpr rfl]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, counter14Color_symm u w⟩))
  have ha : counter14Color u w ≠ .id := fun h ↦ huw ((counter14Color_eq_id_iff u w).mp h)
  have hb : counter14Color w v ≠ .id := fun h ↦ hwv ((counter14Color_eq_id_iff w v).mp h)
  have hc : counter14Color u v ≠ .id := fun h ↦ huv ((counter14Color_eq_id_iff u v).mp h)
  by_cases h1 : u.1 = w.1 <;> by_cases h2 : w.1 = v.1
  · have h3 : u.1 = v.1 := h1.trans h2
    rcases u with ⟨u1, u2⟩; rcases w with ⟨w1, w2⟩; rcases v with ⟨v1, v2⟩
    dsimp only at h1 h2 h3 huw hwv huv; subst h1; subst h2
    have h12 : u2 ≠ w2 := fun h ↦ huw (congrArg (Prod.mk u1) h)
    have h23 : w2 ≠ v2 := fun h ↦ hwv (congrArg (Prod.mk u1) h)
    have h13 : u2 ≠ v2 := fun h ↦ huv (congrArg (Prod.mk u1) h)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u1.1, u1.2.1, u1.2.2, ?_⟩)))))
    fin_cases u2 <;> fin_cases w2 <;> fin_cases v2 <;>
      first | exact absurd rfl h12 | exact absurd rfl h23 | exact absurd rfl h13 |
        simp [counter14Color]
  · have h3 : u.1 ≠ v.1 := fun heq ↦ h2 (h1.symm.trans heq)
    simp only [counter14Color, h2, h3, ↓reduceIte]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha⟩)))))
  · have h3 : u.1 ≠ v.1 := fun heq ↦ h1 (heq.trans h2.symm)
    simp only [counter14Color, h1, h3, ↓reduceIte]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hb⟩))))
  · by_cases h3 : u.1 = v.1
    · simp only [counter14Color, h1, h2, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc⟩)))
    · simp only [counter14Color, h1, h2, h3, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))

private lemma counter14_witness_triple {a b c : Counter14Atom} (htri : counter14Triple a b c) :
    ∃ x y z : (Fin 4 × Fin 4 × Fin 4) × Fin 3,
      counter14Color x z = a ∧ counter14Color z y = b ∧ counter14Color x y = c := by
  rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ |
    ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, ha⟩ | ⟨i, j, k, h⟩
  · obtain ⟨u, v, huv⟩ := counter14Color_surj b
    exact ⟨u, v, u, (counter14Color_eq_id_iff u u).mpr rfl, huv, huv⟩
  · obtain ⟨u, v, huv⟩ := counter14Color_surj a
    exact ⟨u, v, v, huv, (counter14Color_eq_id_iff v v).mpr rfl, huv⟩
  · obtain ⟨u, v, huv⟩ := counter14Color_surj a
    exact ⟨u, u, v, huv, (counter14Color_symm u v).symm ▸ huv,
      (counter14Color_eq_id_iff u u).mpr rfl⟩
  · cases c with
    | id => exact absurd rfl hc
    | bg => exact ⟨((0, 0, 0), 0), ((1, 0, 0), 0), ((2, 0, 0), 0), by decide, by decide, by decide⟩
    | left i =>
      exact ⟨((i, 0, 0), 0), ((i, 0, 0), 1), ((i + 1, 0, 0), 0),
        by simp [counter14Color, show (i, (0 : Fin 4), (0 : Fin 4)) ≠ (i + 1, 0, 0) from
          fun h ↦ by have := congrArg Prod.fst h; simp at this],
        by simp [counter14Color, show (i + 1, (0 : Fin 4), (0 : Fin 4)) ≠ (i, 0, 0) from
          fun h ↦ by have := congrArg Prod.fst h; simp at this],
        by simp [counter14Color]⟩
    | right j => exact ⟨((0, j, 0), 1), ((0, j, 0), 2), ((1, 0, 0), 0),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
    | top k => exact ⟨((0, 0, k), 0), ((0, 0, k), 2), ((1, 0, 0), 0),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
  · cases b with
    | id => exact absurd rfl hb
    | bg => exact ⟨((0, 0, 0), 0), ((1, 0, 0), 0), ((2, 0, 0), 0), by decide, by decide, by decide⟩
    | left i =>
      have hne : (i + 1, (0 : Fin 4), (0 : Fin 4)) ≠ (i, 0, 0) := fun h ↦ by
        have := congrArg Prod.fst h; simp at this
      exact ⟨((i + 1, 0, 0), 0), ((i, 0, 0), 1), ((i, 0, 0), 0),
        by simp [counter14Color, hne], by simp [counter14Color], by simp [counter14Color, hne]⟩
    | right j => exact ⟨((1, 0, 0), 0), ((0, j, 0), 2), ((0, j, 0), 1),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
    | top k => exact ⟨((1, 0, 0), 0), ((0, 0, k), 2), ((0, 0, k), 0),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
  · cases a with
    | id => exact absurd rfl ha
    | bg => exact ⟨((0, 0, 0), 0), ((1, 0, 0), 0), ((2, 0, 0), 0), by decide, by decide, by decide⟩
    | left i =>
      have hne : (i, (0 : Fin 4), (0 : Fin 4)) ≠ (i + 1, 0, 0) := fun h ↦ by
        have := congrArg Prod.fst h; simp at this
      exact ⟨((i, 0, 0), 0), ((i + 1, 0, 0), 0), ((i, 0, 0), 1),
        by simp [counter14Color], by simp [counter14Color, hne], by simp [counter14Color, hne]⟩
    | right j => exact ⟨((0, j, 0), 1), ((1, 0, 0), 0), ((0, j, 0), 2),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
    | top k => exact ⟨((0, 0, k), 0), ((1, 0, 0), 0), ((0, 0, k), 2),
        by simp [counter14Color], by simp [counter14Color], by simp [counter14Color]⟩
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨((i, j, k), 0), ((i, j, k), 2), ((i, j, k), 1), by simp [counter14Color]⟩
    · exact ⟨((i, j, k), 1), ((i, j, k), 2), ((i, j, k), 0), by simp [counter14Color]⟩
    · exact ⟨((i, j, k), 2), ((i, j, k), 0), ((i, j, k), 1), by simp [counter14Color]⟩
    · exact ⟨((i, j, k), 1), ((i, j, k), 0), ((i, j, k), 2), by simp [counter14Color]⟩
    · exact ⟨((i, j, k), 2), ((i, j, k), 1), ((i, j, k), 0), by simp [counter14Color]⟩
    · exact ⟨((i, j, k), 0), ((i, j, k), 1), ((i, j, k), 2), by simp [counter14Color]⟩

/-- `counter14Rep` is a qualitative representation of `ComplexAlgebra counter14AtomStructure`. -/
theorem counter14Rep_isQualRep : RelationAlgebra.IsQualRep counter14Rep := by
  rw [RelationAlgebra.qualRep_iff_atoms counter14Rep_isHerdMap counter14Rep_isAtomCovering,
    RelationAlgebra.satisfiesQualAtomCond_iff]
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
  obtain ⟨c, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hC
  rw [counter14_atom_comp_inf_ne_bot_iff]; constructor
  · intro htri; obtain ⟨x, y, z, ha, hb, hc⟩ := counter14_witness_triple htri
    exact ⟨x, y, z, by simp [mem_counter14Rep, ha, RelationAlgebra.ComplexAlgebra.mem_singleton],
      by simp [mem_counter14Rep, hb, RelationAlgebra.ComplexAlgebra.mem_singleton],
      by simp [mem_counter14Rep, hc, RelationAlgebra.ComplexAlgebra.mem_singleton]⟩
  · rintro ⟨x, y, z, hxz, hzy, hxy⟩
    simp only [mem_counter14Rep, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxz hzy hxy
    rw [← hxz, ← hzy, ← hxy]; exact counter14Color_triangle x z y

/-- `ComplexAlgebra counter14AtomStructure` is qualitatively representable. -/
theorem isQualitativelyRepresentable_counter14 :
    RelationAlgebra.IsQualitativelyRepresentable
      (RelationAlgebra.ComplexAlgebra counter14AtomStructure) :=
  RelationAlgebra.isQualitativelyRepresentable_iff.mpr
    ⟨(Fin 4 × Fin 4 × Fin 4) × Fin 3, counter14Rep, counter14Rep_isQualRep⟩

private lemma counter14_qualRep_inj {U : Type*}
    {φ : RelationAlgebra.ComplexAlgebra counter14AtomStructure → SetRel U U}
    (hφ : RelationAlgebra.IsQualRep φ) :
    ∃ f : Fin 4 × Fin 4 × Fin 4 → U, Function.Injective f := by
  classical
  have hherd : RelationAlgebra.IsHerdMap φ := hφ.isHerdMap
  have hcomp : ∀ a b : RelationAlgebra.ComplexAlgebra counter14AtomStructure,
      φ a ○ φ b ⊆ φ (a ;ᵣ b) :=
    (RelationAlgebra.isFeebleRep_iff.mp hφ.isFeebleRep).2
  have hcond := (RelationAlgebra.satisfiesQualAtomCond_iff).mp hφ.satisfiesQualAtomCond
  have hwit : ∀ t : Fin 4 × Fin 4 × Fin 4, ∃ w : U × U × U,
      (w.1, w.2.2) ∈ φ (RelationAlgebra.ComplexAlgebra.singleton
        counter14AtomStructure (.left t.1)) ∧
      (w.2.2, w.2.1) ∈ φ (RelationAlgebra.ComplexAlgebra.singleton
        counter14AtomStructure (.right t.2.1)) ∧
      (w.1, w.2.1) ∈ φ (RelationAlgebra.ComplexAlgebra.singleton
        counter14AtomStructure (.top t.2.2)) := fun t ↦ by
    have hne : (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.left t.1) ;ᵣ
        RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.right t.2.1)) ⊓
        RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.top t.2.2) ≠ ⊥ := by
      rw [counter14_atom_comp_inf_ne_bot_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨t.1, t.2.1, t.2.2, Or.inl ⟨rfl, rfl, rfl⟩⟩)))))
    obtain ⟨x, y, z, hxz, hzy, hxy⟩ := (hcond
      ⟨_, RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨.left t.1, rfl⟩⟩
      ⟨_, RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨.right t.2.1, rfl⟩⟩
      ⟨_, RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨.top t.2.2, rfl⟩⟩).mp hne
    exact ⟨(x, y, z), hxz, hzy, hxy⟩
  have hrid : RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure .id =
      (RelationAlgebra.NonAssocRelAlg.relId :
        RelationAlgebra.ComplexAlgebra counter14AtomStructure) := by
    rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId]
    ext a; simp [RelationAlgebra.ComplexAlgebra.mem_singleton]
  refine ⟨fun t ↦ (hwit t).choose.2.2, fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ hz ↦ ?_⟩
  obtain ⟨hx1, hy1, hxy1⟩ := (hwit (i₁, j₁, k₁)).choose_spec
  obtain ⟨hx2, hy2, hxy2⟩ := (hwit (i₂, j₂, k₂)).choose_spec
  dsimp only at hz
  have hconv_left : ((hwit (i₂, j₂, k₂)).choose.2.2, (hwit (i₂, j₂, k₂)).choose.1) ∈
      φ (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.left i₂)) := by
    have h1 : ((hwit (i₂, j₂, k₂)).choose.2.2, (hwit (i₂, j₂, k₂)).choose.1) ∈
        (φ (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.left i₂))).inv :=
      hx2
    rwa [← hherd.map_conv, RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv,
      RelationAlgebra.ComplexAlgebra.conv_singleton, counter14AtomStructure_conv] at h1
  have hx12 : ((hwit (i₁, j₁, k₁)).choose.1, (hwit (i₂, j₂, k₂)).choose.1) ∈
      φ (if i₁ = i₂ then RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure .id
        else ⊥) :=
    hherd.le_iff.mpr counter14_left_comp_le
      (hcomp _ _ ⟨(hwit (i₁, j₁, k₁)).choose.2.2, hx1, hz ▸ hconv_left⟩)
  have hi : i₁ = i₂ := by
    by_contra hne; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), hherd.map_bot] at hx12
    exact hx12
  subst hi; simp only [↓reduceIte, hrid, hherd.map_relId, SetRel.mem_id] at hx12
  have hconv_right : ((hwit (i₁, j₁, k₁)).choose.2.1, (hwit (i₁, j₁, k₁)).choose.2.2) ∈
      φ (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.right j₁)) := by
    have h1 : ((hwit (i₁, j₁, k₁)).choose.2.1, (hwit (i₁, j₁, k₁)).choose.2.2) ∈
        (φ (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.right j₁))).inv :=
      hy1
    rwa [← hherd.map_conv, RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv,
      RelationAlgebra.ComplexAlgebra.conv_singleton, counter14AtomStructure_conv] at h1
  have hy12 : ((hwit (i₁, j₁, k₁)).choose.2.1, (hwit (i₁, j₂, k₂)).choose.2.1) ∈
      φ (if j₁ = j₂ then RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure .id
        else ⊥) :=
    hherd.le_iff.mpr counter14_right_comp_le
      (hcomp _ _ ⟨(hwit (i₁, j₂, k₂)).choose.2.2, hz ▸ hconv_right, hy2⟩)
  have hj : j₁ = j₂ := by
    by_contra hne; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), hherd.map_bot] at hy12
    exact hy12
  subst hj; simp only [↓reduceIte, hrid, hherd.map_relId, SetRel.mem_id] at hy12
  have htop : ((hwit (i₁, j₁, k₁)).choose.1, (hwit (i₁, j₁, k₁)).choose.2.1) ∈
      φ (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.top k₁) ⊓
        RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.top k₂)) := by
    rw [hherd.map_inf]; exact ⟨hxy1, hx12 ▸ hy12 ▸ hxy2⟩
  have hk : k₁ = k₂ := by
    by_contra hne
    have hbot : RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.top k₁) ⊓
        RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure (.top k₂) = ⊥ := by
      ext a
      simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
        RelationAlgebra.ComplexAlgebra.mem_inf, RelationAlgebra.ComplexAlgebra.mem_singleton,
        RelationAlgebra.ComplexAlgebra.mem_bot, iff_false, not_and]
      intro h1 h2
      exact hne (Counter14Atom.top.inj (h1.symm.trans h2))
    rw [hbot, hherd.map_bot] at htop
    exact htop
  subst hk
  rfl

/-- Any qualitative representation of `ComplexAlgebra counter14AtomStructure` has extended
cardinality at least `64` (unconditional on finiteness of `U`). -/
theorem counter14_qualRep_enatCard_ge (U : Type*)
    (φ : RelationAlgebra.ComplexAlgebra counter14AtomStructure → SetRel U U)
    (hφ : RelationAlgebra.IsQualRep φ) :
    (64 : ℕ∞) ≤ ENat.card U := by
  obtain ⟨f, hf⟩ := counter14_qualRep_inj hφ
  have hle := ENat.card_le_card_of_injective hf
  simpa [ENat.card_prod] using hle

/-- Every finite qualitative representation of `ComplexAlgebra counter14AtomStructure` requires at
least `64 > 42 = 3 * |At(A)|` points, refuting Lemma `lem:finiterep`. -/
theorem counter14_qualRep_card_ge (U : Type*) [Finite U]
    (φ : RelationAlgebra.ComplexAlgebra counter14AtomStructure → SetRel U U)
    (hφ : RelationAlgebra.IsQualRep φ) :
    64 ≤ Nat.card U ∧ 3 * Nat.card Counter14Atom < Nat.card U := by
  obtain ⟨f, hf⟩ := counter14_qualRep_inj hφ
  have h64 : 64 ≤ Nat.card U := by
    have hle := Nat.card_le_card_of_injective f hf
    simpa [Nat.card_prod] using hle
  rw [natCard_counter14Atom]
  exact ⟨h64, by omega⟩

/-- Direct refutation of the `3 |At(A)|` bound in Lemma `lem:finiterep`. -/
theorem not_exists_qualRep_le_three_mul_atoms_counter14.{u} :
    ¬ ∃ (U : Type u) (_ : Fintype U)
        (φ : RelationAlgebra.ComplexAlgebra counter14AtomStructure → SetRel U U),
        RelationAlgebra.IsQualRep φ ∧
          Fintype.card U ≤ 3 * Nat.card
            {a : RelationAlgebra.ComplexAlgebra counter14AtomStructure // IsAtom a} := by
  classical
  rintro ⟨U, _, φ, hφ, hle⟩
  have hge := (counter14_qualRep_card_ge U φ hφ).2
  have hcard : Nat.card {a : RelationAlgebra.ComplexAlgebra counter14AtomStructure // IsAtom a} =
      Nat.card Counter14Atom := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun a ↦ (RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp a.2).choose
        invFun := fun x ↦ ⟨RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure x,
          RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨x, rfl⟩⟩
        left_inv := fun a ↦ Subtype.ext
          ((RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp a.2).choose_spec).symm
        right_inv := fun x ↦ by
          have ha : IsAtom
              (RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure x) :=
            RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨x, rfl⟩
          have hspec := (RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha).choose_spec
          have hmem : x ∈ RelationAlgebra.ComplexAlgebra.singleton counter14AtomStructure
              (RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp ha).choose := by
            rw [← hspec]
            exact RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl
          exact (RelationAlgebra.ComplexAlgebra.mem_singleton.mp hmem).symm }
  rw [hcard, natCard_counter14Atom] at hle
  rw [natCard_counter14Atom, Nat.card_eq_fintype_card] at hge
  omega

end FiniteRepCounterexample

/-! ### 2. Counterexamples to Lemma `q-rep-char` (injectivity and atom-covering omitted) -/

section QRepCharCounterexamples

/-- Non-injective map `ChromaticAlg (Fin 1) ∅ → SetRel (Fin 1) (Fin 1)` sending `X` to `univ`
iff `id ∈ X`. -/
noncomputable def nonInjCounterMap (X : ChromaticAlg (Fin 1) ∅) : SetRel (Fin 1) (Fin 1) :=
  by classical exact if ChromaticAtom.id ∈ X then Set.univ else ∅

/-- `nonInjCounterMap` preserves `⊥`, `⊤`, `relId`, `⊔`, `⊓`, `ᶜ`, and `⌣`. -/
theorem nonInjCounterMap_props :
    nonInjCounterMap ⊥ = ∅ ∧
    nonInjCounterMap ⊤ = Set.univ ∧
    nonInjCounterMap RelationAlgebra.NonAssocRelAlg.relId = SetRel.id ∧
    (∀ A B, nonInjCounterMap (A ⊔ B) = nonInjCounterMap A ∪ nonInjCounterMap B) ∧
    (∀ A B, nonInjCounterMap (A ⊓ B) = nonInjCounterMap A ∩ nonInjCounterMap B) ∧
    (∀ A, nonInjCounterMap Aᶜ = (nonInjCounterMap A)ᶜ) ∧
    (∀ A, nonInjCounterMap (A⌣) = (nonInjCounterMap A).inv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nonInjCounterMap]
  · simp [nonInjCounterMap]
  · have hid : ChromaticAtom.id ∈
        (RelationAlgebra.NonAssocRelAlg.relId : ChromaticAlg (Fin 1) ∅) := by
      rw [ChromaticAlg.relId_eq_idAtom, ChromaticAlg.mem_idAtom]
    ext ⟨x, y⟩
    simp [nonInjCounterMap, hid, Subsingleton.elim x y]
  · intro A B
    by_cases hA : ChromaticAtom.id ∈ A <;> by_cases hB : ChromaticAtom.id ∈ B <;>
      simp [nonInjCounterMap, hA, hB]
  · intro A B
    by_cases hA : ChromaticAtom.id ∈ A <;> by_cases hB : ChromaticAtom.id ∈ B <;>
      simp [nonInjCounterMap, hA, hB]
  · intro A
    by_cases hA : ChromaticAtom.id ∈ A <;> simp [nonInjCounterMap, hA]
  · intro A
    have hconv : ChromaticAtom.id ∈ A⌣ ↔ ChromaticAtom.id ∈ A := by
      rw [ChromaticAlg.conv_eq, RelationAlgebra.ComplexAlgebra.mem_conv]
      simp [chromaticAtomStructure_conv]
    by_cases hA : ChromaticAtom.id ∈ A <;> simp [nonInjCounterMap, hconv, hA]

/-- `nonInjCounterMap` satisfies `(F2)` (`SatisfiesFeebleAtomCond`). -/
theorem nonInjCounterMap_satisfiesFeebleAtomCond :
    RelationAlgebra.SatisfiesFeebleAtomCond nonInjCounterMap := by
  rw [RelationAlgebra.satisfiesFeebleAtomCond_iff]
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨x, y, z, hxz, hzy, hxy⟩
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
  obtain ⟨c, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hC
  have ha : a = .id := by
    cases a with
    | id => rfl
    | color _ => simp [nonInjCounterMap, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxz
  have hb : b = .id := by
    cases b with
    | id => rfl
    | color _ => simp [nonInjCounterMap, RelationAlgebra.ComplexAlgebra.mem_singleton] at hzy
  have hc : c = .id := by
    cases c with
    | id => rfl
    | color _ => simp [nonInjCounterMap, RelationAlgebra.ComplexAlgebra.mem_singleton] at hxy
  subst ha; subst hb; subst hc
  rw [ChromaticAlg.atom_comp_inf_atom_ne_bot_iff, mem_chromaticAtomStructure_triples_iff]
  exact Or.inl ⟨rfl, rfl⟩

/-- `nonInjCounterMap` is not a feeble representation (failing injectivity), showing `(F2) ⇏ (F1)`
without injectivity. -/
theorem not_isFeebleRep_nonInjCounterMap : ¬ RelationAlgebra.IsFeebleRep nonInjCounterMap := by
  intro hf
  have hcol : nonInjCounterMap (ChromaticAlg.colorAtom (S := ∅) (0 : Fin 1)) =
      nonInjCounterMap ⊥ := by
    simp [nonInjCounterMap]
  exact (ChromaticAlg.isAtom_colorAtom (S := ∅) (0 : Fin 1)).ne_bot (hf.isHerdMap.injective hcol)

/-- Cayley atom structure of `(ℤ, +, 0, -)`. -/
def intGroupAtomStructure : RelationAlgebra.AtomStructure ℤ where
  conv := Neg.neg
  idAtoms := {0}
  triples := {t | t.1 + t.2.1 = t.2.2}

/-- `intGroupAtomStructure` is Peircean. -/
theorem intGroupAtomStructure_isPeircean : intGroupAtomStructure.IsPeircean where
  conv_conv a := neg_neg a
  id_iff b c := by
    simp only [intGroupAtomStructure, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
    omega
  peirce_rot₁ {a b c} h := by
    change a + b = c at h
    change -c + a = -b
    omega
  peirce_rot₂ {a b c} h := by
    change a + b = c at h
    change -b + -a = -c
    omega

/-- Canonical `NonAssocRelAlg` instance on `ComplexAlgebra intGroupAtomStructure`. -/
noncomputable instance instNonAssocRelAlgIntGroup :
    RelationAlgebra.NonAssocRelAlg (RelationAlgebra.ComplexAlgebra intGroupAtomStructure) :=
  RelationAlgebra.ComplexAlgebra.nonAssocRelAlg intGroupAtomStructure_isPeircean

private noncomputable def nonCoveringUltrafilter : Ultrafilter ℤ :=
  Filter.hyperfilter ℤ

private lemma singleton_notMem_nonCoveringUltrafilter (g : ℤ) :
    ({g} : Set ℤ) ∉ nonCoveringUltrafilter :=
  Filter.notMem_hyperfilter_of_finite (Set.finite_singleton g)

/-- Non-atom-covering herd embedding of `ComplexAlgebra intGroupAtomStructure` into
`SetRel (ℤ ⊕ ℤ) (ℤ ⊕ ℤ)` using `Filter.hyperfilter ℤ`. -/
noncomputable def nonCoveringHerdMap
    (S : RelationAlgebra.ComplexAlgebra intGroupAtomStructure) : SetRel (ℤ ⊕ ℤ) (ℤ ⊕ ℤ) :=
  {p | match p with
    | (Sum.inl x, Sum.inl y) => (y - x) ∈ S
    | (Sum.inr x, Sum.inr y) => (y - x) ∈ S
    | (Sum.inl _, Sum.inr _) => S.carrier ∈ nonCoveringUltrafilter
    | (Sum.inr _, Sum.inl _) => {g : ℤ | -g ∈ S.carrier} ∈ nonCoveringUltrafilter}

private lemma mem_nonCoveringHerdMap_inl_inl
    {S : RelationAlgebra.ComplexAlgebra intGroupAtomStructure} {x y : ℤ} :
    (Sum.inl x, Sum.inl y) ∈ nonCoveringHerdMap S ↔ (y - x) ∈ S := Iff.rfl

private lemma mem_nonCoveringHerdMap_inr_inr
    {S : RelationAlgebra.ComplexAlgebra intGroupAtomStructure} {x y : ℤ} :
    (Sum.inr x, Sum.inr y) ∈ nonCoveringHerdMap S ↔ (y - x) ∈ S := Iff.rfl

private lemma mem_nonCoveringHerdMap_inl_inr
    {S : RelationAlgebra.ComplexAlgebra intGroupAtomStructure} {x y : ℤ} :
    (Sum.inl x, Sum.inr y) ∈ nonCoveringHerdMap S ↔ S.carrier ∈ nonCoveringUltrafilter :=
  Iff.rfl

private lemma mem_nonCoveringHerdMap_inr_inl
    {S : RelationAlgebra.ComplexAlgebra intGroupAtomStructure} {x y : ℤ} :
    (Sum.inr x, Sum.inl y) ∈ nonCoveringHerdMap S ↔
      {g : ℤ | -g ∈ S.carrier} ∈ nonCoveringUltrafilter := Iff.rfl

/-- `nonCoveringHerdMap` is an injective herd embedding (`IsHerdMap`). -/
theorem isHerdMap_nonCoveringHerdMap : RelationAlgebra.IsHerdMap nonCoveringHerdMap where
  injective S T hST := by
    ext g
    have hm := congrArg (fun R : SetRel _ _ ↦ (Sum.inl 0, Sum.inl g) ∈ R) hST
    simpa [mem_nonCoveringHerdMap_inl_inl] using hm
  map_bot := by
    have hbot : (⊥ : RelationAlgebra.ComplexAlgebra intGroupAtomStructure).carrier = ∅ := rfl
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · simp [mem_nonCoveringHerdMap_inl_inl]
    · simp [mem_nonCoveringHerdMap_inl_inr, hbot, Ultrafilter.empty_notMem]
    · simp [mem_nonCoveringHerdMap_inr_inl, hbot, Ultrafilter.empty_notMem]
    · simp [mem_nonCoveringHerdMap_inr_inr]
  map_top := by
    have htop : (⊤ : RelationAlgebra.ComplexAlgebra intGroupAtomStructure).carrier = Set.univ :=
      rfl
    have huniv : (Set.univ : Set ℤ) ∈ nonCoveringUltrafilter :=
      Ultrafilter.mem_coe.mp Filter.univ_mem
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · simp [mem_nonCoveringHerdMap_inl_inl]
    · simp [mem_nonCoveringHerdMap_inl_inr, htop, huniv]
    · simp [mem_nonCoveringHerdMap_inr_inl, htop, huniv]
    · simp [mem_nonCoveringHerdMap_inr_inr]
  map_relId := by
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · rw [mem_nonCoveringHerdMap_inl_inl,
        RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId,
        RelationAlgebra.ComplexAlgebra.mem_relId, SetRel.mem_id, Sum.inl.injEq]
      change y - x ∈ ({0} : Set ℤ) ↔ x = y
      rw [Set.mem_singleton_iff]
      exact sub_eq_zero.trans eq_comm
    · rw [mem_nonCoveringHerdMap_inl_inr,
        RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId, SetRel.mem_id]
      have hcar : (RelationAlgebra.ComplexAlgebra.relId intGroupAtomStructure).carrier = {0} :=
        rfl
      rw [hcar]
      simp only [reduceCtorEq, iff_false]
      exact singleton_notMem_nonCoveringUltrafilter 0
    · rw [mem_nonCoveringHerdMap_inr_inl,
        RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId, SetRel.mem_id]
      have hcar : (RelationAlgebra.ComplexAlgebra.relId intGroupAtomStructure).carrier = {0} :=
        rfl
      have hset : ({g : ℤ | -g ∈ ({0} : Set ℤ)} : Set ℤ) = {0} := by ext g; simp
      rw [hcar, hset]
      simp only [reduceCtorEq, iff_false]
      exact singleton_notMem_nonCoveringUltrafilter 0
    · rw [mem_nonCoveringHerdMap_inr_inr,
        RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relId,
        RelationAlgebra.ComplexAlgebra.mem_relId, SetRel.mem_id, Sum.inr.injEq]
      change y - x ∈ ({0} : Set ℤ) ↔ x = y
      rw [Set.mem_singleton_iff]
      exact sub_eq_zero.trans eq_comm
  map_sup S T := by
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · simp [mem_nonCoveringHerdMap_inl_inl]
    · simp [mem_nonCoveringHerdMap_inl_inr, show (S ⊔ T).carrier = S.carrier ∪ T.carrier from rfl]
    · simp only [mem_nonCoveringHerdMap_inr_inl, Set.mem_union]
      have hset : {g : ℤ | -g ∈ (S ⊔ T).carrier} =
          {g : ℤ | -g ∈ S.carrier} ∪ {g : ℤ | -g ∈ T.carrier} := rfl
      rw [hset, Ultrafilter.union_mem_iff]
    · simp [mem_nonCoveringHerdMap_inr_inr]
  map_inf S T := by
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · simp [mem_nonCoveringHerdMap_inl_inl]
    · rw [mem_nonCoveringHerdMap_inl_inr, Set.mem_inter_iff, mem_nonCoveringHerdMap_inl_inr,
        mem_nonCoveringHerdMap_inl_inr]
      have hset : (S ⊓ T).carrier = S.carrier ∩ T.carrier := rfl
      rw [hset, ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe,
        Ultrafilter.mem_coe]
    · rw [mem_nonCoveringHerdMap_inr_inl, Set.mem_inter_iff, mem_nonCoveringHerdMap_inr_inl,
        mem_nonCoveringHerdMap_inr_inl]
      have hset : {g : ℤ | -g ∈ (S ⊓ T).carrier} =
          {g : ℤ | -g ∈ S.carrier} ∩ {g : ℤ | -g ∈ T.carrier} := rfl
      rw [hset, ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe,
        Ultrafilter.mem_coe]
    · simp [mem_nonCoveringHerdMap_inr_inr]
  map_compl S := by
    ext ⟨u, v⟩
    rcases u with x | x <;> rcases v with y | y
    · simp [mem_nonCoveringHerdMap_inl_inl]
    · simp only [mem_nonCoveringHerdMap_inl_inr, Set.mem_compl_iff]
      have hset : Sᶜ.carrier = (S.carrier)ᶜ := rfl
      rw [hset, Ultrafilter.compl_mem_iff_notMem]
    · simp only [mem_nonCoveringHerdMap_inr_inl, Set.mem_compl_iff]
      have hset : {g : ℤ | -g ∈ Sᶜ.carrier} = ({g : ℤ | -g ∈ S.carrier})ᶜ := rfl
      rw [hset, Ultrafilter.compl_mem_iff_notMem]
    · simp [mem_nonCoveringHerdMap_inr_inr]
  map_conv S := by
    ext ⟨u, v⟩
    simp only [SetRel.mem_inv, RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_conv]
    rcases u with x | x <;> rcases v with y | y
    · rw [mem_nonCoveringHerdMap_inl_inl, mem_nonCoveringHerdMap_inl_inl,
        RelationAlgebra.ComplexAlgebra.mem_conv]
      change (∃ s ∈ S, -s = y - x) ↔ x - y ∈ S
      exact ⟨fun ⟨s, hs, hse⟩ ↦ (show x - y = s by omega) ▸ hs,
        fun h ↦ ⟨x - y, h, by omega⟩⟩
    · rw [mem_nonCoveringHerdMap_inl_inr, mem_nonCoveringHerdMap_inr_inl]
      have hset : (RelationAlgebra.ComplexAlgebra.conv S).carrier =
          {g : ℤ | -g ∈ S.carrier} := by
        ext g
        rw [RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_conv,
          Set.mem_ofPred_eq, RelationAlgebra.ComplexAlgebra.mem_carrier]
        change (∃ s ∈ S, -s = g) ↔ -g ∈ S
        exact ⟨fun ⟨s, hs, hse⟩ ↦ (show -g = s by omega) ▸ hs, fun h ↦ ⟨-g, h, by omega⟩⟩
      rw [hset]
    · rw [mem_nonCoveringHerdMap_inr_inl, mem_nonCoveringHerdMap_inl_inr]
      have hset : {g : ℤ | -g ∈ (RelationAlgebra.ComplexAlgebra.conv S).carrier} =
          S.carrier := by
        ext g
        rw [Set.mem_ofPred_eq, RelationAlgebra.ComplexAlgebra.mem_carrier,
          RelationAlgebra.ComplexAlgebra.mem_conv, RelationAlgebra.ComplexAlgebra.mem_carrier]
        change (∃ s ∈ S, -s = -g) ↔ g ∈ S
        exact ⟨fun ⟨s, hs, hse⟩ ↦ (show g = s by omega) ▸ hs, fun h ↦ ⟨g, h, rfl⟩⟩
      rw [hset]
    · rw [mem_nonCoveringHerdMap_inr_inr, mem_nonCoveringHerdMap_inr_inr,
        RelationAlgebra.ComplexAlgebra.mem_conv]
      change (∃ s ∈ S, -s = y - x) ↔ x - y ∈ S
      exact ⟨fun ⟨s, hs, hse⟩ ↦ (show x - y = s by omega) ▸ hs,
        fun h ↦ ⟨x - y, h, by omega⟩⟩

private lemma nonCoveringHerdMap_singleton_not_inl_inr (g : ℤ) (x y : ℤ) :
    (Sum.inl x, Sum.inr y) ∉
      nonCoveringHerdMap (RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure g) := by
  rw [mem_nonCoveringHerdMap_inl_inr]
  exact singleton_notMem_nonCoveringUltrafilter g

private lemma nonCoveringHerdMap_singleton_not_inr_inl (g : ℤ) (x y : ℤ) :
    (Sum.inr x, Sum.inl y) ∉
      nonCoveringHerdMap (RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure g) := by
  rw [mem_nonCoveringHerdMap_inr_inl]
  have hset :
      {h : ℤ | -h ∈
        (RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure g).carrier} =
      {-g} := by
    ext h; simp [RelationAlgebra.ComplexAlgebra.mem_singleton]; omega
  rw [hset]
  exact singleton_notMem_nonCoveringUltrafilter (-g)

private lemma intGroup_atom_comp_inf_ne_bot_iff (a b c : ℤ) :
    (RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure a ;ᵣ
      RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure b) ⊓
      RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure c ≠ ⊥ ↔
      a + b = c := by
  rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp]
  constructor
  · intro hne
    by_contra hnot
    apply hne
    ext t
    simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_inf, RelationAlgebra.ComplexAlgebra.mem_relComp,
      RelationAlgebra.ComplexAlgebra.mem_singleton, RelationAlgebra.ComplexAlgebra.mem_bot,
      iff_false, not_and]
    rintro ⟨a', rfl, b', rfl, htri⟩ rfl
    exact hnot htri
  · intro hab hbot
    have hc : c ∈ (⊥ : RelationAlgebra.ComplexAlgebra intGroupAtomStructure) :=
      hbot ▸ RelationAlgebra.ComplexAlgebra.mem_inf.mpr
        ⟨RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
          ⟨a, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl,
           b, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, hab⟩,
         RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl⟩
    exact RelationAlgebra.ComplexAlgebra.mem_bot.mp hc

/-- `nonCoveringHerdMap` satisfies `(R2)` (`SatisfiesStrongAtomCond`). -/
theorem satisfiesStrongAtomCond_nonCoveringHerdMap :
    RelationAlgebra.SatisfiesStrongAtomCond nonCoveringHerdMap := by
  rw [RelationAlgebra.satisfiesStrongAtomCond_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ hne u v huv
    obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
    obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
    obtain ⟨c, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hC
    have habc : a + b = c := (intGroup_atom_comp_inf_ne_bot_iff a b c).mp hne
    rcases u with x | x <;> rcases v with y | y
    · rw [mem_nonCoveringHerdMap_inl_inl, RelationAlgebra.ComplexAlgebra.mem_singleton] at huv
      refine ⟨Sum.inl (x + a), ?_, ?_⟩
      · simp [mem_nonCoveringHerdMap_inl_inl, RelationAlgebra.ComplexAlgebra.mem_singleton]
      · simp [mem_nonCoveringHerdMap_inl_inl, RelationAlgebra.ComplexAlgebra.mem_singleton]
        omega
    · exact False.elim (nonCoveringHerdMap_singleton_not_inl_inr c x y huv)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inr_inl c x y huv)
    · rw [mem_nonCoveringHerdMap_inr_inr, RelationAlgebra.ComplexAlgebra.mem_singleton] at huv
      refine ⟨Sum.inr (x + a), ?_, ?_⟩
      · simp [mem_nonCoveringHerdMap_inr_inr, RelationAlgebra.ComplexAlgebra.mem_singleton]
      · simp [mem_nonCoveringHerdMap_inr_inr, RelationAlgebra.ComplexAlgebra.mem_singleton]
        omega
  · rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨u, v, w, huw, hwv, huv⟩
    obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
    obtain ⟨b, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hB
    obtain ⟨c, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hC
    rw [intGroup_atom_comp_inf_ne_bot_iff]
    rcases u with x | x <;> rcases w with z | z <;> rcases v with y | y
    · simp only [mem_nonCoveringHerdMap_inl_inl, RelationAlgebra.ComplexAlgebra.mem_singleton]
        at huw hwv huv
      omega
    · exact False.elim (nonCoveringHerdMap_singleton_not_inl_inr b z y hwv)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inl_inr a x z huw)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inl_inr a x z huw)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inr_inl a x z huw)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inr_inl a x z huw)
    · exact False.elim (nonCoveringHerdMap_singleton_not_inr_inl b z y hwv)
    · simp only [mem_nonCoveringHerdMap_inr_inr, RelationAlgebra.ComplexAlgebra.mem_singleton]
        at huw hwv huv
      omega

/-- `nonCoveringHerdMap` satisfies `(Q2)` (`SatisfiesQualAtomCond`). -/
theorem satisfiesQualAtomCond_nonCoveringHerdMap :
    RelationAlgebra.SatisfiesQualAtomCond nonCoveringHerdMap := by
  have hs := (RelationAlgebra.satisfiesStrongAtomCond_iff).mp
    satisfiesStrongAtomCond_nonCoveringHerdMap
  rw [RelationAlgebra.satisfiesQualAtomCond_iff]
  refine fun ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ↦ ⟨fun hne ↦ ?_, hs.2 ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩⟩
  obtain ⟨c, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hC
  have hmem : (Sum.inl 0, Sum.inl c) ∈ nonCoveringHerdMap
      (RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure c) := by
    simp [mem_nonCoveringHerdMap_inl_inl, RelationAlgebra.ComplexAlgebra.mem_singleton]
  obtain ⟨z, hxz, hzy⟩ := hs.1 ⟨A, hA⟩ ⟨B, hB⟩
    ⟨_, RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨c, rfl⟩⟩ hne _ _ hmem
  exact ⟨Sum.inl 0, Sum.inl c, z, hxz, hzy, hmem⟩

/-- `nonCoveringHerdMap` satisfies `(F2)` (`SatisfiesFeebleAtomCond`). -/
theorem satisfiesFeebleAtomCond_nonCoveringHerdMap :
    RelationAlgebra.SatisfiesFeebleAtomCond nonCoveringHerdMap := by
  rw [RelationAlgebra.satisfiesFeebleAtomCond_iff]
  exact ((RelationAlgebra.satisfiesStrongAtomCond_iff).mp
    satisfiesStrongAtomCond_nonCoveringHerdMap).2

/-- `nonCoveringHerdMap` is not atom-covering (no atom hits `(inl 0, inr 0)`). -/
theorem not_isAtomCovering_nonCoveringHerdMap :
    ¬ RelationAlgebra.IsAtomCovering nonCoveringHerdMap := by
  intro hcov
  rw [RelationAlgebra.isAtomCovering_iff] at hcov
  obtain ⟨⟨A, hA⟩, hm⟩ := hcov (Sum.inl 0, Sum.inr 0)
  obtain ⟨a, rfl⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp hA
  exact nonCoveringHerdMap_singleton_not_inl_inr a 0 0 hm

/-- Even with injectivity (`IsHerdMap`) and `(R2)`/`(Q2)`/`(F2)`, `nonCoveringHerdMap` fails `(F1)`
(and hence `(Q1)` and `(R1)`), showing `IsAtomCovering` cannot be omitted in Lemma `q-rep-char`. -/
theorem not_isFeebleRep_nonCoveringHerdMap : ¬ RelationAlgebra.IsFeebleRep nonCoveringHerdMap := by
  intro hf
  let S₁ : RelationAlgebra.ComplexAlgebra intGroupAtomStructure :=
    RelationAlgebra.ComplexAlgebra.singleton intGroupAtomStructure 1
  let E : RelationAlgebra.ComplexAlgebra intGroupAtomStructure := ⟨{g : ℤ | (2 : ℤ) ∣ g}⟩
  have hcomp_E : S₁ ;ᵣ E = Eᶜ := by
    ext u
    rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp,
      RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_relComp, RelationAlgebra.ComplexAlgebra.mem_compl]
    constructor
    · rintro ⟨s, hs, t, ht, htri⟩ h2
      rw [RelationAlgebra.ComplexAlgebra.mem_singleton] at hs
      subst hs
      change 1 + t = u at htri
      change (2 : ℤ) ∣ t at ht
      change (2 : ℤ) ∣ u at h2
      omega
    · intro h2
      refine ⟨1, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, u - 1, ?_, by
        change 1 + (u - 1) = u; omega⟩
      change (2 : ℤ) ∣ u - 1
      change ¬ (2 : ℤ) ∣ u at h2
      omega
  have hcomp_Ec : S₁ ;ᵣ Eᶜ = E := by
    ext u
    rw [RelationAlgebra.ComplexAlgebra.nonAssocRelAlg_relComp,
      RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_relComp]
    constructor
    · rintro ⟨s, hs, t, ht, htri⟩
      rw [RelationAlgebra.ComplexAlgebra.mem_singleton] at hs
      rw [RelationAlgebra.ComplexAlgebra.mem_compl] at ht
      subst hs
      change 1 + t = u at htri
      change ¬ (2 : ℤ) ∣ t at ht
      change (2 : ℤ) ∣ u
      omega
    · intro h2
      refine ⟨1, RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl, u - 1, ?_, by
        change 1 + (u - 1) = u; omega⟩
      rw [RelationAlgebra.ComplexAlgebra.mem_compl]
      change ¬ (2 : ℤ) ∣ u - 1
      change (2 : ℤ) ∣ u at h2
      omega
  have hs1 : (Sum.inl 0, Sum.inl 1) ∈ nonCoveringHerdMap S₁ := by
    simp [mem_nonCoveringHerdMap_inl_inl, S₁, RelationAlgebra.ComplexAlgebra.mem_singleton]
  have hcomp := (RelationAlgebra.isFeebleRep_iff.mp hf).2
  rcases nonCoveringUltrafilter.mem_or_compl_mem E.carrier with hE | hEc
  · have hmem : (Sum.inl 0, Sum.inr 0) ∈ nonCoveringHerdMap S₁ ○ nonCoveringHerdMap E :=
      ⟨Sum.inl 1, hs1, (mem_nonCoveringHerdMap_inl_inr).mpr hE⟩
    have hnot : (Sum.inl 0, Sum.inr 0) ∉ nonCoveringHerdMap (S₁ ;ᵣ E) := by
      rw [hcomp_E, mem_nonCoveringHerdMap_inl_inr]
      exact Ultrafilter.compl_mem_iff_notMem.not.mpr (not_not.mpr hE)
    exact hnot (hcomp S₁ E hmem)
  · have hmem : (Sum.inl 0, Sum.inr 0) ∈ nonCoveringHerdMap S₁ ○ nonCoveringHerdMap Eᶜ :=
      ⟨Sum.inl 1, hs1, (mem_nonCoveringHerdMap_inl_inr).mpr hEc⟩
    have hnot : (Sum.inl 0, Sum.inr 0) ∉ nonCoveringHerdMap (S₁ ;ᵣ Eᶜ) := by
      rw [hcomp_Ec, mem_nonCoveringHerdMap_inl_inr]
      exact Ultrafilter.compl_mem_iff_notMem.mp hEc
    exact hnot (hcomp S₁ Eᶜ hmem)

/-- `nonCoveringHerdMap` is not a qualitative representation (`(Q2) ⇏ (Q1)`). -/
theorem not_isQualRep_nonCoveringHerdMap : ¬ RelationAlgebra.IsQualRep nonCoveringHerdMap :=
  fun hq ↦ not_isFeebleRep_nonCoveringHerdMap hq.isFeebleRep

/-- `nonCoveringHerdMap` is not a strong square representation (`(R2) ⇏ (R1)`). -/
theorem not_isStrongSquareRep_nonCoveringHerdMap :
    ¬ RelationAlgebra.IsStrongSquareRep nonCoveringHerdMap :=
  fun hs ↦ not_isQualRep_nonCoveringHerdMap hs.isQualRep

end QRepCharCounterexamples

end

end Papers.arxiv_2201_03098
