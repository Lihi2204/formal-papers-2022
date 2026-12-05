module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Papers.arxiv_2209_10610.Algebras

/-!
# Relational Models and Counterexample Algebras

This module formalizes the relational operations, full relational $\mathsf{SKAT}^*$-algebras,
and three-element counterexample algebras from Sections 2.1, 3, 4, and 5 of Sedlár and
Wannenburg (`arXiv:2209.10610`):

- Relational residuals, implication, codomain, adjoint, anticodomain, reflexive-transitive
  closure, and transitive closure on `Set (S × S)` (`SetRel S S`).
- The relational Galois connection (eq. `Galois`, `main.tex:298`) and Proposition 1
  (`prop:teTo`, `main.tex:301-306`).
- Full relational $\mathsf{SKAT}^*$-algebras `RelAlg S` (Sections 2.1, 4, and 6).
- The three-element algebra `ThreeAlg` witnessing Figure 2 (`fig:res_not_comp`, `main.tex:251-284`,
  an `RKAT` where `0 → 0 ≠ 0̄`) and Figure 3 (`fig:cod_test_to-closed_invalid`, `main.tex:432-462`,
  a finite $\mathsf{SKAT}^*$-algebra falsifying `c(c(x) → c(y)) = c(x) → c(y)`).

## Main definitions

- `Papers.arxiv_2209_10610.relRRes`, `relLRes`, `relImp`, `relCod`, `relAdj`, `relAnt`,
  `relStar`, `relPlus`
- `Papers.arxiv_2209_10610.RelAlg`
- `Papers.arxiv_2209_10610.ThreeAlg`

## Main results

- `Papers.arxiv_2209_10610.relCod_galoisConnection`: eq. (`Galois`, `main.tex:298`).
- `Papers.arxiv_2209_10610.prop_teTo`: Proposition 1 (`prop:teTo`, `main.tex:301-306`).
- `Papers.arxiv_2209_10610.fig_res_not_comp`: Figure 2 counterexample (`main.tex:249-284`).
- `Papers.arxiv_2209_10610.fig_cod_test_to_closed_invalid`: Figure 3 counterexample
  (`main.tex:427-462`).
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

universe u

/-! ### Relational operations on binary relations (`Set (S × S)`) -/

section RelationalOps

variable {S : Type u}

/-- Relational right residual (`main.tex:288`):
`R → Q = {(s, u) | ∀ v, (u, v) ∈ R → (s, v) ∈ Q}`. -/
def relRRes (R Q : Set (S × S)) : Set (S × S) :=
  { p | ∀ v : S, (p.2, v) ∈ R → (p.1, v) ∈ Q }

/-- Relational left residual (`main.tex:500`):
`R ↪ Q = {(s, u) | ∀ v, (v, s) ∈ R → (v, u) ∈ Q}`. -/
def relLRes (R Q : Set (S × S)) : Set (S × S) :=
  { p | ∀ v : S, (v, p.1) ∈ R → (v, p.2) ∈ Q }

/-- Relational Kozen-Tiuryn implication (`main.tex:289`):
`R ⇒ B = {(u, u) | ∀ v, (u, v) ∈ R → (v, v) ∈ B}`. -/
def relImp (R B : Set (S × S)) : Set (S × S) :=
  { p | p.1 = p.2 ∧ ∀ v : S, (p.1, v) ∈ R → (v, v) ∈ B }

/-- Relational codomain operator (eq. `codomain`, `main.tex:293`):
`c(R) = {(u, u) | ∃ s, (s, u) ∈ R}`. -/
def relCod (R : Set (S × S)) : Set (S × S) :=
  { p | p.1 = p.2 ∧ ∃ s : S, (s, p.1) ∈ R }

/-- Upper adjoint of relational codomain (eq. `codomain-adjoint`, `main.tex:294`):
`e(R) = {(s, u) | (u, u) ∈ R}`. -/
def relAdj (R : Set (S × S)) : Set (S × S) :=
  { p | (p.2, p.2) ∈ R }

/-- Relational anticodomain operator (eq. `anticodomain`, `main.tex:319`):
`a(R) = {(u, u) | ¬ ∃ s, (s, u) ∈ R}`. -/
def relAnt (R : Set (S × S)) : Set (S × S) :=
  { p | p.1 = p.2 ∧ ¬ ∃ s : S, (s, p.1) ∈ R }

/-- Reflexive-transitive closure of a binary relation `R : Set (S × S)`. -/
def relStar (R : Set (S × S)) : Set (S × S) :=
  { p | Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) p.1 p.2 }

/-- Transitive closure of a binary relation `R : Set (S × S)`. -/
def relPlus (R : Set (S × S)) : Set (S × S) :=
  { p | Relation.TransGen (fun a b ↦ (a, b) ∈ R) p.1 p.2 }

/-- Membership characterization of `relRRes`. -/
theorem mem_relRRes {R Q : Set (S × S)} {s u : S} :
    (s, u) ∈ relRRes R Q ↔ ∀ v : S, (u, v) ∈ R → (s, v) ∈ Q := Iff.rfl

/-- Membership characterization of `relLRes`. -/
theorem mem_relLRes {R Q : Set (S × S)} {s u : S} :
    (s, u) ∈ relLRes R Q ↔ ∀ v : S, (v, s) ∈ R → (v, u) ∈ Q := Iff.rfl

/-- Membership characterization of `relImp`. -/
theorem mem_relImp {R B : Set (S × S)} {s u : S} :
    (s, u) ∈ relImp R B ↔ s = u ∧ ∀ v : S, (s, v) ∈ R → (v, v) ∈ B := Iff.rfl

/-- Membership characterization of `relCod`. -/
theorem mem_relCod {R : Set (S × S)} {s u : S} :
    (s, u) ∈ relCod R ↔ s = u ∧ ∃ x : S, (x, s) ∈ R := Iff.rfl

/-- Membership characterization of `relAdj`. -/
theorem mem_relAdj {R : Set (S × S)} {s u : S} :
    (s, u) ∈ relAdj R ↔ (u, u) ∈ R := Iff.rfl

/-- Membership characterization of `relAnt`. -/
theorem mem_relAnt {R : Set (S × S)} {s u : S} :
    (s, u) ∈ relAnt R ↔ s = u ∧ ¬ ∃ x : S, (x, s) ∈ R := Iff.rfl

/-- Membership characterization of `relStar`. -/
theorem mem_relStar {R : Set (S × S)} {s u : S} :
    (s, u) ∈ relStar R ↔ Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) s u := Iff.rfl

/-- Membership characterization of `relPlus`. -/
theorem mem_relPlus {R : Set (S × S)} {s u : S} :
    (s, u) ∈ relPlus R ↔ Relation.TransGen (fun a b ↦ (a, b) ∈ R) s u := Iff.rfl

/-- Right residuation law for relational composition. -/
theorem comp_subset_iff_subset_relRRes (X R Q : Set (S × S)) :
    SetRel.comp X R ⊆ Q ↔ X ⊆ relRRes R Q := by
  constructor
  · intro h p hp v hv
    exact h (SetRel.mem_comp.mpr ⟨p.2, hp, hv⟩)
  · rintro h ⟨s, v⟩ hcomp
    rcases SetRel.mem_comp.mp hcomp with ⟨u, hsu, huv⟩
    exact h hsu v huv

/-- Left residuation law for relational composition. -/
theorem comp_subset_iff_subset_relLRes (R X Q : Set (S × S)) :
    SetRel.comp R X ⊆ Q ↔ X ⊆ relLRes R Q := by
  constructor
  · intro h p hp v hv
    exact h (SetRel.mem_comp.mpr ⟨p.1, hv, hp⟩)
  · rintro h ⟨v, u⟩ hcomp
    rcases SetRel.mem_comp.mp hcomp with ⟨s, hvs, hsu⟩
    exact h hsu v hvs

/-- Equation (`Galois`, `main.tex:298`): `relCod` and `relAdj` form a Galois connection on
`Set (S × S)`. -/
theorem relCod_galoisConnection : GaloisConnection (relCod (S := S)) relAdj := by
  intro R Q
  constructor
  · intro h p hp
    exact h ⟨rfl, p.1, hp⟩
  · rintro h ⟨s, u⟩ ⟨hsu, x, hx⟩
    dsimp only at hsu hx
    subst hsu
    exact h hx

/-- Equation at `main.tex:321`: `relAnt (relAnt R) = relCod R`. -/
theorem relAnt_relAnt_eq_relCod (R : Set (S × S)) : relAnt (relAnt R) = relCod R := by
  ext ⟨s, u⟩
  simp only [mem_relAnt, mem_relCod]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact h ⟨s, rfl, hne⟩
  · rintro ⟨rfl, x, hx⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨y, rfl, hne⟩
    exact hne ⟨x, hx⟩

/-- Proposition 1 (`prop:teTo`, eq. `teTo`, `main.tex:301-306`):
`c(R → e(B)) = R ⇒ B` for all binary relations `R, B ⊆ S × S` (in particular for
`B ⊆ id_S`). -/
theorem prop_teTo (R B : Set (S × S)) : relCod (relRRes R (relAdj B)) = relImp R B := by
  ext ⟨s, u⟩
  simp only [mem_relCod, mem_relRRes, mem_relAdj, mem_relImp]
  constructor
  · rintro ⟨rfl, x, hx⟩
    exact ⟨rfl, fun v hv ↦ hx v hv⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, s, fun v hv ↦ h v hv⟩

/-- Transitive closure equals composition with reflexive-transitive closure:
`R⁺ = R ○ R∗`. -/
theorem relPlus_eq_comp_relStar (R : Set (S × S)) :
    relPlus R = SetRel.comp R (relStar R) := by
  ext ⟨s, u⟩
  simp only [mem_relPlus, SetRel.mem_comp, mem_relStar]
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single hab => exact ⟨_, hab, Relation.ReflTransGen.refl⟩
    | head hab _ ih =>
      rcases ih with ⟨c, hbc, hcu⟩
      exact ⟨_, hab, Relation.ReflTransGen.head hbc hcu⟩
  · rintro ⟨b, hsb, hbu⟩
    exact Relation.TransGen.head' hsb hbu

/-- If `B ⊆ SetRel.id`, then `relCod B = B`. -/
theorem relCod_eq_self_of_subset_id {B : Set (S × S)} (hB : B ⊆ SetRel.id) :
    relCod B = B := by
  ext ⟨s, u⟩
  simp only [mem_relCod]
  constructor
  · rintro ⟨rfl, x, hx⟩
    have hxs : x = s := hB hx
    subst hxs
    exact hx
  · intro h
    have hsu : s = u := hB h
    subst hsu
    exact ⟨rfl, s, h⟩

end RelationalOps

/-! ### Full relational `SKAT^*`-algebra (`RelAlg S`) -/

/-- The full relational algebra `2^{S × S}` over a type `S`, wrapped as a structure to avoid
orphan global typeclass instances on `Set (S × S)`. -/
@[ext]
structure RelAlg (S : Type u) where
  /-- The underlying binary relation on `S`. -/
  val : Set (S × S)

namespace RelAlg

variable {S : Type u}

instance : Zero (RelAlg S) where
  zero := ⟨∅⟩

instance : One (RelAlg S) where
  one := ⟨SetRel.id⟩

instance : Add (RelAlg S) where
  add R Q := ⟨R.val ∪ Q.val⟩

instance : Mul (RelAlg S) where
  mul R Q := ⟨SetRel.comp R.val Q.val⟩

instance : KStar (RelAlg S) where
  kstar R := ⟨relStar R.val⟩

@[simp] theorem val_zero : (0 : RelAlg S).val = ∅ := rfl
@[simp] theorem val_one : (1 : RelAlg S).val = SetRel.id := rfl
@[simp] theorem val_add (R Q : RelAlg S) : (R + Q).val = R.val ∪ Q.val := rfl
@[simp] theorem val_mul (R Q : RelAlg S) : (R * Q).val = SetRel.comp R.val Q.val := rfl
@[simp] theorem val_kstar (R : RelAlg S) : (R∗).val = relStar R.val := rfl

instance : Semiring (RelAlg S) where
  add_assoc _ _ _ := RelAlg.ext (Set.union_assoc _ _ _)
  zero_add _ := RelAlg.ext (Set.empty_union _)
  add_zero _ := RelAlg.ext (Set.union_empty _)
  add_comm _ _ := RelAlg.ext (Set.union_comm _ _)
  nsmul := nsmulRec
  left_distrib R Q T := by
    ext ⟨a, c⟩
    simp only [val_mul, val_add, SetRel.mem_comp, Set.mem_union]
    constructor
    · rintro ⟨b, hab, hbc | hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, hab, Or.inl hbc⟩
      · exact ⟨b, hab, Or.inr hbc⟩
  right_distrib R Q T := by
    ext ⟨a, c⟩
    simp only [val_mul, val_add, SetRel.mem_comp, Set.mem_union]
    constructor
    · rintro ⟨b, hab | hab, hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, Or.inl hab, hbc⟩
      · exact ⟨b, Or.inr hab, hbc⟩
  zero_mul R := RelAlg.ext (SetRel.empty_comp R.val)
  mul_zero R := RelAlg.ext (SetRel.comp_empty R.val)
  mul_assoc R Q T := RelAlg.ext (SetRel.comp_assoc R.val Q.val T.val)
  one_mul R := RelAlg.ext (SetRel.id_comp R.val)
  mul_one R := RelAlg.ext (SetRel.comp_id R.val)

instance : IdemSemiring (RelAlg S) where
  le R Q := R.val ⊆ Q.val
  lt R Q := R.val ⊂ Q.val
  le_refl _ := Set.Subset.refl _
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := RelAlg.ext (Set.Subset.antisymm h1 h2)
  sup R Q := ⟨R.val ∪ Q.val⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  bot := ⟨∅⟩
  bot_le _ := Set.empty_subset _
  add_eq_sup _ _ := rfl

theorem le_iff (R Q : RelAlg S) : R ≤ Q ↔ R.val ⊆ Q.val := Iff.rfl

instance : KleeneAlgebra (RelAlg S) where
  one_le_kstar R := by
    rw [le_iff]
    rintro ⟨a, b⟩ h
    have hab : a = b := h
    subst hab
    exact Relation.ReflTransGen.refl
  mul_kstar_le_kstar R := by
    rw [le_iff]
    rintro ⟨a, c⟩ h
    rcases SetRel.mem_comp.mp h with ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.head hab hbc
  kstar_mul_le_kstar R := by
    rw [le_iff]
    rintro ⟨a, c⟩ h
    rcases SetRel.mem_comp.mp h with ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.tail hab hbc
  mul_kstar_le_self R Q h := by
    rw [le_iff] at h ⊢
    rintro ⟨a, c⟩ hcomp
    rcases SetRel.mem_comp.mp hcomp with ⟨b, hab, hbc⟩
    rw [val_kstar, mem_relStar] at hbc
    clear hcomp
    induction hbc with
    | refl => exact hab
    | tail _ hstep ih => exact h (SetRel.mem_comp.mpr ⟨_, ih, hstep⟩)
  kstar_mul_le_self R Q h := by
    rw [le_iff] at h ⊢
    rintro ⟨a, c⟩ hcomp
    rcases SetRel.mem_comp.mp hcomp with ⟨b, hab, hbc⟩
    rw [val_kstar, mem_relStar] at hab
    clear hcomp
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbc
    | head hstep _ ih => exact h (SetRel.mem_comp.mpr ⟨_, hstep, ih⟩)

private theorem exists_pow_of_reflTransGen (R : RelAlg S) {a b : S}
    (h : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R.val) a b) :
    ∃ n : ℕ, (a, b) ∈ (R ^ n).val := by
  induction h with
  | refl => exact ⟨0, by simp [pow_zero, SetRel.mem_id]⟩
  | tail _ hstep ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, by rw [pow_succ]; exact SetRel.mem_comp.mpr ⟨_, hn, hstep⟩⟩

instance : StarContinuous (RelAlg S) where
  star_continuous X Y Z := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mul_le_mul_left (mul_le_mul_right pow_le_kstar X) Z
    · intro W hW
      rw [le_iff]
      rintro ⟨a, d⟩ hmem
      rcases SetRel.mem_comp.mp hmem with ⟨c, hXY, hZ⟩
      rcases SetRel.mem_comp.mp hXY with ⟨b, hX, hY⟩
      rcases exists_pow_of_reflTransGen Y hY with ⟨n, hn⟩
      have hsub : X * Y ^ n * Z ≤ W := hW ⟨n, rfl⟩
      exact hsub (SetRel.mem_comp.mpr ⟨c, SetRel.mem_comp.mpr ⟨b, hX, hn⟩, hZ⟩)

instance : SKAT (RelAlg S) where
  rres R Q := ⟨relRRes R.val Q.val⟩
  mul_le_iff_le_rres X R Q := comp_subset_iff_subset_relRRes X.val R.val Q.val
  lres R Q := ⟨relLRes R.val Q.val⟩
  mul_le_iff_le_lres R X Q := comp_subset_iff_subset_relLRes R.val X.val Q.val
  ant R := ⟨relAnt R.val⟩
  mul_ant_le_zero R := by
    rw [le_iff]
    rintro ⟨a, b⟩ h
    rcases SetRel.mem_comp.mp h with ⟨c, hac, hcb⟩
    rcases hcb with ⟨hcb1, hne⟩
    dsimp only at hcb1 hne
    subst hcb1
    exact (hne ⟨a, hac⟩).elim
  ant_mul_le R Q := by
    rw [le_iff]
    rintro ⟨a, b⟩ ⟨hab, hne⟩
    dsimp only at hab hne
    subst hab
    refine ⟨rfl, ?_⟩
    rintro ⟨x, hx⟩
    rcases SetRel.mem_comp.mp hx with ⟨y, hxy, hya⟩
    have hyc : (x, y) ∈ relCod R.val := by
      rwa [← relAnt_relAnt_eq_relCod]
    rcases hyc with ⟨hxy1, z, hzx⟩
    dsimp only at hxy1 hzx
    subst hxy1
    exact hne ⟨z, SetRel.mem_comp.mpr ⟨x, hzx, hya⟩⟩
  ant_add_ant_ant R := by
    ext ⟨a, b⟩
    change (a, b) ∈ relAnt R.val ∪ relAnt (relAnt R.val) ↔ (a, b) ∈ SetRel.id
    rw [relAnt_relAnt_eq_relCod]
    simp only [Set.mem_union, mem_relAnt, mem_relCod, SetRel.mem_id]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
    · rintro rfl
      by_cases h : ∃ s : S, (s, a) ∈ R.val
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
  adj R := ⟨relAdj R.val⟩
  cod_adj_le R := by
    change relAnt (relAnt (relAdj R.val)) ⊆ R.val
    rw [relAnt_relAnt_eq_relCod]
    exact (relCod_galoisConnection _ _).mpr (Set.Subset.refl _)
  le_adj_cod R := by
    change R.val ⊆ relAdj (relAnt (relAnt R.val))
    rw [relAnt_relAnt_eq_relCod]
    exact (relCod_galoisConnection _ _).mp (Set.Subset.refl _)
  adj_le_adj_add R Q := by
    rw [le_iff]
    rintro ⟨s, u⟩ hu
    exact Or.inl hu

/-- `cod` on `RelAlg S` coincides with `relCod`. -/
@[simp]
theorem val_cod (R : RelAlg S) : (cod R).val = relCod R.val := by
  rw [cod_eq_ant_ant]
  exact relAnt_relAnt_eq_relCod R.val

/-- `rres` on `RelAlg S` coincides with `relRRes`. -/
@[simp]
theorem val_rres (R Q : RelAlg S) :
    (RightResiduatedIdemSemiring.rres R Q).val = relRRes R.val Q.val := rfl

/-- `adj` on `RelAlg S` coincides with `relAdj`. -/
@[simp]
theorem val_adj (R : RelAlg S) : (SKAT.adj R).val = relAdj R.val := rfl

end RelAlg

/-! ### Three-element counterexample algebra (`ThreeAlg`, Figures 2 and 3) -/

/-- The three-element chain `{0 < 1 < ⊤}` of Figures 2 and 3 (`main.tex:251-284, 432-462`). -/
inductive ThreeAlg : Type where
  /-- Bottom / zero element `0`. -/
  | zero
  /-- Multiplicative unit `1`. -/
  | one
  /-- Top element `⊤`. -/
  | top
  deriving DecidableEq

namespace ThreeAlg

/-- Order embedding of `ThreeAlg` into `ℕ` (`0 < 1 < 2`). -/
@[expose]
def toNat : ThreeAlg → ℕ
  | .zero => 0
  | .one => 1
  | .top => 2

instance : Zero ThreeAlg := ⟨.zero⟩
instance : One ThreeAlg := ⟨.one⟩

/-- Addition (= join) on `ThreeAlg`. -/
def add : ThreeAlg → ThreeAlg → ThreeAlg
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .one
  | _, .top => .top
  | .top, _ => .top

/-- Multiplication on `ThreeAlg` (Figure 2, `main.tex:268-274`). -/
def mul : ThreeAlg → ThreeAlg → ThreeAlg
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .top, .top => .top

/-- Kleene star on `ThreeAlg` (Figure 2, `main.tex:278-282`). -/
def kstar : ThreeAlg → ThreeAlg
  | .zero => .one
  | .one => .one
  | .top => .top

/-- Residual `→` (= `↪`) on `ThreeAlg` (Figures 2 and 3, `main.tex:261-267, 441-447`). -/
def res : ThreeAlg → ThreeAlg → ThreeAlg
  | .zero, _ => .top
  | .one, y => y
  | .top, .top => .top
  | .top, _ => .zero

/-- Anticodomain `a` on `ThreeAlg` (Figure 3, `main.tex:451-455`). -/
def antOp : ThreeAlg → ThreeAlg
  | .zero => .one
  | .one => .zero
  | .top => .zero

/-- Adjoint `e` on `ThreeAlg` (Figure 3, `main.tex:456-460`). -/
def adjOp : ThreeAlg → ThreeAlg
  | .zero => .zero
  | .one => .top
  | .top => .top

/-- Test complementation on `ThreeAlg` with `B = {0, 1}` (Figure 2, `main.tex:249`). -/
def testComplOp : ThreeAlg → ThreeAlg
  | .zero => .one
  | .one => .zero
  | .top => .top

instance : Add ThreeAlg := ⟨ThreeAlg.add⟩
instance : Mul ThreeAlg := ⟨ThreeAlg.mul⟩
instance : KStar ThreeAlg := ⟨ThreeAlg.kstar⟩

instance : Semiring ThreeAlg where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

instance : IdemSemiring ThreeAlg where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm a b h1 h2 := by
    have h : a.toNat = b.toNat := Nat.le_antisymm h1 h2
    cases a <;> cases b <;> first | rfl | contradiction
  sup := ThreeAlg.add
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  bot := .zero
  bot_le a := by cases a <;> decide
  add_eq_sup _ _ := rfl

instance : DecidableRel (· ≤ · : ThreeAlg → ThreeAlg → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

instance : KleeneAlgebra ThreeAlg where
  one_le_kstar a := by cases a <;> decide
  mul_kstar_le_kstar a := by cases a <;> decide
  kstar_mul_le_kstar a := by cases a <;> decide
  mul_kstar_le_self a b := by cases a <;> cases b <;> decide
  kstar_mul_le_self a b := by cases a <;> cases b <;> decide

private theorem pow_eq_kstar_three (y : ThreeAlg) :
    ∃ n : ℕ, y ^ n = y∗ := by
  cases y
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp only [pow_one]; rfl⟩

instance : StarContinuous ThreeAlg where
  star_continuous x y z := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mul_le_mul_left (mul_le_mul_right pow_le_kstar x) z
    · intro w hw
      rcases pow_eq_kstar_three y with ⟨n, hn⟩
      rw [← hn]
      exact hw ⟨n, rfl⟩

instance : RightResiduatedIdemSemiring ThreeAlg where
  rres := ThreeAlg.res
  mul_le_iff_le_rres x y z := by cases x <;> cases y <;> cases z <;> decide

instance : LeftResiduatedIdemSemiring ThreeAlg where
  lres := ThreeAlg.res
  mul_le_iff_le_lres x y z := by cases x <;> cases y <;> cases z <;> decide

instance : ResiduatedIdemSemiring ThreeAlg where

instance : ResiduatedKleeneAlgebra ThreeAlg where

instance : KleeneAlgebraWithTests ThreeAlg where
  tests :=
    { carrier := {.zero, .one}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      one_mem' := Or.inr rfl
      add_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      zero_mem' := Or.inl rfl }
  testCompl := ThreeAlg.testComplOp
  testCompl_mem := by
    rintro b (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl
  test_le_one := by rintro b (rfl | rfl) <;> decide
  test_mul_idem := by rintro b (rfl | rfl) <;> rfl
  test_mul_comm := by rintro b c (rfl | rfl) (rfl | rfl) <;> rfl
  test_add_compl := by rintro b (rfl | rfl) <;> rfl
  test_mul_compl := by rintro b (rfl | rfl) <;> rfl

instance : RightResiduatedKAT ThreeAlg where

instance : KleeneAlgebraWithCodomain ThreeAlg where
  ant := ThreeAlg.antOp
  mul_ant_le_zero x := by cases x <;> decide
  ant_mul_le x y := by cases x <;> cases y <;> decide
  ant_add_ant_ant x := by cases x <;> rfl

instance : SKAT ThreeAlg where
  adj := ThreeAlg.adjOp
  cod_adj_le x := by cases x <;> decide
  le_adj_cod x := by cases x <;> decide
  adj_le_adj_add x y := by cases x <;> cases y <;> decide

end ThreeAlg

/-- Figure 2 (`fig:res_not_comp`, `main.tex:249-284`): in the right-residuated KAT `ThreeAlg`,
`0 → 0 = ⊤ ≠ 1 = 0̄`, so `x → 0` is not test complementation (and `tests` is not closed under
`x → 0`). -/
theorem fig_res_not_comp :
    RightResiduatedIdemSemiring.rres ThreeAlg.zero ThreeAlg.zero ≠
      KleeneAlgebraWithTests.testCompl ThreeAlg.zero := by
  decide

/-- Figure 3 (`fig:cod_test_to-closed_invalid`, `main.tex:427-462`): in the `SKAT^*`-algebra
`ThreeAlg`, `cod (cod 0 → cod 0) = 1 ≠ ⊤ = cod 0 → cod 0`, falsifying eq. (`cod_tests_to-closed`).
-/
theorem fig_cod_test_to_closed_invalid :
    cod (RightResiduatedIdemSemiring.rres (cod ThreeAlg.zero) (cod ThreeAlg.zero)) ≠
      RightResiduatedIdemSemiring.rres (cod ThreeAlg.zero) (cod ThreeAlg.zero) := by
  rw [cod_eq_ant_ant, cod_eq_ant_ant]
  decide

end Papers.arxiv_2209_10610
