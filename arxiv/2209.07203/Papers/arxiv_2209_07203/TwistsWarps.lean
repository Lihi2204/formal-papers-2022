module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Semiheap.Basic
public import PaperLib.Algebra.Semiheap.Defs
public import PaperLib.Algebra.Semiheap.Embedding
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin

/-!
# Twists, Warps, and Warp Equivalence on Semiheaps

Formalization of the twists and warps portion of Section 2 ("Twists, Warps and Switches") of
B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated semigroups*,
`arXiv:2209.07203v1` (2022-09-15).

## Main declarations

- **Twists**: `Papers.«arxiv-2209.07203».ternarTwist`,
  `Papers.«arxiv-2209.07203».ternarTwist_br`, `Papers.«arxiv-2209.07203».ternarTwist_id`,
  `Papers.«arxiv-2209.07203».IsTwist`, `Papers.«arxiv-2209.07203».isTwist_def`,
  `Papers.«arxiv-2209.07203».isTwist_iff`,
  `Papers.«arxiv-2209.07203».isTwist_iff_nonempty_semiheap`,
  `Papers.«arxiv-2209.07203».IsTwist.toSemiheap`,
  `Papers.«arxiv-2209.07203».IsTwist.toSemiheap_br`, `Papers.«arxiv-2209.07203».isTwist_id`.
- **Warps and shifts**: `Papers.«arxiv-2209.07203».IsWarp`,
  `Papers.«arxiv-2209.07203».isWarp_def`, `Papers.«arxiv-2209.07203».isWarp_iff`,
  `Papers.«arxiv-2209.07203».isWarp_id`,
  `Papers.«arxiv-2209.07203».isWarp_rightShift_self`,
  `Papers.«arxiv-2209.07203».isWarp_leftShift_self`,
  `Papers.«arxiv-2209.07203».IsWarp.isTwist`,
  `Papers.«arxiv-2209.07203».IsWarp.toSemiheap`,
  `Papers.«arxiv-2209.07203».IsWarp.toSemiheap_br`,
  `Papers.«arxiv-2209.07203».isTwist_iff_isWarp_of_injective_middleShift`.
- **Abelian middle-shift warps**:
  `Papers.«arxiv-2209.07203».isWarp_middleShift_self_of_isAbelian`,
  `Papers.«arxiv-2209.07203».isWarp_middleShift_self_iff_isAbelian`,
  `Papers.«arxiv-2209.07203».isWarp_middleShift_comp_of_isAbelian`.
- **Composition of warps and matrix counterexample**:
  `Papers.«arxiv-2209.07203».IsWarp.comp_of_commute`,
  `Papers.«arxiv-2209.07203».matrixTransposeStarMul`,
  `Papers.«arxiv-2209.07203».matrixTransposeStarMul_star`,
  `Papers.«arxiv-2209.07203».exists_isWarp_comp_not_isWarp`.
- **Inverses and warp equivalence**: `Papers.«arxiv-2209.07203».IsWarp.symm`,
  `Papers.«arxiv-2209.07203».IsWarp.symm_twist`,
  `Papers.«arxiv-2209.07203».IsWarp.twist_symm_eq`, `Papers.«arxiv-2209.07203».WarpStep`,
  `Papers.«arxiv-2209.07203».WarpEquiv`, `Papers.«arxiv-2209.07203».warpEquiv_def`,
  `Papers.«arxiv-2209.07203».warpEquiv_refl`, `Papers.«arxiv-2209.07203».warpEquiv_symm`,
  `Papers.«arxiv-2209.07203».warpEquiv_trans`,
  `Papers.«arxiv-2209.07203».equivalence_warpEquiv`,
  `Papers.«arxiv-2209.07203».warpEquiv_iff_exists_seq`,
  `Papers.«arxiv-2209.07203».int_subAddHeap_warpEquiv_addSemiheap`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`\label{sec:t-w-s}`, lines 551–684):
- `\label{def:twist}`: `Papers.«arxiv-2209.07203».ternarTwist`,
  `Papers.«arxiv-2209.07203».ternarTwist_br`, `Papers.«arxiv-2209.07203».ternarTwist_id`,
  `Papers.«arxiv-2209.07203».IsTwist`, `Papers.«arxiv-2209.07203».isTwist_def`,
  `Papers.«arxiv-2209.07203».isTwist_iff`,
  `Papers.«arxiv-2209.07203».isTwist_iff_nonempty_semiheap`,
  `Papers.«arxiv-2209.07203».IsTwist.toSemiheap`,
  `Papers.«arxiv-2209.07203».IsTwist.toSemiheap_br`, `Papers.«arxiv-2209.07203».isTwist_id`.
- `\label{def:warp}`: `Papers.«arxiv-2209.07203».IsWarp`,
  `Papers.«arxiv-2209.07203».isWarp_def`, `Papers.«arxiv-2209.07203».isWarp_iff`,
  `Papers.«arxiv-2209.07203».isWarp_id`.
- `\label{lem:shifts}`: `Papers.«arxiv-2209.07203».isWarp_rightShift_self`,
  `Papers.«arxiv-2209.07203».isWarp_leftShift_self`.
- `\label{lem:sgtosh}`: `Papers.«arxiv-2209.07203».IsWarp.isTwist`,
  `Papers.«arxiv-2209.07203».IsWarp.toSemiheap`,
  `Papers.«arxiv-2209.07203».IsWarp.toSemiheap_br`.
- `\label{lem:injsh}`:
  `Papers.«arxiv-2209.07203».isTwist_iff_isWarp_of_injective_middleShift`.
- `\label{lem:mu:absem}` and middle-shift characterization lemmas:
  `Papers.«arxiv-2209.07203».isWarp_middleShift_self_of_isAbelian`,
  `Papers.«arxiv-2209.07203».isWarp_middleShift_self_iff_isAbelian`,
  `Papers.«arxiv-2209.07203».isWarp_middleShift_comp_of_isAbelian`.
- Composition remark and non-commuting matrix counterexample:
  `Papers.«arxiv-2209.07203».IsWarp.comp_of_commute`,
  `Papers.«arxiv-2209.07203».matrixTransposeStarMul`,
  `Papers.«arxiv-2209.07203».matrixTransposeStarMul_star`,
  `Papers.«arxiv-2209.07203».exists_isWarp_comp_not_isWarp`.
- `\label{lem:invwrap}` and warp equivalence definition/relation:
  `Papers.«arxiv-2209.07203».IsWarp.symm`, `Papers.«arxiv-2209.07203».IsWarp.symm_twist`,
  `Papers.«arxiv-2209.07203».IsWarp.twist_symm_eq`, `Papers.«arxiv-2209.07203».WarpStep`,
  `Papers.«arxiv-2209.07203».WarpEquiv`, `Papers.«arxiv-2209.07203».warpEquiv_def`,
  `Papers.«arxiv-2209.07203».warpEquiv_refl`, `Papers.«arxiv-2209.07203».warpEquiv_symm`,
  `Papers.«arxiv-2209.07203».warpEquiv_trans`,
  `Papers.«arxiv-2209.07203».equivalence_warpEquiv`,
  `Papers.«arxiv-2209.07203».warpEquiv_iff_exists_seq`,
  `Papers.«arxiv-2209.07203».int_subAddHeap_warpEquiv_addSemiheap`.
-/

public section

namespace Papers.arxiv_2209_07203

open scoped Matrix

/-! ### Section 1: Twists -/

/-- Deforms a ternar `S` by precomposing the middle argument of its bracket with `φ : S → S`,
yielding `(ternarTwist S φ).br a b c = Ternar.br a (φ b) c`. -/
@[expose, instance_reducible]
def ternarTwist (S : Type*) [Ternar S] (φ : S → S) : Ternar S where
  br a b c := Ternar.br a (φ b) c

/-- Evaluation of the bracket on `ternarTwist S φ`. -/
theorem ternarTwist_br {S : Type*} [Ternar S] (φ : S → S) (a b c : S) :
    (ternarTwist S φ).br a b c = Ternar.br a (φ b) c := rfl

/-- Twisting a `Ternar` structure by the identity map recovers the original `Ternar`. -/
theorem ternarTwist_id (S : Type*) [inst : Ternar S] : ternarTwist S _root_.id = inst :=
  Ternar.ext fun _ _ _ ↦ rfl

section Twist

variable {S : Type*} [Ternar S]

/-- A map `φ : S → S` on a ternar `S` is a *twist* if the deformed ternary bracket
`(a, b, c) ↦ ⁅a, φ b, c⁆` satisfies both semiheap skew-associativity axioms. -/
@[expose]
def IsTwist (φ : S → S) : Prop :=
  (∀ a b c d e : S,
    Ternar.br (Ternar.br a (φ b) c) (φ d) e =
      Ternar.br a (φ (Ternar.br d (φ c) b)) e) ∧
  (∀ a b c d e : S,
    Ternar.br (Ternar.br a (φ b) c) (φ d) e =
      Ternar.br a (φ b) (Ternar.br c (φ d) e))

/-- Definitional characterization of `IsTwist`. -/
theorem isTwist_def (φ : S → S) :
    IsTwist φ ↔
      (∀ a b c d e : S,
        Ternar.br (Ternar.br a (φ b) c) (φ d) e =
          Ternar.br a (φ (Ternar.br d (φ c) b)) e) ∧
      (∀ a b c d e : S,
        Ternar.br (Ternar.br a (φ b) c) (φ d) e =
          Ternar.br a (φ b) (Ternar.br c (φ d) e)) := Iff.rfl

/-- Characterization of `IsTwist` via the two deformed skew-associativity laws. -/
@[simp, grind =]
theorem isTwist_iff {φ : S → S} :
    IsTwist φ ↔
      (∀ a b c d e : S,
        Ternar.br (Ternar.br a (φ b) c) (φ d) e =
          Ternar.br a (φ (Ternar.br d (φ c) b)) e) ∧
      (∀ a b c d e : S,
        Ternar.br (Ternar.br a (φ b) c) (φ d) e =
          Ternar.br a (φ b) (Ternar.br c (φ d) e)) := Iff.rfl

/-- Every twist `φ` on a ternar `S` equips `S` with the `φ`-twisted `Semiheap` structure
`(a, b, c) ↦ ⁅a, φ b, c⁆`. -/
@[expose, instance_reducible]
def IsTwist.toSemiheap {φ : S → S} (hφ : IsTwist φ) : Semiheap S where
  toTernar := ternarTwist S φ
  br_assoc_left := hφ.1
  br_assoc_right := hφ.2

/-- Evaluation of the bracket on `IsTwist.toSemiheap`. -/
theorem IsTwist.toSemiheap_br {φ : S → S} (hφ : IsTwist φ) (a b c : S) :
    @Ternar.br S hφ.toSemiheap.toTernar a b c = Ternar.br a (φ b) c := rfl

/-- A map `φ : S → S` on a ternar `S` is a twist iff `ternarTwist S φ` extends to a `Semiheap`
structure on `S`. -/
theorem isTwist_iff_nonempty_semiheap (φ : S → S) :
    IsTwist φ ↔ Nonempty { s : Semiheap S // s.toTernar = ternarTwist S φ } := by
  refine ⟨fun hφ ↦ ⟨⟨hφ.toSemiheap, rfl⟩⟩, ?_⟩
  rintro ⟨⟨s, hs⟩⟩
  have hbr : ∀ x y z : S, @Ternar.br S s.toTernar x y z = Ternar.br x (φ y) z := by
    intro x y z
    rw [hs, ternarTwist_br]
  refine ⟨fun a b c d e ↦ ?_, fun a b c d e ↦ ?_⟩
  · simpa only [hbr] using s.br_assoc_left a b c d e
  · simpa only [hbr] using s.br_assoc_right a b c d e

end Twist

/-- On any semiheap `S`, the identity map is a twist. -/
theorem isTwist_id {S : Type*} [Semiheap S] : IsTwist (_root_.id : S → S) :=
  ⟨Semiheap.br_assoc_left, Semiheap.br_assoc_right⟩

/-! ### Section 2: Warps and Shift Warps -/

section Warp

variable {S : Type*} [Ternar S]

/-- A map `η : S → S` on a ternar `S` is a *warp* if `η ⁅a, η b, c⁆ = ⁅η a, b, η c⁆` for all
`a, b, c : S`. -/
@[expose]
def IsWarp (η : S → S) : Prop :=
  ∀ a b c : S, η (Ternar.br a (η b) c) = Ternar.br (η a) b (η c)

/-- Definitional characterization of `IsWarp`. -/
theorem isWarp_def (η : S → S) :
    IsWarp η ↔ ∀ a b c : S, η (Ternar.br a (η b) c) = Ternar.br (η a) b (η c) := Iff.rfl

/-- Characterization of `IsWarp` as `η ⁅a, η b, c⁆ = ⁅η a, b, η c⁆`. -/
@[simp, grind =]
theorem isWarp_iff {η : S → S} :
    IsWarp η ↔ ∀ a b c : S, η (Ternar.br a (η b) c) = Ternar.br (η a) b (η c) := Iff.rfl

/-- The identity map on any ternar `S` is a warp. -/
theorem isWarp_id : IsWarp (_root_.id : S → S) := fun _ _ _ ↦ rfl

end Warp

section ShiftWarps

variable {S : Type*} [Semiheap S]

/-- For every `e : S` in a semiheap `S`, the self-right shift `x ↦ ⁅x, e, e⁆` is a warp. -/
theorem isWarp_rightShift_self (e : S) : IsWarp (Ternar.rightShift e e) := by
  intro a b c
  simp only [Ternar.rightShift_apply]
  rw [← Semiheap.br_assoc_left a e e b c]
  exact Semiheap.br_assoc_right (Ternar.br a e e) b c e e

/-- For every `e : S` in a semiheap `S`, the self-left shift `x ↦ ⁅e, e, x⁆` is a warp. -/
theorem isWarp_leftShift_self (e : S) : IsWarp (Ternar.leftShift e e) := by
  intro a b c
  simp only [Ternar.leftShift_apply]
  rw [Semiheap.br_assoc_mid_right a b e e c]
  exact (Semiheap.br_assoc_right e e a b (Ternar.br e e c)).symm

/-- Every warp on a semiheap `S` is a twist on `S`. -/
theorem IsWarp.isTwist {η : S → S} (hη : IsWarp η) : IsTwist η := by
  refine ⟨fun a b c d e ↦ ?_, fun a b c d e ↦ ?_⟩
  · rw [Semiheap.br_assoc_left, ← hη d c b]
  · exact Semiheap.br_assoc_right a (η b) c (η d) e

/-- Every warp `η` on a semiheap `S` equips `S` with the `η`-twisted `Semiheap` structure. -/
@[expose, instance_reducible]
def IsWarp.toSemiheap {η : S → S} (hη : IsWarp η) : Semiheap S :=
  hη.isTwist.toSemiheap

/-- Evaluation of the bracket on `IsWarp.toSemiheap`. -/
theorem IsWarp.toSemiheap_br {η : S → S} (hη : IsWarp η) (a b c : S) :
    @Ternar.br S hη.toSemiheap.toTernar a b c = Ternar.br a (η b) c := rfl

/-- If some middle shift `Ternar.middleShift a b` on a semiheap `S` is injective, then a map
`φ : S → S` is a twist iff it is a warp. -/
theorem isTwist_iff_isWarp_of_injective_middleShift {a b : S} {φ : S → S}
    (hinj : Function.Injective (Ternar.middleShift a b)) :
    IsTwist φ ↔ IsWarp φ := by
  refine ⟨fun hφ c d e ↦ hinj ?_, fun hφ ↦ hφ.isTwist⟩
  simp only [Ternar.middleShift_apply]
  exact ((isTwist_iff.mp hφ).1 a e d c b).symm.trans (Semiheap.br_assoc_left a (φ e) d (φ c) b)

end ShiftWarps

/-! ### Section 3: Abelian Middle-Shift Warps -/

section AbelianMiddleShift

private theorem middleShift_self_br_middleShift {S : Type*} [Semiheap S] (e a b c : S) :
    Ternar.br e (Ternar.br a (Ternar.br e b e) c) e =
      Ternar.br (Ternar.br e c e) b (Ternar.br e a e) := by
  rw [← Semiheap.br_assoc_left a e b e c, ← Semiheap.br_assoc_left e c e (Ternar.br a e b) e]
  exact Semiheap.br_assoc_mid_right (Ternar.br e c e) b e a e

/-- In an abelian semiheap `S`, the self-middle shift `x ↦ ⁅e, x, e⁆` is a warp for every
`e : S`. -/
theorem isWarp_middleShift_self_of_isAbelian {S : Type*} [Semiheap S] [Semiheap.IsAbelian S]
    (e : S) : IsWarp (Ternar.middleShift e e) := by
  intro a b c
  simp only [Ternar.middleShift_apply]
  rw [middleShift_self_br_middleShift]
  exact Semiheap.IsAbelian.br_comm _ _ _

/-- If `Ternar.middleShift e e` is surjective on a semiheap `S`, then `Ternar.middleShift e e`
is a warp iff `S` is abelian. -/
theorem isWarp_middleShift_self_iff_isAbelian {S : Type*} [Semiheap S] {e : S}
    (hsurj : Function.Surjective (Ternar.middleShift e e)) :
    IsWarp (Ternar.middleShift e e) ↔ Semiheap.IsAbelian S := by
  refine ⟨fun hw ↦ ⟨fun x y z ↦ ?_⟩, fun _ ↦ isWarp_middleShift_self_of_isAbelian e⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨c, rfl⟩ := hsurj z
  have hwarped := (hw a y c).symm
  simp only [Ternar.middleShift_apply] at hwarped ⊢
  exact hwarped.trans (middleShift_self_br_middleShift e a y c)

/-- In an abelian semiheap `S`, if `φ : S → S` is an involutive warp fixing `e : S`, then
`Ternar.middleShift e e ∘ φ` is also a warp. -/
theorem isWarp_middleShift_comp_of_isAbelian {S : Type*} [Semiheap S] [Semiheap.IsAbelian S]
    {φ : S → S} {e : S} (hφ : IsWarp φ) (hinv : Function.Involutive φ) (he : φ e = e) :
    IsWarp (Ternar.middleShift e e ∘ φ) := by
  intro a b c
  simp only [Function.comp_apply, Ternar.middleShift_apply]
  have hmid : Ternar.br e (φ b) e = φ (Ternar.br e b e) := by
    calc Ternar.br e (φ b) e
      _ = Ternar.br (φ e) (φ b) (φ e) := by rw [he]
      _ = φ (Ternar.br e (φ (φ b)) e) := (hφ e (φ b) e).symm
      _ = φ (Ternar.br e b e) := by rw [hinv b]
  rw [hmid, hφ a (Ternar.br e b e) c, middleShift_self_br_middleShift]
  exact Semiheap.IsAbelian.br_comm _ _ _

end AbelianMiddleShift

/-! ### Section 4: Composition of Warps and Matrix Counterexample -/

section Composition

/-- If `φ` is a warp on a semiheap `S`, `ψ` is a warp on the `φ`-twisted semiheap `S_φ`, and
`ψ ∘ φ = φ ∘ ψ`, then `ψ ∘ φ` is a warp on `S`. -/
theorem IsWarp.comp_of_commute {S : Type*} [Semiheap S] {φ ψ : S → S} (hφ : IsWarp φ)
    (hψ : @IsWarp S hφ.toSemiheap.toTernar ψ) (hcomm : ψ ∘ φ = φ ∘ ψ) : IsWarp (ψ ∘ φ) := by
  intro a b c
  have hcomm_apply : ∀ x : S, ψ (φ x) = φ (ψ x) := congrFun hcomm
  simp only [Function.comp_apply]
  rw [hcomm_apply, hcomm_apply b]
  have hψ' := hψ a b c
  rw [hφ.toSemiheap_br, hφ.toSemiheap_br] at hψ'
  rw [hψ', hφ (ψ a) b (ψ c), ← hcomm_apply a, ← hcomm_apply c]

end Composition

/-- Equips square matrices `Matrix n n α` (with `Fintype n` and `NonUnitalCommSemiring α`) with
a `StarMul` structure given by matrix transpose `A ↦ Aᵀ`. -/
@[expose, instance_reducible]
def matrixTransposeStarMul (n α : Type*) [Fintype n] [NonUnitalCommSemiring α] :
    StarMul (Matrix n n α) where
  star := Matrix.transpose
  star_involutive := Matrix.transpose_transpose
  star_mul := Matrix.transpose_mul

/-- Evaluation of `star` in `matrixTransposeStarMul`. -/
theorem matrixTransposeStarMul_star {n α : Type*} [Fintype n] [NonUnitalCommSemiring α]
    (A : Matrix n n α) :
    @Star.star (Matrix n n α) (matrixTransposeStarMul n α).toStar A = Aᵀ := rfl

private def finTwoU : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => 2
    | _, _ => 0

private def finTwoV : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 2
    | 1, 0 => 1
    | _, _ => 0

/-- In general, a warp `ψ` on a twisted semiheap `S_φ` (with `φ` a warp on `S`) need not yield
a warp `ψ ∘ φ` on `S`: witnessed by left multiplication by `[[1, 0], [0, 2]]` and
`[[0, 2], [1, 0]]` on `Matrix (Fin 2) (Fin 2) ℤ` with the transpose-induced semiheap. -/
theorem exists_isWarp_comp_not_isWarp :
    ∃ (S : Type) (s : Semiheap S) (φ ψ : S → S) (hφ : @IsWarp S s.toTernar φ),
      @IsWarp S (@IsWarp.toSemiheap S s φ hφ).toTernar ψ ∧
        ¬ @IsWarp S s.toTernar (ψ ∘ φ) := by
  let sm : StarMul (Matrix (Fin 2) (Fin 2) ℤ) := matrixTransposeStarMul (Fin 2) ℤ
  let s : Semiheap (Matrix (Fin 2) (Fin 2) ℤ) := @Semiheap.ofStarMul _ _ sm
  let U := finTwoU
  let V := finTwoV
  let φ : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X ↦ U * X
  let ψ : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X ↦ V * X
  have hU : U.transpose = U := by
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
  have hVU : V.transpose * U = U * V := by
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ?_, Fin.forall_fin_two.2 ?_⟩)
    · constructor <;>
        simp [U, V, finTwoU, finTwoV, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
          Function.swap]
    · constructor <;>
        simp [U, V, finTwoU, finTwoV, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
          Function.swap]
  have hbr : ∀ A B C : Matrix (Fin 2) (Fin 2) ℤ,
      @Ternar.br _ s.toTernar A B C = A * B.transpose * C := fun _ _ _ ↦ rfl
  have hφ : @IsWarp _ s.toTernar φ := by
    intro A B C
    simp only [φ, hbr, Matrix.transpose_mul, hU, mul_assoc]
  have hψ : @IsWarp _ (@IsWarp.toSemiheap _ s φ hφ).toTernar ψ := by
    intro A B C
    rw [@IsWarp.toSemiheap_br _ s φ hφ, @IsWarp.toSemiheap_br _ s φ hφ]
    simp only [ψ, φ, hbr, Matrix.transpose_mul, hU, mul_assoc]
    rw [← mul_assoc V.transpose U C, hVU, mul_assoc U V C]
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, s, φ, ψ, hφ, hψ, fun hcomp ↦ ?_⟩
  have h1 := hcomp 1 1 1
  simp only [Function.comp_apply, φ, ψ, hbr, mul_one, one_mul, Matrix.transpose_one,
    Matrix.transpose_mul] at h1
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h1
  simp only [U, V, finTwoU, finTwoV, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h00
  omega

/-! ### Section 5: Inverse of a Bijective Warp -/

section InverseWarp

/-- The inverse of a bijective warp on a ternar `S` is again a warp. -/
theorem IsWarp.symm {S : Type*} [Ternar S] {η : S ≃ S} (hη : IsWarp (η : S → S)) :
    IsWarp (η.symm : S → S) := by
  intro a b c
  calc η.symm (Ternar.br a (η.symm b) c)
    _ = η.symm (Ternar.br (η (η.symm a)) (η.symm b) (η (η.symm c))) := by simp
    _ = η.symm (η (Ternar.br (η.symm a) (η (η.symm b)) (η.symm c))) := by rw [← hη]
    _ = Ternar.br (η.symm a) b (η.symm c) := by simp

/-- If `η : S ≃ S` is a bijective warp on a semiheap `S`, then `η.symm` is a warp on the
`η`-twisted semiheap `hη.toSemiheap`. -/
theorem IsWarp.symm_twist {S : Type*} [Semiheap S] {η : S ≃ S} (hη : IsWarp (η : S → S)) :
    @IsWarp S hη.toSemiheap.toTernar (η.symm : S → S) := by
  intro a b c
  rw [hη.toSemiheap_br, hη.toSemiheap_br, η.apply_symm_apply]
  have hsymm := hη.symm a (η b) c
  simpa only [Equiv.symm_apply_apply] using hsymm

/-- Twisting `hη.toSemiheap` by `η.symm` recovers the original semiheap structure on `S`. -/
theorem IsWarp.twist_symm_eq {S : Type*} [inst : Semiheap S] {η : S ≃ S}
    (hη : IsWarp (η : S → S)) :
    @IsWarp.toSemiheap S hη.toSemiheap (η.symm : S → S) hη.symm_twist = inst :=
  Semiheap.ext fun a b c ↦ by
    rw [@IsWarp.toSemiheap_br S hη.toSemiheap (η.symm : S → S) hη.symm_twist,
      hη.toSemiheap_br, η.apply_symm_apply]

end InverseWarp

/-! ### Section 6: Warp Equivalence and `ℤ` Witness -/

section WarpEquiv

/-- One-step warp relation on semiheap structures over `S`: `WarpStep s₁ s₂` holds when `s₂`
arises by twisting `s₁` via a bijective warp `φ : S ≃ S` of `s₁`. -/
@[expose]
def WarpStep {S : Type*} (s₁ s₂ : Semiheap S) : Prop :=
  ∃ (φ : S ≃ S) (hφ : @IsWarp S s₁.toTernar φ), s₂ = @IsWarp.toSemiheap S s₁ φ hφ

/-- Two semiheap structures on `S` are *warp equivalent* if one is obtained from the other by a
finite sequence of twists by bijective warps (the reflexive-transitive closure of `WarpStep`). -/
@[expose]
def WarpEquiv {S : Type*} : Semiheap S → Semiheap S → Prop :=
  Relation.ReflTransGen WarpStep

/-- Definitional characterization of `WarpEquiv`. -/
theorem warpEquiv_def {S : Type*} (s₁ s₂ : Semiheap S) :
    WarpEquiv s₁ s₂ ↔ Relation.ReflTransGen WarpStep s₁ s₂ := Iff.rfl

/-- `WarpEquiv` is reflexive. -/
@[refl]
theorem warpEquiv_refl {S : Type*} (s : Semiheap S) : WarpEquiv s s :=
  Relation.ReflTransGen.refl

private theorem warpStep_symm {S : Type*} {s₁ s₂ : Semiheap S} (h : WarpStep s₁ s₂) :
    WarpStep s₂ s₁ := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨φ.symm, @IsWarp.symm_twist S s₁ φ hφ, (@IsWarp.twist_symm_eq S s₁ φ hφ).symm⟩

/-- `WarpEquiv` is symmetric. -/
@[symm]
theorem warpEquiv_symm {S : Type*} {s₁ s₂ : Semiheap S} (h : WarpEquiv s₁ s₂) :
    WarpEquiv s₂ s₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.head (warpStep_symm hstep)

/-- `WarpEquiv` is transitive. -/
@[trans]
theorem warpEquiv_trans {S : Type*} {s₁ s₂ s₃ : Semiheap S} (h₁ : WarpEquiv s₁ s₂)
    (h₂ : WarpEquiv s₂ s₃) : WarpEquiv s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `WarpEquiv` is an equivalence relation on `Semiheap S`. -/
theorem equivalence_warpEquiv {S : Type*} : Equivalence (@WarpEquiv S) :=
  ⟨warpEquiv_refl, fun h ↦ warpEquiv_symm h, fun h₁ h₂ ↦ warpEquiv_trans h₁ h₂⟩

/-- Characterization of `WarpEquiv s₁ s₂` as the existence of a finite sequence of
bijective warps `(φᵢ)_{0 ≤ i ≤ n}` with `φ₀ = Equiv.refl S` iteratively twisting `s₁` to `s₂`. -/
theorem warpEquiv_iff_exists_seq {S : Type*} (s₁ s₂ : Semiheap S) :
    WarpEquiv s₁ s₂ ↔
      ∃ (n : ℕ) (chain : Fin (n + 1) → Semiheap S) (φ : Fin (n + 1) → S ≃ S),
        φ 0 = Equiv.refl S ∧ chain 0 = s₁ ∧ chain (Fin.last n) = s₂ ∧
        ∀ i : Fin n, ∃ hφ : @IsWarp S (chain i.castSucc).toTernar (φ i.succ),
          chain i.succ = @IsWarp.toSemiheap S (chain i.castSucc) (φ i.succ) hφ := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨0, fun _ ↦ s₁, fun _ ↦ Equiv.refl S, rfl, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, chain, φ, hφ0, hc0, hclast, hsteps⟩
      rcases hbc with ⟨ψ, hψ, rfl⟩
      let chain' : Fin (n + 2) → Semiheap S :=
        fun i ↦ Fin.lastCases (@IsWarp.toSemiheap S b ψ hψ) chain i
      let φ' : Fin (n + 2) → S ≃ S := fun i ↦ Fin.lastCases ψ φ i
      refine ⟨n + 1, chain', φ', ?_, ?_, ?_, ?_⟩
      · rw [← Fin.castSucc_zero]
        exact (Fin.lastCases_castSucc 0).trans hφ0
      · rw [← Fin.castSucc_zero]
        exact (Fin.lastCases_castSucc 0).trans hc0
      · exact Fin.lastCases_last
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hc1 : chain' (Fin.last n).castSucc = b :=
            (Fin.lastCases_castSucc (Fin.last n)).trans hclast
          have hc2 : chain' (Fin.last n).succ = @IsWarp.toSemiheap S b ψ hψ := by
            dsimp only [chain']
            rw [Fin.succ_last]
            exact Fin.lastCases_last
          have hφs : φ' (Fin.last n).succ = ψ := by
            dsimp only [φ']
            rw [Fin.succ_last]
            exact Fin.lastCases_last
          rw [hc1, hc2, hφs]
          exact ⟨hψ, rfl⟩
        · obtain ⟨hφj, hstepj⟩ := hsteps j
          have hc1 : chain' j.castSucc.castSucc = chain j.castSucc :=
            Fin.lastCases_castSucc j.castSucc
          have hc2 : chain' j.castSucc.succ = chain j.succ := by
            dsimp only [chain']
            rw [Fin.succ_castSucc]
            exact Fin.lastCases_castSucc j.succ
          have hφs : φ' j.castSucc.succ = φ j.succ := by
            dsimp only [φ']
            rw [Fin.succ_castSucc]
            exact Fin.lastCases_castSucc j.succ
          rw [hc1, hc2, hφs]
          exact ⟨hφj, hstepj⟩
  · rintro ⟨n, chain, φ, _, hc0, hclast, hsteps⟩
    have hreach : ∀ k : ℕ, (hk : k ≤ n) →
        WarpEquiv s₁ (chain ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [← hc0]
        exact warpEquiv_refl (chain 0)
      | succ k ih =>
        intro hk
        have hk' : k ≤ n := Nat.le_of_lt hk
        obtain ⟨hφk, hstepk⟩ := hsteps ⟨k, hk⟩
        have hstep : WarpStep (chain ⟨k, Nat.lt_succ_of_le hk'⟩)
            (chain ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
          ⟨φ ⟨k + 1, Nat.lt_succ_of_le hk⟩, hφk, hstepk⟩
        exact (ih hk').tail hstep
    have hfin := hreach n le_rfl
    change WarpEquiv s₁ (chain (Fin.last n)) at hfin
    rwa [hclast] at hfin

end WarpEquiv

/-- On `ℤ`, the abelian heap `(a, b, c) ↦ a - b + c` and the abelian semiheap `(a, b, c) ↦
a + b + c` are warp equivalent via the negation equivalence `Equiv.neg ℤ`. -/
theorem int_subAddHeap_warpEquiv_addSemiheap :
    WarpEquiv Int.subAddHeap.toSemiheap Int.addSemiheap := by
  have hφ : @IsWarp ℤ Int.subAddHeap.toSemiheap.toTernar (Equiv.neg ℤ) := by
    intro a b c
    change -(Int.subAddHeap.br a (-b) c) = Int.subAddHeap.br (-a) b (-c)
    rw [Int.subAddHeap_br, Int.subAddHeap_br]
    omega
  refine Relation.ReflTransGen.single ⟨Equiv.neg ℤ, hφ, Semiheap.ext fun a b c ↦ ?_⟩
  rw [@IsWarp.toSemiheap_br ℤ Int.subAddHeap.toSemiheap (Equiv.neg ℤ) hφ]
  change Int.addSemiheap.br a b c = Int.subAddHeap.br a (-b) c
  rw [Int.addSemiheap_br, Int.subAddHeap_br]
  omega

end Papers.arxiv_2209_07203
