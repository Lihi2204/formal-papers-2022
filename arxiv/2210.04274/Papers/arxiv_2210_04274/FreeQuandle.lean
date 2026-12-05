module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Kadantsev, Aleksandra Shutova, "On
   Schreier varieties of racks", arXiv:2210.04274 (arXiv:2210.04274v1),
   https://arxiv.org/abs/2210.04274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04274.Defs

import Mathlib.Tactic.Group

/-!
# Joyce's Free Quandle, Canonical Rack-to-Quandle Projection, and Fibers

Formalization of Joyce's free quandle $\mathrm{FQ}(X)$ as the union of conjugacy classes of
generators in $F(X)$, the canonical surjective rack homomorphism $f : \mathrm{FR}(X) \to
\mathrm{FQ}(X)$ sending $(x, w) \mapsto w^{-1} x w$, disjointness of generator conjugacy classes and
generator centralizers in $F(X)$, the fiber characterization $f(r_1) = f(r_2) \iff \exists n \in
\mathbb{Z},\; r_1 = r_2^n$, the universal property of $\mathrm{FQ}(X)$, and `IsFreeQuandle` from
Georgii Kadantsev and Aleksandra Shutova, *On Schreier varieties of racks* (`arXiv:2210.04274v1`),
formalized under standard Lean axioms.

## Main declarations
- `IsConjOfGenerator`, `FreeQuandle`, `FreeQuandle.instQuandle`, `FreeQuandle.toRightConj`,
  `FreeQuandle.of`: Joyce's free quandle $\mathrm{FQ}(X)$ of generator conjugates in `FreeGroup X`.
- `toFreeQuandle`, `toFreeQuandle_surjective`, `genExpSum`, `zpow_of_injective`,
  `conj_of_eq_conj_of_imp_eq`, `comm_of_iff_mem_zpowers`, `toFreeQuandle_eq_iff`,
  `toFreeQuandle_eq_iff_exists_selfApplyZPow`, `FreeRack.selfApplyZPow_right_injective`:
  canonical rack projection, free-group conjugacy/centralizer lemmas, and fiber characterization.
- `FreeQuandle.lift`, `FreeQuandle.existsUnique_hom`, `FreeQuandleBasis`, `IsFreeQuandle`,
  `isFreeQuandle_iff_exists_universal`, `FreeQuandle.infinite_of_nontrivial`,
  `not_isFreeQuandle_dihedral_three`: universal property, freeness, and sharpness witness.

## Source correspondence
`main.tex` (`arXiv:2210.04274v1`):
- *Algebraic representation of racks and quandles* (lines 110–113): `IsConjOfGenerator`,
  `FreeQuandle`, `FreeQuandle.instQuandle`, `FreeQuandle.lift`, `FreeQuandle.existsUnique_hom`,
  `IsFreeQuandle`, `isFreeQuandle_iff_exists_universal`.
- *Proof* (lines 120–121, 128–132, 161–162): `toFreeQuandle`, `conj_of_eq_conj_of_imp_eq`,
  `comm_of_iff_mem_zpowers`, `toFreeQuandle_eq_iff`, `toFreeQuandle_eq_iff_exists_selfApplyZPow`,
  `FreeRack.selfApplyZPow_right_injective`.
-/

public section
open scoped Quandles
universe u v
namespace Papers.arxiv_2210_04274

/-! ### 1. Joyce's Free Quandle and Canonical Projection from `FreeRack` -/

/-- Predicate asserting that `g : FreeGroup X` is conjugate to some generator `FreeGroup.of x`. -/
def IsConjOfGenerator {X : Type u} (g : FreeGroup X) : Prop :=
  ∃ (x : X) (w : FreeGroup X), g = w⁻¹ * FreeGroup.of x * w

theorem isConjOfGenerator_def {X : Type u} (g : FreeGroup X) :
    IsConjOfGenerator g = (∃ (x : X) (w : FreeGroup X), g = w⁻¹ * FreeGroup.of x * w) := by rfl

@[simp, grind =] theorem isConjOfGenerator_iff {X : Type u} {g : FreeGroup X} :
    IsConjOfGenerator g ↔ ∃ (x : X) (w : FreeGroup X), g = w⁻¹ * FreeGroup.of x * w := Iff.rfl

/-- Every generator `FreeGroup.of x` satisfies `IsConjOfGenerator`. -/
theorem IsConjOfGenerator.of {X : Type u} (x : X) : IsConjOfGenerator (FreeGroup.of x) :=
  ⟨x, 1, by simp⟩

/-- Closure of `IsConjOfGenerator` under right conjugation $v^{-1} g v$. -/
theorem IsConjOfGenerator.conj {X : Type u} {g : FreeGroup X} (hg : IsConjOfGenerator g)
    (v : FreeGroup X) : IsConjOfGenerator (v⁻¹ * g * v) :=
  let ⟨x, w, hw⟩ := hg; ⟨x, w * v, by rw [hw]; group⟩

/-- Closure of `IsConjOfGenerator` under inverse right conjugation $v g v^{-1}$. -/
theorem IsConjOfGenerator.conj_inv {X : Type u} {g : FreeGroup X} (hg : IsConjOfGenerator g)
    (v : FreeGroup X) : IsConjOfGenerator (v * g * v⁻¹) := by simpa using hg.conj v⁻¹

/-- Joyce's free quandle $\mathrm{FQ}(X)$ on `X` of generator conjugates in `FreeGroup X`. -/
@[ext] structure FreeQuandle (X : Type u) : Type u where
  /-- Underlying group element in `FreeGroup X`. -/
  val : FreeGroup X
  /-- Witness that `val` is conjugate to some generator `FreeGroup.of x`. -/
  isConj : IsConjOfGenerator val

namespace FreeQuandle
/-- Right-conjugation quandle structure on `FreeQuandle X`. -/
instance instQuandle (X : Type u) : Quandle (FreeQuandle X) where
  act y x := ⟨y.val⁻¹ * x.val * y.val, x.isConj.conj y.val⟩
  self_distrib := by intro x y z; exact FreeQuandle.ext (by group)
  invAct y x := ⟨y.val * x.val * y.val⁻¹, x.isConj.conj_inv y.val⟩
  left_inv x y := FreeQuandle.ext (by group); right_inv x y := FreeQuandle.ext (by group)
  fix := by intro x; exact FreeQuandle.ext (by group)

@[simp, grind =] theorem val_act {X : Type u} (y x : FreeQuandle X) :
    (y ◃ x).val = y.val⁻¹ * x.val * y.val := by rfl
@[simp, grind =] theorem val_invAct {X : Type u} (y x : FreeQuandle X) :
    (y ◃⁻¹ x).val = y.val * x.val * y.val⁻¹ := by rfl
@[simp, grind =] theorem val_rightAct {X : Type u} (x y : FreeQuandle X) :
    (rightAct x y).val = y.val⁻¹ * x.val * y.val := by rw [rightAct_def, val_act]
@[simp, grind =] theorem val_rightInvAct {X : Type u} (x y : FreeQuandle X) :
    (rightInvAct x y).val = y.val * x.val * y.val⁻¹ := by rw [rightInvAct_def, val_invAct]

/-- Canonical injective quandle homomorphism `FreeQuandle X →◃ RightConj (FreeGroup X)`. -/
def toRightConj {X : Type u} : FreeQuandle X →◃ RightConj (FreeGroup X) := ⟨fun q ↦ ⟨q.val⟩, rfl⟩
@[simp, grind =] theorem val_toRightConj {X : Type u} (q : FreeQuandle X) :
    (toRightConj q).val = q.val := by rfl

/-- `FreeQuandle.toRightConj` is injective. -/
theorem toRightConj_injective {X : Type u} : Function.Injective (toRightConj (X := X)) :=
  fun _ _ h ↦ FreeQuandle.ext (congrArg RightConj.val h)

/-- Canonical embedding of generators `X → FreeQuandle X`. -/
def of {X : Type u} (x : X) : FreeQuandle X := ⟨FreeGroup.of x, IsConjOfGenerator.of x⟩
theorem of_def {X : Type u} (x : X) : of x = ⟨FreeGroup.of x, IsConjOfGenerator.of x⟩ := by rfl
@[simp, grind =] theorem val_of {X : Type u} (x : X) : (of x).val = FreeGroup.of x := by rfl

/-- The canonical generator map `FreeQuandle.of` is injective. -/
theorem of_injective {X : Type u} : Function.Injective (of (X := X)) :=
  fun _ _ h ↦ FreeGroup.of_injective (congrArg val h)
end FreeQuandle

/-- Canonical surjective rack homomorphism `f : FreeRack X →◃ FreeQuandle X`. -/
def toFreeQuandle {X : Type u} : FreeRack X →◃ FreeQuandle X where
  toFun r := ⟨r.word⁻¹ * FreeGroup.of r.gen * r.word, r.gen, r.word, rfl⟩
  map_act' := by
    intro y x; refine FreeQuandle.ext ?_
    rw [FreeRack.gen_act, FreeRack.word_act, FreeQuandle.val_act]; group

@[simp, grind =] theorem val_toFreeQuandle {X : Type u} (r : FreeRack X) :
    (toFreeQuandle r).val = r.word⁻¹ * FreeGroup.of r.gen * r.word := by rfl
@[simp, grind =] theorem toFreeQuandle_of {X : Type u} (x : X) :
    toFreeQuandle (FreeRack.of x) = FreeQuandle.of x := by ext; simp

/-- The canonical projection `toFreeQuandle : FreeRack X →◃ FreeQuandle X` is surjective. -/
theorem toFreeQuandle_surjective {X : Type u} : Function.Surjective (toFreeQuandle (X := X)) :=
  fun q ↦ let ⟨x, w, hw⟩ := q.isConj; ⟨⟨x, w⟩, FreeQuandle.ext hw.symm⟩

/-! ### 2. Generator Conjugacy Separation, Centralizers, and Fiber Characterization -/

/-- Exponent-sum group homomorphism `FreeGroup X →* Multiplicative ℤ` for a generator `x : X`. -/
noncomputable def genExpSum {X : Type*} (x : X) : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun y ↦ @ite _ (y = x) (Classical.propDecidable (y = x)) (Multiplicative.ofAdd 1) 1

@[simp] theorem genExpSum_of_self {X : Type*} (x : X) :
    genExpSum x (FreeGroup.of x) = Multiplicative.ofAdd 1 := by
  classical simp [genExpSum]

/-- Exponent sum of `x` on a distinct generator `y ≠ x` is trivial. -/
theorem genExpSum_of_ne {X : Type*} {x y : X} (hyx : y ≠ x) :
    genExpSum x (FreeGroup.of y) = 1 := by
  classical simp [genExpSum, hyx]

@[simp] theorem genExpSum_of_zpow_self {X : Type*} (x : X) (n : ℤ) :
    genExpSum x (FreeGroup.of x ^ n) = Multiplicative.ofAdd n :=
  Multiplicative.toAdd.injective <| by
    rw [map_zpow, genExpSum_of_self, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, toAdd_ofAdd]

/-- Integer powers `n ↦ (FreeGroup.of x) ^ n` of any generator in `FreeGroup X` are injective. -/
theorem zpow_of_injective {X : Type*} (x : X) :
    Function.Injective (fun n : ℤ ↦ (FreeGroup.of x) ^ n) := by
  intro m n h; simpa using congrArg (fun g ↦ Multiplicative.toAdd (genExpSum x g)) h

/-- Distinct generators of `FreeGroup X` lie in disjoint conjugacy classes. -/
theorem conj_of_eq_conj_of_imp_eq {X : Type*} {x y : X} {w₁ w₂ : FreeGroup X}
    (h : w₁⁻¹ * FreeGroup.of x * w₁ = w₂⁻¹ * FreeGroup.of y * w₂) : x = y := by
  have hconj : ∀ (u a : FreeGroup X), genExpSum x (u⁻¹ * a * u) = genExpSum x a := fun u a ↦ by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have heq := congrArg (genExpSum x) h; rw [hconj, hconj, genExpSum_of_self] at heq
  by_contra hxy; rw [genExpSum_of_ne (Ne.symm hxy)] at heq
  exact one_ne_zero (Multiplicative.ofAdd.injective heq)

private theorem list_eq_replicate_of_cons_eq_append {α : Type*} (a : α) :
    ∀ (L : List α), a :: L = L ++ [a] → L = List.replicate L.length a
  | [], _ => rfl
  | _ :: tl, h => by
    obtain ⟨rfl, htl⟩ := List.cons.inj h; rw [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons a) (list_eq_replicate_of_cons_eq_append a tl htl)

private theorem exists_zpow_of_comm_of_aux {X : Type*} [DecidableEq X] (x : X) :
    ∀ (n : ℕ) (g : FreeGroup X), g.toWord.length ≤ n →
      g * FreeGroup.of x = FreeGroup.of x * g → ∃ k : ℤ, g = (FreeGroup.of x) ^ k
  | 0, g, hlen, _ =>
    ⟨0, by simpa using FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega))⟩
  | n + 1, g, hlen, hcomm => by
    by_cases hnil : g.toWord = []
    · exact ⟨0, by simpa using FreeGroup.toWord_eq_nil_iff.mp hnil⟩
    have hpos : 0 < g.toWord.length := List.length_pos_of_ne_nil hnil
    by_cases hhead : g.toWord.head? = some (x, false)
    · let g' : FreeGroup X := FreeGroup.of x * g
      have hg'word : g'.toWord = g.toWord.tail := by
        have hmul := FreeGroup.toWord_mk_mul_eq x true g
        rw [Bool.not_true] at hmul; change g'.toWord = _ at hmul
        simpa only [hhead, ↓reduceIte] using hmul
      have hg'len : g'.toWord.length ≤ n := by rw [hg'word, List.length_tail]; omega
      have hg'comm : g' * FreeGroup.of x = FreeGroup.of x * g' := by
        dsimp [g']; rw [mul_assoc, hcomm, ← mul_assoc]
      obtain ⟨m, hm⟩ := exists_zpow_of_comm_of_aux x n g' hg'len hg'comm
      have hg : g = (FreeGroup.of x)⁻¹ * g' := by simp [g']
      exact ⟨m - 1, by rw [hg, hm, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub]⟩
    · have hlhs : (FreeGroup.of x * g).toWord = (x, true) :: g.toWord := by
        have hmul := FreeGroup.toWord_mk_mul_eq x true g
        rw [Bool.not_true] at hmul; change (FreeGroup.of x * g).toWord = _ at hmul
        simpa only [hhead, ↓reduceIte] using hmul
      have hrhs_raw := FreeGroup.toWord_mul_mk_eq x true g
      rw [Bool.not_true] at hrhs_raw; change (g * FreeGroup.of x).toWord = _ at hrhs_raw
      have hlast : g.toWord.getLast? ≠ some (x, false) := fun hlast_eq ↦ by
        have hlen_eq : (g * FreeGroup.of x).toWord.length = (FreeGroup.of x * g).toWord.length :=
          congrArg (fun w ↦ w.toWord.length) hcomm
        rw [hrhs_raw, hlhs] at hlen_eq
        simp only [hlast_eq, ↓reduceIte, List.length_dropLast, List.length_cons] at hlen_eq; omega
      have hrhs : (g * FreeGroup.of x).toWord = g.toWord ++ [(x, true)] := by
        simpa only [hlast, ↓reduceIte, List.concat_eq_append] using hrhs_raw
      have hrep := list_eq_replicate_of_cons_eq_append (x, true) g.toWord
        (by rw [← hlhs, ← hcomm, hrhs])
      exact ⟨(g.toWord.length : ℤ), FreeGroup.toWord_injective
        (by rw [zpow_natCast, FreeGroup.toWord_of_pow]; exact hrep)⟩

/-- Centralizer of a generator in `FreeGroup X`: `g` commutes with `FreeGroup.of x` iff `g` is an
integer power of `FreeGroup.of x`. -/
theorem comm_of_iff_mem_zpowers {X : Type*} (x : X) (g : FreeGroup X) :
    g * FreeGroup.of x = FreeGroup.of x * g ↔ ∃ n : ℤ, g = (FreeGroup.of x) ^ n := by
  classical
  refine ⟨exists_zpow_of_comm_of_aux x g.toWord.length g le_rfl, ?_⟩
  rintro ⟨n, rfl⟩; rw [← zpow_add_one, ← zpow_one_add, add_comm]

/-- Fiber characterization of `toFreeQuandle`: `toFreeQuandle r₁ = toFreeQuandle r₂` iff
`r₁.gen = r₂.gen` and `r₁.word = (FreeGroup.of r₁.gen) ^ n * r₂.word` for some `n : ℤ`. -/
theorem toFreeQuandle_eq_iff {X : Type u} (r₁ r₂ : FreeRack X) :
    toFreeQuandle r₁ = toFreeQuandle r₂ ↔
      r₁.gen = r₂.gen ∧ ∃ n : ℤ, r₁.word = (FreeGroup.of r₁.gen) ^ n * r₂.word := by
  rw [FreeQuandle.ext_iff, val_toFreeQuandle, val_toFreeQuandle]; refine ⟨fun h ↦ ?_, ?_⟩
  · have hgen : r₁.gen = r₂.gen := conj_of_eq_conj_of_imp_eq h; rw [← hgen] at h
    have hcomm : (r₁.word * r₂.word⁻¹) * FreeGroup.of r₁.gen =
        FreeGroup.of r₁.gen * (r₁.word * r₂.word⁻¹) := by
      have h1 : (r₁.word * r₂.word⁻¹) * FreeGroup.of r₁.gen =
          r₁.word * (r₂.word⁻¹ * FreeGroup.of r₁.gen * r₂.word) * r₂.word⁻¹ := by group
      rw [h1, ← h]; group
    obtain ⟨n, hn⟩ := (comm_of_iff_mem_zpowers r₁.gen (r₁.word * r₂.word⁻¹)).mp hcomm
    exact ⟨hgen, n, eq_mul_of_mul_inv_eq hn⟩
  · rintro ⟨hgen, n, hword⟩; have hcomm := (comm_of_iff_mem_zpowers r₁.gen _).mpr ⟨n, rfl⟩
    rw [hword, ← hgen]
    have h1 : (FreeGroup.of r₁.gen ^ n * r₂.word)⁻¹ * FreeGroup.of r₁.gen *
        (FreeGroup.of r₁.gen ^ n * r₂.word) = r₂.word⁻¹ * (FreeGroup.of r₁.gen ^ n)⁻¹ *
        (FreeGroup.of r₁.gen * FreeGroup.of r₁.gen ^ n) * r₂.word := by group
    rw [h1, ← hcomm]; group

/-- `toFreeQuandle` annihilates integer self-powers `selfApplyZPow`. -/
@[grind =] theorem toFreeQuandle_selfApplyZPow {X : Type u} (r : FreeRack X) (n : ℤ) :
    toFreeQuandle (selfApplyZPow r n) = toFreeQuandle r := by
  rw [ShelfHom.map_selfApplyZPow, Quandle.selfApplyZPow_eq]

/-- Fiber characterization of `toFreeQuandle` via `selfApplyZPow`. -/
theorem toFreeQuandle_eq_iff_exists_selfApplyZPow {X : Type u} (r₁ r₂ : FreeRack X) :
    toFreeQuandle r₁ = toFreeQuandle r₂ ↔ ∃ n : ℤ, r₁ = selfApplyZPow r₂ n := by
  rw [toFreeQuandle_eq_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hgen, n, hword⟩; rcases r₁ with ⟨a₁, u₁⟩; rcases r₂ with ⟨a₂, u₂⟩
    dsimp at hgen hword; subst hgen; exact ⟨n, by rw [FreeRack.selfApplyZPow_mk, hword]⟩
  · rintro ⟨n, rfl⟩; rcases r₂ with ⟨a, u⟩; rw [FreeRack.selfApplyZPow_mk]; exact ⟨rfl, n, rfl⟩

/-- Integer self-powers `n ↦ selfApplyZPow r n` are injective for every `r : FreeRack X`. -/
theorem FreeRack.selfApplyZPow_right_injective {X : Type u} (r : FreeRack X) :
    Function.Injective (fun n : ℤ ↦ selfApplyZPow r n) := by
  rcases r with ⟨a, u⟩; intro m n h; dsimp only at h
  rw [FreeRack.selfApplyZPow_mk, FreeRack.selfApplyZPow_mk, FreeRack.mk.injEq] at h
  exact zpow_of_injective a (mul_right_cancel h.2)

/-! ### 3. Universal Property of `FreeQuandle`, `IsFreeQuandle`, and Sharpness -/

namespace FreeQuandle
/-- Every rack homomorphism from `FreeRack X` into a quandle is constant on `toFreeQuandle`-fibers.
-/
theorem apply_eq_of_toFreeQuandle_eq {X : Type*} {Q : Type*} [Quandle Q] (F : FreeRack X →◃ Q)
    {r₁ r₂ : FreeRack X} (h : toFreeQuandle r₁ = toFreeQuandle r₂) : F r₁ = F r₂ := by
  obtain ⟨n, rfl⟩ := (toFreeQuandle_eq_iff_exists_selfApplyZPow r₁ r₂).mp h
  rw [ShelfHom.map_selfApplyZPow, Quandle.selfApplyZPow_eq]

/-- Universal lift equivalence `(X → Q) ≃ (FreeQuandle X →◃ Q)` for `FreeQuandle X`. -/
noncomputable def lift {X : Type*} {Q : Type*} [Quandle Q] : (X → Q) ≃ (FreeQuandle X →◃ Q) where
  toFun ρ :=
    let s : FreeQuandle X → FreeRack X := Function.surjInv toFreeQuandle_surjective
    { toFun := fun q ↦ FreeRack.lift ρ (s q)
      map_act' := fun {q₁ q₂} ↦ by
        have hs := Function.surjInv_eq (@toFreeQuandle_surjective X)
        have hact : toFreeQuandle (s (q₁ ◃ q₂)) = toFreeQuandle (s q₁ ◃ s q₂) := by
          rw [hs (q₁ ◃ q₂), toFreeQuandle.map_act, hs q₁, hs q₂]
        rw [apply_eq_of_toFreeQuandle_eq (FreeRack.lift ρ) hact, (FreeRack.lift ρ).map_act] }
  invFun f := f ∘ of
  left_inv ρ := funext fun x ↦ by
    let s : FreeQuandle X → FreeRack X := Function.surjInv toFreeQuandle_surjective
    have hs : toFreeQuandle (s (of x)) = toFreeQuandle (FreeRack.of x) := by
      rw [Function.surjInv_eq toFreeQuandle_surjective, toFreeQuandle_of]
    change FreeRack.lift ρ (s (of x)) = ρ x
    rw [apply_eq_of_toFreeQuandle_eq (FreeRack.lift ρ) hs, FreeRack.lift_of]
  right_inv f := by
    let s : FreeQuandle X → FreeRack X := Function.surjInv toFreeQuandle_surjective
    have hhom : FreeRack.lift (f ∘ of) = f.comp toFreeQuandle := FreeRack.hom_ext fun x ↦ by simp
    ext q; change FreeRack.lift (f ∘ of) (s q) = f q
    rw [hhom, ShelfHom.comp_apply, Function.surjInv_eq toFreeQuandle_surjective]

@[simp, grind =] theorem lift_of {X : Type*} {Q : Type*} [Quandle Q] (ρ : X → Q) (x : X) :
    lift ρ (of x) = ρ x := congr_fun (lift.symm_apply_apply ρ) x
@[simp, grind =] theorem lift_symm_apply {X : Type*} {Q : Type*} [Quandle Q]
    (f : FreeQuandle X →◃ Q) (x : X) : lift.symm f x = f (of x) := by rfl

/-- Two quandle homomorphisms out of `FreeQuandle X` are equal if they agree on `FreeQuandle.of`. -/
@[ext] theorem hom_ext {X : Type*} {Q : Type*} [Quandle Q] {f₁ f₂ : FreeQuandle X →◃ Q}
    (h : ∀ x : X, f₁ (of x) = f₂ (of x)) : f₁ = f₂ := lift.symm.injective (funext h)

@[simp, grind =] theorem lift_toFreeQuandle {X : Type*} {Q : Type*} [Quandle Q] (ρ : X → Q)
    (r : FreeRack X) : lift ρ (toFreeQuandle r) = FreeRack.lift ρ r :=
  DFunLike.congr_fun (FreeRack.hom_ext fun x ↦ by simp : (lift ρ).comp toFreeQuandle = _) r

/-- Universal property of `FreeQuandle X`: every `ρ : X → Q` extends uniquely. -/
theorem existsUnique_hom {X : Type*} {Q : Type*} [Quandle Q] (ρ : X → Q) :
    ∃! f : FreeQuandle X →◃ Q, f ∘ of = ρ := lift.symm.bijective.existsUnique ρ

/-- Functoriality of `FreeQuandle` along `f : X → Y`. -/
def map {X Y : Type*} (f : X → Y) : FreeQuandle X →◃ FreeQuandle Y :=
  ⟨fun q ↦ ⟨FreeGroup.map f q.val,
    let ⟨x, w, hw⟩ := q.isConj; ⟨f x, FreeGroup.map f w, by simp [hw]⟩⟩, by intro y x; ext; simp⟩

@[simp, grind =] theorem val_map {X Y : Type*} (f : X → Y) (q : FreeQuandle X) :
    (map f q).val = FreeGroup.map f q.val := by rfl
@[simp, grind =] theorem map_of {X Y : Type*} (f : X → Y) (x : X) : map f (of x) = of (f x) := by
  ext; simp

/-- Functorial quandle isomorphism `FreeQuandle X ≃◃ FreeQuandle Y` induced by `e : X ≃ Y`. -/
def congr {X Y : Type*} (e : X ≃ Y) : FreeQuandle X ≃◃ FreeQuandle Y where
  toFun := map e; invFun := map e.symm; map_act' := (map e).map_act
  left_inv q := FreeQuandle.ext (by
    change FreeGroup.map e.symm (FreeGroup.map e q.val) = q.val
    rw [FreeGroup.map.comp, Equiv.symm_comp_self, FreeGroup.map.id])
  right_inv q := FreeQuandle.ext (by
    change FreeGroup.map e (FreeGroup.map e.symm q.val) = q.val
    rw [FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id])

@[simp, grind =] theorem congr_apply {X Y : Type*} (e : X ≃ Y) (q : FreeQuandle X) :
    congr e q = map e q := by rfl
@[simp, grind =] theorem congr_symm {X Y : Type*} (e : X ≃ Y) : (congr e).symm = congr e.symm :=
  by rfl

/-- Whenever `X` has at least two distinct elements, `FreeQuandle X` is infinite. -/
theorem infinite_of_nontrivial {X : Type u} [Nontrivial X] : Infinite (FreeQuandle X) := by
  obtain ⟨x₁, x₂, hx⟩ := exists_pair_ne X
  refine Infinite.of_injective (fun n : ℕ ↦ toFreeQuandle ⟨x₂, FreeGroup.of x₁ ^ (n : ℤ)⟩)
    fun m n hmn ↦ ?_
  obtain ⟨_, k, hk⟩ := (toFreeQuandle_eq_iff _ _).mp hmn
  dsimp only at hk
  have hexp := congrArg (genExpSum x₂) hk
  rw [map_zpow, genExpSum_of_ne hx, one_zpow, map_mul, genExpSum_of_zpow_self, map_zpow,
    genExpSum_of_ne hx, one_zpow, mul_one, ← ofAdd_zero] at hexp
  have hk0 : k = 0 := (Multiplicative.ofAdd.injective hexp).symm
  subst hk0; rw [zpow_zero, one_mul] at hk
  exact Int.ofNat.inj (zpow_of_injective x₁ hk)
end FreeQuandle

/-- A free quandle basis of `Q` indexed by `ι`, given by `Q ≃◃ FreeQuandle ι`. -/
structure FreeQuandleBasis (ι : Type*) (Q : Type*) [Quandle Q] where
  /-- Constructs a `FreeQuandleBasis` from a quandle isomorphism `Q ≃◃ FreeQuandle ι`. -/
  ofRepr ::
  /-- Underlying quandle isomorphism `Q ≃◃ FreeQuandle ι`. -/
  repr : Q ≃◃ FreeQuandle ι

/-- Typeclass asserting that a quandle `Q : Type u` admits a `FreeQuandleBasis` in `Type u`. -/
class IsFreeQuandle (Q : Type u) [Quandle Q] : Prop where
  /-- Existence of a free quandle basis of `Q` indexed in `Type u`. -/
  nonempty_basis : ∃ (ι : Type u), Nonempty (FreeQuandleBasis ι Q)

namespace FreeQuandleBasis
section BasisAPI
variable {ι ι' Q Q' : Type*} [Quandle Q] [Quandle Q']

/-- Coercion of a `FreeQuandleBasis ι Q` to its generator embedding `ι → Q`. -/
instance instFunLike : FunLike (FreeQuandleBasis ι Q) ι Q where
  coe b i := b.repr.symm (FreeQuandle.of i)
  coe_injective := by
    rintro ⟨b⟩ ⟨b'⟩ hbb'
    have hhom : b.symm.toShelfHom = b'.symm.toShelfHom := FreeQuandle.hom_ext (congr_fun hbb')
    have hsymm : b.symm = b'.symm := ShelfEquiv.ext fun x ↦ DFunLike.congr_fun hhom x
    rw [ofRepr.injEq, ← ShelfEquiv.symm_symm b, ← ShelfEquiv.symm_symm b', hsymm]

@[simp, grind =] theorem repr_apply_coe (b : FreeQuandleBasis ι Q) (i : ι) :
    b.repr (b i) = FreeQuandle.of i := b.repr.apply_symm_apply (FreeQuandle.of i)

/-- Canonical basis of `FreeQuandle X` indexed by `X`. -/
def ofFreeQuandle (X : Type*) : FreeQuandleBasis X (FreeQuandle X) :=
  ofRepr (.refl (FreeQuandle X))
@[simp, grind =] theorem ofFreeQuandle_apply {X : Type*} (x : X) :
    ofFreeQuandle X x = FreeQuandle.of x := by rfl

/-- Reindexes a `FreeQuandleBasis` along `e : ι ≃ ι'`. -/
protected def reindex (b : FreeQuandleBasis ι Q) (e : ι ≃ ι') : FreeQuandleBasis ι' Q :=
  ofRepr (b.repr.trans (FreeQuandle.congr e))
@[simp, grind =] theorem reindex_apply (b : FreeQuandleBasis ι Q) (e : ι ≃ ι') (i' : ι') :
    b.reindex e i' = b (e.symm i') := by rfl

/-- Transports a `FreeQuandleBasis` along `e : Q ≃◃ Q'`. -/
protected def map (b : FreeQuandleBasis ι Q) (e : Q ≃◃ Q') : FreeQuandleBasis ι Q' :=
  ofRepr (e.symm.trans b.repr)
@[simp, grind =] theorem map_apply (b : FreeQuandleBasis ι Q) (e : Q ≃◃ Q') (i : ι) :
    b.map e i = e (b i) := by rfl

/-- Every `FreeQuandleBasis` is injective. -/
protected theorem injective (b : FreeQuandleBasis ι Q) : Function.Injective b :=
  b.repr.symm.injective.comp FreeQuandle.of_injective

/-- Universal lift equivalence `(ι → T) ≃ (Q →◃ T)` associated to `b : FreeQuandleBasis ι Q`. -/
noncomputable def lift (b : FreeQuandleBasis ι Q) {T : Type*} [Quandle T] : (ι → T) ≃ (Q →◃ T) :=
  FreeQuandle.lift.trans ⟨fun f ↦ f.comp b.repr.toShelfHom, fun f ↦ f.comp b.repr.symm.toShelfHom,
    fun f ↦ by ext q; simp, fun f ↦ by ext q; simp⟩

@[simp, grind =] theorem lift_apply_coe (b : FreeQuandleBasis ι Q) {T : Type*} [Quandle T]
    (ρ : ι → T) (i : ι) : b.lift ρ (b i) = ρ i := by simp [lift]
@[simp, grind =] theorem lift_symm_apply (b : FreeQuandleBasis ι Q) {T : Type*} [Quandle T]
    (f : Q →◃ T) (i : ι) : b.lift.symm f i = f (b i) := by rfl
end BasisAPI

/-- Constructs a `FreeQuandleBasis X Q` from the universal property in `Type u`. -/
noncomputable def ofUniqueLift {Q : Type u} [Quandle Q] (X : Type u) (φ : X → Q)
    (h : ∀ {T : Type u} [Quandle T] (ρ : X → T), ∃! f : Q →◃ T, f ∘ φ = ρ) : FreeQuandleBasis X Q :=
  let g : Q →◃ FreeQuandle X := (h FreeQuandle.of).choose
  let f : FreeQuandle X →◃ Q := FreeQuandle.lift φ
  ofRepr { toFun := g, invFun := f, map_act' := g.map_act
           left_inv := fun q ↦ by
             have hg : ∀ x, g (φ x) = FreeQuandle.of x := congr_fun (h FreeQuandle.of).choose_spec.1
             have hu := (h φ).choose_spec.2
             have hc : (f.comp g : Q →◃ Q) ∘ φ = φ := funext fun x ↦ by
               change f (g (φ x)) = φ x; rw [hg x, FreeQuandle.lift_of]
             exact DFunLike.congr_fun ((hu (f.comp g) hc).trans (hu (.id Q) rfl).symm) q
           right_inv := fun w ↦ by
             have hg : ∀ x, g (φ x) = FreeQuandle.of x := congr_fun (h FreeQuandle.of).choose_spec.1
             have hgf : g.comp f = .id (FreeQuandle X) := FreeQuandle.hom_ext fun x ↦ by
               change g (f (FreeQuandle.of x)) = FreeQuandle.of x; rw [FreeQuandle.lift_of, hg x]
             exact DFunLike.congr_fun hgf w }

/-- Any quandle admitting a `FreeQuandleBasis` (over any universe) satisfies `IsFreeQuandle`. -/
theorem isFreeQuandle {ι : Type*} {Q : Type u} [Quandle Q] (b : FreeQuandleBasis ι Q) :
    IsFreeQuandle Q := ⟨Set.range b, ⟨b.reindex (Equiv.ofInjective b b.injective)⟩⟩
end FreeQuandleBasis

/-- Every `FreeQuandle X` is a free quandle. -/
instance FreeQuandle.instIsFreeQuandle (X : Type u) : IsFreeQuandle (FreeQuandle X) :=
  (FreeQuandleBasis.ofFreeQuandle X).isFreeQuandle

/-- Freeness of quandles is preserved across quandle isomorphisms. -/
theorem IsFreeQuandle.ofShelfEquiv {Q₁ : Type*} {Q₂ : Type u} [Quandle Q₁] [Quandle Q₂]
    [IsFreeQuandle Q₁] (e : Q₁ ≃◃ Q₂) : IsFreeQuandle Q₂ :=
  let ⟨_, ⟨b⟩⟩ := IsFreeQuandle.nonempty_basis (Q := Q₁); (b.map e).isFreeQuandle

/-- Universal-property characterization of `IsFreeQuandle`. -/
theorem isFreeQuandle_iff_exists_universal {Q : Type u} [Quandle Q] :
    IsFreeQuandle Q ↔ ∃ (X : Type u) (φ : X → Q), Function.Injective φ ∧
      ∀ {T : Type u} [Quandle T] (ρ : X → T), ∃! f : Q →◃ T, f ∘ φ = ρ :=
  ⟨fun ⟨X, ⟨b⟩⟩ ↦ ⟨X, b, b.injective, fun ρ ↦ b.lift.symm.bijective.existsUnique ρ⟩,
    fun ⟨X, φ, _, h⟩ ↦ (FreeQuandleBasis.ofUniqueLift X φ @h).isFreeQuandle⟩

private theorem conj_of_subsingleton {X : Type u} [Subsingleton X] (x : X) (w : FreeGroup X) :
    w⁻¹ * FreeGroup.of x * w = FreeGroup.of x := by
  refine FreeGroup.induction_on w (by group) (fun y ↦ ?_) (fun y _ ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · rw [Subsingleton.elim y x]; group
  · rw [Subsingleton.elim y x]; group
  · calc (u * v)⁻¹ * FreeGroup.of x * (u * v)
        = v⁻¹ * (u⁻¹ * FreeGroup.of x * u) * v := by group
      _ = FreeGroup.of x := by rw [ihu, ihv]

private theorem subsingleton_freeQuandle_of_subsingleton {X : Type u} [Subsingleton X] :
    Subsingleton (FreeQuandle X) := by
  refine ⟨fun q₁ q₂ ↦ FreeQuandle.ext ?_⟩
  obtain ⟨x₁, w₁, hw₁⟩ := q₁.isConj; obtain ⟨x₂, w₂, hw₂⟩ := q₂.isConj
  have hx : x₁ = x₂ := Subsingleton.elim x₁ x₂; subst hx
  rw [hw₁, hw₂, conj_of_subsingleton x₁ w₁, conj_of_subsingleton x₁ w₂]

/-- Sharpness witness on `Quandle.Dihedral 3`: it is a finite nontrivial quandle of order `3`,
hence is not a free quandle (`FreeQuandle ι` has cardinality `0`, `1`, or is infinite). -/
theorem not_isFreeQuandle_dihedral_three : ¬ IsFreeQuandle (Quandle.Dihedral 3) := by
  rintro ⟨ι, ⟨b⟩⟩
  by_cases hsub : Subsingleton ι
  · have hq_sub : Subsingleton (FreeQuandle ι) := subsingleton_freeQuandle_of_subsingleton
    exact absurd (b.repr.injective (hq_sub.elim _ _) :
      Quandle.Dihedral.ofZMod (0 : ZMod 3) = Quandle.Dihedral.ofZMod 1) (by decide)
  · have hnt : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    have _ : Infinite (FreeQuandle ι) := @FreeQuandle.infinite_of_nontrivial ι hnt
    have _ : Finite (FreeQuandle ι) := Finite.of_equiv (Quandle.Dihedral 3) b.repr.toEquiv
    exact not_finite (FreeQuandle ι)

end Papers.arxiv_2210_04274
end
