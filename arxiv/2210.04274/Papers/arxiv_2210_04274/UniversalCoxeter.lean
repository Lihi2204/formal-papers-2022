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

public import PaperLib.GroupTheory.Coxeter.ReflectionSubgroup
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Group

/-!
# Universal Coxeter Groups, Reduced-Word Normal Forms, and Reflection Centralizers

Formalization of the universal Coxeter group $W(X) = \langle X \mid x^2 = 1 \;\forall x \in X
\rangle$ on an arbitrary type `X`, its universal property over involutive maps, reduced-word normal
form via adjacent-distinct lists, disjointness of generator conjugacy classes, generator
centralizers $\{1, s_x\}$, and infinite order of products of distinct reflections, providing the
group-theoretic foundation for free involutory quandles and racks in Georgii Kadantsev and
Aleksandra Shutova, *On Schreier varieties of racks* (`arXiv:2210.04274v1`), formalized under
standard Lean axioms.

## Main declarations
- `universalCoxeterMatrix`, `UniversalCoxeterGroup`, `universalCoxeterSystem`,
  `UniversalCoxeterGroup.of`, `UniversalCoxeterGroup.lift`,
  `UniversalCoxeterGroup.existsUnique_hom`, `UniversalCoxeterGroup.map`,
  `UniversalCoxeterGroup.congr`: universal Coxeter group $\langle X \mid x^2 = 1 \rangle$ and
  universal property.
- `redWordEquiv`, `redWordEquiv_eq_of_isChain_of_wordProd`, `UniversalCoxeterGroup.of_ne_one`,
  `UniversalCoxeterGroup.of_injective`: reduced-word bijection with `{ L : List X //
  L.IsChain (· ≠ ·) }`.
- `conj_of_eq_conj_of_imp_eq_involutory`, `comm_of_iff_involutory`, `universalParityHom`,
  `orderOf_mul_eq_zero_of_isReflection_ne`: conjugacy separation, generator centralizers, parity
  homomorphism, and infinite order of products of distinct reflections.

## Source correspondence
`main.tex` (`arXiv:2210.04274v1`):
- *Algebraic representation of racks and quandles* (line 114): `universalCoxeterMatrix`,
  `UniversalCoxeterGroup`, `UniversalCoxeterGroup.existsUnique_hom`.
- *Proof* (lines 165–168, involutory counterpart of lines 129–132): `redWordEquiv`,
  `conj_of_eq_conj_of_imp_eq_involutory`, `comm_of_iff_involutory`,
  `orderOf_mul_eq_zero_of_isReflection_ne`.
-/

public section
universe u v
namespace Papers.arxiv_2210_04274

/-! ### 1. Universal Coxeter Group and Universal Property -/

/-- Universal Coxeter matrix on `X`, with `1` on the diagonal and `0` (`∞`) off the diagonal. -/
noncomputable def universalCoxeterMatrix (X : Type u) : CoxeterMatrix X where
  M := Matrix.of fun i j ↦ @ite ℕ (i = j) (Classical.propDecidable (i = j)) 1 0
  isSymm := Matrix.ext fun i j ↦ by
    classical simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  diagonal i := by classical simp
  off_diagonal i j hij := by classical simp [hij]

theorem universalCoxeterMatrix_def (X : Type u) : (universalCoxeterMatrix X).M =
    Matrix.of fun i j ↦ @ite ℕ (i = j) (Classical.propDecidable (i = j)) 1 0 := by rfl

/-- Diagonal entry $(x, x)$ of `universalCoxeterMatrix X` is `1`. -/
@[grind =] theorem universalCoxeterMatrix_self {X : Type u} (x : X) :
    universalCoxeterMatrix X x x = 1 := (universalCoxeterMatrix X).diagonal x

/-- Off-diagonal entry $(x, y)$ ($x \neq y$) of `universalCoxeterMatrix X` is `0`. -/
@[simp, grind =] theorem universalCoxeterMatrix_of_ne {X : Type u} {x y : X} (h : x ≠ y) :
    universalCoxeterMatrix X x y = 0 := by
  classical change (@ite ℕ (x = y) (Classical.propDecidable (x = y)) 1 0) = 0; simp [h]

/-- Universal Coxeter group $\langle X \mid x^2 = 1 \;\forall x \in X \rangle$ on a type `X`. -/
def UniversalCoxeterGroup (X : Type u) : Type u := (universalCoxeterMatrix X).Group

/-- Group structure on `UniversalCoxeterGroup X`. -/
noncomputable instance UniversalCoxeterGroup.instGroup (X : Type u) :
    Group (UniversalCoxeterGroup X) := inferInstanceAs (Group (universalCoxeterMatrix X).Group)

/-- Canonical Coxeter system on `UniversalCoxeterGroup X` with matrix `universalCoxeterMatrix X`. -/
noncomputable def universalCoxeterSystem (X : Type u) :
    CoxeterSystem (universalCoxeterMatrix X) (UniversalCoxeterGroup X) :=
  (universalCoxeterMatrix X).toCoxeterSystem

/-- Canonical involution generator `x ↦ s_x` of `UniversalCoxeterGroup X`. -/
noncomputable def UniversalCoxeterGroup.of {X : Type u} (x : X) : UniversalCoxeterGroup X :=
  (universalCoxeterSystem X).simple x

namespace UniversalCoxeterGroup
theorem of_def {X : Type u} (x : X) : of x = (universalCoxeterSystem X).simple x := by rfl
@[simp, grind =] theorem of_mul_self {X : Type u} (x : X) : of x * of x = 1 :=
  (universalCoxeterSystem X).simple_mul_simple_self x
@[simp, grind =] theorem of_mul_cancel_right {X : Type u} (w : UniversalCoxeterGroup X) (x : X) :
    w * of x * of x = w := (universalCoxeterSystem X).simple_mul_simple_cancel_right x
@[simp, grind =] theorem of_mul_cancel_left {X : Type u} (x : X) (w : UniversalCoxeterGroup X) :
    of x * (of x * w) = w := (universalCoxeterSystem X).simple_mul_simple_cancel_left x
@[simp, grind =] theorem of_sq {X : Type u} (x : X) : of x ^ 2 = 1 :=
  (universalCoxeterSystem X).simple_sq x
@[simp, grind =] theorem inv_of {X : Type u} (x : X) : (of x)⁻¹ = of x :=
  (universalCoxeterSystem X).inv_simple x

/-- Two group homomorphisms out of `UniversalCoxeterGroup X` are equal if they agree on `of`. -/
@[ext] theorem hom_ext {X : Type*} {G : Type*} [Group G]
    {φ₁ φ₂ : UniversalCoxeterGroup X →* G} (h : ∀ x : X, φ₁ (of x) = φ₂ (of x)) : φ₁ = φ₂ :=
  (universalCoxeterSystem X).ext_simple h

private theorem isLiftable_iff {X : Type*} {G : Type*} [Group G] (f : X → G) :
    (universalCoxeterMatrix X).IsLiftable f ↔ ∀ x : X, f x ^ 2 = 1 := by
  refine ⟨fun hf x ↦ ?_, fun hf i j ↦ ?_⟩
  · have h := hf x x; rwa [universalCoxeterMatrix_self, pow_one, ← sq] at h
  · classical by_cases hij : i = j
    · subst hij; rw [universalCoxeterMatrix_self, pow_one, ← sq]; exact hf i
    · rw [universalCoxeterMatrix_of_ne hij, pow_zero]

/-- Universal property of `UniversalCoxeterGroup X`: maps `f : X → G` with `∀ x, f x ^ 2 = 1`
correspond bijectively to group homomorphisms `UniversalCoxeterGroup X →* G`. -/
noncomputable def lift {X : Type*} {G : Type*} [Group G] :
    { f : X → G // ∀ x, f x ^ 2 = 1 } ≃ (UniversalCoxeterGroup X →* G) :=
  (Equiv.subtypeEquivRight fun f ↦ (by exact (isLiftable_iff f).symm)).trans
    (universalCoxeterSystem X).lift

@[simp, grind =] theorem lift_of {X : Type*} {G : Type*} [Group G] (f : X → G)
    (hf : ∀ x, f x ^ 2 = 1) (x : X) : lift ⟨f, hf⟩ (of x) = f x :=
  (universalCoxeterSystem X).lift_apply_simple ((isLiftable_iff f).mpr hf) x

@[simp, grind =] theorem lift_symm_apply {X : Type*} {G : Type*} [Group G]
    (φ : UniversalCoxeterGroup X →* G) (x : X) : (lift.symm φ).1 x = φ (of x) := by
  rw [← lift_of (lift.symm φ).1 (lift.symm φ).2 x, Subtype.coe_eta, lift.apply_symm_apply]

/-- Existence and uniqueness of a group homomorphism extending `f : X → G` with `f x ^ 2 = 1`. -/
theorem existsUnique_hom {X : Type*} {G : Type*} [Group G] (f : X → G) (hf : ∀ x, f x ^ 2 = 1) :
    ∃! φ : UniversalCoxeterGroup X →* G, φ ∘ of = f := by
  refine ⟨lift ⟨f, hf⟩, funext (lift_of f hf), fun φ hφ ↦ hom_ext fun x ↦ ?_⟩
  rw [show φ (of x) = f x from congr_fun hφ x, lift_of]

/-- Functoriality of `UniversalCoxeterGroup` along `f : X → Y`. -/
noncomputable def map {X Y : Type*} (f : X → Y) :
    UniversalCoxeterGroup X →* UniversalCoxeterGroup Y :=
  lift ⟨fun x ↦ of (f x), fun x ↦ of_sq (f x)⟩

@[simp, grind =] theorem map_of {X Y : Type*} (f : X → Y) (x : X) : map f (of x) = of (f x) :=
  lift_of _ _ x

/-- Group isomorphism `UniversalCoxeterGroup X ≃* UniversalCoxeterGroup Y` along `e : X ≃ Y`. -/
noncomputable def congr {X Y : Type*} (e : X ≃ Y) :
    UniversalCoxeterGroup X ≃* UniversalCoxeterGroup Y where
  toFun := map e; invFun := map e.symm; map_mul' := (map e).map_mul
  left_inv g := DFunLike.congr_fun (hom_ext fun x ↦ by simp : (map e.symm).comp (map e) = .id _) g
  right_inv g := DFunLike.congr_fun (hom_ext fun y ↦ by simp : (map e).comp (map e.symm) = .id _) g

@[simp, grind =] theorem congr_apply {X Y : Type*} (e : X ≃ Y) (g : UniversalCoxeterGroup X) :
    congr e g = map e g := by rfl
@[simp, grind =] theorem congr_symm {X Y : Type*} (e : X ≃ Y) : (congr e).symm = congr e.symm :=
  by rfl
end UniversalCoxeterGroup

/-! ### 2. Reduced-Word Normal Form -/

private theorem wordProd_cons_of {X : Type u} (x : X) (L : List X) :
    (universalCoxeterSystem X).wordProd (x :: L) =
      UniversalCoxeterGroup.of x * (universalCoxeterSystem X).wordProd L :=
  (universalCoxeterSystem X).wordProd_cons x L

private theorem wordProd_singleton_of {X : Type u} (x : X) :
    (universalCoxeterSystem X).wordProd [x] = UniversalCoxeterGroup.of x :=
  (universalCoxeterSystem X).wordProd_singleton x

private abbrev RedWord (X : Type u) : Type u := { L : List X // L.IsChain (· ≠ ·) }

private def step {X : Type u} [DecidableEq X] (x : X) : RedWord X → RedWord X
  | ⟨[], _⟩ => ⟨[x], List.isChain_singleton x⟩
  | ⟨y :: rest, h⟩ =>
    if hyx : y = x then ⟨rest, (List.isChain_cons.mp h).2⟩
    else ⟨x :: y :: rest, List.isChain_cons_cons.mpr ⟨Ne.symm hyx, h⟩⟩

private theorem step_involutive {X : Type u} [DecidableEq X] (x : X) :
    Function.Involutive (step x) := by
  rintro ⟨_ | ⟨y, rest⟩, hL⟩
  · simp [step]
  · by_cases hyx : y = x
    · subst y
      have h1 : step x ⟨x :: rest, hL⟩ = ⟨rest, (List.isChain_cons.mp hL).2⟩ := by simp [step]
      rw [h1]; rcases rest with _ | ⟨z, rest'⟩
      · simp [step]
      · simp [step, Ne.symm (List.isChain_cons_cons.mp hL).1]
    · have h1 : step x ⟨y :: rest, hL⟩ =
          ⟨x :: y :: rest, List.isChain_cons_cons.mpr ⟨Ne.symm hyx, hL⟩⟩ := by simp [step, hyx]
      rw [h1]; simp [step]

private def stepPerm {X : Type u} [DecidableEq X] (x : X) : Equiv.Perm (RedWord X) :=
  ⟨step x, step x, step_involutive x, step_involutive x⟩

private theorem stepPerm_sq {X : Type u} [DecidableEq X] (x : X) : stepPerm x ^ 2 = 1 := by
  rw [sq]; exact Equiv.ext (step_involutive x)

private noncomputable def wordAction {X : Type u} [DecidableEq X] :
    UniversalCoxeterGroup X →* Equiv.Perm (RedWord X) :=
  UniversalCoxeterGroup.lift ⟨stepPerm, stepPerm_sq⟩

private theorem wordAction_wordProd_nil {X : Type u} [DecidableEq X] :
    ∀ (L : List X) (hL : L.IsChain (· ≠ ·)),
      wordAction ((universalCoxeterSystem X).wordProd L) ⟨[], List.isChain_nil⟩ = ⟨L, hL⟩
  | [], _ => by simp
  | x :: rest, hL => by
    have ih := wordAction_wordProd_nil rest (List.isChain_cons.mp hL).2
    have hact : wordAction (UniversalCoxeterGroup.of x) = stepPerm x :=
      UniversalCoxeterGroup.lift_of _ _ x
    rw [wordProd_cons_of, map_mul, Equiv.Perm.mul_apply, ih, hact]
    change step x ⟨rest, (List.isChain_cons.mp hL).2⟩ = ⟨x :: rest, hL⟩
    rcases rest with _ | ⟨y, rest'⟩
    · rfl
    · simp [step, Ne.symm (List.isChain_cons_cons.mp hL).1]

private theorem wordProd_step {X : Type u} [DecidableEq X] (x : X) (w : RedWord X) :
    (universalCoxeterSystem X).wordProd (step x w).1 =
      UniversalCoxeterGroup.of x * (universalCoxeterSystem X).wordProd w.1 := by
  rcases w with ⟨_ | ⟨y, rest⟩, hL⟩
  · simp [step, UniversalCoxeterGroup.of_def]
  · by_cases hyx : y = x
    · subst y; simp [step, wordProd_cons_of]
    · simp [step, hyx, wordProd_cons_of]

/-- Reduced-word normal form equivalence between `UniversalCoxeterGroup X` and adjacent-distinct
words `{ L : List X // L.IsChain (· ≠ ·) }`. -/
noncomputable def redWordEquiv (X : Type u) :
    UniversalCoxeterGroup X ≃ { L : List X // L.IsChain (· ≠ ·) } where
  toFun g := @wordAction X (Classical.decEq X) g ⟨[], List.isChain_nil⟩
  invFun w := (universalCoxeterSystem X).wordProd w.1
  left_inv g := by
    let dec : DecidableEq X := Classical.decEq X
    refine (universalCoxeterSystem X).simple_induction_left
      (p := fun u ↦ (universalCoxeterSystem X).wordProd
        (@wordAction X dec u ⟨[], List.isChain_nil⟩).1 = u) g (by simp) fun u x ih ↦ ?_
    rw [show (universalCoxeterSystem X).simple x = UniversalCoxeterGroup.of x from rfl, map_mul,
      Equiv.Perm.mul_apply, show @wordAction X dec (UniversalCoxeterGroup.of x) = @stepPerm X dec x
        from UniversalCoxeterGroup.lift_of _ _ x]
    change (universalCoxeterSystem X).wordProd
      (@step X dec x (@wordAction X dec u ⟨[], List.isChain_nil⟩)).1 = _
    rw [@wordProd_step X dec, ih]
  right_inv w := @wordAction_wordProd_nil X (Classical.decEq X) w.1 w.2

@[simp, grind =] theorem redWordEquiv_symm_apply {X : Type u}
    (w : { L : List X // L.IsChain (· ≠ ·) }) :
    (redWordEquiv X).symm w = (universalCoxeterSystem X).wordProd w.1 := by rfl

/-- Uniqueness of reduced words: if `L.IsChain (· ≠ ·)` evaluates to `g`, then `redWordEquiv X g`
is `⟨L, hL⟩`. -/
theorem redWordEquiv_eq_of_isChain_of_wordProd {X : Type u} {g : UniversalCoxeterGroup X}
    {L : List X} (hL : L.IsChain (· ≠ ·)) (hprod : (universalCoxeterSystem X).wordProd L = g) :
    redWordEquiv X g = ⟨L, hL⟩ := by
  rw [← hprod]; exact (redWordEquiv X).apply_symm_apply ⟨L, hL⟩

@[simp, grind =] theorem redWordEquiv_one (X : Type u) : (redWordEquiv X 1).1 = [] :=
  congrArg Subtype.val (redWordEquiv_eq_of_isChain_of_wordProd List.isChain_nil
    (universalCoxeterSystem X).wordProd_nil)

@[simp, grind =] theorem redWordEquiv_of {X : Type u} (x : X) :
    (redWordEquiv X (UniversalCoxeterGroup.of x)).1 = [x] :=
  congrArg Subtype.val (redWordEquiv_eq_of_isChain_of_wordProd (List.isChain_singleton x)
    (wordProd_singleton_of x))

/-- Left multiplication by `UniversalCoxeterGroup.of x` prepends `x` to `(redWordEquiv X w).1`
whenever `(redWordEquiv X w).1.head? ≠ some x`, and strips the leading `x` when
`(redWordEquiv X w).1 = x :: rest`. -/
theorem redWordEquiv_of_mul_head_ne {X : Type u} (x : X) (w : UniversalCoxeterGroup X)
    (hhead : (redWordEquiv X w).1.head? ≠ some x) :
    (redWordEquiv X (UniversalCoxeterGroup.of x * w)).1 = x :: (redWordEquiv X w).1 := by
  set L := (redWordEquiv X w).1
  have hL : L.IsChain (· ≠ ·) := (redWordEquiv X w).2
  have hw : (universalCoxeterSystem X).wordProd L = w := (redWordEquiv X).symm_apply_apply w
  have hchain : (x :: L).IsChain (· ≠ ·) := by
    rcases L with _ | ⟨y, tl⟩
    · exact List.isChain_singleton x
    · exact List.isChain_cons_cons.mpr ⟨fun hxy ↦ hhead (by simp [hxy]), hL⟩
  have hprod : (universalCoxeterSystem X).wordProd (x :: L) = UniversalCoxeterGroup.of x * w := by
    rw [wordProd_cons_of, hw]
  exact congrArg Subtype.val (redWordEquiv_eq_of_isChain_of_wordProd hchain hprod)

/-- Every generator `UniversalCoxeterGroup.of x` is distinct from `1`. -/
theorem UniversalCoxeterGroup.of_ne_one {X : Type u} (x : X) :
    UniversalCoxeterGroup.of x ≠ 1 := (universalCoxeterSystem X).simple_ne_one x

/-- The canonical generator map `UniversalCoxeterGroup.of` is injective. -/
theorem UniversalCoxeterGroup.of_injective {X : Type u} :
    Function.Injective (UniversalCoxeterGroup.of (X := X)) := fun _ _ h ↦ by
  simpa using congrArg (fun g ↦ (redWordEquiv X g).1) h

/-! ### 3. Conjugacy Separation, Centralizers, and Reflection Products -/

/-- `(Multiplicative.ofAdd 1)^2 = 1` in `Multiplicative (ZMod 2)`. -/
theorem zmod2_ofAdd_one_sq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
  rw [sq, ← ofAdd_add]; have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h11, ofAdd_zero]

private noncomputable def genIndicatorHom {X : Type*} [DecidableEq X] (x : X) :
    UniversalCoxeterGroup X →* Multiplicative (ZMod 2) :=
  UniversalCoxeterGroup.lift ⟨fun y ↦ if y = x then Multiplicative.ofAdd 1 else 1, fun y ↦ by
    dsimp only; split_ifs
    · exact zmod2_ofAdd_one_sq
    · exact one_pow 2⟩

/-- Distinct generators of `UniversalCoxeterGroup X` lie in disjoint conjugacy classes. -/
theorem conj_of_eq_conj_of_imp_eq_involutory {X : Type*} {x y : X}
    {w₁ w₂ : UniversalCoxeterGroup X}
    (h : w₁⁻¹ * UniversalCoxeterGroup.of x * w₁ = w₂⁻¹ * UniversalCoxeterGroup.of y * w₂) :
    x = y := by
  classical
  have hconj : ∀ (u a : UniversalCoxeterGroup X),
      genIndicatorHom x (u⁻¹ * a * u) = genIndicatorHom x a := fun u a ↦ by
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have heq := congrArg (genIndicatorHom x) h
  rw [hconj, hconj] at heq; simp only [genIndicatorHom, UniversalCoxeterGroup.lift_of, ↓reduceIte]
    at heq
  by_contra hxy; rw [ite_eq_right (Ne.symm hxy)] at heq
  exact absurd (Multiplicative.ofAdd.injective heq) (by decide)

private theorem exists_cons_append_of_length_ge_two {α : Type*} :
    ∀ (L : List α), 2 ≤ L.length → ∃ (a : α) (mid : List α) (b : α), L = a :: (mid ++ [b])
  | a :: tl, h => by
    have htl : tl ≠ [] := by intro h0; subst h0; simp at h
    exact ⟨a, tl.dropLast, tl.getLast htl,
      congrArg (List.cons a) (List.dropLast_append_getLast htl).symm⟩

private theorem getLast?_cons_append_singleton {α : Type*} (a : α) (mid : List α) (b : α) :
    (a :: (mid ++ [b])).getLast? = some b := by rw [← List.cons_append, List.getLast?_concat]

private theorem comm_of_aux {X : Type*} (x : X) :
    ∀ (n : ℕ) (w : UniversalCoxeterGroup X), (redWordEquiv X w).1.length ≤ n →
      w * UniversalCoxeterGroup.of x = UniversalCoxeterGroup.of x * w →
      w = 1 ∨ w = UniversalCoxeterGroup.of x := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hcomm; set L := (redWordEquiv X w).1
    have hL : L.IsChain (· ≠ ·) := (redWordEquiv X w).2
    have hw : (universalCoxeterSystem X).wordProd L = w := (redWordEquiv X).symm_apply_apply w
    rcases hlen_cases : L.length with _ | _ | k
    · rw [← hw, List.eq_nil_of_length_eq_zero hlen_cases, (universalCoxeterSystem X).wordProd_nil]
      exact Or.inl rfl
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen_cases
      rw [ha, wordProd_singleton_of] at hw
      by_cases hax : a = x
      · exact Or.inr (hw.symm.trans (congrArg UniversalCoxeterGroup.of hax))
      · exfalso
        have hp1 : (universalCoxeterSystem X).wordProd [a, x] = w * UniversalCoxeterGroup.of x := by
          rw [wordProd_cons_of, wordProd_singleton_of, hw]
        have hp2 : (universalCoxeterSystem X).wordProd [x, a] = UniversalCoxeterGroup.of x * w := by
          rw [wordProd_cons_of, wordProd_singleton_of, hw]
        have heq1 := redWordEquiv_eq_of_isChain_of_wordProd (List.isChain_pair.mpr hax) hp1
        have heq2 := redWordEquiv_eq_of_isChain_of_wordProd (List.isChain_pair.mpr (Ne.symm hax))
          hp2
        rw [hcomm, heq2] at heq1
        exact hax (List.cons.inj (congrArg Subtype.val heq1)).1.symm
    · obtain ⟨a, mid, b, hL_eq⟩ := exists_cons_append_of_length_ge_two L (by omega)
      have hL_chain : (a :: (mid ++ [b])).IsChain (· ≠ ·) := hL_eq ▸ hL
      have hw_split : w = UniversalCoxeterGroup.of a *
          (universalCoxeterSystem X).wordProd mid * UniversalCoxeterGroup.of b := by
        rw [← hw, hL_eq, wordProd_cons_of, (universalCoxeterSystem X).wordProd_append,
          wordProd_singleton_of, mul_assoc]
      by_cases hax : a = x
      · by_cases hbx : b = x
        · subst a; subst b; set w' := (universalCoxeterSystem X).wordProd mid
          have hmid_chain : mid.IsChain (· ≠ ·) := hL_chain.tail.left_of_append
          have hw'_red : redWordEquiv X w' = ⟨mid, hmid_chain⟩ :=
            redWordEquiv_eq_of_isChain_of_wordProd hmid_chain rfl
          have hw'_len : (redWordEquiv X w').1.length < n := by
            rw [hw'_red]; dsimp only
            have hlen_eq : L.length = mid.length + 2 := by simp [hL_eq]
            omega
          have hw'_eq : w' = UniversalCoxeterGroup.of x * w * UniversalCoxeterGroup.of x := by
            rw [hw_split]; simp [mul_assoc]
          have hw'_comm : w' * UniversalCoxeterGroup.of x = UniversalCoxeterGroup.of x * w' := by
            calc w' * UniversalCoxeterGroup.of x
                = UniversalCoxeterGroup.of x * (w * (UniversalCoxeterGroup.of x *
                    UniversalCoxeterGroup.of x)) := by rw [hw'_eq]; group
              _ = UniversalCoxeterGroup.of x * w := by
                  rw [UniversalCoxeterGroup.of_mul_self, mul_one]
              _ = UniversalCoxeterGroup.of x * (UniversalCoxeterGroup.of x *
                    (w * UniversalCoxeterGroup.of x)) := by
                  rw [← hcomm, UniversalCoxeterGroup.of_mul_cancel_left]
              _ = UniversalCoxeterGroup.of x * w' := by rw [hw'_eq]; group
          rcases ih (redWordEquiv X w').1.length hw'_len w' le_rfl hw'_comm with hw'1 | hw'x
          · left; rw [hw_split, hw'1]; simp
          · right; rw [hw_split, hw'x]; simp
        · exfalso; subst a
          have hL1_prod : (universalCoxeterSystem X).wordProd (mid ++ [b]) =
              UniversalCoxeterGroup.of x * w := by
            rw [hw_split, (universalCoxeterSystem X).wordProd_append, wordProd_singleton_of]
            simp [mul_assoc]
          have hL2_chain : ((x :: (mid ++ [b])) ++ [x]).IsChain (· ≠ ·) :=
            hL_chain.append (List.isChain_singleton x)
              (by rw [getLast?_cons_append_singleton]; simpa using hbx)
          have hL2_prod : (universalCoxeterSystem X).wordProd ((x :: (mid ++ [b])) ++ [x]) =
              w * UniversalCoxeterGroup.of x := by
            rw [(universalCoxeterSystem X).wordProd_append, wordProd_singleton_of, ← hL_eq, hw]
          have heq1 := redWordEquiv_eq_of_isChain_of_wordProd hL_chain.tail hL1_prod
          have heq2 := redWordEquiv_eq_of_isChain_of_wordProd hL2_chain hL2_prod
          rw [hcomm, heq1] at heq2
          have hlen_bad := congrArg (fun u ↦ u.1.length) heq2; simp at hlen_bad
      · by_cases hbx : b = x
        · exfalso; subst b
          have hL1_chain : (x :: a :: (mid ++ [x])).IsChain (· ≠ ·) :=
            List.isChain_cons_cons.mpr ⟨Ne.symm hax, hL_chain⟩
          have hL1_prod : (universalCoxeterSystem X).wordProd (x :: a :: (mid ++ [x])) =
              UniversalCoxeterGroup.of x * w := by rw [wordProd_cons_of, ← hL_eq, hw]
          have hL2_chain : (a :: mid).IsChain (· ≠ ·) := by
            rw [← List.cons_append] at hL_chain; exact hL_chain.left_of_append
          have hL2_prod : (universalCoxeterSystem X).wordProd (a :: mid) =
              w * UniversalCoxeterGroup.of x := by
            rw [hw_split, wordProd_cons_of]; simp [mul_assoc]
          have heq1 := redWordEquiv_eq_of_isChain_of_wordProd hL1_chain hL1_prod
          have heq2 := redWordEquiv_eq_of_isChain_of_wordProd hL2_chain hL2_prod
          rw [hcomm, heq1] at heq2
          have hlen_bad := congrArg (fun u ↦ u.1.length) heq2; simp at hlen_bad; omega
        · exfalso
          have hL1_chain : (x :: a :: (mid ++ [b])).IsChain (· ≠ ·) :=
            List.isChain_cons_cons.mpr ⟨Ne.symm hax, hL_chain⟩
          have hL1_prod : (universalCoxeterSystem X).wordProd (x :: a :: (mid ++ [b])) =
              UniversalCoxeterGroup.of x * w := by rw [wordProd_cons_of, ← hL_eq, hw]
          have hL2_chain : ((a :: (mid ++ [b])) ++ [x]).IsChain (· ≠ ·) :=
            hL_chain.append (List.isChain_singleton x)
              (by rw [getLast?_cons_append_singleton]; simpa using hbx)
          have hL2_prod : (universalCoxeterSystem X).wordProd ((a :: (mid ++ [b])) ++ [x]) =
              w * UniversalCoxeterGroup.of x := by
            rw [(universalCoxeterSystem X).wordProd_append, wordProd_singleton_of, ← hL_eq, hw]
          have heq1 := redWordEquiv_eq_of_isChain_of_wordProd hL1_chain hL1_prod
          have heq2 := redWordEquiv_eq_of_isChain_of_wordProd hL2_chain hL2_prod
          rw [hcomm, heq1] at heq2
          exact hax (List.cons.inj (congrArg Subtype.val heq2)).1.symm

/-- Centralizer of a generator in `UniversalCoxeterGroup X`: `w` commutes with
`UniversalCoxeterGroup.of x` iff `w = 1` or `w = UniversalCoxeterGroup.of x`. -/
theorem comm_of_iff_involutory {X : Type*} (x : X) (w : UniversalCoxeterGroup X) :
    w * UniversalCoxeterGroup.of x = UniversalCoxeterGroup.of x * w ↔
      w = 1 ∨ w = UniversalCoxeterGroup.of x :=
  ⟨comm_of_aux x (redWordEquiv X w).1.length w le_rfl,
    fun h ↦ h.elim (fun hw ↦ by simp [hw]) (fun hw ↦ by simp [hw])⟩

/-- Word-length parity homomorphism `UniversalCoxeterGroup X →* Multiplicative (ZMod 2)`. -/
noncomputable def universalParityHom (X : Type*) :
    UniversalCoxeterGroup X →* Multiplicative (ZMod 2) :=
  UniversalCoxeterGroup.lift ⟨fun _ ↦ Multiplicative.ofAdd 1, fun _ ↦ zmod2_ofAdd_one_sq⟩

@[simp, grind =] theorem universalParityHom_of {X : Type*} (x : X) :
    universalParityHom X (UniversalCoxeterGroup.of x) = Multiplicative.ofAdd 1 :=
  UniversalCoxeterGroup.lift_of _ _ x

private theorem universalParityHom_wordProd {X : Type*} :
    ∀ L : List X, universalParityHom X ((universalCoxeterSystem X).wordProd L) =
      Multiplicative.ofAdd (L.length : ZMod 2)
  | [] => by simp
  | x :: tl => by
    rw [wordProd_cons_of, map_mul, universalParityHom_wordProd tl, universalParityHom_of,
      ← ofAdd_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private theorem universalParityHom_isReflection {X : Type*} {r : UniversalCoxeterGroup X}
    (hr : (universalCoxeterSystem X).IsReflection r) :
    universalParityHom X r = Multiplicative.ofAdd 1 := by
  rcases hr with ⟨u, x, rfl⟩
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  exact universalParityHom_of x

private theorem isChain_replicate_flatten {X : Type*} {a b : X} {mid : List X}
    (hL : (a :: (mid ++ [b])).IsChain (· ≠ ·)) (hba : b ≠ a) :
    ∀ m : ℕ, ((List.replicate m (a :: (mid ++ [b]))).flatten).IsChain (· ≠ ·)
  | 0 => List.isChain_nil
  | 1 => by simpa using hL
  | m + 2 => by
    rw [List.replicate_succ, List.flatten_cons]
    refine hL.append (isChain_replicate_flatten hL hba (m + 1)) ?_
    rw [getLast?_cons_append_singleton, List.replicate_succ, List.flatten_cons]; simpa using hba

private theorem wordProd_replicate_flatten {X : Type*} (L : List X) :
    ∀ m : ℕ, (universalCoxeterSystem X).wordProd ((List.replicate m L).flatten) =
      ((universalCoxeterSystem X).wordProd L) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, (universalCoxeterSystem X).wordProd_append,
      wordProd_replicate_flatten L m, pow_succ']

/-- In `UniversalCoxeterGroup X`, the product of any two distinct reflections has infinite order
(`orderOf (r₁ * r₂) = 0`). -/
theorem orderOf_mul_eq_zero_of_isReflection_ne {X : Type*} {r₁ r₂ : UniversalCoxeterGroup X}
    (h₁ : (universalCoxeterSystem X).IsReflection r₁)
    (h₂ : (universalCoxeterSystem X).IsReflection r₂) (hne : r₁ ≠ r₂) :
    orderOf (r₁ * r₂) = 0 := by
  classical
  set g₀ := r₁ * r₂
  have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ hne ((eq_inv_of_mul_eq_one_left h1).trans h₂.inv)
  have hg₀_par : universalParityHom X g₀ = 1 := by
    rw [map_mul, universalParityHom_isReflection h₁, universalParityHom_isReflection h₂,
      ← ofAdd_add]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, ofAdd_zero]
  let P : ℕ → Prop := fun n ↦
    ∃ v : UniversalCoxeterGroup X, (redWordEquiv X (v * g₀ * v⁻¹)).1.length = n
  have hP_ex : ∃ n, P n := ⟨(redWordEquiv X g₀).1.length, 1, by simp⟩
  obtain ⟨v₀, hv₀⟩ := Nat.find_spec hP_ex; set c := v₀ * g₀ * v₀⁻¹
  have hc_ne : c ≠ 1 := fun hc1 ↦ hg₀_ne <| by
    have hg₀_eq : g₀ = v₀⁻¹ * c * v₀ := by dsimp only [c]; group
    rw [hg₀_eq, hc1]; simp
  have hc_par : universalParityHom X c = 1 := by
    dsimp [c]; rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, hg₀_par]
  set L := (redWordEquiv X c).1; have hL : L.IsChain (· ≠ ·) := (redWordEquiv X c).2
  have hc_prod : (universalCoxeterSystem X).wordProd L = c := (redWordEquiv X).symm_apply_apply c
  have hL_even : Even L.length := by
    rw [← hc_prod, universalParityHom_wordProd, ← ofAdd_zero] at hc_par
    exact ZMod.natCast_eq_zero_iff_even.mp (Multiplicative.ofAdd.injective hc_par)
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil fun hnil ↦ hc_ne <| by
    rw [← hc_prod, hnil, (universalCoxeterSystem X).wordProd_nil]
  obtain ⟨a, mid, b, hL_eq⟩ :=
    exists_cons_append_of_length_ge_two L (by obtain ⟨k, hk⟩ := hL_even; omega)
  have hL_chain : (a :: (mid ++ [b])).IsChain (· ≠ ·) := hL_eq ▸ hL
  have hab : a ≠ b := by
    intro hab_eq; subst b
    have hmid_chain : mid.IsChain (· ≠ ·) := hL_chain.tail.left_of_append
    have hconj_prod : (universalCoxeterSystem X).wordProd mid =
        (UniversalCoxeterGroup.of a * v₀) * g₀ * (UniversalCoxeterGroup.of a * v₀)⁻¹ := by
      have hc_split : c = UniversalCoxeterGroup.of a *
          (universalCoxeterSystem X).wordProd mid * UniversalCoxeterGroup.of a := by
        rw [← hc_prod, hL_eq, wordProd_cons_of, (universalCoxeterSystem X).wordProd_append,
          wordProd_singleton_of, mul_assoc]
      calc (universalCoxeterSystem X).wordProd mid
          = UniversalCoxeterGroup.of a * c * UniversalCoxeterGroup.of a := by
            rw [hc_split]; simp [mul_assoc]
        _ = (UniversalCoxeterGroup.of a * v₀) * g₀ * (UniversalCoxeterGroup.of a * v₀)⁻¹ := by
            dsimp only [c]; rw [mul_inv_rev, UniversalCoxeterGroup.inv_of]; group
    have hred_mid := redWordEquiv_eq_of_isChain_of_wordProd hmid_chain hconj_prod
    have hmin : Nat.find hP_ex ≤ mid.length :=
      Nat.find_min' hP_ex ⟨UniversalCoxeterGroup.of a * v₀, by rw [hred_mid]⟩
    have hlen_rel : L.length = mid.length + 2 := by simp [hL_eq]
    have hv₀' : L.length = Nat.find hP_ex := hv₀; omega
  rw [orderOf_eq_zero_iff']; intro m hm hc_pow
  have hcpow : c ^ m = 1 := by
    have hconj_pow : ∀ k : ℕ, c ^ k = v₀ * g₀ ^ k * v₀⁻¹ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih]; dsimp only [c]; group
    rw [hconj_pow m, hc_pow]; simp
  have hrep_chain := isChain_replicate_flatten hL_chain (Ne.symm hab) m
  have hrep_prod : (universalCoxeterSystem X).wordProd
      ((List.replicate m (a :: (mid ++ [b]))).flatten) = c ^ m := by
    rw [wordProd_replicate_flatten, ← hL_eq, hc_prod]
  have hred_pow := redWordEquiv_eq_of_isChain_of_wordProd hrep_chain hrep_prod
  rw [hcpow] at hred_pow
  have hlen_zero := congrArg (fun u ↦ u.1.length) hred_pow
  rw [redWordEquiv_one] at hlen_zero
  simp only [List.length_nil, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at hlen_zero
  have hlen_pos : 0 < m * (a :: (mid ++ [b])).length := Nat.mul_pos hm (by simp)
  omega

end Papers.arxiv_2210_04274
end
