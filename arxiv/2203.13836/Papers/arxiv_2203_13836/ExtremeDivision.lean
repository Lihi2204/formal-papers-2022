module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PFun
public import Papers.arxiv_2203_13836.Subtraction

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Extreme Division (`xdiv`) and Graded Termination

Formalizes the operational definition, mutual recursion equations, X-divisibility, inverse-pair
bijection property, and linear-graded termination theorem for extreme division (`xdiv`) from
Section 5 ("Extreme division") of Peter G. Doyle, *Let's reinvent subtraction*
(`arXiv:2203.13836`).

## Main declarations

- `Papers.arxiv_2203_13836.XDivF`, `Papers.arxiv_2203_13836.XDivG`,
  `Papers.arxiv_2203_13836.XDivWhileF`, `Papers.arxiv_2203_13836.XDivWhileG`: mutually
  inductive big-step operational semantics of `xdiv((F, G), ω) = (f, g)`.
- `Papers.arxiv_2203_13836.xdivF`, `Papers.arxiv_2203_13836.xdivG`,
  `Papers.arxiv_2203_13836.xdiv`: the resulting partial functions `A →. B` and `B →. A`,
  satisfying the exact `while`-loop equations.
- `Papers.arxiv_2203_13836.xdivEval`: computable fuel-bounded evaluator equivalent to `xdiv`.
- `Papers.arxiv_2203_13836.IsXDivisible`, `Papers.arxiv_2203_13836.IsExtremePoint`:
  totality of both partial functions `f` and `g`.
- `Papers.arxiv_2203_13836.xdivEquiv`: when `G = F.symm` and `(F, F.symm)` is X-divisible
  for `ω`, `f` and `g` are mutual inverses forming `A ≃ B` (general graded termination is proved
  in `Papers.arxiv_2203_13836.GradedXDivisibility`).

## Source correspondence

- `lrs.tex:528-574` (`\op{xdiv}((F, G), \omega) = (f, g)`): `XDivF`, `XDivG`, `XDivWhileF`,
  `XDivWhileG`, `xdivF`, `xdivG`, `xdiv`, `xdivF_eq_whileF`, `xdivG_eq_whileG`, `xdivEval`.
- `lrs.tex:575-579` (X-divisibility and extreme points): `IsXDivisible`, `IsExtremePoint`.
- `lrs.tex:537` (Section 5, `G = F⁻¹` inverse symmetry): `xdivF_symm_iff_xdivG`, `xdivEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13836

section OperationalSemantics

variable {A B C : Type*}

mutual
  /-- Big-step evaluation relation for `f(a) = b` in `xdiv((F, G), ω) = (f, g)`. -/
  inductive XDivF (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : A → B → Prop
    | intro {a : A} {b : B} : XDivWhileF F G ω (F (a, ω)) b → XDivF F G ω a b

  /-- Big-step evaluation relation for `g(b) = a` in `xdiv((F, G), ω) = (f, g)`. -/
  inductive XDivG (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : B → A → Prop
    | intro {b : B} {a : A} : XDivWhileG F G ω (G (b, ω)) a → XDivG F G ω b a

  /-- Big-step evaluation of the `while z ≠ ω` loop inside `f`. -/
  inductive XDivWhileF (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : B × C → B → Prop
    | stop (b : B) : XDivWhileF F G ω (b, ω) b
    | step {y : B} {z : C} {x' : A} {b : B} :
        z ≠ ω → XDivG F G ω y x' → XDivWhileF F G ω (F (x', z)) b → XDivWhileF F G ω (y, z) b

  /-- Big-step evaluation of the `while z ≠ ω` loop inside `g`. -/
  inductive XDivWhileG (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : A × C → A → Prop
    | stop (a : A) : XDivWhileG F G ω (a, ω) a
    | step {y : A} {z : C} {x' : B} {a : A} :
        z ≠ ω → XDivF F G ω y x' → XDivWhileG F G ω (G (x', z)) a → XDivWhileG F G ω (y, z) a
end

mutual
  /-- Determinism of `XDivF`. -/
  theorem xdivF_unique {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {a : A} {b₁ b₂ : B} (h₁ : XDivF F G ω a b₁) (h₂ : XDivF F G ω a b₂) : b₁ = b₂ :=
    match h₁, h₂ with
    | .intro w₁, .intro w₂ => xdivWhileF_unique w₁ w₂
  termination_by structural h₁

  /-- Determinism of `XDivG`. -/
  theorem xdivG_unique {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {b : B} {a₁ a₂ : A} (h₁ : XDivG F G ω b a₁) (h₂ : XDivG F G ω b a₂) : a₁ = a₂ :=
    match h₁, h₂ with
    | .intro w₁, .intro w₂ => xdivWhileG_unique w₁ w₂
  termination_by structural h₁

  private theorem xdivWhileF_unique {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {p : B × C} {b₁ b₂ : B} (h₁ : XDivWhileF F G ω p b₁) (h₂ : XDivWhileF F G ω p b₂) :
      b₁ = b₂ :=
    match h₁, h₂ with
    | .stop _, .stop _ => rfl
    | .stop _, .step hne _ _ => absurd rfl hne
    | .step hne _ _, .stop _ => absurd rfl hne
    | .step _ hg₁ hw₁, .step _ hg₂ hw₂ => by
      obtain rfl := xdivG_unique hg₁ hg₂
      exact xdivWhileF_unique hw₁ hw₂
  termination_by structural h₁

  private theorem xdivWhileG_unique {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      {p : A × C} {a₁ a₂ : A} (h₁ : XDivWhileG F G ω p a₁) (h₂ : XDivWhileG F G ω p a₂) :
      a₁ = a₂ :=
    match h₁, h₂ with
    | .stop _, .stop _ => rfl
    | .stop _, .step hne _ _ => absurd rfl hne
    | .step hne _ _, .stop _ => absurd rfl hne
    | .step _ hf₁ hw₁, .step _ hf₂ hw₂ => by
      obtain rfl := xdivF_unique hf₁ hf₂
      exact xdivWhileG_unique hw₁ hw₂
  termination_by structural h₁
end

/-- Forward partial function `f : A →. B` produced by `xdiv((F, G), ω)`. -/
noncomputable def xdivF (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : A →. B :=
  fun a ↦ ⟨∃ b : B, XDivF F G ω a b, fun h ↦ Classical.choose h⟩

/-- Backward partial function `g : B →. A` produced by `xdiv((F, G), ω)`. -/
noncomputable def xdivG (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : B →. A :=
  fun b ↦ ⟨∃ a : A, XDivG F G ω b a, fun h ↦ Classical.choose h⟩

/-- Extreme division operator `xdiv((F, G), ω) = (f, g)` (`lrs.tex:540-573`). -/
noncomputable def xdiv (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) :
    (A →. B) × (B →. A) :=
  (xdivF F G ω, xdivG F G ω)

@[simp]
theorem mem_xdivF_iff {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} {a : A} {b : B} :
    b ∈ xdivF F G ω a ↔ XDivF F G ω a b := by
  unfold xdivF
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨b, h⟩, xdivF_unique (Classical.choose_spec ⟨b, h⟩) h⟩

@[simp]
theorem mem_xdivG_iff {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} {b : B} {a : A} :
    a ∈ xdivG F G ω b ↔ XDivG F G ω b a := by
  unfold xdivG
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨a, h⟩, xdivG_unique (Classical.choose_spec ⟨a, h⟩) h⟩

/-- Loop partial function for the `while z ≠ ω` loop of `f`. -/
noncomputable def xdivWhileFPFun (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) :
    B × C →. B :=
  fun p ↦ ⟨∃ b : B, XDivWhileF F G ω p b, fun h ↦ Classical.choose h⟩

/-- Loop partial function for the `while z ≠ ω` loop of `g`. -/
noncomputable def xdivWhileGPFun (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) :
    A × C →. A :=
  fun p ↦ ⟨∃ a : A, XDivWhileG F G ω p a, fun h ↦ Classical.choose h⟩

@[simp]
theorem mem_xdivWhileFPFun_iff {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
    {p : B × C} {b : B} :
    b ∈ xdivWhileFPFun F G ω p ↔ XDivWhileF F G ω p b := by
  unfold xdivWhileFPFun
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨b, h⟩, xdivWhileF_unique (Classical.choose_spec ⟨b, h⟩) h⟩

@[simp]
theorem mem_xdivWhileGPFun_iff {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
    {p : A × C} {a : A} :
    a ∈ xdivWhileGPFun F G ω p ↔ XDivWhileG F G ω p a := by
  unfold xdivWhileGPFun
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨a, h⟩, xdivWhileG_unique (Classical.choose_spec ⟨a, h⟩) h⟩

/-- Mutual recursion equation `f(a) = whileF (F(a, ω))` (`lrs.tex:549-559`). -/
theorem xdivF_eq_whileF (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) (a : A) :
    xdivF F G ω a = xdivWhileFPFun F G ω (F (a, ω)) := by
  ext b
  simp only [mem_xdivF_iff, mem_xdivWhileFPFun_iff]
  exact ⟨fun ⟨h⟩ ↦ h, fun h ↦ XDivF.intro h⟩

/-- Mutual recursion equation `g(b) = whileG (G(b, ω))` (`lrs.tex:562-572`). -/
theorem xdivG_eq_whileG (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) (b : B) :
    xdivG F G ω b = xdivWhileGPFun F G ω (G (b, ω)) := by
  ext a
  simp only [mem_xdivG_iff, mem_xdivWhileGPFun_iff]
  exact ⟨fun ⟨h⟩ ↦ h, fun h ↦ XDivG.intro h⟩

@[simp]
theorem xdivWhileFPFun_stop (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) (b : B) :
    xdivWhileFPFun F G ω (b, ω) = Part.some b := by
  ext b'
  simp only [mem_xdivWhileFPFun_iff, Part.mem_some_iff]
  constructor
  · intro h
    cases h with
    | stop => rfl
    | step hne => exact absurd rfl hne
  · rintro rfl; exact XDivWhileF.stop b'

theorem xdivWhileFPFun_step (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C)
    {y : B} {z : C} (hz : z ≠ ω) :
    xdivWhileFPFun F G ω (y, z) =
      (xdivG F G ω y).bind (fun x' ↦ xdivWhileFPFun F G ω (F (x', z))) := by
  ext b
  simp only [mem_xdivWhileFPFun_iff, Part.mem_bind_iff, mem_xdivG_iff]
  constructor
  · intro h
    cases h with
    | stop => exact absurd rfl hz
    | step _ hg hw => exact ⟨_, hg, hw⟩
  · rintro ⟨x', hg, hw⟩
    exact XDivWhileF.step hz hg hw

@[simp]
theorem xdivWhileGPFun_stop (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) (a : A) :
    xdivWhileGPFun F G ω (a, ω) = Part.some a := by
  ext a'
  simp only [mem_xdivWhileGPFun_iff, Part.mem_some_iff]
  constructor
  · intro h
    cases h with
    | stop => rfl
    | step hne => exact absurd rfl hne
  · rintro rfl; exact XDivWhileG.stop a'

theorem xdivWhileGPFun_step (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C)
    {y : A} {z : C} (hz : z ≠ ω) :
    xdivWhileGPFun F G ω (y, z) =
      (xdivF F G ω y).bind (fun x' ↦ xdivWhileGPFun F G ω (G (x', z))) := by
  ext a
  simp only [mem_xdivWhileGPFun_iff, Part.mem_bind_iff, mem_xdivF_iff]
  constructor
  · intro h
    cases h with
    | stop => exact absurd rfl hz
    | step _ hf hw => exact ⟨_, hf, hw⟩
  · rintro ⟨x', hf, hw⟩
    exact XDivWhileG.step hz hf hw

/-- Computable fuel-bounded loop for `f` inside `xdivEval`. -/
@[expose] def xdivEvalLoopF {A B C : Type*} [DecidableEq C] (F : A × C ≃ B × C) (ω : C)
    (g : B → Option A) : ℕ → B × C → Option B
  | 0, _ => none
  | k + 1, (y, z) =>
    if z = ω then some y
    else match g y with
      | none => none
      | some x' => xdivEvalLoopF F ω g k (F (x', z))

/-- Computable fuel-bounded loop for `g` inside `xdivEval`. -/
@[expose] def xdivEvalLoopG {A B C : Type*} [DecidableEq C] (G : B × C ≃ A × C) (ω : C)
    (f : A → Option B) : ℕ → A × C → Option A
  | 0, _ => none
  | k + 1, (y, z) =>
    if z = ω then some y
    else match f y with
      | none => none
      | some x' => xdivEvalLoopG G ω f k (G (x', z))

/-- Computable fuel-bounded mutual evaluator for `xdiv((F, G), ω)`. -/
@[expose] def xdivEval {A B C : Type*} [DecidableEq C] (F : A × C ≃ B × C)
    (G : B × C ≃ A × C) (ω : C) : ℕ → (A → Option B) × (B → Option A)
  | 0 => (fun _ ↦ none, fun _ ↦ none)
  | n + 1 =>
    let prev := xdivEval F G ω n
    (fun a ↦ xdivEvalLoopF F ω prev.2 (n + 1) (F (a, ω)),
     fun b ↦ xdivEvalLoopG G ω prev.1 (n + 1) (G (b, ω)))

/-- Soundness of `xdivEvalLoopF` against `XDivWhileF` given a sound table `g` for `XDivG`. -/
theorem xdivEvalLoopF_sound {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} [DecidableEq C]
    {g : B → Option A} (hg : ∀ y x', g y = some x' → XDivG F G ω y x') :
    ∀ (k : ℕ) (p : B × C) (b : B), xdivEvalLoopF F ω g k p = some b → XDivWhileF F G ω p b := by
  intro k
  induction k with
  | zero => intro p b h; simp [xdivEvalLoopF] at h
  | succ k ih =>
    intro p b h
    rcases p with ⟨y, z⟩
    dsimp only [xdivEvalLoopF] at h
    split_ifs at h with hz
    · subst hz
      cases h
      exact XDivWhileF.stop b
    · cases hgy : g y with
      | none => simp [hgy] at h
      | some x' =>
        rw [hgy] at h
        exact XDivWhileF.step hz (hg y x' hgy) (ih (F (x', z)) b h)

/-- Soundness of `xdivEvalLoopG` against `XDivWhileG` given a sound table `f` for `XDivF`. -/
theorem xdivEvalLoopG_sound {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} [DecidableEq C]
    {f : A → Option B} (hf : ∀ y x', f y = some x' → XDivF F G ω y x') :
    ∀ (k : ℕ) (p : A × C) (a : A), xdivEvalLoopG G ω f k p = some a → XDivWhileG F G ω p a := by
  intro k
  induction k with
  | zero => intro p a h; simp [xdivEvalLoopG] at h
  | succ k ih =>
    intro p a h
    rcases p with ⟨y, z⟩
    dsimp only [xdivEvalLoopG] at h
    split_ifs at h with hz
    · subst hz
      cases h
      exact XDivWhileG.stop a
    · cases hfy : f y with
      | none => simp [hfy] at h
      | some x' =>
        rw [hfy] at h
        exact XDivWhileG.step hz (hf y x' hfy) (ih (G (x', z)) a h)

/-- Any value returned by `xdivEval` satisfies the big-step operational semantics `XDivF` /
`XDivG`. -/
theorem xdivEval_sound {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} [DecidableEq C] (n : ℕ) :
    (∀ a b, (xdivEval F G ω n).1 a = some b → XDivF F G ω a b) ∧
    (∀ b a, (xdivEval F G ω n).2 b = some a → XDivG F G ω b a) := by
  induction n with
  | zero =>
    constructor <;> intro _ _ h <;> simp [xdivEval] at h
  | succ n ih =>
    refine ⟨fun a b h ↦ ?_, fun b a h ↦ ?_⟩
    · exact XDivF.intro (xdivEvalLoopF_sound ih.2 (n + 1) (F (a, ω)) b h)
    · exact XDivG.intro (xdivEvalLoopG_sound ih.1 (n + 1) (G (b, ω)) a h)

/-- `(F, G)` is **X-divisible for `ω`** (`lrs.tex:575-578`) if both `f` and `g` in
`xdiv((F, G), ω) = (f, g)` are total. -/
@[expose] def IsXDivisible (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : Prop :=
  (xdivF F G ω).Dom = Set.univ ∧ (xdivG F G ω).Dom = Set.univ

/-- `ω` is an **extreme point** for `(F, G)` (`lrs.tex:578`) when `(F, G)` is X-divisible
for `ω`. -/
abbrev IsExtremePoint (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C) : Prop :=
  IsXDivisible F G ω

theorem isXDivisible_iff {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} :
    IsXDivisible F G ω ↔ (∀ a : A, ∃ b : B, XDivF F G ω a b) ∧
      (∀ b : B, ∃ a : A, XDivG F G ω b a) := by
  simp only [IsXDivisible, Set.eq_univ_iff_forall, PFun.mem_dom, mem_xdivF_iff, mem_xdivG_iff]

end OperationalSemantics

section InversePairSymmetry

variable {A B C : Type*}

mutual
  private theorem xdivWhileF_reverse {F : A × C ≃ B × C} {ω : C} :
      ∀ {u : B × C} {b : B}, XDivWhileF F F.symm ω u b →
        ∀ (x₀ : A) (z' : C) (a : A), F (x₀, z') = u →
          XDivWhileG F F.symm ω (x₀, z') a → XDivG F F.symm ω b a
    | _, b, .stop _, x₀, z', a, hF, hWG =>
      have hG : F.symm (b, ω) = (x₀, z') := by rw [← hF, F.symm_apply_apply]
      XDivG.intro (hG ▸ hWG)
    | _, _, .step (y := y) (z := z) (x' := x') hne hg hw', x₀, z', a, hF, hWG =>
      have hf : XDivF F F.symm ω x' y := xdivG_symm hg
      have hG : F.symm (y, z) = (x₀, z') := by rw [← hF, F.symm_apply_apply]
      have hWG' : XDivWhileG F F.symm ω (x', z) a := XDivWhileG.step hne hf (hG ▸ hWG)
      xdivWhileF_reverse hw' x' z a rfl hWG'

  private theorem xdivWhileG_reverse {F : A × C ≃ B × C} {ω : C} :
      ∀ {u : A × C} {a : A}, XDivWhileG F F.symm ω u a →
        ∀ (y₀ : B) (z' : C) (b : B), F.symm (y₀, z') = u →
          XDivWhileF F F.symm ω (y₀, z') b → XDivF F F.symm ω a b
    | _, a, .stop _, y₀, z', b, hG, hWF =>
      have hF : F (a, ω) = (y₀, z') := by rw [← hG, F.apply_symm_apply]
      XDivF.intro (hF ▸ hWF)
    | _, _, .step (y := y) (z := z) (x' := x') hne hf hw', y₀, z', b, hG, hWF =>
      have hg : XDivG F F.symm ω x' y := xdivF_symm hf
      have hF : F (y, z) = (y₀, z') := by rw [← hG, F.apply_symm_apply]
      have hWF' : XDivWhileF F F.symm ω (x', z) b := XDivWhileF.step hne hg (hF ▸ hWF)
      xdivWhileG_reverse hw' x' z b rfl hWF'

  private theorem xdivF_symm {F : A × C ≃ B × C} {ω : C} :
      ∀ {a : A} {b : B}, XDivF F F.symm ω a b → XDivG F F.symm ω b a
    | a, _, .intro hw => xdivWhileF_reverse hw a ω a rfl (XDivWhileG.stop a)

  private theorem xdivG_symm {F : A × C ≃ B × C} {ω : C} :
      ∀ {b : B} {a : A}, XDivG F F.symm ω b a → XDivF F F.symm ω a b
    | b, _, .intro hw => xdivWhileG_reverse hw b ω b rfl (XDivWhileF.stop b)
end

/-- For `G = F⁻¹`, `f(a) = b ↔ g(b) = a` unconditionally on the terminating domains. -/
theorem xdivF_symm_iff_xdivG {F : A × C ≃ B × C} {ω : C} {a : A} {b : B} :
    XDivF F F.symm ω a b ↔ XDivG F F.symm ω b a :=
  ⟨xdivF_symm, xdivG_symm⟩

/-- When `G = F.symm` and `(F, F.symm)` is X-divisible for `ω`, `xdiv` produces an explicit
bijection `A ≃ B` (`lrs.tex:537`). -/
noncomputable def xdivEquiv (F : A × C ≃ B × C) (ω : C) (h : IsXDivisible F F.symm ω) :
    A ≃ B where
  toFun a := (xdivF F F.symm ω a).get (Set.eq_univ_iff_forall.mp h.1 a)
  invFun b := (xdivG F F.symm ω b).get (Set.eq_univ_iff_forall.mp h.2 b)
  left_inv a := by
    let b := (xdivF F F.symm ω a).get (Set.eq_univ_iff_forall.mp h.1 a)
    have ha : b ∈ xdivF F F.symm ω a := Part.get_mem (Set.eq_univ_iff_forall.mp h.1 a)
    rw [mem_xdivF_iff, xdivF_symm_iff_xdivG] at ha
    have hb : (xdivG F F.symm ω b).get (Set.eq_univ_iff_forall.mp h.2 b) ∈
        xdivG F F.symm ω b :=
      Part.get_mem (Set.eq_univ_iff_forall.mp h.2 b)
    rw [mem_xdivG_iff] at hb
    exact xdivG_unique hb ha
  right_inv b := by
    let a := (xdivG F F.symm ω b).get (Set.eq_univ_iff_forall.mp h.2 b)
    have hb : a ∈ xdivG F F.symm ω b := Part.get_mem (Set.eq_univ_iff_forall.mp h.2 b)
    rw [mem_xdivG_iff, ← xdivF_symm_iff_xdivG] at hb
    have ha : (xdivF F F.symm ω a).get (Set.eq_univ_iff_forall.mp h.1 a) ∈
        xdivF F F.symm ω a :=
      Part.get_mem (Set.eq_univ_iff_forall.mp h.1 a)
    rw [mem_xdivF_iff] at ha
    exact xdivF_unique ha hb

theorem xdivEquiv_apply_mem (F : A × C ≃ B × C) (ω : C) (h : IsXDivisible F F.symm ω)
    (a : A) : xdivEquiv F ω h a ∈ xdivF F F.symm ω a :=
  Part.get_mem _

theorem xdivEquiv_symm_apply_mem (F : A × C ≃ B × C) (ω : C) (h : IsXDivisible F F.symm ω)
    (b : B) : (xdivEquiv F ω h).symm b ∈ xdivG F F.symm ω b :=
  Part.get_mem _

end InversePairSymmetry

section Witness

/-- Concrete non-trivial `xdiv` loop witness on `Fin 2` verified via `xdivEval_sound`. -/
example :
    let F : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.swap (0, 1) (1, 0)
    IsXDivisible F F.symm (1 : Fin 2) ∧
      (xdivEval F F.symm 1 3).1 0 = some 0 ∧ (xdivEval F F.symm 1 3).1 1 = some 1 := by
  intro F
  have hF0 : (xdivEval F F.symm 1 3).1 0 = some 0 := by decide
  have hF1 : (xdivEval F F.symm 1 3).1 1 = some 1 := by decide
  have hG0 : (xdivEval F F.symm 1 3).2 0 = some 0 := by decide
  have hG1 : (xdivEval F F.symm 1 3).2 1 = some 1 := by decide
  refine ⟨isXDivisible_iff.mpr ⟨?_, ?_⟩, hF0, hF1⟩
  · intro a
    match a with
    | ⟨0, _⟩ => exact ⟨0, (xdivEval_sound 3).1 0 0 hF0⟩
    | ⟨1, _⟩ => exact ⟨1, (xdivEval_sound 3).1 1 1 hF1⟩
    | ⟨_ + 2, h⟩ => exact absurd h (by omega)
  · intro b
    match b with
    | ⟨0, _⟩ => exact ⟨0, (xdivEval_sound 3).2 0 0 hG0⟩
    | ⟨1, _⟩ => exact ⟨1, (xdivEval_sound 3).2 1 1 hG1⟩
    | ⟨_ + 2, h⟩ => exact absurd h (by omega)

end Witness

end Papers.arxiv_2203_13836
