module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Matchings and Respectful Subtraction

Formalizes Sections 1 ("Matchings") and 2 ("Respectful subtraction") of Peter G. Doyle,
*Let's reinvent subtraction* (`arXiv:2203.13836`), on canonical `Equiv`, `Sum`, and `Prod`
carriers.

## Main declarations

- `Papers.arxiv_2203_13836.Matching`: propositional matching `Nonempty (A ≃ B)`.
- `Papers.arxiv_2203_13836.matching_refl`, `matching_symm`, `matching_trans`,
  `matching_add`, `matching_mul`: basic matching closure rules under identity, inversion,
  composition, disjoint union, and Cartesian product.
- `Papers.arxiv_2203_13836.swapSum`: swap the two summands of `A ⊕ C ≃ B ⊕ D` to
  `C ⊕ A ≃ D ⊕ B`.
- `Papers.arxiv_2203_13836.Respects`, `Papers.arxiv_2203_13836.RespectsLeft`: the
  respectfulness relations $g \ll f$ on the right and left summands.
- `Papers.arxiv_2203_13836.respectfulSdiff`, `Papers.arxiv_2203_13836.respectfulSdiffLeft`:
  respectful bijection subtraction $f \setminus g : A \simeq B$ (without finiteness hypotheses),
  its piecewise formula, `respectsLeft_respectfulSdiff`, and `respectfulSdiffLeft_respectfulSdiff`.

## Source correspondence

- `lrs.tex:130-177` (Section 1, Matchings): `Matching`, `matching_refl`, `matching_symm`,
  `matching_trans`, `matching_add`, `matching_mul`.
- `lrs.tex:190-199` (Section 2, Definition of $g \ll f$): `Respects`, `RespectsLeft`.
- `lrs.tex:201-238` (Section 2, Proposition: Respectful subtraction): `respectfulSdiff`,
  `respectfulSdiff_apply_inl`, `respectfulSdiff_apply_inr`, `respectsLeft_respectfulSdiff`,
  `respectfulSdiffLeft_respectfulSdiff`.

## Formalization Notes

None (minor typographical slip in `lrs.tex:141` printing $f^{-1} : A \equiv B$ rather than
$f^{-1} : B \equiv A$; formalized as `f.symm : B ≃ A`).
-/

public section

namespace Papers.arxiv_2203_13836

/-! ### 1. Matchings (Section 1) -/

section Matchings

/-- Two types match (`A ≡ B` in the paper) if there exists a bijection `A ≃ B`. -/
@[expose] def Matching (A B : Type*) : Prop := Nonempty (A ≃ B)

/-- Definitional unfolding of `Matching`. -/
theorem matching_def (A B : Type*) : Matching A B = Nonempty (A ≃ B) := rfl

/-- Characterization of `Matching` via `Nonempty (A ≃ B)`. -/
@[simp]
theorem matching_iff {A B : Type*} : Matching A B ↔ Nonempty (A ≃ B) := Iff.rfl

/-- Every type matches itself. -/
theorem matching_refl (A : Type*) : Matching A A := ⟨Equiv.refl A⟩

/-- Matching is symmetric. -/
theorem matching_symm {A B : Type*} (h : Matching A B) : Matching B A :=
  h.map Equiv.symm

/-- Matching is transitive. -/
theorem matching_trans {A B C : Type*} (h₁ : Matching A B) (h₂ : Matching B C) :
    Matching A C :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨e₁.trans e₂⟩

/-- Sum ("addition") of matchings: `A ≡ B ∧ C ≡ D → A ⊕ C ≡ B ⊕ D`. -/
theorem matching_add {A B C D : Type*} (h₁ : Matching A B) (h₂ : Matching C D) :
    Matching (A ⊕ C) (B ⊕ D) :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨Equiv.sumCongr e₁ e₂⟩

/-- Product ("multiplication") of matchings: `A ≡ B ∧ C ≡ D → A × C ≡ B × D`. -/
theorem matching_mul {A B C D : Type*} (h₁ : Matching A B) (h₂ : Matching C D) :
    Matching (A × C) (B × D) :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  ⟨Equiv.prodCongr e₁ e₂⟩

/-- Swap both sides of a sum bijection `f : A ⊕ C ≃ B ⊕ D` to obtain `C ⊕ A ≃ D ⊕ B`. -/
@[expose] def swapSum {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) : C ⊕ A ≃ D ⊕ B :=
  (Equiv.sumComm C A).trans (f.trans (Equiv.sumComm B D))

/-- Definitional unfolding of `swapSum`. -/
theorem swapSum_def {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) :
    swapSum f = (Equiv.sumComm C A).trans (f.trans (Equiv.sumComm B D)) := rfl

@[simp]
theorem swapSum_apply_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (c : C) :
    swapSum f (Sum.inl c) = (f (Sum.inr c)).swap := rfl

@[simp]
theorem swapSum_apply_inr {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (a : A) :
    swapSum f (Sum.inr a) = (f (Sum.inl a)).swap := rfl

@[simp]
theorem swapSum_symm_apply_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (d : D) :
    (swapSum f).symm (Sum.inl d) = (f.symm (Sum.inr d)).swap := rfl

@[simp]
theorem swapSum_symm_apply_inr {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (b : B) :
    (swapSum f).symm (Sum.inr b) = (f.symm (Sum.inl b)).swap := rfl

@[simp]
theorem swapSum_swapSum {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) :
    swapSum (swapSum f) = f := by
  ext x
  cases x <;> simp

@[simp]
theorem swapSum_symm {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) :
    (swapSum f).symm = swapSum f.symm := rfl

end Matchings

/-! ### 2. Respectful subtraction (Section 2) -/

section RespectfulSubtraction

/-- `g : C ≃ D` respects `f : A ⊕ C ≃ B ⊕ D` (`g ≪ f`) if whenever `f` maps `c : C` into `D`,
it agrees with `g` on `c`. -/
@[expose] def Respects {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : Prop :=
  ∀ (c : C) (d : D), f (Sum.inr c) = Sum.inr d → g c = d

/-- Definitional unfolding of `Respects`. -/
theorem respects_def {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    Respects f g = ∀ (c : C) (d : D), f (Sum.inr c) = Sum.inr d → g c = d := rfl

/-- Characterization of `Respects f g`. -/
@[simp]
theorem respects_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} :
    Respects f g ↔ ∀ (c : C) (d : D), f (Sum.inr c) = Sum.inr d → g c = d := Iff.rfl

/-- `h : A ≃ B` respects `f : A ⊕ C ≃ B ⊕ D` on the left summand (`h ≪ f`) if whenever `f`
maps `a : A` into `B`, it agrees with `h` on `a`. -/
@[expose] def RespectsLeft {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B) : Prop :=
  Respects (swapSum f) h

/-- Definitional unfolding of `RespectsLeft`. -/
theorem respectsLeft_def {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B) :
    RespectsLeft f h = Respects (swapSum f) h := rfl

/-- Characterization of `RespectsLeft f h`. -/
@[simp]
theorem respectsLeft_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {h : A ≃ B} :
    RespectsLeft f h ↔ ∀ (a : A) (b : B), f (Sum.inl a) = Sum.inl b → h a = b := by
  simp only [RespectsLeft, respects_iff]
  constructor
  · intro H a b hab
    exact H a b (by simp [hab])
  · intro H a b hab
    rw [swapSum_apply_inr] at hab
    cases hfa : f (Sum.inl a) with
    | inl b' =>
      simp only [hfa, Sum.swap_inl, Sum.inr.injEq] at hab
      subst hab
      exact H a b' hfa
    | inr d => simp [hfa] at hab

/-- `g` respects `f` if and only if `g.symm` respects `f.symm`. -/
theorem respects_symm_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} :
    Respects f.symm g.symm ↔ Respects f g := by
  constructor
  · intro h c d hcd
    have hd : f.symm (Sum.inr d) = Sum.inr c := by rw [← hcd, f.symm_apply_apply]
    exact g.eq_symm_apply.mp (h d c hd).symm
  · intro h d c hdc
    have hc : f (Sum.inr c) = Sum.inr d := by rw [← hdc, f.apply_symm_apply]
    exact g.symm_apply_eq.mpr (h c d hc).symm

/-- `h` respects `f` on the left if and only if `h.symm` respects `f.symm` on the left. -/
theorem respectsLeft_symm_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {h : A ≃ B} :
    RespectsLeft f.symm h.symm ↔ RespectsLeft f h := by
  simpa [RespectsLeft, swapSum_symm] using respects_symm_iff (f := swapSum f) (g := h)

/-- Forward map of respectful subtraction `f \ g : A → B`. -/
private def respectfulSubFun {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) (a : A) : B :=
  match ha : f (Sum.inl a) with
  | Sum.inl b => b
  | Sum.inr d =>
    match hf : f (Sum.inr (g.symm d)) with
    | Sum.inl b => b
    | Sum.inr d' =>
      False.elim (by
        have hd : g (g.symm d) = d' := hg (g.symm d) d' hf
        rw [g.apply_symm_apply] at hd
        subst hd
        exact Sum.inr_ne_inl (f.injective (hf.trans ha.symm)))

private lemma respectfulSubFun_apply_inl {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    (hg : Respects f g) {a : A} {b : B} (h : f (Sum.inl a) = Sum.inl b) :
    respectfulSubFun f g hg a = b := by
  dsimp only [respectfulSubFun]
  split
  · rename_i b' h'
    exact Sum.inl.inj (h'.symm.trans h)
  · rename_i d h'
    exact absurd (h'.symm.trans h) Sum.inr_ne_inl

private lemma respectfulSubFun_apply_inr {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    (hg : Respects f g) {a : A} {d : D} (h : f (Sum.inl a) = Sum.inr d) :
    Sum.inl (respectfulSubFun f g hg a) = f (Sum.inr (g.symm d)) := by
  dsimp only [respectfulSubFun]
  split
  · rename_i b h'
    exact absurd (h'.symm.trans h) Sum.inl_ne_inr
  · rename_i d₀ h'
    obtain rfl : d₀ = d := Sum.inr.inj (h'.symm.trans h)
    split
    · rename_i b hf
      exact hf.symm
    · rename_i d' hf
      have hd : g (g.symm d₀) = d' := hg (g.symm d₀) d' hf
      rw [g.apply_symm_apply] at hd
      subst hd
      exact absurd (f.injective (hf.trans h'.symm)) Sum.inr_ne_inl

private lemma respectfulSubFun_left_inv {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) (a : A) :
    respectfulSubFun f.symm g.symm (respects_symm_iff.mpr hg)
      (respectfulSubFun f g hg a) = a := by
  cases hfa : f (Sum.inl a) with
  | inl b =>
    rw [respectfulSubFun_apply_inl hg hfa]
    have hfb : f.symm (Sum.inl b) = Sum.inl a := by rw [← hfa, f.symm_apply_apply]
    exact respectfulSubFun_apply_inl (respects_symm_iff.mpr hg) hfb
  | inr d =>
    have h1 := respectfulSubFun_apply_inr hg hfa
    set b := respectfulSubFun f g hg a
    have hfb : f.symm (Sum.inl b) = Sum.inr (g.symm d) := by rw [h1, f.symm_apply_apply]
    have h2 := respectfulSubFun_apply_inr (respects_symm_iff.mpr hg) hfb
    rw [g.symm.symm_apply_apply, ← hfa, f.symm_apply_apply] at h2
    exact Sum.inl.inj h2

/-- **Respectful subtraction** (`f \ g` in Section 2): given `f : A ⊕ C ≃ B ⊕ D`, `g : C ≃ D`,
and `g ≪ f`, produces the bijection `A ≃ B`. No finiteness assumption is needed. -/
def respectfulSdiff {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) : A ≃ B where
  toFun := respectfulSubFun f g hg
  invFun := respectfulSubFun f.symm g.symm (respects_symm_iff.mpr hg)
  left_inv := respectfulSubFun_left_inv f g hg
  right_inv := respectfulSubFun_left_inv f.symm g.symm (respects_symm_iff.mpr hg)

/-- Subtracting a left-respecting bijection `h : A ≃ B` from `f : A ⊕ C ≃ B ⊕ D` yields `C ≃ D`.
-/
def respectfulSdiffLeft {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B)
    (hh : RespectsLeft f h) : C ≃ D :=
  respectfulSdiff (swapSum f) h hh

/-- Definitional unfolding of `respectfulSdiffLeft`. -/
theorem respectfulSdiffLeft_def {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B)
    (hh : RespectsLeft f h) :
    respectfulSdiffLeft f h hh = respectfulSdiff (swapSum f) h hh := by
  unfold respectfulSdiffLeft
  rfl

/-- When `f (Sum.inl a) = Sum.inl b`, respectful subtraction sends `a` directly to `b`. -/
@[simp]
theorem respectfulSdiff_apply_inl {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    (hg : Respects f g) {a : A} {b : B} (h : f (Sum.inl a) = Sum.inl b) :
    respectfulSdiff f g hg a = b := by
  change respectfulSubFun f g hg a = b
  exact respectfulSubFun_apply_inl hg h

/-- When `f (Sum.inl a) = Sum.inr d`, respectful subtraction sends `a` to the `B`-part of
`f (Sum.inr (g.symm d))`. -/
theorem respectfulSdiff_apply_inr {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    (hg : Respects f g) {a : A} {d : D} (h : f (Sum.inl a) = Sum.inr d) :
    Sum.inl (respectfulSdiff f g hg a) = f (Sum.inr (g.symm d)) := by
  change Sum.inl (respectfulSubFun f g hg a) = f (Sum.inr (g.symm d))
  exact respectfulSubFun_apply_inr hg h

/-- Pointwise piecewise formula for respectful subtraction (`lrs.tex:217-219`):
`(f \ g)(x) = f(x)` if `f(x) ∈ B`, else `f(g⁻¹(f(x)))`. -/
theorem respectfulSdiff_apply {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    (hg : Respects f g) (a : A) :
    Sum.inl (respectfulSdiff f g hg a) =
      match f (Sum.inl a) with
      | Sum.inl b => Sum.inl b
      | Sum.inr d => f (Sum.inr (g.symm d)) := by
  cases hfa : f (Sum.inl a) with
  | inl b => simp [respectfulSdiff_apply_inl hg hfa]
  | inr d => exact respectfulSdiff_apply_inr hg hfa

/-- The inverse of `respectfulSdiff f g hg` is `respectfulSdiff f.symm g.symm`. -/
theorem respectfulSdiff_symm {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) :
    (respectfulSdiff f g hg).symm = respectfulSdiff f.symm g.symm (respects_symm_iff.mpr hg) := by
  ext b
  rfl

/-- When `f (Sum.inr c) = Sum.inr d`, `respectfulSdiffLeft` sends `c` directly to `d`. -/
@[simp]
theorem respectfulSdiffLeft_apply_inr {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {h : A ≃ B}
    (hh : RespectsLeft f h) {c : C} {d : D} (hcd : f (Sum.inr c) = Sum.inr d) :
    respectfulSdiffLeft f h hh c = d := by
  have hswap : swapSum f (Sum.inl c) = Sum.inl d := by simp [hcd]
  rw [respectfulSdiffLeft_def]
  exact respectfulSdiff_apply_inl hh hswap

/-- When `f (Sum.inr c) = Sum.inl b`, `respectfulSdiffLeft` sends `c` via `h.symm`. -/
theorem respectfulSdiffLeft_apply_inl {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {h : A ≃ B}
    (hh : RespectsLeft f h) {c : C} {b : B} (hcb : f (Sum.inr c) = Sum.inl b) :
    Sum.inr (respectfulSdiffLeft f h hh c) = f (Sum.inl (h.symm b)) := by
  have h1 : swapSum f (Sum.inl c) = Sum.inr b := by simp [hcb]
  have h2 := respectfulSdiff_apply_inr (f := swapSum f) (g := h) hh h1
  rw [respectfulSdiffLeft_def]
  have h3 := congrArg Sum.swap h2
  simpa using h3

/-- Moreover (part 1 of Proposition: Respectful subtraction): `f \ g ≪ f`. -/
theorem respectsLeft_respectfulSdiff {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) : RespectsLeft f (respectfulSdiff f g hg) := by
  rw [respectsLeft_iff]
  intro a b hab
  exact respectfulSdiff_apply_inl hg hab

/-- Moreover (part 2 of Proposition: Respectful subtraction): `f \ (f \ g) = g`. -/
theorem respectfulSdiffLeft_respectfulSdiff {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (hg : Respects f g) :
    respectfulSdiffLeft f (respectfulSdiff f g hg) (respectsLeft_respectfulSdiff f g hg) = g := by
  ext c
  cases hfc : f (Sum.inr c) with
  | inr d =>
    rw [respectfulSdiffLeft_apply_inr (respectsLeft_respectfulSdiff f g hg) hfc]
    exact (hg c d hfc).symm
  | inl b =>
    have hinl := respectfulSdiffLeft_apply_inl (respectsLeft_respectfulSdiff f g hg) hfc
    have hfb : f.symm (Sum.inl b) = Sum.inr c := by rw [← hfc, f.symm_apply_apply]
    have hstep := respectfulSdiff_apply_inr (respects_symm_iff.mpr hg) hfb
    change Sum.inl ((respectfulSdiff f g hg).symm b) = f.symm (Sum.inr (g.symm.symm c)) at hstep
    rw [Equiv.symm_symm] at hstep
    have h1 : f (Sum.inl ((respectfulSdiff f g hg).symm b)) = Sum.inr (g c) := by
      have := congrArg f hstep
      simpa using this
    rw [← hinl] at h1
    exact Sum.inr.inj h1

/-! ### 3. Sanity witness on finite types -/

/-- Non-degenerate respectful subtraction witness where `f` mixes `A = Fin 2` and `C = Fin 2`. -/
example :
    let f : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
      Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 2))
    let g : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
    Respects f g ∧
      respectfulSdiff f g (fun c d h ↦ by
        match c, d with
        | 0, 0 => rfl
        | 0, 1 => simp [f] at h
        | 1, 0 => simp [f, Equiv.swap_apply_of_ne_of_ne] at h
        | 1, 1 => rfl) = Equiv.refl (Fin 2) := by
  intro f g
  have hresp : Respects f g := fun c d h ↦ by
    match c, d with
    | 0, 0 => rfl
    | 0, 1 => simp [f] at h
    | 1, 0 => simp [f, Equiv.swap_apply_of_ne_of_ne] at h
    | 1, 1 => rfl
  refine ⟨hresp, ?_⟩
  ext x
  match x with
  | 0 =>
    have h0 : f (Sum.inl (0 : Fin 2)) = Sum.inr (0 : Fin 2) := by simp [f]
    have hs := respectfulSdiff_apply_inr (f := f) (g := g) hresp h0
    have hf0 : f (Sum.inr (g.symm (0 : Fin 2))) = Sum.inl (0 : Fin 2) := by simp [f, g]
    rw [hf0] at hs
    have hsinj : (respectfulSdiff f g hresp) 0 = 0 := Sum.inl.inj hs
    simp [hsinj, g]
  | 1 =>
    have h1 : f (Sum.inl (1 : Fin 2)) = Sum.inl (1 : Fin 2) := by
      simp [f, Equiv.swap_apply_of_ne_of_ne]
    rw [respectfulSdiff_apply_inl hresp h1]
    rfl

end RespectfulSubtraction

end Papers.arxiv_2203_13836
