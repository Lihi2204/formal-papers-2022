module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v2),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_06217.SyntaxAndContexts

/-!
# Canonical Normal-Form Contexts for Multimodal Logic

Formalization of canonical normal-form contexts `NormCtx`, collapsing adjacent locks between
tagged variable assumptions into a single trailing morphism, and proof of soundness and
completeness of context normalization (`NormCtx.normalize`) with respect to the context equality
judgement `EqCx` from Subsection 3.3 of G. A. Kavvos and Daniel Gratzer, *Under Lock and Key: A
Proof System for a Multimodal Logic* (arXiv:2211.06217v2,
`smtt.tex`).

## Main declarations

- **Canonical normal forms**: `MultimodalLogic.NormCtx`, `NormCtx.lock`, `NormCtx.extTop`,
  `NormCtx.locks`, `NormCtx.toPreContext`, `NormCtx.normalize`, and `NormCtx.append`.
- **Soundness and completeness**: `NormCtx.eqCx_toPreContext_normalize`, `EqCx.normalize_eq`,
  `MultimodalLogic.eqCx_iff_normalize_eq`, and `NormCtx.normalize_toPreContext`.

## Source correspondence

- `smtt.tex` (Subsection 3.3, lines 639–694 and 838–846):
  `\label{equation:ctxlockid}` and `\label{equation:ctxlockcomp}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u'

namespace MultimodalLogic

open CategoryTheory Bicategory

/-- Canonical normal-form context from root mode `r` to target mode `m`, collapsing all
adjacent locks between tagged variable assumptions into a single trailing morphism. -/
inductive NormCtx (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u') (r : M) :
    M → Type (max u v u') where
  /-- Base locked empty context from `r` to `m` via `μ : m ⟶ r`. -/
  | base {m : M} (μ : m ⟶ r) : NormCtx M PropVar r m
  /-- Tagged assumption `(μ | φ)` followed by a collapsed trailing lock `ξ : k ⟶ m`. -/
  | ext {m n k : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m) (φ : PreFormula M PropVar)
      (hφ : φ.IsWff n) (ξ : k ⟶ m) : NormCtx M PropVar r k

namespace NormCtx

section NormBasic

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Locking a normal-form context by `ν : k ⟶ m` composes `ν` onto the trailing lock. -/
def lock {r m k : M} : NormCtx M PropVar r m → (k ⟶ m) → NormCtx M PropVar r k
  | .base μ, ν => .base (ν ≫ μ)
  | .ext Γ μ φ hφ ξ, ν => .ext Γ μ φ hφ (ν ≫ ξ)

/-- Locking a `base` normal-form context composes onto its modality. -/
@[simp] theorem lock_base {r m k : M} (μ : m ⟶ r) (ν : k ⟶ m) :
    (NormCtx.base (PropVar := PropVar) μ).lock ν = .base (ν ≫ μ) := by simp [lock]

/-- Locking an `ext` normal-form context composes onto its trailing lock. -/
@[simp] theorem lock_ext {r m n k p : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) (ξ : k ⟶ m) (ν : p ⟶ k) :
    (Γ.ext μ φ hφ ξ).lock ν = Γ.ext μ φ hφ (ν ≫ ξ) := by simp [lock]

/-- Extending a normal-form context by a tagged formula `(μ | φ)` with trivial trailing lock
`𝟙 m`. -/
def extTop {r m n : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) : NormCtx M PropVar r m :=
  Γ.ext μ φ hφ (𝟙 m)

/-- Definitional expansion of `NormCtx.extTop`. -/
theorem extTop_def {r m n : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) :
    Γ.extTop μ φ hφ = Γ.ext μ φ hφ (𝟙 m) := by rfl

/-- Lock-composition morphism `m ⟶ r` of a normal-form context `NormCtx M PropVar r m`. -/
def locks {r : M} : ∀ {m : M}, NormCtx M PropVar r m → (m ⟶ r)
  | _, .base μ => μ
  | _, .ext Γ _ _ _ ξ => ξ ≫ Γ.locks

/-- `NormCtx.locks` on `base μ` is `μ`. -/
@[simp] theorem locks_base {r m : M} (μ : m ⟶ r) :
    (NormCtx.base (PropVar := PropVar) μ).locks = μ := by rfl

/-- `NormCtx.locks` on `ext Γ μ φ hφ ξ` is `ξ ≫ Γ.locks`. -/
@[simp] theorem locks_ext {r m n k : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) (ξ : k ⟶ m) :
    (Γ.ext μ φ hφ ξ).locks = ξ ≫ Γ.locks := by rfl

/-- Embedding a normal-form context back into `PreContext`. -/
def toPreContext {r : M} : ∀ {m : M}, NormCtx M PropVar r m → PreContext M PropVar
  | _, .base μ => PreContext.emp.lock μ
  | _, .ext Γ μ φ _ ξ => (Γ.toPreContext.ext μ φ).lock ξ

/-- `toPreContext` on `base μ` is `·, 🔒_μ`. -/
@[simp] theorem toPreContext_base {r m : M} (μ : m ⟶ r) :
    (NormCtx.base (PropVar := PropVar) μ).toPreContext = PreContext.emp.lock μ := by rfl

/-- `toPreContext` on `ext Γ μ φ hφ ξ` is `(Γ.toPreContext, (μ | φ)), 🔒_ξ`. -/
@[simp] theorem toPreContext_ext {r m n k : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) (ξ : k ⟶ m) :
    (Γ.ext μ φ hφ ξ).toPreContext = (Γ.toPreContext.ext μ φ).lock ξ := by rfl

/-- `toPreContext` on `extTop Γ μ φ hφ` is `(Γ.toPreContext, (μ | φ)), 🔒_{1_m}`. -/
@[simp] theorem toPreContext_extTop {r m n : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) :
    (Γ.extTop μ φ hφ).toPreContext = (Γ.toPreContext.ext μ φ).lock (𝟙 m) := by rfl

/-- The embedded pre-context `Γ.toPreContext` is a valid typed suffix from `r` to `m`. -/
theorem isExt_toPreContext {r m : M} (Γ : NormCtx M PropVar r m) :
    PreContext.IsExt r Γ.toPreContext m := by
  induction Γ with
  | base μ => exact (PreContext.IsExt.emp r).lock μ
  | ext Γ μ φ hφ ξ ih => exact (ih.ext μ hφ).lock ξ

/-- The embedded pre-context `Γ.toPreContext` is well-formed at mode `m`. -/
theorem isCx_toPreContext {r m : M} (Γ : NormCtx M PropVar r m) : Γ.toPreContext.IsCx m :=
  Γ.isExt_toPreContext.toIsCx

/-- Constructive normalization of a typed context suffix `IsExt r Γ m` into canonical form
`NormCtx M PropVar r m`. -/
def normalize : ∀ (Γ : PreContext M PropVar) {r m : M},
    PreContext.IsExt r Γ m → NormCtx M PropVar r m
  | .emp, r, _, h => (PreContext.isExt_emp_iff.mp h) ▸ .base (𝟙 r)
  | .ext Γ μ φ, _, _, h =>
    let ⟨hm, hΓ, hφ⟩ := PreContext.isExt_ext_iff.mp h
    hm.symm ▸ (normalize Γ hΓ).extTop μ φ hφ
  | .lock Γ μ, _, _, h =>
    let ⟨hm, hΓ⟩ := PreContext.isExt_lock_iff.mp h
    hm.symm ▸ (normalize Γ hΓ).lock μ

/-- Normalization of the empty suffix is `base (𝟙 m)`. -/
@[simp] theorem normalize_emp (m : M) :
    normalize (.emp : PreContext M PropVar) (.emp m) = .base (𝟙 m) := by rfl

/-- Normalization of a tagged extension is `extTop` of the normalized prefix. -/
@[simp] theorem normalize_ext {Γ : PreContext M PropVar} {r n m : M} (hΓ : PreContext.IsExt r Γ m)
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    normalize (Γ.ext μ φ) (hΓ.ext μ hφ) = (normalize Γ hΓ).extTop μ φ hφ := by rfl

/-- Normalization of a lock extension locks the normalized prefix. -/
@[simp] theorem normalize_lock {Γ : PreContext M PropVar} {r n m : M} (hΓ : PreContext.IsExt r Γ m)
    (μ : n ⟶ m) :
    normalize (Γ.lock μ) (hΓ.lock μ) = (normalize Γ hΓ).lock μ := by rfl

private theorem normalize_ext_of {Γ : PreContext M PropVar} {r n m : M}
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (h : PreContext.IsExt r (Γ.ext μ φ) m) :
    normalize (Γ.ext μ φ) h =
      (normalize Γ (PreContext.isExt_ext_iff.mp h).2.1).extTop μ φ
        (PreContext.isExt_ext_iff.mp h).2.2 := by rfl

private theorem normalize_lock_of {Γ : PreContext M PropVar} {r n m : M}
    (μ : n ⟶ m) (h : PreContext.IsExt r (Γ.lock μ) n) :
    normalize (Γ.lock μ) h = (normalize Γ (PreContext.isExt_lock_iff.mp h).2).lock μ := by rfl

/-- Concatenation of normal-form contexts by recursion on the right-hand normal context. -/
def append {r m : M} (Γ : NormCtx M PropVar r m) :
    ∀ {p : M}, NormCtx M PropVar m p → NormCtx M PropVar r p
  | _, .base μ => Γ.lock μ
  | _, .ext Δ μ φ hφ ξ => (Γ.append Δ).ext μ φ hφ ξ

/-- Appending a `base` normal context locks the left-hand context. -/
@[simp] theorem append_base {r m p : M} (Γ : NormCtx M PropVar r m) (μ : p ⟶ m) :
    Γ.append (.base μ) = Γ.lock μ := by rfl

/-- Appending an `ext` normal context commutes with `ext`. -/
@[simp] theorem append_ext {r m p n k : M} (Γ : NormCtx M PropVar r m)
    (Δ : NormCtx M PropVar m p) (μ : n ⟶ p) (φ : PreFormula M PropVar)
    (hφ : φ.IsWff n) (ξ : k ⟶ p) :
    Γ.append (Δ.ext μ φ hφ ξ) = (Γ.append Δ).ext μ φ hφ ξ := by rfl

/-- Appending an `extTop` normal context commutes with `extTop`. -/
@[simp] theorem append_extTop {r m p n : M} (Γ : NormCtx M PropVar r m)
    (Δ : NormCtx M PropVar m p) (μ : n ⟶ p) (φ : PreFormula M PropVar)
    (hφ : φ.IsWff n) :
    Γ.append (Δ.extTop μ φ hφ) = (Γ.append Δ).extTop μ φ hφ := by rfl

private theorem eqCx_toPreContext_lock {r m k : M} (Γ : NormCtx M PropVar r m) (ν : k ⟶ m) :
    EqCx (Γ.lock ν).toPreContext (Γ.toPreContext.lock ν) k := by
  cases Γ with
  | base μ => exact (EqCx.lockComp PreContext.IsCx.emp μ ν).symm
  | ext Γ μ φ hφ ξ => exact (EqCx.lockComp (Γ.isCx_toPreContext.ext μ hφ) ξ ν).symm

/-- Every normal-form representation embeds back to a pre-context equal under `EqCx`. -/
theorem eqCx_toPreContext_normalize {Γ : PreContext M PropVar} {r m : M}
    (h : PreContext.IsExt r Γ m) : EqCx (normalize Γ h).toPreContext Γ m := by
  induction Γ generalizing m with
  | emp => cases PreContext.isExt_emp_iff.mp h; exact EqCx.lockId .emp
  | ext Δ μ φ ih =>
    rcases PreContext.isExt_ext_iff.mp h with ⟨rfl, hΔ, hφ⟩
    have h₁ : EqCx (((normalize Δ hΔ).toPreContext.ext μ φ).lock (𝟙 _))
        ((normalize Δ hΔ).toPreContext.ext μ φ) _ :=
      EqCx.lockId ((normalize Δ hΔ).isCx_toPreContext.ext μ hφ)
    exact h₁.trans ((ih hΔ).ext μ hφ)
  | lock Δ ν ih =>
    rcases PreContext.isExt_lock_iff.mp h with ⟨rfl, hΔ⟩
    exact (eqCx_toPreContext_lock (normalize Δ hΔ) ν).trans ((ih hΔ).lock ν)

end NormBasic

section StrictNorm

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- Locking a normal-form context by the identity modality is the identity. -/
@[simp] theorem lock_id {r m : M} (Γ : NormCtx M PropVar r m) : Γ.lock (𝟙 m) = Γ := by
  cases Γ <;> simp

/-- Successive locking of a normal-form context collapses by morphism composition. -/
@[simp] theorem lock_lock {r m n k : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m) (ν : k ⟶ n) :
    (Γ.lock μ).lock ν = Γ.lock (ν ≫ μ) := by
  cases Γ <;> simp

/-- Locking an `extTop` normal-form context replaces the trivial trailing lock with `ν`. -/
@[simp] theorem lock_extTop {r m n k : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) (ν : k ⟶ m) :
    (Γ.extTop μ φ hφ).lock ν = Γ.ext μ φ hφ ν := by simp [extTop]

/-- `NormCtx.locks` ignores `extTop` extensions. -/
@[simp] theorem locks_extTop {r m n : M} (Γ : NormCtx M PropVar r m) (μ : n ⟶ m)
    (φ : PreFormula M PropVar) (hφ : φ.IsWff n) :
    (Γ.extTop μ φ hφ).locks = Γ.locks := by simp [extTop]

/-- `NormCtx.locks` on a locked normal context precomposes by the lock modality. -/
@[simp] theorem locks_lock {r m k : M} (Γ : NormCtx M PropVar r m) (ν : k ⟶ m) :
    (Γ.lock ν).locks = ν ≫ Γ.locks := by
  cases Γ <;> simp

/-- Embedding a normal-form context into `PreContext` preserves `locks`. -/
@[simp] theorem locks_toPreContext {r m : M} (Γ : NormCtx M PropVar r m) :
    Γ.toPreContext.locks Γ.isExt_toPreContext = Γ.locks := by
  induction Γ with
  | base μ => simp
  | ext Γ μ φ hφ ξ ih =>
    simp only [toPreContext_ext, locks_ext, PreContext.locks_lock_of, PreContext.locks_ext_of]
    exact congrArg (ξ ≫ ·) ih

/-- Normalizing a typed context suffix preserves `locks`. -/
@[simp] theorem locks_normalize {Γ : PreContext M PropVar} {r m : M}
    (h : PreContext.IsExt r Γ m) : (normalize Γ h).locks = Γ.locks h := by
  induction Γ generalizing m with
  | emp => cases PreContext.isExt_emp_iff.mp h; simp
  | ext Δ μ φ ih =>
    rcases PreContext.isExt_ext_iff.mp h with ⟨rfl, hΔ, hφ⟩
    rw [normalize_ext_of, PreContext.locks_ext_of, locks_extTop, ih hΔ]
  | lock Δ μ ih =>
    rcases PreContext.isExt_lock_iff.mp h with ⟨rfl, hΔ⟩
    rw [normalize_lock_of, PreContext.locks_lock_of, locks_lock, ih hΔ]

/-- Appending a locked normal context locks the concatenation. -/
@[simp] theorem append_lock {r m p k : M} (Γ : NormCtx M PropVar r m)
    (Δ : NormCtx M PropVar m p) (ν : k ⟶ p) :
    Γ.append (Δ.lock ν) = (Γ.append Δ).lock ν := by
  cases Δ <;> simp

/-- Concatenation of normal-form contexts reverses into morphism composition under `locks`. -/
@[simp] theorem locks_append {r m p : M} (Γ : NormCtx M PropVar r m)
    (Δ : NormCtx M PropVar m p) : (Γ.append Δ).locks = Δ.locks ≫ Γ.locks := by
  induction Δ with
  | base μ => simp
  | ext Δ μ φ hφ ξ ih => simp [ih]

/-- Concatenation of normal-form contexts is associative. -/
@[simp] theorem append_assoc {r m p q : M} (Γ : NormCtx M PropVar r m)
    (Δ : NormCtx M PropVar m p) (Θ : NormCtx M PropVar p q) :
    (Γ.append Δ).append Θ = Γ.append (Δ.append Θ) := by
  induction Θ with
  | base μ => simp
  | ext Θ μ φ hφ ξ ih => simp [ih]

/-- Appending `base (𝟙 m)` on the right is the identity. -/
theorem append_base_id {r m : M} (Γ : NormCtx M PropVar r m) :
    Γ.append (.base (𝟙 m)) = Γ := by simp

/-- Appending `base (𝟙 r)` on the left is the identity. -/
@[simp] theorem base_id_append {r m : M} (Γ : NormCtx M PropVar r m) :
    (NormCtx.base (PropVar := PropVar) (𝟙 r)).append Γ = Γ := by
  induction Γ with
  | base μ => simp
  | ext Δ μ φ hφ ξ ih => simp [ih]

/-- Normalization commutes with pre-context concatenation. -/
theorem normalize_append {Δ₁ Δ₂ : PreContext M PropVar} {r m p : M}
    (h₁ : PreContext.IsExt r Δ₁ m) (h₂ : PreContext.IsExt m Δ₂ p) :
    normalize (Δ₁.append Δ₂) (h₁.append h₂) =
      (normalize Δ₁ h₁).append (normalize Δ₂ h₂) := by
  induction Δ₂ generalizing p with
  | emp => cases PreContext.isExt_emp_iff.mp h₂; simp
  | ext Δ₂ μ φ ih =>
    rcases PreContext.isExt_ext_iff.mp h₂ with ⟨rfl, h₂', hφ⟩
    simp only [PreContext.append_ext, normalize_ext_of, append_extTop]
    exact congrArg (extTop · μ φ hφ) (ih h₂')
  | lock Δ₂ ν ih =>
    rcases PreContext.isExt_lock_iff.mp h₂ with ⟨rfl, h₂'⟩
    simp only [PreContext.append_lock, normalize_lock_of]
    exact (congrArg (lock · ν) (ih h₂')).trans (append_lock _ _ _).symm

/-- Round-trip identity: normalizing `Γ.toPreContext` recovers `Γ`. -/
@[simp] theorem normalize_toPreContext {r m : M} (Γ : NormCtx M PropVar r m) :
    normalize Γ.toPreContext Γ.isExt_toPreContext = Γ := by
  induction Γ with
  | base μ => simp
  | ext Γ μ φ hφ ξ ih =>
    exact (congrArg (fun x ↦ (x.extTop μ φ hφ).lock ξ) ih).trans (lock_extTop _ _ _ _ _)

end StrictNorm

end NormCtx

section NormalizeCompleteness

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- Context equality implies equality of canonical normal forms. -/
theorem EqCx.normalize_eq {Γ₁ Γ₂ : PreContext M PropVar} {r m : M}
    (h : EqCx Γ₁ Γ₂ m) (h₁ : PreContext.IsExt r Γ₁ m) (h₂ : PreContext.IsExt r Γ₂ m) :
    NormCtx.normalize Γ₁ h₁ = NormCtx.normalize Γ₂ h₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih h₂ h₁).symm
  | trans h₁₂ _ ih₁ ih₂ =>
    have hmid := h₁₂.isExt_left_iff.mp h₁
    exact (ih₁ h₁ hmid).trans (ih₂ hmid h₂)
  | ext _ μ hφ ih =>
    rcases PreContext.isExt_ext_iff.mp h₁ with ⟨_, h₁', _⟩
    rcases PreContext.isExt_ext_iff.mp h₂ with ⟨_, h₂', _⟩
    rw [NormCtx.normalize_ext_of, NormCtx.normalize_ext_of, ih h₁' h₂']
  | lock _ μ ih =>
    rcases PreContext.isExt_lock_iff.mp h₁ with ⟨_, h₁'⟩
    rcases PreContext.isExt_lock_iff.mp h₂ with ⟨_, h₂'⟩
    rw [NormCtx.normalize_lock_of, NormCtx.normalize_lock_of, ih h₁' h₂']
  | lockId _ =>
    rcases PreContext.isExt_lock_iff.mp h₁ with ⟨_, h₁'⟩
    rw [NormCtx.normalize_lock_of, NormCtx.lock_id]
  | lockComp _ μ ν =>
    rw [NormCtx.normalize_lock_of, NormCtx.normalize_lock_of, NormCtx.normalize_lock_of,
      NormCtx.lock_lock]

/-- Soundness and completeness of `NormCtx.normalize` for context equality `EqCx`. -/
theorem eqCx_iff_normalize_eq
    {Γ₁ Γ₂ : PreContext M PropVar} {m : M} :
    EqCx Γ₁ Γ₂ m ↔
      ∃ (r : M) (h₁ : PreContext.IsExt r Γ₁ m) (h₂ : PreContext.IsExt r Γ₂ m),
        NormCtx.normalize Γ₁ h₁ = NormCtx.normalize Γ₂ h₂ := by
  constructor
  · intro h
    rcases PreContext.isCx_iff_exists_isExt.mp h.left_isCx with ⟨r, h₁⟩
    have h₂ := h.isExt_left_iff.mp h₁
    exact ⟨r, h₁, h₂, h.normalize_eq h₁ h₂⟩
  · rintro ⟨r, h₁, h₂, heq⟩
    have h1 := NormCtx.eqCx_toPreContext_normalize h₁
    have h2 := NormCtx.eqCx_toPreContext_normalize h₂
    rw [heq] at h1
    exact h1.symm.trans h2

end NormalizeCompleteness

end MultimodalLogic

end Papers.arxiv_2211_06217

end
