module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2212_00831.FusionRing

import Mathlib.Tactic.Ring

/-!
# $6j$-Systems ($F$-Matrices) and Multiplicity-Free Anyon Systems

This module formalizes left and right fusion channels, admissible sextuples, invertible
$6j$-systems ($F$-matrices) satisfying the pentagon, triangle, and rigidity axioms, the
closed-form inverse construction from nonvanishing vacuum diagonal entries, and full
multiplicity-free anyon systems equipped with $R$-symbols and compatible pivotal structures.

## Main declarations

* `Papers.arxiv_2212_00831.LeftChannel` and `Papers.arxiv_2212_00831.RightChannel`:
  left and right intermediate fusion-channel subtypes, proved equinumerous in
  `card_leftChannel_eq_card_rightChannel`.
* `Papers.arxiv_2212_00831.AdmissibleSextuple`: four-vertex admissibility condition on
  `(a, b, c, d, e, f)`.
* `Papers.arxiv_2212_00831.SixJSystem`: invertible $6j$-system ($F$-matrix) with channel
  inverse `fInv`, pentagon, triangle, and rigidity axioms, plus channel-block matrices
  `channelMatrix` and `channelInvMatrix`.
* `Papers.arxiv_2212_00831.SixJSystem.ofVacuumDiagNeZero`: closed-form construction of the
  two-sided channel inverse `fInv` solely from the pentagon and triangle axioms and nonvanishing
  of `F (dual c) c (dual c) (dual c) one one`.
* `Papers.arxiv_2212_00831.AnyonSystem`: full multiplicity-free anyon system combining a fusion
  ring, $6j$-system, $R$-symbols satisfying the forward and reverse hexagon equations, and a
  compatible `±1`-valued pivotal structure.

## Source correspondence

* `source/anyon_systems.tex` (`\label[defn]{anyon system}`, items (i)–(vi), lines 5–59):
  `AdmissibleSextuple`, `SixJSystem`, `AnyonSystem`, `AnyonSystem.rSym_one_left`,
  `AnyonSystem.rSym_one_right`, and `AnyonSystem.pivotal_dual`.

## Source discrepancies and conventions

* In `source/anyon_systems.tex` (line 14), admissible sextuples `(a, b, c, d, e, f)` list three
  conditions (`e ∈ a × b`, `d ∈ e × c`, `f ∈ b × c`), omitting `d ∈ a × f`; `AdmissibleSextuple`
  includes all four fusion-tree vertex conditions so left and right channel blocks have equal
  cardinality, and `SixJSystem.zero_of_not_admissible_fourth` proves that the pentagon and
  triangle axioms already force `F a b c d e f = 0` whenever `d ∉ a × f`.
* In `source/anyon_systems.tex` (`\eqref{pent eqn}`, line 31), `[F^{ab\ell}_d]_{fk}` is a
  subscript misprint for `[F^{ab\ell}_e]_{fk}` (matching Figure 3, line 225).
* In `source/anyon_systems.tex` (line 35), the triangle condition `F^{abc}_d = I` for
  `1 ∈ {a, b, c}` means the unique admissible `1 × 1` channel entry equals `1` (`triangle_left`,
  `triangle_mid`, `triangle_right`), since left and right admissible channel labels need not
  coincide as elements of `I`.
* In `source/anyon_systems.tex` (`\eqref{hex eqn}`, line 46), the `-1` exponent branch has
  gauge-covariant indices `(R^{ca}_e)⁻¹`, `(R^{cb}_g)⁻¹`, `(R^{cf}_d)⁻¹` (matching Figure 6,
  lines 443–448, and `BraidedCategory.hexagon_forward`); when `R` is symmetric (`R^{xy}_z =
  R^{yx}_z`), this coincides with `(R^{ac}_e)⁻¹`, `(R^{bc}_g)⁻¹`, `(R^{fc}_d)⁻¹`
  (`AnyonSystem.hexagon_neg_of_symm`).
* In `source/anyon_systems.tex` (lines 54–56), the unique admissible channel subscripts on the
  three `F_{1}` factors in the pivotal axiom are `(c, a*)`, `(a*, b*)`, `(b*, c)` rather than
  `(a*, c)`, `(a*, a)`, `(b*, b)`.
-/

public section

namespace Papers.arxiv_2212_00831

open scoped Matrix

universe u

/-! ### Fusion channels, admissible sextuples, and $6j$-systems -/

section SixJ

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Left intermediate channel subtype `{e : I // e ∈ a × b ∧ d ∈ e × c}` for `(a × b) × c → d`. -/
abbrev LeftChannel (R : MultiplicityFreeFusionRing I) (a b c d : I) : Type u :=
  { e : I // R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d }

/-- Right intermediate channel subtype `{f : I // f ∈ b × c ∧ d ∈ a × f}` for `a × (b × c) → d`. -/
abbrev RightChannel (R : MultiplicityFreeFusionRing I) (a b c d : I) : Type u :=
  { f : I // R.AdmissibleTriple b c f ∧ R.AdmissibleTriple a f d }

/-- Associativity of the multiplicity-free fusion ring implies equal cardinalities for left and
right fusion channels of `(a, b, c, d)`. -/
theorem card_leftChannel_eq_card_rightChannel (R : MultiplicityFreeFusionRing I)
    (a b c d : I) :
    Fintype.card (LeftChannel R a b c d) = Fintype.card (RightChannel R a b c d) := by
  have hL : Fintype.card (LeftChannel R a b c d) = ∑ e : I, R.N a b e * R.N e c d := by
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases R.N_eq_zero_or_one a b e with h1 | h1 <;>
      rcases R.N_eq_zero_or_one e c d with h2 | h2 <;>
      simp [MultiplicityFreeFusionRing.admissibleTriple_iff, h1, h2]
  have hR : Fintype.card (RightChannel R a b c d) = ∑ f : I, R.N b c f * R.N a f d := by
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rcases R.N_eq_zero_or_one b c f with h1 | h1 <;>
      rcases R.N_eq_zero_or_one a f d with h2 | h2 <;>
      simp [MultiplicityFreeFusionRing.admissibleTriple_iff, h1, h2]
  rw [hL, hR, R.assoc a b c d]

/-- Complete four-vertex admissibility condition on a sextuple `(a, b, c, d, e, f)` indexing
`F^{abc}_{d; ef}`: `e ∈ a × b`, `d ∈ e × c`, `f ∈ b × c`, and `d ∈ a × f`. -/
def AdmissibleSextuple (R : MultiplicityFreeFusionRing I) (a b c d e f : I) : Prop :=
  R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d ∧
    R.AdmissibleTriple b c f ∧ R.AdmissibleTriple a f d

@[simp]
theorem admissibleSextuple_iff {R : MultiplicityFreeFusionRing I} {a b c d e f : I} :
    AdmissibleSextuple R a b c d e f ↔
      R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d ∧
        R.AdmissibleTriple b c f ∧ R.AdmissibleTriple a f d :=
  (Iff.rfl)

instance instDecidableAdmissibleSextuple (R : MultiplicityFreeFusionRing I)
    (a b c d e f : I) : Decidable (AdmissibleSextuple R a b c d e f) :=
  inferInstanceAs (Decidable (R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d ∧
    R.AdmissibleTriple b c f ∧ R.AdmissibleTriple a f d))

private theorem sum_subtype_eq_sum_of_zero {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (g : α → ℂ) (h0 : ∀ x, ¬ P x → g x = 0) :
    (∑ r : {x : α // P x}, g r.1) = ∑ x : α, g x := by
  have hmap : Finset.univ.map (Function.Embedding.subtype P) = Finset.univ.filter P := by
    ext x
    simp
  calc (∑ r : {x : α // P x}, g r.1)
      = ∑ x ∈ Finset.univ.map (Function.Embedding.subtype P), g x :=
          (Finset.sum_map Finset.univ (Function.Embedding.subtype P) g).symm
    _ = ∑ x : α, if P x then g x else 0 := by rw [hmap, Finset.sum_filter]
    _ = ∑ x : α, g x := Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : P x
          · simp [hx]
          · simp [hx, h0 x hx]

/-- An invertible $6j$-system ($F$-matrix) on a multiplicity-free fusion ring `R`. -/
structure SixJSystem (R : MultiplicityFreeFusionRing I) where
  /-- $6j$-symbol `F^{abc}_{d; ef}`. -/
  F : I → I → I → I → I → I → ℂ
  /-- Channel-restricted inverse $6j$-symbol `[(F^{abc}_d)⁻¹]_{fe}`. -/
  fInv : I → I → I → I → I → I → ℂ
  /-- Admissibility: `F^{abc}_{d; ef} = 0` off admissible sextuples. -/
  admissible_zero : ∀ a b c d e f : I, ¬ AdmissibleSextuple R a b c d e f → F a b c d e f = 0
  /-- Admissibility of the inverse block: `fInv a b c d f e = 0` off admissible sextuples. -/
  fInv_admissible_zero : ∀ a b c d f e : I,
    ¬ AdmissibleSextuple R a b c d e f → fInv a b c d f e = 0
  /-- Right inverse identity `F^{abc}_d * (F^{abc}_d)⁻¹ = I` on `LeftChannel`. -/
  mul_fInv : ∀ {a b c d e e' : I},
    R.AdmissibleTriple a b e → R.AdmissibleTriple e c d →
    R.AdmissibleTriple a b e' → R.AdmissibleTriple e' c d →
    ∑ f : I, F a b c d e f * fInv a b c d f e' = if e = e' then 1 else 0
  /-- Left inverse identity `(F^{abc}_d)⁻¹ * F^{abc}_d = I` on `RightChannel`. -/
  fInv_mul : ∀ {a b c d f f' : I},
    R.AdmissibleTriple b c f → R.AdmissibleTriple a f d →
    R.AdmissibleTriple b c f' → R.AdmissibleTriple a f' d →
    ∑ e : I, fInv a b c d f e * F a b c d e f' = if f = f' then 1 else 0
  /-- Pentagon equation
  `[F^{fcd}_e]_{gl} [F^{abl}_e]_{fk} = ∑_h [F^{abc}_g]_{fh} [F^{ahd}_e]_{gk} [F^{bcd}_k]_{hl}`. -/
  pentagon : ∀ a b c d e f g k l : I,
    F f c d e g l * F a b l e f k =
      ∑ h : I, F a b c g f h * F a h d e g k * F b c d k h l
  /-- Left triangle axiom for `F^{1 b c}_d`. -/
  triangle_left : ∀ b c d e f : I,
    F R.one b c d e f = if e = b ∧ f = d ∧ R.AdmissibleTriple b c d then 1 else 0
  /-- Middle triangle axiom for `F^{a 1 c}_d`. -/
  triangle_mid : ∀ a c d e f : I,
    F a R.one c d e f = if e = a ∧ f = c ∧ R.AdmissibleTriple a c d then 1 else 0
  /-- Right triangle axiom for `F^{a b 1}_d`. -/
  triangle_right : ∀ a b d e f : I,
    F a b R.one d e f = if e = d ∧ f = b ∧ R.AdmissibleTriple a b d then 1 else 0
  /-- Rigidity `[F^{a, a*, a}_a]_{1, 1} = [(F^{a*, a, a*}_{a*})⁻¹]_{1, 1}`. -/
  rigidity : ∀ a : I,
    F a (R.dual a) a a R.one R.one = fInv (R.dual a) a (R.dual a) (R.dual a) R.one R.one

namespace SixJSystem

variable {R : MultiplicityFreeFusionRing I}

/-- The inverse `fInv` of a `SixJSystem` is uniquely determined by `F`. -/
@[ext]
theorem ext {S₁ S₂ : SixJSystem R} (hF : S₁.F = S₂.F) : S₁ = S₂ := by
  cases S₁ with
  | mk F₁ fInv₁ hadm₁ hinvadm₁ hmul₁ hfmul₁ hp₁ htl₁ htm₁ htr₁ hrig₁ =>
  cases S₂ with
  | mk F₂ fInv₂ hadm₂ hinvadm₂ hmul₂ hfmul₂ hp₂ htl₂ htm₂ htr₂ hrig₂ =>
  simp only at hF
  subst hF
  congr
  funext a b c d f e
  by_cases hsex : AdmissibleSextuple R a b c d e f
  · rcases hsex with ⟨habe, hecd, hbcf, hafd⟩
    calc fInv₁ a b c d f e
        = ∑ f' : I, (if f = f' then (1 : ℂ) else 0) * fInv₁ a b c d f' e := by simp
      _ = ∑ f' : I, (∑ e' : I, fInv₂ a b c d f e' * F₁ a b c d e' f') * fInv₁ a b c d f' e := by
          refine Finset.sum_congr rfl fun f' _ ↦ ?_
          by_cases hf' : R.AdmissibleTriple b c f' ∧ R.AdmissibleTriple a f' d
          · rw [hfmul₂ hbcf hafd hf'.1 hf'.2]
          · have hzero : fInv₁ a b c d f' e = 0 :=
              hinvadm₁ a b c d f' e (fun hs ↦ hf' ⟨hs.2.2.1, hs.2.2.2⟩)
            simp [hzero]
      _ = ∑ e' : I, fInv₂ a b c d f e' * (∑ f' : I, F₁ a b c d e' f' * fInv₁ a b c d f' e) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ ↦ by rw [Finset.mul_sum]
      _ = ∑ e' : I, fInv₂ a b c d f e' * (if e' = e then 1 else 0) := by
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          by_cases he' : R.AdmissibleTriple a b e' ∧ R.AdmissibleTriple e' c d
          · rw [hmul₁ he'.1 he'.2 habe hecd]
          · have hzero : fInv₂ a b c d f e' = 0 :=
              hinvadm₂ a b c d f e' (fun hs ↦ he' ⟨hs.1, hs.2.1⟩)
            simp [hzero]
      _ = fInv₂ a b c d f e := by simp
  · rw [hinvadm₁ a b c d f e hsex, hinvadm₂ a b c d f e hsex]

/-- Even if only the three conditions `e ∈ a × b`, `d ∈ e × c`, `f ∈ b × c` are assumed, the
pentagon and right-triangle axioms alone force `F a b c d e f = 0` whenever `d ∉ a × f`. -/
theorem zero_of_not_admissible_fourth (F : I → I → I → I → I → I → ℂ)
    (hpent : ∀ a b c d e f g k l : I,
      F f c d e g l * F a b l e f k =
        ∑ h : I, F a b c g f h * F a h d e g k * F b c d k h l)
    (htr : ∀ a b d e f : I,
      F a b R.one d e f = if e = d ∧ f = b ∧ R.AdmissibleTriple a b d then 1 else 0)
    {a b c d e f : I} (hecd : R.AdmissibleTriple e c d) (hnot : ¬ R.AdmissibleTriple a f d) :
    F a b c d e f = 0 := by
  have hp := hpent a b c R.one d e d f c
  have h1 : F e c R.one d d c = 1 := by simp [htr, hecd]
  rw [h1, one_mul] at hp
  rw [hp]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have h2 : F a h R.one d d f = 0 := by
    rw [htr]
    by_cases hEq : f = h
    · subst hEq; simp [hnot]
    · simp [hEq]
  rw [h2, mul_zero, zero_mul]

/-- Channel-restricted matrix `F^{abc}_d : LeftChannel × RightChannel → ℂ`. -/
def channelMatrix (S : SixJSystem R) (a b c d : I) :
    Matrix (LeftChannel R a b c d) (RightChannel R a b c d) ℂ :=
  Matrix.of fun e f ↦ S.F a b c d e.1 f.1

/-- Channel-restricted inverse matrix `(F^{abc}_d)⁻¹ : RightChannel × LeftChannel → ℂ`. -/
def channelInvMatrix (S : SixJSystem R) (a b c d : I) :
    Matrix (RightChannel R a b c d) (LeftChannel R a b c d) ℂ :=
  Matrix.of fun f e ↦ S.fInv a b c d f.1 e.1

@[simp]
theorem channelMatrix_mul_channelInvMatrix (S : SixJSystem R) (a b c d : I) :
    S.channelMatrix a b c d * S.channelInvMatrix a b c d = 1 := by
  ext e e'
  simp only [channelMatrix, channelInvMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [sum_subtype_eq_sum_of_zero (fun x ↦ R.AdmissibleTriple b c x ∧ R.AdmissibleTriple a x d)
    (fun x ↦ S.F a b c d e.1 x * S.fInv a b c d x e'.1) fun x hx ↦ by
      rw [S.admissible_zero a b c d e.1 x (fun hs ↦ hx ⟨hs.2.2.1, hs.2.2.2⟩), zero_mul]]
  rw [S.mul_fInv e.2.1 e.2.2 e'.2.1 e'.2.2]
  simp [Subtype.ext_iff]

@[simp]
theorem channelInvMatrix_mul_channelMatrix (S : SixJSystem R) (a b c d : I) :
    S.channelInvMatrix a b c d * S.channelMatrix a b c d = 1 := by
  ext f f'
  simp only [channelMatrix, channelInvMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [sum_subtype_eq_sum_of_zero (fun x ↦ R.AdmissibleTriple a b x ∧ R.AdmissibleTriple x c d)
    (fun x ↦ S.fInv a b c d f.1 x * S.F a b c d x f'.1) fun x hx ↦ by
      rw [S.admissible_zero a b c d x f'.1 (fun hs ↦ hx ⟨hs.1, hs.2.1⟩), mul_zero]]
  rw [S.fInv_mul f.2.1 f.2.2 f'.2.1 f'.2.2]
  simp [Subtype.ext_iff]

/-- Left triangle identity for `fInv`. -/
theorem fInv_triangle_left (S : SixJSystem R) (b c d f e : I) :
    S.fInv R.one b c d f e = if e = b ∧ f = d ∧ R.AdmissibleTriple b c d then 1 else 0 := by
  by_cases h : e = b ∧ f = d ∧ R.AdmissibleTriple b c d
  · rcases h with ⟨rfl, rfl, hbcd⟩
    have hmul := S.fInv_mul (a := R.one) (b := e) (c := c) (d := f) (f := f) (f' := f)
      hbcd (by simp) hbcd (by simp)
    simp only [↓reduceIte] at hmul
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨rfl, rfl, hbcd⟩ hnot), ← hmul]
    rw [Finset.sum_eq_single e]
    · simp [S.triangle_left, hbcd]
    · intro x _ hxe
      simp [S.triangle_left, hxe]
    · intro he; exact absurd (Finset.mem_univ e) he
  · rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos h)]
    refine S.fInv_admissible_zero R.one b c d f e fun hs ↦ h ?_
    have heb : b = e := R.admissibleTriple_one_left.mp hs.1
    have hfd : f = d := R.admissibleTriple_one_left.mp hs.2.2.2
    subst heb hfd
    exact ⟨rfl, rfl, hs.2.1⟩

/-- Middle triangle identity for `fInv`. -/
theorem fInv_triangle_mid (S : SixJSystem R) (a c d f e : I) :
    S.fInv a R.one c d f e = if e = a ∧ f = c ∧ R.AdmissibleTriple a c d then 1 else 0 := by
  by_cases h : e = a ∧ f = c ∧ R.AdmissibleTriple a c d
  · rcases h with ⟨rfl, rfl, hacd⟩
    have hmul := S.fInv_mul (a := e) (b := R.one) (c := f) (d := d) (f := f) (f' := f)
      (by simp) hacd (by simp) hacd
    simp only [↓reduceIte] at hmul
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨rfl, rfl, hacd⟩ hnot), ← hmul]
    rw [Finset.sum_eq_single e]
    · simp [S.triangle_mid, hacd]
    · intro x _ hxe
      simp [S.triangle_mid, hxe]
    · intro he; exact absurd (Finset.mem_univ e) he
  · rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos h)]
    refine S.fInv_admissible_zero a R.one c d f e fun hs ↦ h ?_
    have hea : a = e := R.admissibleTriple_one_right.mp hs.1
    have hfc : c = f := R.admissibleTriple_one_left.mp hs.2.2.1
    subst hea hfc
    exact ⟨rfl, rfl, hs.2.1⟩

/-- Right triangle identity for `fInv`. -/
theorem fInv_triangle_right (S : SixJSystem R) (a b d f e : I) :
    S.fInv a b R.one d f e = if e = d ∧ f = b ∧ R.AdmissibleTriple a b d then 1 else 0 := by
  by_cases h : e = d ∧ f = b ∧ R.AdmissibleTriple a b d
  · rcases h with ⟨rfl, rfl, habd⟩
    have hmul := S.fInv_mul (a := a) (b := f) (c := R.one) (d := e) (f := f) (f' := f)
      (by simp) habd (by simp) habd
    simp only [↓reduceIte] at hmul
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨rfl, rfl, habd⟩ hnot), ← hmul]
    rw [Finset.sum_eq_single e]
    · simp [S.triangle_right, habd]
    · intro x _ hxe
      simp [S.triangle_right, hxe]
    · intro he; exact absurd (Finset.mem_univ e) he
  · rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos h)]
    refine S.fInv_admissible_zero a b R.one d f e fun hs ↦ h ?_
    have hed : e = d := R.admissibleTriple_one_right.mp hs.2.1
    have hfb : b = f := R.admissibleTriple_one_right.mp hs.2.2.1
    subst hed hfb
    exact ⟨rfl, rfl, hs.1⟩

/-- Helper expression for the closed-form channel inverse of `F` constructed via the pentagon and
right-triangle identities. -/
private noncomputable def closedFormFInv (R : MultiplicityFreeFusionRing I)
    (F : I → I → I → I → I → I → ℂ) (a b c g h e : I) : ℂ :=
  if AdmissibleSextuple R a b c g e h then
    (F a h (R.dual c) e g b * F b c (R.dual c) b h R.one) * (F e c (R.dual c) e g R.one)⁻¹
  else 0

/-- Smart constructor building a full `SixJSystem` (including its two-sided channel inverse `fInv`)
from `F`, admissibility, pentagon, triangle, nonvanishing of the vacuum diagonal entries
`F (dual c) c (dual c) (dual c) one one ≠ 0`, and rigidity. -/
noncomputable def ofVacuumDiagNeZero (F : I → I → I → I → I → I → ℂ)
    (hadm : ∀ a b c d e f : I, ¬ AdmissibleSextuple R a b c d e f → F a b c d e f = 0)
    (hpent : ∀ a b c d e f g k l : I,
      F f c d e g l * F a b l e f k =
        ∑ h : I, F a b c g f h * F a h d e g k * F b c d k h l)
    (htl : ∀ b c d e f : I,
      F R.one b c d e f = if e = b ∧ f = d ∧ R.AdmissibleTriple b c d then 1 else 0)
    (htm : ∀ a c d e f : I,
      F a R.one c d e f = if e = a ∧ f = c ∧ R.AdmissibleTriple a c d then 1 else 0)
    (htr : ∀ a b d e f : I,
      F a b R.one d e f = if e = d ∧ f = b ∧ R.AdmissibleTriple a b d then 1 else 0)
    (hdiag : ∀ c : I, F (R.dual c) c (R.dual c) (R.dual c) R.one R.one ≠ 0)
    (hrig_inv : ∀ a : I,
      ∀ (G : I → I → ℂ),
        (∀ f e : I, ¬ AdmissibleSextuple R (R.dual a) a (R.dual a) (R.dual a) e f → G f e = 0) →
        (∀ e e' : I,
          R.AdmissibleTriple (R.dual a) a e → R.AdmissibleTriple e (R.dual a) (R.dual a) →
          R.AdmissibleTriple (R.dual a) a e' → R.AdmissibleTriple e' (R.dual a) (R.dual a) →
          ∑ f : I, F (R.dual a) a (R.dual a) (R.dual a) e f * G f e' =
            if e = e' then 1 else 0) →
        F a (R.dual a) a a R.one R.one = G R.one R.one) :
    SixJSystem R := by
  have hcap_ne_zero : ∀ {f c g : I}, R.AdmissibleTriple f c g →
      F f c (R.dual c) f g R.one ≠ 0 := by
    intro f c g hfcg
    have hp := hpent (R.dual g) f c (R.dual c) (R.dual c) (R.dual c) R.one f R.one
    have hadm_gf : R.AdmissibleTriple (R.dual g) f (R.dual c) :=
      R.admissibleTriple_comm.mp
        (R.admissibleTriple_dual_rot.mp (R.admissibleTriple_comm.mp hfcg))
    have htr1 : F (R.dual g) f R.one (R.dual c) (R.dual c) f = 1 := by simp [htr, hadm_gf]
    rw [htr1, mul_one] at hp
    have hsum : (∑ h : I, F (R.dual g) f c R.one (R.dual c) h *
        F (R.dual g) h (R.dual c) (R.dual c) R.one f * F f c (R.dual c) f h R.one) =
        F (R.dual g) f c R.one (R.dual c) g *
          F (R.dual g) g (R.dual c) (R.dual c) R.one f * F f c (R.dual c) f g R.one := by
      refine Finset.sum_eq_single g (fun h _ hne ↦ ?_) (fun hg ↦ absurd (Finset.mem_univ g) hg)
      have hzero : F (R.dual g) f c R.one (R.dual c) h = 0 := by
        refine hadm _ _ _ _ _ _ fun hs ↦ hne ?_
        have h1 := R.admissibleTriple_one_out.mp hs.2.2.2
        simpa using h1
      rw [hzero, zero_mul, zero_mul]
    rw [hsum] at hp
    intro hzero
    rw [hzero, mul_zero] at hp
    exact hdiag c hp
  have hmul_right : ∀ {a b c g e e' : I},
      R.AdmissibleTriple a b e → R.AdmissibleTriple e c g →
      R.AdmissibleTriple a b e' → R.AdmissibleTriple e' c g →
      ∑ h : I, F a b c g e h * closedFormFInv R F a b c g h e' = if e = e' then 1 else 0 := by
    intro a b c g e e' habe hecg habe' he'cg
    have hne : F e' c (R.dual c) e' g R.one ≠ 0 := hcap_ne_zero he'cg
    have hp := hpent a b c (R.dual c) e' e g b R.one
    have htr_val : F a b R.one e' e b = if e = e' then 1 else 0 := by
      rw [htr a b e' e b]
      by_cases hee : e = e'
      · subst hee; simp [habe]
      · simp [hee]
    rw [htr_val] at hp
    have hlhs : F e c (R.dual c) e' g R.one * (if e = e' then (1 : ℂ) else 0) =
        if e = e' then F e' c (R.dual c) e' g R.one else 0 := by
      split_ifs with hee
      · subst hee; ring
      · ring
    rw [hlhs] at hp
    have hsum_eq : (∑ h : I, F a b c g e h * closedFormFInv R F a b c g h e') =
        (∑ h : I, F a b c g e h * F a h (R.dual c) e' g b * F b c (R.dual c) b h R.one) *
          (F e' c (R.dual c) e' g R.one)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hrh : R.AdmissibleTriple b c h ∧ R.AdmissibleTriple a h g
      · have hsex' : AdmissibleSextuple R a b c g e' h := ⟨habe', he'cg, hrh.1, hrh.2⟩
        have hcf : closedFormFInv R F a b c g h e' =
            (F a h (R.dual c) e' g b * F b c (R.dual c) b h R.one) *
              (F e' c (R.dual c) e' g R.one)⁻¹ := by
          simp only [closedFormFInv]
          exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hsex' hnot)
        rw [hcf]
        ring
      · have hF0 : F a b c g e h = 0 :=
          hadm a b c g e h (fun hs ↦ hrh ⟨hs.2.2.1, hs.2.2.2⟩)
        simp [hF0]
    rw [hsum_eq, ← hp]
    split_ifs with hee
    · exact mul_inv_cancel₀ hne
    · exact zero_mul _
  have hfInv_adm : ∀ a b c d h e : I,
      ¬ AdmissibleSextuple R a b c d e h → closedFormFInv R F a b c d h e = 0 := by
    intro a b c d h e hnot
    simp only [closedFormFInv]
    exact ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hnot)
  have hmul_left : ∀ {a b c g h h' : I},
      R.AdmissibleTriple b c h → R.AdmissibleTriple a h g →
      R.AdmissibleTriple b c h' → R.AdmissibleTriple a h' g →
      ∑ e : I, closedFormFInv R F a b c g h e * F a b c g e h' = if h = h' then 1 else 0 := by
    intro a b c g h h' hbch hahg hbch' hahg'
    let ev : LeftChannel R a b c g ≃ RightChannel R a b c g :=
      Fintype.equivOfCardEq (card_leftChannel_eq_card_rightChannel R a b c g)
    let A : Matrix (LeftChannel R a b c g) (LeftChannel R a b c g) ℂ :=
      Matrix.of fun e l ↦ F a b c g e.1 (ev l).1
    let B : Matrix (LeftChannel R a b c g) (LeftChannel R a b c g) ℂ :=
      Matrix.of fun l e ↦ closedFormFInv R F a b c g (ev l).1 e.1
    have hAB : A * B = 1 := by
      ext e₁ e₂
      simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [ev.sum_comp (fun r ↦ F a b c g e₁.1 r.1 * closedFormFInv R F a b c g r.1 e₂.1)]
      rw [sum_subtype_eq_sum_of_zero
        (fun x ↦ R.AdmissibleTriple b c x ∧ R.AdmissibleTriple a x g)
        (fun x ↦ F a b c g e₁.1 x * closedFormFInv R F a b c g x e₂.1) fun x hx ↦ by
          rw [hadm a b c g e₁.1 x (fun hs ↦ hx ⟨hs.2.2.1, hs.2.2.2⟩), zero_mul]]
      rw [hmul_right e₁.2.1 e₁.2.2 e₂.2.1 e₂.2.2]
      simp [Subtype.ext_iff]
    have hBA : B * A = 1 := _root_.mul_eq_one_comm.mp hAB
    let r₁ : RightChannel R a b c g := ⟨h, hbch, hahg⟩
    let r₂ : RightChannel R a b c g := ⟨h', hbch', hahg'⟩
    have hentry := congr_fun (congr_fun hBA (ev.symm r₁)) (ev.symm r₂)
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Equiv.apply_symm_apply] at hentry
    rw [← sum_subtype_eq_sum_of_zero
      (fun x ↦ R.AdmissibleTriple a b x ∧ R.AdmissibleTriple x c g)
      (fun x ↦ closedFormFInv R F a b c g h x * F a b c g x h') fun x hx ↦ by
        rw [hadm a b c g x h' (fun hs ↦ hx ⟨hs.1, hs.2.1⟩), mul_zero]]
    calc (∑ e : LeftChannel R a b c g, closedFormFInv R F a b c g h e.1 * F a b c g e.1 h')
        = if ev.symm r₁ = ev.symm r₂ then (1 : ℂ) else 0 := hentry
      _ = if h = h' then 1 else 0 := by simp [r₁, r₂, Subtype.ext_iff]
  exact
    { F := F
      fInv := closedFormFInv R F
      admissible_zero := hadm
      fInv_admissible_zero := hfInv_adm
      mul_fInv := hmul_right
      fInv_mul := hmul_left
      pentagon := hpent
      triangle_left := htl
      triangle_mid := htm
      triangle_right := htr
      rigidity := fun a ↦ hrig_inv a (closedFormFInv R F (R.dual a) a (R.dual a) (R.dual a))
        (hfInv_adm (R.dual a) a (R.dual a) (R.dual a))
        (fun _ _ h₁ h₂ h₃ h₄ ↦ hmul_right h₁ h₂ h₃ h₄) }

end SixJSystem

end SixJ

/-! ### Multiplicity-free anyon systems -/

/-- A multiplicity-free anyon system on a finite label set `I`: a multiplicity-free fusion ring,
an invertible $6j$-system `sixJ`, nonvanishing $R$-symbols satisfying the positive and negative
hexagon equations, and a compatible `±1`-valued pivotal structure. -/
structure AnyonSystem (I : Type u) [Fintype I] [DecidableEq I]
    extends MultiplicityFreeFusionRing I where
  /-- Underlying $6j$-system ($F$-matrix and channel inverse). -/
  sixJ : SixJSystem toMultiplicityFreeFusionRing
  /-- $R$-symbol (`3j`-symbol / braiding scalar) `R^{ab}_c`. -/
  rSym : I → I → I → ℂ
  /-- Nonvanishing of `R^{ab}_c` on admissible triples. -/
  rSym_ne_zero : ∀ {a b c : I}, toMultiplicityFreeFusionRing.AdmissibleTriple a b c →
    rSym a b c ≠ 0
  /-- Positive-exponent hexagon equation
  `R^{ac}_e F^{acb}_{d; eg} R^{bc}_g = ∑_f F^{cab}_{d; ef} R^{fc}_d F^{abc}_{d; fg}`. -/
  hexagon_pos : ∀ a b c d e g : I,
    rSym a c e * sixJ.F a c b d e g * rSym b c g =
      ∑ f : I, sixJ.F c a b d e f * rSym f c d * sixJ.F a b c d f g
  /-- Negative-exponent hexagon equation (gauge-covariant form matching Figure 6):
  `(R^{ca}_e)⁻¹ F^{acb}_{d; eg} (R^{cb}_g)⁻¹ = ∑_f F^{cab}_{d; ef} (R^{cf}_d)⁻¹ F^{abc}_{d; fg}`. -/
  hexagon_neg : ∀ a b c d e g : I,
    (rSym c a e)⁻¹ * sixJ.F a c b d e g * (rSym c b g)⁻¹ =
      ∑ f : I, sixJ.F c a b d e f * (rSym c f d)⁻¹ * sixJ.F a b c d f g
  /-- Pivotal sign `t_a ∈ {1, -1}`. -/
  pivotal : I → ℂ
  /-- Every pivotal value lies in `{1, -1}`. -/
  pivotal_eq_one_or_neg_one : ∀ a : I, pivotal a = 1 ∨ pivotal a = -1
  /-- Vacuum normalization `t_1 = 1`. -/
  pivotal_one : pivotal one = 1
  /-- Pivotal compatibility on admissible triples `(a, b, c)`:
  `t_a t_b t_c = [F^{a, b, c*}_1]_{c, a*} [F^{b, c*, a}_1]_{a*, b*} [F^{c*, a, b}_1]_{b*, c}`. -/
  pivotal_compat : ∀ {a b c : I}, toMultiplicityFreeFusionRing.AdmissibleTriple a b c →
    pivotal a * pivotal b * pivotal c =
      sixJ.F a b (dual c) one c (dual a) *
        sixJ.F b (dual c) a one (dual a) (dual b) *
        sixJ.F (dual c) a b one (dual b) c

namespace AnyonSystem

variable {I : Type u} [Fintype I] [DecidableEq I] (A : AnyonSystem I)

/-- Shorthand for `A.sixJ.F`. -/
abbrev F : I → I → I → I → I → I → ℂ :=
  A.sixJ.F

/-- Shorthand for `A.sixJ.fInv`. -/
abbrev fInv : I → I → I → I → I → I → ℂ :=
  A.sixJ.fInv

/-- When the braiding is symmetric in its upper indices (`R^{xy}_z = R^{yx}_z`), the negative
hexagon equation matches the unswapped `-1` exponent formula in `\eqref{hex eqn}`. -/
theorem hexagon_neg_of_symm (hsym : ∀ x y z : I, A.rSym x y z = A.rSym y x z)
    (a b c d e g : I) :
    (A.rSym a c e)⁻¹ * A.F a c b d e g * (A.rSym b c g)⁻¹ =
      ∑ f : I, A.F c a b d e f * (A.rSym f c d)⁻¹ * A.F a b c d f g := by
  simpa only [hsym c a e, hsym c b g, hsym c _ d] using A.hexagon_neg a b c d e g

/-- Braiding with the vacuum on the left is trivial: `R^{1, c}_c = 1`. -/
@[simp]
theorem rSym_one_left (c : I) : A.rSym A.one c c = 1 := by
  have hhex := A.hexagon_pos A.one A.one c c c c
  have hF1 : A.sixJ.F A.one c A.one c c c = 1 := by simp [A.sixJ.triangle_left]
  rw [hF1, mul_one] at hhex
  have hrhs : (∑ f : I, A.sixJ.F c A.one A.one c c f * A.rSym f c c *
      A.sixJ.F A.one A.one c c f c) = A.rSym A.one c c := by
    rw [Finset.sum_eq_single A.one]
    · simp [A.sixJ.triangle_mid]
    · intro f _ hf
      have h0 : A.sixJ.F c A.one A.one c c f = 0 := by simp [A.sixJ.triangle_mid, hf]
      rw [h0, zero_mul, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ A.one) h1
  rw [hrhs] at hhex
  have hne : A.rSym A.one c c ≠ 0 := A.rSym_ne_zero (by simp)
  exact mul_left_cancel₀ hne (hhex.trans (mul_one _).symm)

/-- Braiding with the vacuum on the right is trivial: `R^{a, 1}_a = 1`. -/
@[simp]
theorem rSym_one_right (a : I) : A.rSym a A.one a = 1 := by
  have hhex := A.hexagon_neg A.one A.one a a a a
  have hF1 : A.sixJ.F A.one a A.one a a a = 1 := by simp [A.sixJ.triangle_left]
  rw [hF1, mul_one] at hhex
  have hrhs : (∑ f : I, A.sixJ.F a A.one A.one a a f * (A.rSym a f a)⁻¹ *
      A.sixJ.F A.one A.one a a f a) = (A.rSym a A.one a)⁻¹ := by
    rw [Finset.sum_eq_single A.one]
    · simp [A.sixJ.triangle_mid]
    · intro f _ hf
      have h0 : A.sixJ.F a A.one A.one a a f = 0 := by simp [A.sixJ.triangle_mid, hf]
      rw [h0, zero_mul, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ A.one) h1
  rw [hrhs] at hhex
  have hne : (A.rSym a A.one a)⁻¹ ≠ 0 := inv_ne_zero (A.rSym_ne_zero (by simp))
  have hinv_one : (A.rSym a A.one a)⁻¹ = 1 :=
    mul_left_cancel₀ hne (hhex.trans (mul_one _).symm)
  exact inv_eq_one.mp hinv_one

@[simp]
theorem pivotal_mul_self (a : I) : A.pivotal a * A.pivotal a = 1 := by
  rcases A.pivotal_eq_one_or_neg_one a with h | h <;> simp [h]

theorem pivotal_ne_zero (a : I) : A.pivotal a ≠ 0 := by
  rcases A.pivotal_eq_one_or_neg_one a with h | h <;> simp [h]

/-- Conjugation preserves the pivotal sign: `t_{a*} = t_a`. -/
@[simp]
theorem pivotal_dual (a : I) : A.pivotal (A.dual a) = A.pivotal a := by
  have hadm : A.AdmissibleTriple a (A.dual a) A.one := by simp
  have hcompat := A.pivotal_compat hadm
  rw [A.pivotal_one, mul_one] at hcompat
  have h1 : A.sixJ.F a (A.dual a) (A.dual A.one) A.one A.one (A.dual a) = 1 := by
    simp [A.sixJ.triangle_right]
  have h2 : A.sixJ.F (A.dual a) (A.dual A.one) a A.one (A.dual a) (A.dual (A.dual a)) = 1 := by
    simp [A.sixJ.triangle_mid]
  have h3 : A.sixJ.F (A.dual A.one) a (A.dual a) A.one (A.dual (A.dual a)) A.one = 1 := by
    simp [A.sixJ.triangle_left]
  rw [h1, h2, h3, one_mul, one_mul] at hcompat
  calc A.pivotal (A.dual a)
      = 1 * A.pivotal (A.dual a) := (one_mul _).symm
    _ = (A.pivotal a * A.pivotal a) * A.pivotal (A.dual a) := by rw [A.pivotal_mul_self]
    _ = A.pivotal a * (A.pivotal a * A.pivotal (A.dual a)) := mul_assoc _ _ _
    _ = A.pivotal a * 1 := by rw [hcompat]
    _ = A.pivotal a := mul_one _

end AnyonSystem

end Papers.arxiv_2212_00831
