module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Petri Nets, Firing Semantics, and Hurdles

Formalization of Section 2 (`sec:petri-nets`, `main.tex:337-458`) of Nicolas Amat, Silvano Dal
Zilio, and Thomas Hujsa, *"Property Directed Reachability for Generalized Petri Nets"*
(`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.Marking`: markings `P → ℕ` over a type of places `P`.
- `Papers.arxiv_2208_03043.PetriNet`: generalized Petri net `(P, T, pre, post)` with arbitrary
  natural-number arc weights.
- `Papers.arxiv_2208_03043.MarkedPetriNet`: a Petri net together with an initial marking `m₀`.
- `Papers.arxiv_2208_03043.PetriNet.toLTS`: the `Cslib.LTS` induced by single-transition firing,
  connecting firing sequences (`MTr`) and reachability (`CanReach`) directly to `Cslib.LTS`.
- `Papers.arxiv_2208_03043.PetriNet.displacement`,
  `Papers.arxiv_2208_03043.PetriNet.seqDisplacement`: transition and sequence displacements in
  `P → ℤ`.
- `Papers.arxiv_2208_03043.PetriNet.hurdle`: the minimal enabling marking `H(σ)` of a firing
  sequence `σ`.
- `Papers.arxiv_2208_03043.posPart`, `Papers.arxiv_2208_03043.repeatSeq`: positive part `v⁺`
  of an integer vector and `k`-fold repetition `σᵏ` of a firing sequence.

## Main results

- `Papers.arxiv_2208_03043.PetriNet.firesSeq_add`: Property (H1) (`eq:h0`, `main.tex:409-412`),
  monotonicity of firing sequences under marking addition.
- `Papers.arxiv_2208_03043.PetriNet.hurdle_append`: Property (H2) (`eq:h1`, `main.tex:421-425`),
  inductive characterization of hurdles under concatenation.
- `Papers.arxiv_2208_03043.PetriNet.firesSeq_iff_hurdle`: firing sequence characterization via
  hurdles and displacements (`main.tex:427-430`).
- `Papers.arxiv_2208_03043.PetriNet.hurdle_repeatSeq_succ`: Property (H3) (`eq:h2`,
  `main.tex:449-453`), exact formula for the hurdle of `σ^{k+1}`.
- `Papers.arxiv_2208_03043.PetriNet.firesSeq_repeatSeq_succ_iff`: necessary and sufficient
  condition for firing `σ^{k+1}` (`main.tex:442-444`).
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

/-- A marking over a type of places `P` assigns a natural number of tokens to each place. -/
abbrev Marking (P : Type u) : Type u := P → ℕ

/-- A generalized Petri net `N = (P, T, pre, post)` with arbitrary natural-number arc weights
(`main.tex:352-357`). -/
@[ext]
structure PetriNet (P : Type u) (T : Type v) where
  /-- The pre-condition (input arc weight) function `pre : T → (P → ℕ)`. -/
  pre : T → Marking P
  /-- The post-condition (output arc weight) function `post : T → (P → ℕ)`. -/
  post : T → Marking P

/-- A marked Petri net `(N, m₀)` consists of a Petri net together with an initial marking
(`main.tex:360-361`). -/
@[ext]
structure MarkedPetriNet (P : Type u) (T : Type v) where
  /-- The underlying Petri net. -/
  net : PetriNet P T
  /-- The initial marking `m₀`. -/
  init : Marking P

/-- The positive part `v⁺ : P → ℕ` of an integer vector `v : P → ℤ`, satisfying `v⁺(p) = 0` when
`v(p) ≤ 0` and `v⁺(p) = v(p)` when `v(p) > 0` (`main.tex:445-446`). -/
def posPart {P : Type u} (v : P → ℤ) : Marking P :=
  fun p ↦ (v p).toNat

/-- Coordinatewise evaluation of `posPart` as an integer. -/
theorem posPart_cast_eq_max {P : Type u} (v : P → ℤ) (p : P) :
    (posPart v p : ℤ) = max 0 (v p) := by
  unfold posPart
  omega

/-- `posPart v p = 0` whenever `v p ≤ 0`. -/
theorem posPart_eq_zero_of_nonpos {P : Type u} {v : P → ℤ} {p : P} (h : v p ≤ 0) :
    posPart v p = 0 := by
  unfold posPart
  omega

/-- `(posPart v p : ℤ) = v p` whenever `0 ≤ v p`. -/
theorem posPart_cast_of_nonneg {P : Type u} {v : P → ℤ} {p : P} (h : 0 ≤ v p) :
    (posPart v p : ℤ) = v p := by
  unfold posPart
  omega

/-- The `k`-fold repetition `σᵏ` of a firing sequence `σ`. -/
def repeatSeq {T : Type v} (σ : List T) : ℕ → List T
  | 0 => []
  | k + 1 => σ ++ repeatSeq σ k

@[simp]
theorem repeatSeq_zero {T : Type v} (σ : List T) : repeatSeq σ 0 = [] := by rfl

@[simp]
theorem repeatSeq_succ {T : Type v} (σ : List T) (k : ℕ) :
    repeatSeq σ (k + 1) = σ ++ repeatSeq σ k := by rfl

theorem repeatSeq_one {T : Type v} (σ : List T) : repeatSeq σ 1 = σ := by
  simp [repeatSeq]

theorem repeatSeq_add {T : Type v} (σ : List T) (j k : ℕ) :
    repeatSeq σ (j + k) = repeatSeq σ j ++ repeatSeq σ k := by
  induction j with
  | zero => simp
  | succ j ih => simp [Nat.succ_add, ih, List.append_assoc]

/-- A marking `m` is `k`-bounded when every place holds at most `k` tokens (`main.tex:380-381`). -/
def IsKBounded {P : Type u} (k : ℕ) (m : Marking P) : Prop :=
  ∀ p, m p ≤ k

namespace PetriNet

variable {P : Type u} {T : Type v}

/-- Transition `t` is enabled at marking `m` iff `N.pre t ≤ m` (`main.tex:363-364`). -/
def IsEnabled (N : PetriNet P T) (t : T) (m : Marking P) : Prop :=
  N.pre t ≤ m

theorem isEnabled_iff (N : PetriNet P T) (t : T) (m : Marking P) :
    N.IsEnabled t m ↔ ∀ p, N.pre t p ≤ m p := by rfl

/-- The displacement `Δ(t) = post(t) - pre(t) ∈ ℤ^P` of a transition `t` (`main.tex:367-369`). -/
def displacement (N : PetriNet P T) (t : T) : P → ℤ :=
  fun p ↦ (N.post t p : ℤ) - (N.pre t p : ℤ)

/-- Coordinatewise formula for `displacement`. -/
theorem displacement_apply (N : PetriNet P T) (t : T) (p : P) :
    N.displacement t p = (N.post t p : ℤ) - (N.pre t p : ℤ) := by rfl

/-- The displacement `Δ(σ) = Δ(t₁) + ⋯ + Δ(tₖ) ∈ ℤ^P` of a firing sequence `σ`
(`main.tex:375-377`). -/
def seqDisplacement (N : PetriNet P T) : List T → (P → ℤ)
  | [] => 0
  | t :: σ => N.displacement t + N.seqDisplacement σ

@[simp]
theorem seqDisplacement_nil (N : PetriNet P T) :
    N.seqDisplacement [] = 0 := by rfl

@[simp]
theorem seqDisplacement_cons (N : PetriNet P T) (t : T) (σ : List T) :
    N.seqDisplacement (t :: σ) = N.displacement t + N.seqDisplacement σ := by rfl

theorem seqDisplacement_singleton (N : PetriNet P T) (t : T) :
    N.seqDisplacement [t] = N.displacement t := by
  ext p
  change N.displacement t p + N.seqDisplacement [] p = N.displacement t p
  simp [seqDisplacement]

theorem seqDisplacement_append (N : PetriNet P T) (σ₁ σ₂ : List T) :
    N.seqDisplacement (σ₁ ++ σ₂) = N.seqDisplacement σ₁ + N.seqDisplacement σ₂ := by
  induction σ₁ with
  | nil => simp [N.seqDisplacement_nil]
  | cons t σ₁ ih =>
    ext p
    simp [ih, add_assoc]

theorem seqDisplacement_repeatSeq (N : PetriNet P T) (σ : List T) (k : ℕ) (p : P) :
    N.seqDisplacement (repeatSeq σ k) p = (k : ℤ) * N.seqDisplacement σ p := by
  induction k with
  | zero => simp [N.seqDisplacement_nil]
  | succ k ih =>
    simp only [repeatSeq_succ, seqDisplacement_append, Pi.add_apply, ih, Nat.cast_add,
      Nat.cast_one]
    linarith

/-- Single-step firing relation `m -[t]-> m'`: `t` is enabled at `m` and
`m' = m - pre(t) + post(t)` (`main.tex:363-367`). -/
def Fires (N : PetriNet P T) (m : Marking P) (t : T) (m' : Marking P) : Prop :=
  N.IsEnabled t m ∧ ∀ p, m' p = m p - N.pre t p + N.post t p

/-- Semantic characterization of single-step firing. -/
theorem fires_iff (N : PetriNet P T) (m : Marking P) (t : T) (m' : Marking P) :
    N.Fires m t m' ↔ N.IsEnabled t m ∧ ∀ p, m' p = m p - N.pre t p + N.post t p := by rfl

/-- Firing characterized via integer displacement (`main.tex:367-369`). -/
theorem fires_iff_displacement (N : PetriNet P T) (m : Marking P) (t : T) (m' : Marking P) :
    N.Fires m t m' ↔
      N.IsEnabled t m ∧ ∀ p, (m' p : ℤ) = (m p : ℤ) + N.displacement t p := by
  constructor
  · rintro ⟨hen, hstep⟩
    refine ⟨hen, fun p ↦ ?_⟩
    have hle : N.pre t p ≤ m p := hen p
    have hp := hstep p
    simp only [displacement_apply]
    omega
  · rintro ⟨hen, hstep⟩
    refine ⟨hen, fun p ↦ ?_⟩
    have hle : N.pre t p ≤ m p := hen p
    have hp := hstep p
    simp only [displacement_apply] at hp
    omega

/-- The labelled transition system (`Cslib.LTS`) associated to a Petri net `N`. -/
def toLTS (N : PetriNet P T) : Cslib.LTS (Marking P) T where
  Tr := N.Fires

@[simp]
theorem toLTS_tr (N : PetriNet P T) (m : Marking P) (t : T) (m' : Marking P) :
    N.toLTS.Tr m t m' ↔ N.Fires m t m' := by rfl

/-- Firing a transition from a marking uniquely determines the resulting marking. -/
theorem fires_unique {N : PetriNet P T} {m m₁ m₂ : Marking P} {t : T}
    (h₁ : N.Fires m t m₁) (h₂ : N.Fires m t m₂) : m₁ = m₂ := by
  ext p
  rw [h₁.2 p, h₂.2 p]

/-- Every Petri net induces a deterministic `Cslib.LTS`. -/
theorem toLTS_deterministic (N : PetriNet P T) : N.toLTS.Deterministic := by
  refine ⟨fun m t m₁ m₂ h₁ h₂ ↦ fires_unique h₁ h₂⟩

/-- Firing sequence relation `m =[σ]=> m'` (`main.tex:371-375`), defined directly as
`Cslib.LTS.MTr` on `N.toLTS`. -/
abbrev FiresSeq (N : PetriNet P T) (m : Marking P) (σ : List T) (m' : Marking P) : Prop :=
  N.toLTS.MTr m σ m'

/-- Reachability relation `m →⋆ m'` (`main.tex:375`), defined directly as `Cslib.LTS.CanReach` on
`N.toLTS`. -/
abbrev Reachable (N : PetriNet P T) (m m' : Marking P) : Prop :=
  N.toLTS.CanReach m m'

/-- Reachability is transitive. -/
theorem reachable_trans {N : PetriNet P T} {m₁ m₂ m₃ : Marking P}
    (h₁ : N.Reachable m₁ m₂) (h₂ : N.Reachable m₂ m₃) : N.Reachable m₁ m₃ := by
  rcases h₁ with ⟨σ₁, hσ₁⟩
  rcases h₂ with ⟨σ₂, hσ₂⟩
  exact ⟨σ₁ ++ σ₂, hσ₁.comp N.toLTS hσ₂⟩

/-- A single transition firing yields a length-1 firing sequence. -/
theorem firesSeq_single {N : PetriNet P T} {m m' : Marking P} {t : T}
    (h : N.Fires m t m') : N.FiresSeq m [t] m' :=
  Cslib.LTS.MTr.single N.toLTS h

/-- A single firing implies reachability. -/
theorem reachable_of_fires {N : PetriNet P T} {m m' : Marking P} {t : T}
    (h : N.Fires m t m') : N.Reachable m m' :=
  ⟨[t], firesSeq_single h⟩

/-- A firing sequence implies reachability. -/
theorem reachable_of_firesSeq {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    (h : N.FiresSeq m σ m') : N.Reachable m m' :=
  ⟨σ, h⟩

/-- Single-step monotonicity: adding a marking preserves firing. -/
theorem fires_add {N : PetriNet P T} {m₁ m₂ : Marking P} {t : T} (m : Marking P)
    (h : N.Fires m₁ t m₂) : N.Fires (m₁ + m) t (m₂ + m) := by
  rw [fires_iff_displacement] at h ⊢
  refine ⟨fun p ↦ le_trans (h.1 p) (Nat.le_add_right (m₁ p) (m p)), fun p ↦ ?_⟩
  have hp := h.2 p
  simp only [Pi.add_apply, Nat.cast_add]
  linarith

/-- **Property (H1)** (`eq:h0`, `main.tex:409-412`): monotonicity of firing sequences under
componentwise marking addition. -/
theorem firesSeq_add {N : PetriNet P T} {m₁ m₂ : Marking P} {σ : List T} (m : Marking P)
    (h : N.FiresSeq m₁ σ m₂) : N.FiresSeq (m₁ + m) σ (m₂ + m) := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL (fires_add m htr) ih

/-- The hurdle `H(σ) ∈ ℕ^P` of a firing sequence `σ`, defined inductively as the smallest marking
from which `σ` is fireable (`main.tex:414-425`). -/
def hurdle (N : PetriNet P T) : List T → Marking P
  | [] => 0
  | t :: σ => fun p ↦ max (N.pre t p) ((N.hurdle σ p : ℤ) - N.displacement t p).toNat

@[simp]
theorem hurdle_nil (N : PetriNet P T) : N.hurdle [] = 0 := by rfl

/-- Base case of Property (H2) (`eq:h1`, `main.tex:422`): `H(t) = pre(t)`. -/
@[simp]
theorem hurdle_singleton (N : PetriNet P T) (t : T) : N.hurdle [t] = N.pre t := by
  ext p
  change max (N.pre t p) ((N.hurdle [] p : ℤ) - N.displacement t p).toNat = N.pre t p
  simp only [hurdle_nil, Pi.zero_apply, Nat.cast_zero, displacement_apply]
  omega

/-- Coordinatewise integer identity for `hurdle` on a cons step. -/
theorem hurdle_cons_cast (N : PetriNet P T) (t : T) (σ : List T) (p : P) :
    (N.hurdle (t :: σ) p : ℤ) =
      max (N.pre t p : ℤ) ((N.hurdle σ p : ℤ) - N.displacement t p) := by
  change ((max (N.pre t p) ((N.hurdle σ p : ℤ) - N.displacement t p).toNat : ℕ) : ℤ) =
    max (N.pre t p : ℤ) ((N.hurdle σ p : ℤ) - N.displacement t p)
  omega

/-- Every firing sequence satisfies `H(σ) + Δ(σ) ≥ 0` coordinatewise. -/
theorem hurdle_add_seqDisplacement_nonneg (N : PetriNet P T) (σ : List T) (p : P) :
    0 ≤ (N.hurdle σ p : ℤ) + N.seqDisplacement σ p := by
  induction σ with
  | nil => simp
  | cons t σ ih =>
    rw [hurdle_cons_cast, seqDisplacement_cons, Pi.add_apply]
    have hle : (N.hurdle σ p : ℤ) - N.displacement t p ≤
        max (N.pre t p : ℤ) ((N.hurdle σ p : ℤ) - N.displacement t p) := le_max_right _ _
    linarith

/-- **Property (H2)** (`eq:h1`, `main.tex:421-425`): inductive formula for the hurdle of a
concatenated firing sequence `σ₁ · σ₂`:
`H(σ₁ · σ₂) = max (H(σ₁), H(σ₂) - Δ(σ₁))`. -/
theorem hurdle_append (N : PetriNet P T) (σ₁ σ₂ : List T) (p : P) :
    (N.hurdle (σ₁ ++ σ₂) p : ℤ) =
      max (N.hurdle σ₁ p : ℤ) ((N.hurdle σ₂ p : ℤ) - N.seqDisplacement σ₁ p) := by
  induction σ₁ with
  | nil =>
    simp only [List.nil_append, N.hurdle_nil, Pi.zero_apply, Nat.cast_zero,
      N.seqDisplacement_nil, sub_zero]
    exact (max_eq_right (Int.natCast_nonneg _)).symm
  | cons t σ₁ ih =>
    rw [List.cons_append, hurdle_cons_cast, ih, hurdle_cons_cast, seqDisplacement_cons,
      Pi.add_apply]
    omega

/-- **Hurdle Characterization of Firing Sequences** (`main.tex:427-430`):
`m =[σ]=> m'` if and only if `m ≥ H(σ)` and `m' = m + Δ(σ)`. -/
theorem firesSeq_iff_hurdle (N : PetriNet P T) (m : Marking P) (σ : List T) (m' : Marking P) :
    N.FiresSeq m σ m' ↔
      N.hurdle σ ≤ m ∧ ∀ p, (m' p : ℤ) = (m p : ℤ) + N.seqDisplacement σ p := by
  induction σ generalizing m with
  | nil =>
    rw [FiresSeq, Cslib.LTS.MTr.nil_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ by simp⟩
    · rintro ⟨_, hdisp⟩
      ext p
      have hp := hdisp p
      simp only [seqDisplacement_nil, Pi.zero_apply, add_zero] at hp
      exact Int.ofNat.inj hp.symm
  | cons t σ ih =>
    rw [FiresSeq, Cslib.LTS.MTr.cons_iff]
    constructor
    · rintro ⟨m₁, htr, hseq⟩
      rw [toLTS_tr, fires_iff_displacement] at htr
      have hseq' := (ih m₁).mp hseq
      refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
      · have h1 : (N.pre t p : ℤ) ≤ (m p : ℤ) := Int.ofNat_le.mpr (htr.1 p)
        have h2 : (N.hurdle σ p : ℤ) ≤ (m₁ p : ℤ) := Int.ofNat_le.mpr (hseq'.1 p)
        have h3 : (m₁ p : ℤ) = (m p : ℤ) + N.displacement t p := htr.2 p
        have hc := N.hurdle_cons_cast t σ p
        exact Int.ofNat_le.mp (by rw [hc]; exact max_le h1 (by linarith))
      · have h3 : (m₁ p : ℤ) = (m p : ℤ) + N.displacement t p := htr.2 p
        have h4 : (m' p : ℤ) = (m₁ p : ℤ) + N.seqDisplacement σ p := hseq'.2 p
        simp only [seqDisplacement_cons, Pi.add_apply]
        linarith
    · rintro ⟨hhurdle, hdisp⟩
      let m₁ : Marking P := fun p ↦ m p - N.pre t p + N.post t p
      have hen : N.IsEnabled t m := by
        intro p
        have hp : (N.hurdle (t :: σ) p : ℤ) ≤ (m p : ℤ) := Int.ofNat_le.mpr (hhurdle p)
        rw [hurdle_cons_cast] at hp
        have hpre : (N.pre t p : ℤ) ≤ (m p : ℤ) := le_trans (le_max_left _ _) hp
        exact Int.ofNat_le.mp hpre
      have htr : N.Fires m t m₁ := ⟨hen, fun _ ↦ rfl⟩
      have hm₁ : ∀ p, (m₁ p : ℤ) = (m p : ℤ) + N.displacement t p :=
        (fires_iff_displacement N m t m₁).mp htr |>.2
      refine ⟨m₁, htr, (ih m₁).mpr ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
      · have hp : (N.hurdle (t :: σ) p : ℤ) ≤ (m p : ℤ) := Int.ofNat_le.mpr (hhurdle p)
        rw [hurdle_cons_cast] at hp
        have hsub : (N.hurdle σ p : ℤ) - N.displacement t p ≤ (m p : ℤ) :=
          le_trans (le_max_right _ _) hp
        have hm1p := hm₁ p
        exact Int.ofNat_le.mp (by linarith)
      · have hm1p := hm₁ p
        have hdp := hdisp p
        simp only [seqDisplacement_cons, Pi.add_apply] at hdp
        linarith

/-- `σ` is fireable from `m` if and only if `m ≥ H(σ)` (`main.tex:417-418`, `427-430`). -/
theorem exists_firesSeq_iff_hurdle (N : PetriNet P T) (m : Marking P) (σ : List T) :
    (∃ m', N.FiresSeq m σ m') ↔ N.hurdle σ ≤ m := by
  constructor
  · rintro ⟨m', hm'⟩
    exact ((firesSeq_iff_hurdle N m σ m').mp hm').1
  · intro hle
    refine ⟨fun p ↦ ((m p : ℤ) + N.seqDisplacement σ p).toNat, ?_⟩
    rw [firesSeq_iff_hurdle]
    refine ⟨hle, fun p ↦ ?_⟩
    have hnn := N.hurdle_add_seqDisplacement_nonneg σ p
    have hmp : (N.hurdle σ p : ℤ) ≤ (m p : ℤ) := Int.ofNat_le.mpr (hle p)
    omega

/-- In particular, `σ` is always fireable from its own hurdle `H(σ)`. -/
theorem exists_firesSeq_from_hurdle (N : PetriNet P T) (σ : List T) :
    ∃ m', N.FiresSeq (N.hurdle σ) σ m' :=
  (exists_firesSeq_iff_hurdle N (N.hurdle σ) σ).mpr le_rfl

/-- **Property (H3), first equality** (`eq:h2`, `main.tex:450-452`):
`H(σ^{k+1}) = max (H(σ), H(σ) - k · Δ(σ))`. -/
theorem hurdle_repeatSeq_succ_max (N : PetriNet P T) (σ : List T) (k : ℕ) (p : P) :
    (N.hurdle (repeatSeq σ (k + 1)) p : ℤ) =
      max (N.hurdle σ p : ℤ) ((N.hurdle σ p : ℤ) - (k : ℤ) * N.seqDisplacement σ p) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, repeatSeq_one, Nat.cast_zero, zero_mul, sub_zero, max_self]
  | succ k ih =>
    rw [repeatSeq_succ, hurdle_append, ih]
    set h : ℤ := (N.hurdle σ p : ℤ)
    set d : ℤ := N.seqDisplacement σ p
    by_cases hd : 0 ≤ d
    · have h1 : h - (k : ℤ) * d ≤ h := by nlinarith
      have h2 : h - d ≤ h := by linarith
      have h3 : h - ((k + 1 : ℕ) : ℤ) * d ≤ h := by push_cast; nlinarith
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    · push Not at hd
      have h1 : h ≤ h - (k : ℤ) * d := by nlinarith
      have h2 : h ≤ h - (k : ℤ) * d - d := by nlinarith
      have h3 : h ≤ h - ((k + 1 : ℕ) : ℤ) * d := by push_cast; nlinarith
      rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
      push_cast
      ring

/-- **Property (H3), second equality** (`eq:h2`, `main.tex:450-453`):
`H(σ^{k+1}) = H(σ) + k · (-Δ(σ))⁺`. -/
theorem hurdle_repeatSeq_succ (N : PetriNet P T) (σ : List T) (k : ℕ) (p : P) :
    N.hurdle (repeatSeq σ (k + 1)) p =
      N.hurdle σ p + k * posPart (-N.seqDisplacement σ) p := by
  apply Nat.cast_inj (R := ℤ) |>.mp
  rw [hurdle_repeatSeq_succ_max, Nat.cast_add, Nat.cast_mul, posPart_cast_eq_max, Pi.neg_apply]
  set h : ℤ := (N.hurdle σ p : ℤ)
  set d : ℤ := N.seqDisplacement σ p
  by_cases hd : 0 ≤ d
  · have h1 : h - (k : ℤ) * d ≤ h := by nlinarith
    have h2 : -d ≤ 0 := by linarith
    rw [max_eq_left h1, max_eq_left h2]
    ring
  · push Not at hd
    have h1 : h ≤ h - (k : ℤ) * d := by nlinarith
    have h2 : 0 ≤ -d := by linarith
    rw [max_eq_right h1, max_eq_right h2]
    ring

/-- **Iterated Firing Characterization** (`main.tex:442-444`):
`m =[σ^{k+1}]=> m'` iff `m ≥ H(σ) + k · (-Δ(σ))⁺` and `m' = m + (k + 1) · Δ(σ)`. -/
theorem firesSeq_repeatSeq_succ_iff (N : PetriNet P T) (m : Marking P) (σ : List T) (k : ℕ)
    (m' : Marking P) :
    N.FiresSeq m (repeatSeq σ (k + 1)) m' ↔
      (∀ p, N.hurdle σ p + k * posPart (-N.seqDisplacement σ) p ≤ m p) ∧
        ∀ p, (m' p : ℤ) = (m p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p := by
  rw [firesSeq_iff_hurdle]
  constructor
  · rintro ⟨hle, hdisp⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · rw [← hurdle_repeatSeq_succ]
      exact hle p
    · rw [hdisp p, seqDisplacement_repeatSeq]
  · rintro ⟨hle, hdisp⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · rw [hurdle_repeatSeq_succ]
      exact hle p
    · rw [hdisp p, seqDisplacement_repeatSeq]

end PetriNet

namespace MarkedPetriNet

variable {P : Type u} {T : Type v}

/-- The set `R(N, m₀)` of markings reachable from `m₀` in `N` (`main.tex:379`). -/
def reachableSet (M : MarkedPetriNet P T) : Set (Marking P) :=
  { m | M.net.Reachable M.init m }

@[simp]
theorem mem_reachableSet_iff (M : MarkedPetriNet P T) (m : Marking P) :
    m ∈ M.reachableSet ↔ M.net.Reachable M.init m := by rfl

/-- The initial marking is always reachable. -/
theorem init_mem_reachableSet (M : MarkedPetriNet P T) : M.init ∈ M.reachableSet :=
  Cslib.LTS.CanReach.refl M.net.toLTS M.init

/-- A marked Petri net `(N, m₀)` is bounded when there exists `k` such that every reachable
marking is `k`-bounded (`main.tex:381-383`). -/
def IsBounded (M : MarkedPetriNet P T) : Prop :=
  ∃ k, ∀ m ∈ M.reachableSet, IsKBounded k m

/-- Semantic characterization of `IsBounded`. -/
theorem isBounded_iff (M : MarkedPetriNet P T) :
    M.IsBounded ↔ ∃ k, ∀ m ∈ M.reachableSet, ∀ p, m p ≤ k := by rfl

end MarkedPetriNet

end Papers.arxiv_2208_03043
