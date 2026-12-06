module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Pietro Vigiani, "Relevant
   Reasoners in a Classical World", arXiv:2206.03109 (v1), https://arxiv.org/abs/2206.03109.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03109.WorldFrames

/-!
# The `F⁺` State-Space and `W`-Frame Extension Construction

Extended state space `PlusState S = S ∪ {w, 0, 1}` adjoining a fresh classical possible world,
bottom state, and top state to an `L`-frame `F`, together with tonicity proofs and construction
of the extended `W`-frame `plusWFrame F`.

## Main declarations

- `Papers.arxiv_2206_03109.PlusState`: extended state space `S ∪ {world, zero, one}` equipped
  with `PartialOrder` and `BoundedOrder` instances.
- `Papers.arxiv_2206_03109.PlusState.plusR`, `Papers.arxiv_2206_03109.PlusState.plusStar`,
  `Papers.arxiv_2206_03109.PlusState.plusQ`, `Papers.arxiv_2206_03109.PlusState.plusQL`:
  extended ternary combination, Routley star, and modal accessibility relations on `PlusState S`.
- `Papers.arxiv_2206_03109.plusWFrame`,
  `Papers.arxiv_2206_03109.mem_plusWFrame_qlImage_iff`: extended `W`-frame `F⁺` with designated
  world `{PlusState.world}` and characterization of `Q_L⁺({w})`.

## Source correspondence

Corresponds to the Technical Appendix (`main.tex:726–744`) of `arXiv:2206.03109v1`:
- Definition of `S⁺, ≤⁺, W⁺, R⁺, *⁺, Q⁺, Q_L⁺` (`main.tex:726–734`): `PlusState`,
  `PlusState.plusR`, `PlusState.plusStar`, `PlusState.plusQ`, `PlusState.plusQL`.
- Claim A.1 (`main.tex:739–744`, `W`-frame verification): `plusWFrame`,
  `mem_plusWFrame_qlImage_iff`.
-/

public section

namespace Papers.arxiv_2206_03109

/-- Extended state space `S⁺ = S ∪ {w, 0, 1}` adjoining a possible world `world`, a bottom
element `zero`, and a top element `one` to `S`. -/
inductive PlusState (S : Type*) : Type _
  /-- Embedded state `s : S` from the original frame. -/
  | of (s : S) : PlusState S
  /-- Fresh designated possible world `w`. -/
  | world : PlusState S
  /-- Fresh bottom state `0`. -/
  | zero : PlusState S
  /-- Fresh top state `1`. -/
  | one : PlusState S
  deriving DecidableEq

namespace PlusState

section Order
variable {S : Type*} [PartialOrder S]

/-- Partial order relation `≤⁺` on `PlusState S`. -/
@[expose] def le : PlusState S → PlusState S → Prop
  | .zero, _ => True
  | _, .one => True
  | .world, .world => True
  | .of s, .of t => s ≤ t
  | _, _ => False

/-- Definitional unfolding of `PlusState.le`. -/
lemma le_def (a b : PlusState S) :
    le a b =
      match a, b with
      | .zero, _ => True
      | _, .one => True
      | .world, .world => True
      | .of s, .of t => s ≤ t
      | _, _ => False := rfl

/-- `PartialOrder` instance on `PlusState S`. -/
instance instPartialOrder : PartialOrder (PlusState S) where
  le := le
  le_refl a := by cases a <;> simp only [le_def, le_refl]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [le_def] at hab hbc ⊢
    exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [le_def] at hab hba
    · exact congrArg PlusState.of (le_antisymm hab hba)
    · rfl
    · rfl
    · rfl

/-- `BoundedOrder` instance on `PlusState S` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder (PlusState S) where
  top := .one
  bot := .zero
  le_top a := by cases a <;> trivial
  bot_le a := by cases a <;> trivial

/-- Definitional equality `(⊥ : PlusState S) = .zero`. -/
lemma bot_eq_zero : (⊥ : PlusState S) = .zero := rfl

/-- Definitional equality `(⊤ : PlusState S) = .one`. -/
lemma top_eq_one : (⊤ : PlusState S) = .one := rfl

/-- Order characterization on embedded states: `of s ≤ of t ↔ s ≤ t`. -/
@[simp, grind =] lemma of_le_of (s t : S) : PlusState.of s ≤ PlusState.of t ↔ s ≤ t := Iff.rfl

/-- `zero` is below every element of `PlusState S`. -/
@[simp] lemma zero_le (a : PlusState S) : PlusState.zero ≤ a := by cases a <;> trivial

/-- Every element of `PlusState S` is below `one`. -/
@[simp] lemma le_one (a : PlusState S) : a ≤ PlusState.one := by cases a <;> trivial

/-- Characterization of `a ≤ zero`. -/
@[simp, grind =] lemma le_zero_iff (a : PlusState S) : a ≤ PlusState.zero ↔ a = .zero := by
  cases a <;> simp [LE.le, le_def]

/-- Characterization of `one ≤ a`. -/
@[simp, grind =] lemma one_le_iff (a : PlusState S) : PlusState.one ≤ a ↔ a = .one := by
  cases a <;> simp [LE.le, le_def]

/-- Characterization of `a ≤ world`. -/
@[simp, grind =] lemma le_world_iff (a : PlusState S) :
    a ≤ PlusState.world ↔ a = .zero ∨ a = .world := by
  cases a <;> simp [LE.le, le_def]

/-- Characterization of `world ≤ a`. -/
@[simp, grind =] lemma world_le_iff (a : PlusState S) :
    PlusState.world ≤ a ↔ a = .world ∨ a = .one := by
  cases a <;> simp [LE.le, le_def]

/-- Characterization of `of s ≤ a`. -/
lemma of_le_iff (s : S) (a : PlusState S) :
    PlusState.of s ≤ a ↔ (∃ t, a = .of t ∧ s ≤ t) ∨ a = .one := by
  cases a <;> simp [LE.le, le_def]

/-- Characterization of `a ≤ of t`. -/
lemma le_of_iff (a : PlusState S) (t : S) :
    a ≤ PlusState.of t ↔ a = .zero ∨ (∃ s, a = .of s ∧ s ≤ t) := by
  cases a <;> simp [LE.le, le_def]

end Order

/-- `PlusState.of` is injective. -/
lemma of_injective (S : Type*) : Function.Injective (PlusState.of : S → PlusState S) := by
  intro s t h
  cases h
  rfl

/-- `PlusState.world` does not lie in the range of `PlusState.of`. -/
lemma world_not_mem_range_of (S : Type*) :
    (PlusState.world : PlusState S) ∉ Set.range (PlusState.of : S → PlusState S) := by
  rintro ⟨s, hs⟩
  cases hs

/-- The image of `S` under `PlusState.of` is a strict subset of `PlusState S`. -/
lemma range_of_ssubset_univ (S : Type*) :
    Set.range (PlusState.of : S → PlusState S) ⊂ Set.univ :=
  ⟨Set.subset_univ _, fun h => world_not_mem_range_of S (h (Set.mem_univ PlusState.world))⟩

section FrameOperations
variable {S : Type*} [PartialOrder S] (F : Frame S)

/-- Extended ternary relation `R⁺` on `PlusState S`. -/
@[expose] def plusR : PlusState S → PlusState S → PlusState S → Prop
  | .zero, _, _ => True
  | _, .zero, _ => True
  | _, _, .one => True
  | .world, .world, .world => True
  | .of s, .of t, .of u => F.R s t u
  | _, _, _ => False

/-- Definitional unfolding of `PlusState.plusR`. -/
lemma plusR_def (a b c : PlusState S) :
    plusR F a b c =
      match a, b, c with
      | .zero, _, _ => True
      | _, .zero, _ => True
      | _, _, .one => True
      | .world, .world, .world => True
      | .of s, .of t, .of u => F.R s t u
      | _, _, _ => False := rfl

/-- `plusR F` on embedded states coincides with `F.R`. -/
@[simp, grind =] lemma plusR_of (s t u : S) :
    plusR F (.of s) (.of t) (.of u) ↔ F.R s t u := Iff.rfl

/-- `plusR F` holds whenever the first argument is `zero`. -/
@[simp] lemma plusR_zero_left (a b : PlusState S) : plusR F .zero a b := by
  cases a <;> cases b <;> trivial

/-- `plusR F` holds whenever the second argument is `zero`. -/
@[simp] lemma plusR_zero_mid (a b : PlusState S) : plusR F a .zero b := by
  cases a <;> cases b <;> trivial

/-- `plusR F` holds whenever the third argument is `one`. -/
@[simp] lemma plusR_one_right (a b : PlusState S) : plusR F a b .one := by
  cases a <;> cases b <;> trivial

/-- `plusR F` holds on `(.world, .world, .world)`. -/
@[simp] lemma plusR_world : plusR F .world .world .world := trivial

/-- Extended Routley star `*⁺` on `PlusState S`. -/
@[expose] def plusStar : PlusState S → PlusState S
  | .of s => .of (F.star s)
  | .world => .world
  | .zero => .one
  | .one => .zero

/-- Definitional unfolding of `PlusState.plusStar`. -/
lemma plusStar_def (a : PlusState S) :
    plusStar F a =
      match a with
      | .of s => .of (F.star s)
      | .world => .world
      | .zero => .one
      | .one => .zero := rfl

/-- `plusStar F` on embedded states coincides with `F.star`. -/
@[simp, grind =] lemma plusStar_of (s : S) : plusStar F (.of s) = .of (F.star s) := rfl

/-- `plusStar F` fixes `world`. -/
@[simp, grind =] lemma plusStar_world : plusStar F .world = .world := rfl

/-- `plusStar F` maps `zero` to `one`. -/
@[simp, grind =] lemma plusStar_zero : plusStar F .zero = .one := rfl

/-- `plusStar F` maps `one` to `zero`. -/
@[simp, grind =] lemma plusStar_one : plusStar F .one = .zero := rfl

/-- Extended epistemic accessibility relation `Q⁺` on `PlusState S`. -/
@[expose] def plusQ : PlusState S → PlusState S → Prop
  | .zero, _ => True
  | _, .one => True
  | .world, .world => True
  | .of s, .of t => F.Q s t
  | _, _ => False

/-- Definitional unfolding of `PlusState.plusQ`. -/
lemma plusQ_def (a b : PlusState S) :
    plusQ F a b =
      match a, b with
      | .zero, _ => True
      | _, .one => True
      | .world, .world => True
      | .of s, .of t => F.Q s t
      | _, _ => False := rfl

/-- `plusQ F` on embedded states coincides with `F.Q`. -/
@[simp, grind =] lemma plusQ_of (s t : S) : plusQ F (.of s) (.of t) ↔ F.Q s t := Iff.rfl

/-- `plusQ F` holds whenever the first argument is `zero`. -/
@[simp] lemma plusQ_zero_left (a : PlusState S) : plusQ F .zero a := by
  cases a <;> trivial

/-- `plusQ F` holds whenever the second argument is `one`. -/
@[simp] lemma plusQ_one_right (a : PlusState S) : plusQ F a .one := by
  cases a <;> trivial

/-- `plusQ F` holds on `(.world, .world)`. -/
@[simp] lemma plusQ_world : plusQ F .world .world := trivial

end FrameOperations

section LFrameOperations
variable {S : Type*} [PartialOrder S] (F : LFrame S)

/-- Extended auxiliary accessibility relation `Q_L⁺` on `PlusState S`. -/
@[expose] def plusQL : PlusState S → PlusState S → Prop
  | .zero, _ => True
  | _, .one => True
  | .world, .world => True
  | .world, .of s => s ∈ F.L
  | .of s, .of t => F.QL s t
  | _, _ => False

/-- Definitional unfolding of `PlusState.plusQL`. -/
lemma plusQL_def (a b : PlusState S) :
    plusQL F a b =
      match a, b with
      | .zero, _ => True
      | _, .one => True
      | .world, .world => True
      | .world, .of s => s ∈ F.L
      | .of s, .of t => F.QL s t
      | _, _ => False := rfl

/-- `plusQL F` on embedded states coincides with `F.QL`. -/
@[simp, grind =] lemma plusQL_of (s t : S) :
    plusQL F (.of s) (.of t) ↔ F.QL s t := Iff.rfl

/-- `plusQL F` connects `world` to `of s` iff `s ∈ F.L`. -/
@[simp, grind =] lemma plusQL_world_of (s : S) :
    plusQL F .world (.of s) ↔ s ∈ F.L := Iff.rfl

/-- `plusQL F` holds whenever the first argument is `zero`. -/
@[simp] lemma plusQL_zero_left (a : PlusState S) :
    plusQL F .zero a := by
  cases a <;> trivial

/-- `plusQL F` holds whenever the second argument is `one`. -/
@[simp] lemma plusQL_one_right (a : PlusState S) :
    plusQL F a .one := by
  cases a <;> trivial

/-- `plusQL F` holds on `(.world, .world)`. -/
@[simp] lemma plusQL_world :
    plusQL F .world .world := trivial

end LFrameOperations

section FrameLemmas
variable {S : Type*} [PartialOrder S]

/-- Case split for `plusR F a b .world`. -/
lemma plusR_world_cases {F : Frame S} {a b : PlusState S} (h : plusR F a b .world) :
    a = .zero ∨ b = .zero ∨ (a = .world ∧ b = .world) := by
  cases a <;> cases b <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Case split for `plusR F .world c d`. -/
lemma world_plusR_cases {F : Frame S} {c d : PlusState S} (h : plusR F .world c d) :
    c = .zero ∨ d = .one ∨ (c = .world ∧ d = .world) := by
  cases c <;> cases d <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Case split for `plusR F a b (.of x)`. -/
lemma plusR_of_cases {F : Frame S} {a b : PlusState S} {x : S} (h : plusR F a b (.of x)) :
    a = .zero ∨ b = .zero ∨ ∃ s t, a = .of s ∧ b = .of t ∧ F.R s t x := by
  cases a <;> cases b <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩)

/-- Case split for `plusR F (.of x) c d`. -/
lemma of_plusR_cases {F : Frame S} {x : S} {c d : PlusState S} (h : plusR F (.of x) c d) :
    c = .zero ∨ d = .one ∨ ∃ u v, c = .of u ∧ d = .of v ∧ F.R x u v := by
  cases c <;> cases d <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩)

/-- Case split for `plusR F a b .zero`. -/
lemma plusR_zero_cases {F : Frame S} {a b : PlusState S} (h : plusR F a b .zero) :
    a = .zero ∨ b = .zero := by
  cases a <;> cases b <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

/-- Case split for `plusR F .one c d`. -/
lemma one_plusR_cases {F : Frame S} {c d : PlusState S} (h : plusR F .one c d) :
    c = .zero ∨ d = .one := by
  cases c <;> cases d <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

private lemma plusR_one_mid_cases {F : Frame S} {a c : PlusState S} (h : plusR F a .one c) :
    a = .zero ∨ c = .one := by
  cases a <;> cases c <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

private lemma plusR_world_mid_cases {F : Frame S} {a c : PlusState S} (h : plusR F a .world c) :
    a = .zero ∨ c = .one ∨ (a = .world ∧ c = .world) := by
  cases a <;> cases c <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma plusR_of_mid_cases {F : Frame S} {a : PlusState S} {t : S} {c : PlusState S}
    (h : plusR F a (.of t) c) :
    a = .zero ∨ c = .one ∨ ∃ s u, a = .of s ∧ c = .of u ∧ F.R s t u := by
  cases a <;> cases c <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩)

/-- Case split for chained ternary relations `plusR F a b x` and `plusR F x c d`. -/
lemma plusR_chain_cases {F : Frame S} {a b c d x : PlusState S}
    (h1 : plusR F a b x) (h2 : plusR F x c d) :
    a = .zero ∨ b = .zero ∨ c = .zero ∨ d = .one ∨
      (a = .world ∧ b = .world ∧ c = .world ∧ d = .world) ∨
      (∃ s t u v x', a = .of s ∧ b = .of t ∧ c = .of u ∧ d = .of v ∧
        F.R s t x' ∧ F.R x' u v) := by
  cases x with
  | zero =>
    rcases plusR_zero_cases h1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | one =>
    rcases one_plusR_cases h2 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | world =>
    rcases plusR_world_cases h1 with rfl | rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases world_plusR_cases h2 with rfl | rfl | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
  | of x' =>
    rcases plusR_of_cases h1 with rfl | rfl | ⟨s, t, rfl, rfl, hst⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases of_plusR_cases h2 with rfl | rfl | ⟨u, v, rfl, rfl, huv⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, t, u, v, x',
          rfl, rfl, rfl, rfl, hst, huv⟩))))

/-- Case split for `plusQ F .one a`. -/
lemma one_plusQ_cases {F : Frame S} {a : PlusState S} (h : plusQ F .one a) : a = .one := by
  cases a <;> first | exact False.elim h | rfl

/-- Case split for `plusQ F .world a`. -/
lemma world_plusQ_cases {F : Frame S} {a : PlusState S} (h : plusQ F .world a) :
    a = .world ∨ a = .one := by
  cases a <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

/-- Case split for `plusQ F (.of s) a`. -/
lemma of_plusQ_cases {F : Frame S} {s : S} {a : PlusState S} (h : plusQ F (.of s) a) :
    a = .one ∨ ∃ t, a = .of t ∧ F.Q s t := by
  cases a <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr ⟨_, rfl, h⟩

/-- Case split for `plusQ F a (.of t)`. -/
lemma plusQ_of_cases {F : Frame S} {a : PlusState S} {t : S} (h : plusQ F a (.of t)) :
    a = .zero ∨ ∃ s, a = .of s ∧ F.Q s t := by
  cases a <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr ⟨_, rfl, h⟩

/-- Case split for `plusQ F a .zero`. -/
lemma plusQ_zero_right {F : Frame S} {a : PlusState S} (h : plusQ F a .zero) :
    a = .zero := by
  cases a <;> first | exact False.elim h | rfl

/-- Case split for `plusQ F a .world`. -/
lemma plusQ_world_right {F : Frame S} {a : PlusState S} (h : plusQ F a .world) :
    a = .zero ∨ a = .world := by
  cases a <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

private lemma one_plusQL_cases {F : LFrame S} {b : PlusState S} (h : plusQL F .one b) :
    b = .one := by
  cases b <;> first | exact False.elim h | rfl

private lemma world_plusQL_cases {F : LFrame S} {b : PlusState S} (h : plusQL F .world b) :
    b = .world ∨ b = .one ∨ ∃ s, b = .of s ∧ s ∈ F.L := by
  cases b <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl, h⟩)

private lemma of_plusQL_cases {F : LFrame S} {s : S} {b : PlusState S} (h : plusQL F (.of s) b) :
    b = .one ∨ ∃ t, b = .of t ∧ F.QL s t := by
  cases b <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr ⟨_, rfl, h⟩

private lemma plusQL_zero_right {F : LFrame S} {a : PlusState S} (h : plusQL F a .zero) :
    a = .zero := by
  cases a <;> first | exact False.elim h | rfl

private lemma plusQL_world_right {F : LFrame S} {a : PlusState S} (h : plusQL F a .world) :
    a = .zero ∨ a = .world := by
  cases a <;> first | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl

private lemma plusQL_of_right {F : LFrame S} {a : PlusState S} {t : S}
    (h : plusQL F a (.of t)) :
    a = .zero ∨ (a = .world ∧ t ∈ F.L) ∨ ∃ s, a = .of s ∧ F.QL s t := by
  cases a <;> first
    | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl ⟨rfl, h⟩)
    | exact Or.inr (Or.inr ⟨_, rfl, h⟩)

/-- Antitonicity of `plusR F` in its first argument. -/
lemma plusR_anti_left (F : Frame S) {a a' b c : PlusState S}
    (haa' : a' ≤ a) (h : plusR F a b c) : plusR F a' b c := by
  cases a with
  | zero => obtain rfl := (le_zero_iff a').mp haa'; exact h
  | one =>
    rcases one_plusR_cases h with rfl | rfl
    · exact plusR_zero_mid F _ _
    · exact plusR_one_right F _ _
  | world =>
    rcases world_plusR_cases h with rfl | rfl | ⟨rfl, rfl⟩
    · exact plusR_zero_mid F _ _
    · exact plusR_one_right F _ _
    · rcases (le_world_iff a').mp haa' with rfl | rfl
      · exact plusR_zero_left F _ _
      · exact plusR_world F
  | of s =>
    rcases of_plusR_cases h with rfl | rfl | ⟨t, u, rfl, rfl, hstu⟩
    · exact plusR_zero_mid F _ _
    · exact plusR_one_right F _ _
    · rcases (le_of_iff a' s).mp haa' with rfl | ⟨s', rfl, hs'⟩
      · exact plusR_zero_left F _ _
      · exact F.R_anti_left hs' hstu

/-- Antitonicity of `plusR F` in its second argument. -/
lemma plusR_anti_mid (F : Frame S) {a b b' c : PlusState S}
    (hbb' : b' ≤ b) (h : plusR F a b c) : plusR F a b' c := by
  cases b with
  | zero => obtain rfl := (le_zero_iff b').mp hbb'; exact h
  | one =>
    rcases plusR_one_mid_cases h with rfl | rfl
    · exact plusR_zero_left F _ _
    · exact plusR_one_right F _ _
  | world =>
    rcases plusR_world_mid_cases h with rfl | rfl | ⟨rfl, rfl⟩
    · exact plusR_zero_left F _ _
    · exact plusR_one_right F _ _
    · rcases (le_world_iff b').mp hbb' with rfl | rfl
      · exact plusR_zero_mid F _ _
      · exact plusR_world F
  | of t =>
    rcases plusR_of_mid_cases h with rfl | rfl | ⟨s, u, rfl, rfl, hstu⟩
    · exact plusR_zero_left F _ _
    · exact plusR_one_right F _ _
    · rcases (le_of_iff b' t).mp hbb' with rfl | ⟨t', rfl, ht'⟩
      · exact plusR_zero_mid F _ _
      · exact F.R_anti_mid ht' hstu

/-- Monotonicity of `plusR F` in its third argument. -/
lemma plusR_mono_right (F : Frame S) {a b c c' : PlusState S}
    (hcc' : c ≤ c') (h : plusR F a b c) : plusR F a b c' := by
  cases c with
  | one => obtain rfl := (one_le_iff c').mp hcc'; exact h
  | zero =>
    rcases plusR_zero_cases h with rfl | rfl
    · exact plusR_zero_left F _ _
    · exact plusR_zero_mid F _ _
  | world =>
    rcases plusR_world_cases h with rfl | rfl | ⟨rfl, rfl⟩
    · exact plusR_zero_left F _ _
    · exact plusR_zero_mid F _ _
    · rcases (world_le_iff c').mp hcc' with rfl | rfl
      · exact plusR_world F
      · exact plusR_one_right F _ _
  | of u =>
    rcases plusR_of_cases h with rfl | rfl | ⟨s, t, rfl, rfl, hstu⟩
    · exact plusR_zero_left F _ _
    · exact plusR_zero_mid F _ _
    · rcases (of_le_iff u c').mp hcc' with ⟨u', rfl, hu'⟩ | rfl
      · exact F.R_mono_right hu' hstu
      · exact plusR_one_right F _ _

/-- Antitonicity of `plusStar F`. -/
lemma plusStar_anti (F : Frame S) : Antitone (plusStar F) := by
  intro a b hab
  cases a <;> cases b <;> simp only [LE.le, le_def, plusStar_def] at hab ⊢
  exact F.star_anti hab

/-- Antitonicity of `plusQ F` in its first argument. -/
lemma plusQ_anti_left (F : Frame S) {a a' b : PlusState S}
    (haa' : a' ≤ a) (h : plusQ F a b) : plusQ F a' b := by
  cases a with
  | zero => obtain rfl := (le_zero_iff a').mp haa'; exact h
  | one => obtain rfl := one_plusQ_cases h; exact plusQ_one_right F _
  | world =>
    rcases world_plusQ_cases h with rfl | rfl
    · rcases (le_world_iff a').mp haa' with rfl | rfl
      · exact plusQ_zero_left F _
      · exact plusQ_world F
    · exact plusQ_one_right F _
  | of s =>
    rcases of_plusQ_cases h with rfl | ⟨t, rfl, hst⟩
    · exact plusQ_one_right F _
    · rcases (le_of_iff a' s).mp haa' with rfl | ⟨s', rfl, hs'⟩
      · exact plusQ_zero_left F _
      · exact F.Q_anti_left hs' hst

/-- Monotonicity of `plusQ F` in its second argument. -/
lemma plusQ_mono_right (F : Frame S) {a b b' : PlusState S}
    (hbb' : b ≤ b') (h : plusQ F a b) : plusQ F a b' := by
  cases b with
  | one => obtain rfl := (one_le_iff b').mp hbb'; exact h
  | zero => obtain rfl := plusQ_zero_right h; exact plusQ_zero_left F _
  | world =>
    rcases plusQ_world_right h with rfl | rfl
    · exact plusQ_zero_left F _
    · rcases (world_le_iff b').mp hbb' with rfl | rfl
      · exact plusQ_world F
      · exact plusQ_one_right F _
  | of t =>
    rcases plusQ_of_cases h with rfl | ⟨s, rfl, hst⟩
    · exact plusQ_zero_left F _
    · rcases (of_le_iff t b').mp hbb' with ⟨t', rfl, ht'⟩ | rfl
      · exact F.Q_mono_right ht' hst
      · exact plusQ_one_right F _

/-- Antitonicity of `plusQL F` in its first argument. -/
lemma plusQL_anti_left (F : LFrame S) {a a' b : PlusState S}
    (haa' : a' ≤ a) (h : plusQL F a b) : plusQL F a' b := by
  cases a with
  | zero => obtain rfl := (le_zero_iff a').mp haa'; exact h
  | one => obtain rfl := one_plusQL_cases h; exact plusQL_one_right F _
  | world =>
    rcases world_plusQL_cases h with rfl | rfl | ⟨s, rfl, hsL⟩
    · rcases (le_world_iff a').mp haa' with rfl | rfl
      · exact plusQL_zero_left F _
      · exact plusQL_world F
    · exact plusQL_one_right F _
    · rcases (le_world_iff a').mp haa' with rfl | rfl
      · exact plusQL_zero_left F _
      · exact hsL
  | of s =>
    rcases of_plusQL_cases h with rfl | ⟨t, rfl, hst⟩
    · exact plusQL_one_right F _
    · rcases (le_of_iff a' s).mp haa' with rfl | ⟨s', rfl, hs'⟩
      · exact plusQL_zero_left F _
      · exact F.QL_anti_left hs' hst

/-- Monotonicity of `plusQL F` in its second argument. -/
lemma plusQL_mono_right (F : LFrame S) {a b b' : PlusState S}
    (hbb' : b ≤ b') (h : plusQL F a b) : plusQL F a b' := by
  cases b with
  | one => obtain rfl := (one_le_iff b').mp hbb'; exact h
  | zero => obtain rfl := plusQL_zero_right h; exact plusQL_zero_left F _
  | world =>
    rcases plusQL_world_right h with rfl | rfl
    · exact plusQL_zero_left F _
    · rcases (world_le_iff b').mp hbb' with rfl | rfl
      · exact plusQL_world F
      · exact plusQL_one_right F _
  | of t =>
    rcases plusQL_of_right h with rfl | ⟨rfl, htL⟩ | ⟨s, rfl, hst⟩
    · exact plusQL_zero_left F _
    · rcases (of_le_iff t b').mp hbb' with ⟨t', rfl, ht'⟩ | rfl
      · exact F.L_upper ht' htL
      · exact plusQL_one_right F _
    · rcases (of_le_iff t b').mp hbb' with ⟨t', rfl, ht'⟩ | rfl
      · exact F.QL_mono_right ht' hst
      · exact plusQL_one_right F _

end FrameLemmas
end PlusState

/-- Extended `W`-frame `F⁺` constructed from an `L`-frame `F` over `PlusState S`, with designated
possible world set `{PlusState.world}`. -/
@[expose] def plusWFrame {S : Type*} [PartialOrder S] (F : LFrame S) : WFrame (PlusState S) where
  RSet := { p | PlusState.plusR F.toFrame p.1 p.2.1 p.2.2 }
  star := PlusState.plusStar F.toFrame
  QSet := { p | PlusState.plusQ F.toFrame p.1 p.2 }
  QLSet := { p | PlusState.plusQL F p.1 p.2 }
  R_anti_left := PlusState.plusR_anti_left F.toFrame
  R_anti_mid := PlusState.plusR_anti_mid F.toFrame
  R_mono_right := PlusState.plusR_mono_right F.toFrame
  star_anti := PlusState.plusStar_anti F.toFrame
  Q_anti_left := PlusState.plusQ_anti_left F.toFrame
  Q_mono_right := PlusState.plusQ_mono_right F.toFrame
  QL_anti_left := PlusState.plusQL_anti_left F
  QL_mono_right := PlusState.plusQL_mono_right F
  star_top := rfl
  star_bot := rfl
  Q_bot_bot := trivial
  QL_bot_bot := trivial
  Q_top_eq {s} hs := by cases s <;> first | exact False.elim hs | rfl
  QL_top_eq {s} hs := by cases s <;> first | exact False.elim hs | rfl
  R_bot_top_bot := trivial
  R_top_eq {s t} hst := by
    cases s <;> cases t <;> first | exact False.elim hst | exact Or.inl rfl | exact Or.inr rfl
  W := {.world}
  W_worlds w hw := by
    obtain rfl : w = .world := hw
    refine ⟨rfl, trivial, ?_, ?_⟩
    · intro s t hst
      obtain rfl | rfl | ⟨rfl, rfl⟩ := PlusState.world_plusR_cases hst
      · exact Or.inl rfl
      · exact Or.inr le_top
      · exact Or.inr le_rfl
    · intro s t hst
      obtain rfl | rfl | ⟨rfl, rfl⟩ := PlusState.world_plusR_cases hst
      · exact Or.inr bot_le
      · exact Or.inl rfl
      · exact Or.inr le_rfl
  QL_world_order {w u s t} hw hwu hur := by
    obtain rfl : w = .world := hw
    cases u with
    | zero => exact False.elim hwu
    | one =>
      obtain rfl | rfl := PlusState.one_plusR_cases hur
      · exact bot_le
      · exact le_top
    | world =>
      obtain rfl | rfl | ⟨rfl, rfl⟩ := PlusState.world_plusR_cases hur
      · exact bot_le
      · exact le_top
      · exact le_rfl
    | of x =>
      change x ∈ F.L at hwu
      obtain rfl | rfl | ⟨s', t', rfl, rfl, hst⟩ := PlusState.of_plusR_cases hur
      · exact bot_le
      · exact le_top
      · exact F.L_order hwu hst
  QL_world_refl s := by
    cases s with
    | of x => obtain ⟨u, huL, hur⟩ := F.L_refl_witness x; exact ⟨.world, rfl, .of u, huL, hur⟩
    | _ => exact ⟨.world, rfl, .world, trivial, trivial⟩

section PlusWFrameAPI
variable {S : Type*} [PartialOrder S] (F : LFrame S)

/-- Designated possible world set of `plusWFrame F` is `{PlusState.world}`. -/
@[simp, grind =] lemma plusWFrame_W : (plusWFrame F).W = {.world} := rfl

/-- Ternary relation of `plusWFrame F` is `PlusState.plusR F.toFrame`. -/
@[simp, grind =] lemma plusWFrame_R : (plusWFrame F).R = PlusState.plusR F.toFrame := rfl

/-- Routley star of `plusWFrame F` is `PlusState.plusStar F.toFrame`. -/
@[simp, grind =] lemma plusWFrame_star : (plusWFrame F).star = PlusState.plusStar F.toFrame := rfl

/-- Epistemic accessibility of `plusWFrame F` is `PlusState.plusQ F.toFrame`. -/
@[simp, grind =] lemma plusWFrame_Q : (plusWFrame F).Q = PlusState.plusQ F.toFrame := rfl

/-- Auxiliary accessibility of `plusWFrame F` is `PlusState.plusQL F`. -/
@[simp, grind =] lemma plusWFrame_QL : (plusWFrame F).QL = PlusState.plusQL F := rfl

/-- Membership characterization for `(plusWFrame F).qlImage`. -/
lemma mem_plusWFrame_qlImage_iff (a : PlusState S) :
    a ∈ (plusWFrame F).qlImage ↔
      match a with
      | .of s => s ∈ F.L
      | .world => True
      | .zero => False
      | .one => True := by
  rw [WFrame.mem_qlImage_iff]
  simp only [plusWFrame_W, Set.mem_singleton_iff, exists_eq_left, plusWFrame_QL]
  cases a <;> rfl

end PlusWFrameAPI

end Papers.arxiv_2206_03109
