module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Pic, Marc Antonini, "A constrained
   Shannon-Fano entropy coder for image storage in synthetic DNA", arXiv:2203.09988 (v1),
   https://arxiv.org/abs/2203.09988. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Constrained Shannon-Fano Coder and DNA Transcoding

This module formalizes the DNA nucleotide alphabet (`Nucleotide`), the quaternary and Goldman
rotating transcoding tables (`quaternaryTranscode`, `goldmanStep`, `goldmanTranscode`, and
`sfcTranscode`), the depth-constrained Shannon-Fano coding tree construction (`SfcTree`,
`balancedPartition`, `sfcAux`, and `sfc`), and prefix-freeness and unique decodability of the
resulting DNA coder (`sfcCoder_isPrefixFreeCode` and `sfcCoder_isUniquelyDecodableCode`) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_09988

/-! ### DNA Nucleotide Alphabet -/

/-- The four DNA nucleotide bases `{A, C, G, T}`. -/
inductive Nucleotide where
  | A
  | C
  | G
  | T
  deriving DecidableEq, Repr

/-- Exhaustive case decomposition of a DNA nucleotide. -/
theorem nucleotide_eq_or (b : Nucleotide) :
    b = .A ∨ b = .C ∨ b = .G ∨ b = .T := by
  cases b <;> simp

instance : Fintype Nucleotide where
  elems := {.A, .C, .G, .T}
  complete b := by cases b <;> simp

instance : Nonempty Nucleotide := ⟨.A⟩

instance : Nontrivial Nucleotide := ⟨⟨.A, .C, by decide⟩⟩

/-- The DNA nucleotide alphabet has cardinality `4`. -/
@[simp] theorem nucleotide_card : Fintype.card Nucleotide = 4 := rfl

/-! ### Quaternary and Goldman Transcoding Tables -/

/-- Quaternary transcoding table mapping `{0, 1, 2, 3}` to `{A, T, C, G}`. -/
@[expose] def quaternaryTranscode : Fin 4 → Nucleotide
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .T
  | ⟨2, _⟩ => .C
  | ⟨3, _⟩ => .G

/-- Definitional unfolding of `quaternaryTranscode`. -/
theorem quaternaryTranscode_def :
    quaternaryTranscode = fun
      | ⟨0, _⟩ => .A
      | ⟨1, _⟩ => .T
      | ⟨2, _⟩ => .C
      | ⟨3, _⟩ => .G := rfl

@[simp] theorem quaternaryTranscode_zero : quaternaryTranscode 0 = .A := rfl
@[simp] theorem quaternaryTranscode_one : quaternaryTranscode 1 = .T := rfl
@[simp] theorem quaternaryTranscode_two : quaternaryTranscode 2 = .C := rfl
@[simp] theorem quaternaryTranscode_three : quaternaryTranscode 3 = .G := rfl

/-- `quaternaryTranscode` is injective. -/
theorem quaternaryTranscode_injective : Function.Injective quaternaryTranscode := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

/-- `quaternaryTranscode` is surjective. -/
theorem quaternaryTranscode_surjective : Function.Surjective quaternaryTranscode := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩

/-- `quaternaryTranscode` is a bijection between `Fin 4` and `Nucleotide`. -/
theorem quaternaryTranscode_bijective : Function.Bijective quaternaryTranscode :=
  ⟨quaternaryTranscode_injective, quaternaryTranscode_surjective⟩

/-- Goldman rotating transcoding step mapping the previous nucleotide and a ternary digit
`t ∈ Fin 3` to a distinct nucleotide. -/
@[expose] def goldmanStep : Nucleotide → Fin 3 → Nucleotide
  | .A, ⟨0, _⟩ => .T
  | .A, ⟨1, _⟩ => .C
  | .A, ⟨2, _⟩ => .G
  | .T, ⟨0, _⟩ => .A
  | .T, ⟨1, _⟩ => .C
  | .T, ⟨2, _⟩ => .G
  | .C, ⟨0, _⟩ => .A
  | .C, ⟨1, _⟩ => .T
  | .C, ⟨2, _⟩ => .G
  | .G, ⟨0, _⟩ => .A
  | .G, ⟨1, _⟩ => .T
  | .G, ⟨2, _⟩ => .C

/-- Definitional unfolding of `goldmanStep`. -/
theorem goldmanStep_def :
    goldmanStep = fun
      | .A, ⟨0, _⟩ => .T
      | .A, ⟨1, _⟩ => .C
      | .A, ⟨2, _⟩ => .G
      | .T, ⟨0, _⟩ => .A
      | .T, ⟨1, _⟩ => .C
      | .T, ⟨2, _⟩ => .G
      | .C, ⟨0, _⟩ => .A
      | .C, ⟨1, _⟩ => .T
      | .C, ⟨2, _⟩ => .G
      | .G, ⟨0, _⟩ => .A
      | .G, ⟨1, _⟩ => .T
      | .G, ⟨2, _⟩ => .C := rfl

@[simp] theorem goldmanStep_A_zero : goldmanStep .A 0 = .T := rfl
@[simp] theorem goldmanStep_A_one : goldmanStep .A 1 = .C := rfl
@[simp] theorem goldmanStep_A_two : goldmanStep .A 2 = .G := rfl
@[simp] theorem goldmanStep_T_zero : goldmanStep .T 0 = .A := rfl
@[simp] theorem goldmanStep_T_one : goldmanStep .T 1 = .C := rfl
@[simp] theorem goldmanStep_T_two : goldmanStep .T 2 = .G := rfl
@[simp] theorem goldmanStep_C_zero : goldmanStep .C 0 = .A := rfl
@[simp] theorem goldmanStep_C_one : goldmanStep .C 1 = .T := rfl
@[simp] theorem goldmanStep_C_two : goldmanStep .C 2 = .G := rfl
@[simp] theorem goldmanStep_G_zero : goldmanStep .G 0 = .A := rfl
@[simp] theorem goldmanStep_G_one : goldmanStep .G 1 = .T := rfl
@[simp] theorem goldmanStep_G_two : goldmanStep .G 2 = .C := rfl

/-- Every Goldman transition produces a nucleotide strictly different from `prev`. -/
theorem goldmanStep_ne (prev : Nucleotide) (t : Fin 3) :
    goldmanStep prev t ≠ prev := by
  cases prev <;> fin_cases t <;> decide

/-- For each previous nucleotide `prev`, `goldmanStep prev` is injective. -/
theorem goldmanStep_injective (prev : Nucleotide) :
    Function.Injective (goldmanStep prev) := by
  intro t₁ t₂ h
  cases prev <;> fin_cases t₁ <;> fin_cases t₂ <;> simp_all

/-! ### Sequential Goldman and Constrained Shannon-Fano Transcoders -/

private theorem list_prefix_eq_of_length_eq {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) (hlen : l₁.length = l₂.length) :
    l₁ = l₂ := by
  rcases h₁ with ⟨s₁, hs₁⟩
  rcases h₂ with ⟨s₂, hs₂⟩
  exact (List.append_inj (hs₁.trans hs₂.symm) hlen).1

/-- Sequential Goldman rotating transcoder translating a ternary word into nucleotides
starting from initial state `init`. -/
@[expose] def goldmanTranscode (init : Nucleotide) : List (Fin 3) → List Nucleotide
  | [] => []
  | t :: ts =>
    let next := goldmanStep init t
    next :: goldmanTranscode next ts

/-- Definitional unfolding of `goldmanTranscode`. -/
theorem goldmanTranscode_def (init : Nucleotide) :
    goldmanTranscode init = fun
      | [] => []
      | t :: ts =>
        let next := goldmanStep init t
        next :: goldmanTranscode next ts := by
  funext ts; cases ts <;> rfl

@[simp] theorem goldmanTranscode_nil (init : Nucleotide) :
    goldmanTranscode init [] = [] := rfl

@[simp] theorem goldmanTranscode_cons (init : Nucleotide) (t : Fin 3) (ts : List (Fin 3)) :
    goldmanTranscode init (t :: ts) =
      goldmanStep init t :: goldmanTranscode (goldmanStep init t) ts := rfl

/-- `goldmanTranscode` preserves word length. -/
@[simp] theorem goldmanTranscode_length (init : Nucleotide) (ts : List (Fin 3)) :
    (goldmanTranscode init ts).length = ts.length := by
  induction ts generalizing init with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- `goldmanTranscode` preserves the list prefix relation `<+:`. -/
theorem goldmanTranscode_prefix_mono (init : Nucleotide) {ts₁ ts₂ : List (Fin 3)}
    (h : ts₁ <+: ts₂) :
    goldmanTranscode init ts₁ <+: goldmanTranscode init ts₂ := by
  induction ts₁ generalizing init ts₂ with
  | nil => simp
  | cons t₁ ts₁ ih =>
    rcases h with ⟨suf, rfl⟩
    simp only [List.cons_append, goldmanTranscode_cons, List.cons_prefix_cons, true_and]
    exact ih (goldmanStep init t₁) ⟨suf, rfl⟩

/-- `goldmanTranscode` is injective on ternary words of equal length. -/
theorem goldmanTranscode_injective_of_length_eq (init : Nucleotide) {ts₁ ts₂ : List (Fin 3)}
    (hlen : ts₁.length = ts₂.length)
    (heq : goldmanTranscode init ts₁ = goldmanTranscode init ts₂) :
    ts₁ = ts₂ := by
  induction ts₁ generalizing init ts₂ with
  | nil =>
    cases ts₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons t₁ ts₁ ih =>
    cases ts₂ with
    | nil => simp at hlen
    | cons t₂ ts₂ =>
      simp only [goldmanTranscode_cons, List.cons.injEq] at heq
      have ht : t₁ = t₂ := goldmanStep_injective init heq.1
      subst ht
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact congrArg (t₁ :: ·) (ih (goldmanStep init t₁) hlen heq.2)

/-- Transcoding a prefix-free ternary code via `goldmanTranscode` yields a prefix-free
nucleotide code. -/
theorem goldmanTranscode_isPrefixFreeCode {X : Type*} (init : Nucleotide)
    {c : X → List (Fin 3)} (hc : InformationTheory.IsPrefixFreeCode c) :
    InformationTheory.IsPrefixFreeCode (fun x ↦ goldmanTranscode init (c x)) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix] at hc ⊢
  intro x₁ x₂ hpref
  have hlen : (c x₁).length ≤ (c x₂).length := by
    have := hpref.length_le
    simpa using this
  have htake : (c x₂).take (c x₁).length <+: c x₂ := List.take_prefix _ _
  have htrans_take :
      goldmanTranscode init ((c x₂).take (c x₁).length) <+:
        goldmanTranscode init (c x₂) :=
    goldmanTranscode_prefix_mono init htake
  have heq :
      goldmanTranscode init (c x₁) =
        goldmanTranscode init ((c x₂).take (c x₁).length) :=
    list_prefix_eq_of_length_eq hpref htrans_take (by simp [hlen])
  have hcx : c x₁ = (c x₂).take (c x₁).length :=
    goldmanTranscode_injective_of_length_eq init (by simp [hlen]) heq
  exact hc x₁ x₂ (hcx ▸ htake)

/-- Auxiliary sequential transcoder for the constrained Shannon-Fano coder starting at
1-based depth `d` and previous nucleotide `prev`. -/
@[expose] def sfcTranscodeAux (maxHl d : ℕ) (prev : Nucleotide) : List ℕ → List Nucleotide
  | [] => []
  | b :: bs =>
    let next :=
      if maxHl ∣ d then
        goldmanStep prev ⟨b % 3, Nat.mod_lt b (by decide)⟩
      else
        quaternaryTranscode ⟨b % 4, Nat.mod_lt b (by decide)⟩
    next :: sfcTranscodeAux maxHl (d + 1) next bs

/-- Definitional unfolding of `sfcTranscodeAux`. -/
theorem sfcTranscodeAux_def (maxHl d : ℕ) (prev : Nucleotide) :
    sfcTranscodeAux maxHl d prev = fun
      | [] => []
      | b :: bs =>
        let next :=
          if maxHl ∣ d then
            goldmanStep prev ⟨b % 3, Nat.mod_lt b (by decide)⟩
          else
            quaternaryTranscode ⟨b % 4, Nat.mod_lt b (by decide)⟩
        next :: sfcTranscodeAux maxHl (d + 1) next bs := by
  funext ds; cases ds <;> rfl

@[simp] theorem sfcTranscodeAux_nil (maxHl d : ℕ) (prev : Nucleotide) :
    sfcTranscodeAux maxHl d prev [] = [] := rfl

@[simp] theorem sfcTranscodeAux_cons (maxHl d : ℕ) (prev : Nucleotide) (b : ℕ) (bs : List ℕ) :
    sfcTranscodeAux maxHl d prev (b :: bs) =
      (if maxHl ∣ d then
        goldmanStep prev ⟨b % 3, Nat.mod_lt b (by decide)⟩
      else
        quaternaryTranscode ⟨b % 4, Nat.mod_lt b (by decide)⟩) ::
      sfcTranscodeAux maxHl (d + 1)
        (if maxHl ∣ d then
          goldmanStep prev ⟨b % 3, Nat.mod_lt b (by decide)⟩
        else
          quaternaryTranscode ⟨b % 4, Nat.mod_lt b (by decide)⟩)
        bs := rfl

/-- `sfcTranscodeAux` preserves word length. -/
@[simp] theorem sfcTranscodeAux_length (maxHl d : ℕ) (prev : Nucleotide) (digits : List ℕ) :
    (sfcTranscodeAux maxHl d prev digits).length = digits.length := by
  induction digits generalizing d prev with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- `sfcTranscodeAux` preserves the list prefix relation `<+:`. -/
theorem sfcTranscodeAux_prefix_mono (maxHl d : ℕ) (prev : Nucleotide) {ds₁ ds₂ : List ℕ}
    (h : ds₁ <+: ds₂) :
    sfcTranscodeAux maxHl d prev ds₁ <+: sfcTranscodeAux maxHl d prev ds₂ := by
  induction ds₁ generalizing d prev ds₂ with
  | nil => simp
  | cons b bs ih =>
    rcases h with ⟨suf, rfl⟩
    simp only [List.cons_append, sfcTranscodeAux_cons, List.cons_prefix_cons, true_and]
    exact ih (d + 1) _ ⟨suf, rfl⟩

/-- Predicate stating that `digits` are valid branch indices starting at 1-based depth `d`
(`digit < 3` when `maxHl ∣ d`, and `digit < 4` otherwise). -/
@[expose] def ValidSfcDigitsFrom (maxHl d : ℕ) : List ℕ → Prop
  | [] => True
  | b :: bs =>
    (if maxHl ∣ d then b < 3 else b < 4) ∧ ValidSfcDigitsFrom maxHl (d + 1) bs

/-- Definitional unfolding of `ValidSfcDigitsFrom`. -/
theorem validSfcDigitsFrom_def (maxHl d : ℕ) :
    ValidSfcDigitsFrom maxHl d = fun
      | [] => True
      | b :: bs =>
        (if maxHl ∣ d then b < 3 else b < 4) ∧ ValidSfcDigitsFrom maxHl (d + 1) bs := by
  funext ds; cases ds <;> rfl

@[simp] theorem validSfcDigitsFrom_nil (maxHl d : ℕ) :
    ValidSfcDigitsFrom maxHl d [] ↔ True := Iff.rfl

@[simp] theorem validSfcDigitsFrom_cons (maxHl d b : ℕ) (bs : List ℕ) :
    ValidSfcDigitsFrom maxHl d (b :: bs) ↔
      (if maxHl ∣ d then b < 3 else b < 4) ∧ ValidSfcDigitsFrom maxHl (d + 1) bs := Iff.rfl

/-- Taking a prefix preserves `ValidSfcDigitsFrom`. -/
theorem ValidSfcDigitsFrom.take {maxHl d : ℕ} {digits : List ℕ}
    (h : ValidSfcDigitsFrom maxHl d digits) (k : ℕ) :
    ValidSfcDigitsFrom maxHl d (digits.take k) := by
  induction digits generalizing d k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, validSfcDigitsFrom_cons] at h ⊢
      exact ⟨h.1, ih h.2 k⟩

/-- `sfcTranscodeAux` is injective on valid digit sequences of equal length. -/
theorem sfcTranscodeAux_injective_of_valid {maxHl d : ℕ} (prev : Nucleotide)
    {ds₁ ds₂ : List ℕ}
    (hv₁ : ValidSfcDigitsFrom maxHl d ds₁) (hv₂ : ValidSfcDigitsFrom maxHl d ds₂)
    (hlen : ds₁.length = ds₂.length)
    (heq : sfcTranscodeAux maxHl d prev ds₁ = sfcTranscodeAux maxHl d prev ds₂) :
    ds₁ = ds₂ := by
  induction ds₁ generalizing d prev ds₂ with
  | nil =>
    cases ds₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ ds₁ ih =>
    cases ds₂ with
    | nil => simp at hlen
    | cons b₂ ds₂ =>
      simp only [validSfcDigitsFrom_cons] at hv₁ hv₂
      simp only [sfcTranscodeAux_cons, List.cons.injEq] at heq
      have hb : b₁ = b₂ := by
        by_cases hdvd : maxHl ∣ d
        · simp only [hdvd, ↓reduceIte] at hv₁ hv₂ heq
          have hfin := goldmanStep_injective prev heq.1
          have hmod : b₁ % 3 = b₂ % 3 := congrArg Fin.val hfin
          omega
        · simp only [hdvd, ↓reduceIte] at hv₁ hv₂ heq
          have hfin := quaternaryTranscode_injective heq.1
          have hmod : b₁ % 4 = b₂ % 4 := congrArg Fin.val hfin
          omega
      subst hb
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact congrArg (b₁ :: ·) (ih _ hv₁.2 hv₂.2 hlen heq.2)

/-- At any constrained position `d + i` (`maxHl ∣ (d + i)`) with `1 ≤ i`, the `i`-th
nucleotide output by `sfcTranscodeAux` differs from the `(i - 1)`-th nucleotide. -/
theorem sfcTranscodeAux_getElem_ne_prev_of_dvd {maxHl d : ℕ} {prev : Nucleotide}
    {digits : List ℕ} {i : ℕ} (hi0 : 1 ≤ i) (hi : i < digits.length)
    (hdvd : maxHl ∣ (d + i)) :
    (sfcTranscodeAux maxHl d prev digits)[i]'(by simpa using hi) ≠
      (sfcTranscodeAux maxHl d prev digits)[i - 1]'(by simp; omega) := by
  induction digits generalizing d prev i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        cases bs with
        | nil => simp at hi
        | cons b₂ bs₂ =>
          have hdvd1 : maxHl ∣ (d + 1) := by simpa using hdvd
          simp only [sfcTranscodeAux_cons, hdvd1, ↓reduceIte, Nat.add_sub_cancel,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact goldmanStep_ne _ _
      | succ k =>
        simp only [sfcTranscodeAux_cons, List.getElem_cons_succ]
        have hi' : k + 1 < bs.length := by simpa using hi
        have hdvd' : maxHl ∣ ((d + 1) + (k + 1)) := by
          have : (d + 1) + (k + 1) = d + (k + 2) := by omega
          simpa [this] using hdvd
        exact ih (by omega) hi' hdvd'

/-- Constrained Shannon-Fano DNA transcoder starting at 1-based position `1` from initial
nucleotide `init`. -/
@[expose] def sfcTranscode (maxHl : ℕ) (init : Nucleotide) (digits : List ℕ) : List Nucleotide :=
  sfcTranscodeAux maxHl 1 init digits

/-- Definitional unfolding of `sfcTranscode`. -/
theorem sfcTranscode_def (maxHl : ℕ) (init : Nucleotide) (digits : List ℕ) :
    sfcTranscode maxHl init digits = sfcTranscodeAux maxHl 1 init digits := rfl

@[simp] theorem sfcTranscode_nil (maxHl : ℕ) (init : Nucleotide) :
    sfcTranscode maxHl init [] = [] := rfl

/-- `sfcTranscode` preserves word length. -/
@[simp] theorem sfcTranscode_length (maxHl : ℕ) (init : Nucleotide) (digits : List ℕ) :
    (sfcTranscode maxHl init digits).length = digits.length :=
  sfcTranscodeAux_length maxHl 1 init digits

/-- `sfcTranscode` preserves the list prefix relation `<+:`. -/
theorem sfcTranscode_prefix_mono (maxHl : ℕ) (init : Nucleotide) {ds₁ ds₂ : List ℕ}
    (h : ds₁ <+: ds₂) :
    sfcTranscode maxHl init ds₁ <+: sfcTranscode maxHl init ds₂ :=
  sfcTranscodeAux_prefix_mono maxHl 1 init h

/-- Predicate stating that `digits` are valid branch indices for `sfcTranscode maxHl`. -/
@[expose] def ValidSfcDigits (maxHl : ℕ) (digits : List ℕ) : Prop :=
  ValidSfcDigitsFrom maxHl 1 digits

/-- Definitional unfolding of `ValidSfcDigits`. -/
theorem validSfcDigits_def (maxHl : ℕ) (digits : List ℕ) :
    ValidSfcDigits maxHl digits = ValidSfcDigitsFrom maxHl 1 digits := rfl

@[simp] theorem validSfcDigits_nil (maxHl : ℕ) :
    ValidSfcDigits maxHl [] ↔ True := Iff.rfl

@[simp] theorem validSfcDigits_cons (maxHl b : ℕ) (bs : List ℕ) :
    ValidSfcDigits maxHl (b :: bs) ↔
      (if maxHl ∣ 1 then b < 3 else b < 4) ∧ ValidSfcDigitsFrom maxHl 2 bs := Iff.rfl

/-- Taking a prefix preserves `ValidSfcDigits`. -/
theorem ValidSfcDigits.take {maxHl : ℕ} {digits : List ℕ}
    (h : ValidSfcDigits maxHl digits) (k : ℕ) :
    ValidSfcDigits maxHl (digits.take k) :=
  ValidSfcDigitsFrom.take h k

/-- `sfcTranscode` is injective on valid digit sequences of equal length. -/
theorem sfcTranscode_injective_of_valid {maxHl : ℕ} (init : Nucleotide)
    {ds₁ ds₂ : List ℕ}
    (hv₁ : ValidSfcDigits maxHl ds₁) (hv₂ : ValidSfcDigits maxHl ds₂)
    (hlen : ds₁.length = ds₂.length)
    (heq : sfcTranscode maxHl init ds₁ = sfcTranscode maxHl init ds₂) :
    ds₁ = ds₂ :=
  sfcTranscodeAux_injective_of_valid init hv₁ hv₂ hlen heq

/-- At any constrained 1-based position `i + 1` (`maxHl ∣ (i + 1)`) with `1 ≤ i`, the `i`-th
nucleotide output by `sfcTranscode` differs from the `(i - 1)`-th nucleotide. -/
theorem sfcTranscode_getElem_ne_prev_of_dvd {maxHl : ℕ} {init : Nucleotide}
    {digits : List ℕ} {i : ℕ} (hi0 : 1 ≤ i) (hi : i < digits.length)
    (hdvd : maxHl ∣ (i + 1)) :
    (sfcTranscode maxHl init digits)[i]'(by simpa using hi) ≠
      (sfcTranscode maxHl init digits)[i - 1]'(by simp; omega) := by
  have hdvd' : maxHl ∣ (1 + i) := by
    have : 1 + i = i + 1 := by omega
    simpa [this] using hdvd
  exact sfcTranscodeAux_getElem_ne_prev_of_dvd hi0 hi hdvd'

/-! ### Constrained Shannon-Fano Coding Tree Construction -/

/-- Coding tree for the constrained Shannon-Fano algorithm: empty node, symbol leaf, or
internal node with an ordered list of child subtrees. -/
inductive SfcTree (α : Type*) where
  | empty
  | leaf (sym : α)
  | node (children : List (SfcTree α))

/-- Cumulative weight of a symbol-frequency list. -/
@[expose] noncomputable def listWeight {α : Type*} (items : List (α × ℝ)) : ℝ :=
  (items.map Prod.snd).sum

/-- Definitional unfolding of `listWeight`. -/
theorem listWeight_def {α : Type*} (items : List (α × ℝ)) :
    listWeight items = (items.map Prod.snd).sum := rfl

@[simp] theorem listWeight_nil {α : Type*} :
    listWeight ([] : List (α × ℝ)) = 0 := rfl

@[simp] theorem listWeight_cons {α : Type*} (p : α × ℝ) (ps : List (α × ℝ)) :
    listWeight (p :: ps) = p.2 + listWeight ps := rfl

private noncomputable def greedySplitAux {α : Type*} (target : ℝ) :
    List (α × ℝ) → ℝ → α × ℝ → List (α × ℝ) → List (α × ℝ) × List (α × ℝ)
  | accRev, _, last, [] => (accRev.reverse, [last])
  | accRev, accW, cur, nxt :: rest =>
    if |accW + cur.2 - target| ≤ |accW - target| then
      greedySplitAux target (cur :: accRev) (accW + cur.2) nxt rest
    else
      (accRev.reverse, cur :: nxt :: rest)

private theorem greedySplitAux_spec {α : Type*} (target : ℝ)
    (accRev : List (α × ℝ)) (hacc : 1 ≤ accRev.length)
    (accW : ℝ) (cur : α × ℝ) (rem : List (α × ℝ)) :
    let res := greedySplitAux target accRev accW cur rem
    res.1 ++ res.2 = accRev.reverse ++ cur :: rem ∧
      1 ≤ res.1.length ∧ 1 ≤ res.2.length := by
  induction rem generalizing accRev accW cur with
  | nil =>
    simp [greedySplitAux, hacc]
  | cons nxt rest ih =>
    simp only [greedySplitAux]
    split_ifs
    · have hacc' : 1 ≤ (cur :: accRev).length := by simp
      have hrec := ih (cur :: accRev) hacc' (accW + cur.2) nxt
      simpa [List.reverse_cons, List.append_assoc] using hrec
    · exact ⟨rfl, by simpa using hacc, by simp⟩

private noncomputable def balancedFirstSplit {α : Type*} (x y : α × ℝ)
    (rest : List (α × ℝ)) (parts : ℕ) :
    List (α × ℝ) × List (α × ℝ) :=
  let target := listWeight (x :: y :: rest) / (parts : ℝ)
  greedySplitAux target [x] x.2 y rest

private theorem balancedFirstSplit_append {α : Type*} (x y : α × ℝ) (rest : List (α × ℝ))
    (parts : ℕ) :
    (balancedFirstSplit x y rest parts).1 ++ (balancedFirstSplit x y rest parts).2 =
      x :: y :: rest :=
  (greedySplitAux_spec _ [x] (by simp) x.2 y rest).1

private theorem balancedFirstSplit_fst_length_lt {α : Type*} (x y : α × ℝ)
    (rest : List (α × ℝ)) (parts : ℕ) :
    (balancedFirstSplit x y rest parts).1.length < (x :: y :: rest).length := by
  dsimp only [balancedFirstSplit]
  have hspec := greedySplitAux_spec
    (listWeight (x :: y :: rest) / (parts : ℝ)) [x] (by simp) x.2 y rest
  have happ :
      (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).1.length +
        (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).2.length =
        (x :: y :: rest).length := by
    rw [← List.length_append, hspec.1]
    simp
  have h2 : 1 ≤
      (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).2.length :=
    hspec.2.2
  omega

private theorem balancedFirstSplit_snd_length_lt {α : Type*} (x y : α × ℝ)
    (rest : List (α × ℝ)) (parts : ℕ) :
    (balancedFirstSplit x y rest parts).2.length < (x :: y :: rest).length := by
  dsimp only [balancedFirstSplit]
  have hspec := greedySplitAux_spec
    (listWeight (x :: y :: rest) / (parts : ℝ)) [x] (by simp) x.2 y rest
  have happ :
      (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).1.length +
        (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).2.length =
        (x :: y :: rest).length := by
    rw [← List.length_append, hspec.1]
    simp
  have h1 : 1 ≤
      (greedySplitAux (listWeight (x :: y :: rest) / (parts : ℝ)) [x] x.2 y rest).1.length :=
    hspec.2.1
  omega

/-- Partitions a symbol-frequency list `items` into `n` contiguous slices using greedy
cumulative-frequency balanced splitting. -/
noncomputable def balancedPartition {α : Type*} (items : List (α × ℝ)) (n : ℕ) :
    List (List (α × ℝ)) :=
  match n, items with
  | 0, _ => []
  | 1, xs => [xs]
  | k + 2, [] => List.replicate (k + 2) []
  | k + 2, [x] => [x] :: List.replicate (k + 1) []
  | k + 2, x :: y :: rest =>
    let split := balancedFirstSplit x y rest (k + 2)
    split.1 :: balancedPartition split.2 (k + 1)

@[simp] theorem balancedPartition_zero {α : Type*} (items : List (α × ℝ)) :
    balancedPartition items 0 = [] := by
  simp [balancedPartition]

@[simp] theorem balancedPartition_one {α : Type*} (items : List (α × ℝ)) :
    balancedPartition items 1 = [items] := by
  simp [balancedPartition]

@[simp] theorem balancedPartition_succ_succ_nil {α : Type*} (k : ℕ) :
    balancedPartition ([] : List (α × ℝ)) (k + 2) = List.replicate (k + 2) [] := by
  simp [balancedPartition]

@[simp] theorem balancedPartition_succ_succ_singleton {α : Type*} (k : ℕ) (x : α × ℝ) :
    balancedPartition [x] (k + 2) = [x] :: List.replicate (k + 1) [] := by
  simp [balancedPartition]

/-- When the first two items already exceed the target bucket weight `total / (k + 2)`,
`balancedPartition` places the head item in its own singleton bucket. -/
theorem balancedPartition_head_singleton_of_lt {α : Type*} (k : ℕ)
    (x y : α × ℝ) (rest : List (α × ℝ))
    (hstep : |listWeight (x :: y :: rest) / ((k + 2 : ℕ) : ℝ) - x.2| <
      |x.2 + y.2 - listWeight (x :: y :: rest) / ((k + 2 : ℕ) : ℝ)|) :
    balancedPartition (x :: y :: rest) (k + 2) =
      [x] :: balancedPartition (y :: rest) (k + 1) := by
  cases rest with
  | nil =>
    simp [balancedPartition, balancedFirstSplit, greedySplitAux]
  | cons z zs =>
    have hnot : ¬ (|x.2 + y.2 - listWeight (x :: y :: z :: zs) / ((k + 2 : ℕ) : ℝ)| ≤
        |x.2 - listWeight (x :: y :: z :: zs) / ((k + 2 : ℕ) : ℝ)|) := by
      rw [abs_sub_comm x.2]
      exact not_le_of_gt hstep
    simp only [listWeight_cons, Nat.cast_add, Nat.cast_ofNat] at hnot
    simp [balancedPartition, balancedFirstSplit, greedySplitAux, hnot]

/-- When splitting a list `a :: b :: c :: d :: rest` into `2` parts, if adding `b` and `c`
improves closeness to `total / 2` while adding `d` worsens it, `balancedPartition` splits
after `c`. -/
theorem balancedPartition_two_three_prefix {α : Type*}
    (a b c d : α × ℝ) (rest : List (α × ℝ))
    (h1 : |a.2 + b.2 - listWeight (a :: b :: c :: d :: rest) / 2| ≤
      |a.2 - listWeight (a :: b :: c :: d :: rest) / 2|)
    (h2 : |a.2 + b.2 + c.2 - listWeight (a :: b :: c :: d :: rest) / 2| ≤
      |a.2 + b.2 - listWeight (a :: b :: c :: d :: rest) / 2|)
    (h3 : ¬ (|a.2 + b.2 + c.2 + d.2 - listWeight (a :: b :: c :: d :: rest) / 2| ≤
      |a.2 + b.2 + c.2 - listWeight (a :: b :: c :: d :: rest) / 2|)) :
    balancedPartition (a :: b :: c :: d :: rest) 2 =
      [[a, b, c], d :: rest] := by
  cases rest with
  | nil =>
    simp only [listWeight_cons, listWeight_nil, add_zero] at h1 h2
    simp [balancedPartition, balancedFirstSplit, greedySplitAux, h1, h2]
  | cons e es =>
    simp only [listWeight_cons] at h1 h2 h3
    simp [balancedPartition, balancedFirstSplit, greedySplitAux, h1, h2, h3]

/-- `balancedPartition items n` always produces a list of `n` slices. -/
@[simp] theorem balancedPartition_length {α : Type*} (items : List (α × ℝ)) (n : ℕ) :
    (balancedPartition items n).length = n := by
  induction n generalizing items with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      cases items with
      | nil => simp [balancedPartition]
      | cons x xs =>
        cases xs with
        | nil => simp [balancedPartition]
        | cons y rest => simp [balancedPartition, ih]

/-- Flattening `balancedPartition items n` recovers `items` whenever `1 ≤ n`. -/
theorem balancedPartition_flatten {α : Type*} (items : List (α × ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    (balancedPartition items n).flatten = items := by
  induction n generalizing items with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [balancedPartition]
    | succ k =>
      cases items with
      | nil => simp [balancedPartition]
      | cons x xs =>
        cases xs with
        | nil => simp [balancedPartition]
        | cons y rest =>
          simp only [balancedPartition, List.flatten_cons]
          rw [ih _ (by omega), balancedFirstSplit_append]

private theorem length_le_flatten_of_mem {β : Type*} {ll : List (List β)} {s : List β}
    (hs : s ∈ ll) : s.length ≤ ll.flatten.length := by
  induction ll with
  | nil => simp at hs
  | cons l ls ih =>
    simp only [List.mem_cons] at hs
    simp only [List.flatten_cons, List.length_append]
    rcases hs with rfl | hs
    · omega
    · have := ih hs
      omega

/-- Whenever `2 ≤ items.length` and `2 ≤ n`, every slice in `balancedPartition items n` is
strictly shorter than `items`. -/
theorem balancedPartition_length_lt {α : Type*} {items : List (α × ℝ)} {n : ℕ}
    (hitems : 2 ≤ items.length) (hn : 2 ≤ n) {s : List (α × ℝ)}
    (hs : s ∈ balancedPartition items n) :
    s.length < items.length := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  have h2k : 2 + k = k + 2 := by omega
  rw [h2k] at hs
  cases items with
  | nil => simp at hitems
  | cons x xs =>
    cases xs with
    | nil => simp at hitems
    | cons y rest =>
      simp only [balancedPartition, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact balancedFirstSplit_fst_length_lt x y rest (k + 2)
      · have hle := length_le_flatten_of_mem hs
        rw [balancedPartition_flatten _ (by omega)] at hle
        exact lt_of_le_of_lt hle (balancedFirstSplit_snd_length_lt x y rest (k + 2))

/-- Auxiliary recursive constructor for the constrained Shannon-Fano coding tree at
1-based depth `d`. -/
noncomputable def sfcAux {α : Type*} (items : List (α × ℝ)) (maxHl d : ℕ) : SfcTree α :=
  match items with
  | [] => .empty
  | [(x, _)] => .leaf x
  | x :: y :: rest =>
    let n := if maxHl ∣ d then 3 else 4
    let slices := balancedPartition (x :: y :: rest) n
    .node (slices.attach.map fun ⟨s, hs⟩ ↦
      have : s.length < (x :: y :: rest).length :=
        balancedPartition_length_lt (by simp) (by dsimp only [n]; split_ifs <;> decide) hs
      sfcAux s maxHl (d + 1))
termination_by items.length
decreasing_by
  simp only [List.length_cons] at this ⊢
  omega

@[simp] theorem sfcAux_nil {α : Type*} (maxHl d : ℕ) :
    sfcAux ([] : List (α × ℝ)) maxHl d = .empty := by
  simp [sfcAux]

@[simp] theorem sfcAux_singleton {α : Type*} (p : α × ℝ) (maxHl d : ℕ) :
    sfcAux [p] maxHl d = .leaf p.1 := by
  rcases p with ⟨a, w⟩
  simp [sfcAux]

/-- Recursive unfolding of `sfcAux` on lists of length at least `2`. -/
theorem sfcAux_cons_cons {α : Type*} (x y : α × ℝ) (rest : List (α × ℝ)) (maxHl d : ℕ) :
    sfcAux (x :: y :: rest) maxHl d =
      .node ((balancedPartition (x :: y :: rest) (if maxHl ∣ d then 3 else 4)).map
        (fun s ↦ sfcAux s maxHl (d + 1))) := by
  rcases x with ⟨a, w⟩
  conv_lhs => unfold sfcAux
  dsimp only
  congr 1
  generalize balancedPartition ((a, w) :: y :: rest) (if maxHl ∣ d then 3 else 4) = slices
  induction slices with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    congr 1

/-- Constrained Shannon-Fano coding tree starting at root depth `1`. -/
@[expose] noncomputable def sfc {α : Type*} (items : List (α × ℝ)) (maxHl : ℕ) : SfcTree α :=
  sfcAux items maxHl 1

/-- Definitional unfolding of `sfc`. -/
theorem sfc_def {α : Type*} (items : List (α × ℝ)) (maxHl : ℕ) :
    sfc items maxHl = sfcAux items maxHl 1 := rfl

/-! ### Codeword Extraction and Prefix-Freeness -/

mutual
  private def findInChildren {α : Type*} [DecidableEq α] (idx : ℕ) :
      List (SfcTree α) → α → Option (List ℕ)
    | [], _ => none
    | c :: cs, x =>
      match SfcTree.codeword? c x with
      | some path => some (idx :: path)
      | none => findInChildren (idx + 1) cs x

  /-- Finds the root-to-leaf child-index path `[b₁, ..., b_L]` for symbol `x` in `t`, or `none`
  if `x` does not appear in a leaf of `t`. -/
  def SfcTree.codeword? {α : Type*} [DecidableEq α] : SfcTree α → α → Option (List ℕ)
    | .empty, _ => none
    | .leaf y, x => if y = x then some [] else none
    | .node children, x => findInChildren 0 children x
end

@[simp] theorem SfcTree.codeword?_empty {α : Type*} [DecidableEq α] (x : α) :
    (SfcTree.empty : SfcTree α).codeword? x = none := by
  simp [SfcTree.codeword?]

@[simp] theorem SfcTree.codeword?_leaf {α : Type*} [DecidableEq α] (y x : α) :
    (SfcTree.leaf y).codeword? x = if y = x then some [] else none := by
  simp [SfcTree.codeword?]

private theorem findInChildren_eq_some_iff {α : Type*} [DecidableEq α]
    (idx : ℕ) (cs : List (SfcTree α)) (x : α) (path : List ℕ) :
    findInChildren idx cs x = some path ↔
      ∃ (i : ℕ) (hi : i < cs.length) (rest : List ℕ),
        path = (idx + i) :: rest ∧
        cs[i].codeword? x = some rest ∧
        ∀ (j : ℕ) (hj : j < i), cs[j].codeword? x = none := by
  induction cs generalizing idx path with
  | nil =>
    simp [findInChildren]
  | cons c cs ih =>
    simp only [findInChildren]
    cases hcw : c.codeword? x with
    | some r =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, by simp, r, by simp, by simp [hcw], fun j hj ↦ by omega⟩
      · rintro ⟨i, hi, rest, hpath, hci, hprev⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hci
          rw [hcw] at hci
          cases hci
          simpa using hpath.symm
        | succ k =>
          have h0 := hprev 0 (by omega)
          simp only [List.getElem_cons_zero] at h0
          rw [hcw] at h0
          cases h0
    | none =>
      rw [ih (idx + 1) path]
      constructor
      · rintro ⟨i, hi, rest, hpath, hci, hprev⟩
        refine ⟨i + 1, by simp [hi], rest, ?_, by simpa using hci, ?_⟩
        · have : idx + 1 + i = idx + (i + 1) := by omega
          simpa [this] using hpath
        · intro j hj
          cases j with
          | zero => simpa using hcw
          | succ k =>
            simpa using hprev k (by omega)
      · rintro ⟨i, hi, rest, hpath, hci, hprev⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hci
          rw [hcw] at hci
          cases hci
        | succ k =>
          refine ⟨k, by simpa using hi, rest, ?_, by simpa using hci, ?_⟩
          · have : idx + 1 + k = idx + (k + 1) := by omega
            simpa [this] using hpath
          · intro j hj
            simpa using hprev (j + 1) (by omega)

/-- Characterization of `(.node children).codeword? x = some path` by the first child
containing `x`. -/
theorem SfcTree.codeword?_node_eq_some_iff {α : Type*} [DecidableEq α]
    (children : List (SfcTree α)) (x : α) (path : List ℕ) :
    (SfcTree.node children).codeword? x = some path ↔
      ∃ (i : ℕ) (hi : i < children.length) (rest : List ℕ),
        path = i :: rest ∧
        children[i].codeword? x = some rest ∧
        ∀ (j : ℕ) (hj : j < i), children[j].codeword? x = none := by
  have hnode : (SfcTree.node children).codeword? x = findInChildren 0 children x := by
    simp [SfcTree.codeword?]
  rw [hnode, findInChildren_eq_some_iff]
  simp

/-- Any two symbols whose paths in `t : SfcTree α` are comparable under `<+:` are equal. -/
theorem SfcTree.eq_of_codeword?_prefix {α : Type*} [DecidableEq α] (t : SfcTree α)
    {x₁ x₂ : α} {w₁ w₂ : List ℕ}
    (hw₁ : t.codeword? x₁ = some w₁) (hw₂ : t.codeword? x₂ = some w₂)
    (hpref : w₁ <+: w₂) :
    x₁ = x₂ := by
  match t with
  | .empty => simp at hw₁
  | .leaf y =>
    simp only [SfcTree.codeword?_leaf] at hw₁ hw₂
    split_ifs at hw₁ hw₂ with hy₁ hy₂
    exact hy₁.symm.trans hy₂
  | .node children =>
    rw [SfcTree.codeword?_node_eq_some_iff] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, hi₁, r₁, rfl, hcw₁, _⟩
    rcases hw₂ with ⟨i₂, hi₂, r₂, rfl, hcw₂, _⟩
    simp only [List.cons_prefix_cons] at hpref
    rcases hpref with ⟨rfl, hr⟩
    exact SfcTree.eq_of_codeword?_prefix children[i₁] hcw₁ hcw₂ hr

private theorem sfcAux_codeword?_eq_none_of_not_mem {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) (maxHl d : ℕ) {x : α} (hx : x ∉ items.map Prod.fst) :
    (sfcAux items maxHl d).codeword? x = none := by
  induction nlen : items.length using Nat.strong_induction_on generalizing items d with
  | ind len ih =>
    cases items with
    | nil => simp
    | cons p ps =>
      cases ps with
      | nil =>
        have hne : p.1 ≠ x := by
          intro h
          apply hx
          simp [h]
        simp [hne]
      | cons y rest =>
        rw [sfcAux_cons_cons]
        by_contra hne_none
        obtain ⟨path, hsome⟩ := Option.ne_none_iff_exists'.mp hne_none
        rw [SfcTree.codeword?_node_eq_some_iff] at hsome
        rcases hsome with ⟨i, hi, r, _, hci, _⟩
        simp only [List.length_map] at hi
        rw [List.getElem_map] at hci
        set slices := balancedPartition (p :: y :: rest) (if maxHl ∣ d then 3 else 4)
        have hmem_s : slices[i] ∈ slices := List.getElem_mem hi
        have hlt : slices[i].length < len := by
          rw [← nlen]
          exact balancedPartition_length_lt (by simp) (by split_ifs <;> decide) hmem_s
        have hnot_mem_s : x ∉ slices[i].map Prod.fst := by
          intro hmem_x
          apply hx
          have hflat : slices.flatten = p :: y :: rest :=
            balancedPartition_flatten _ (by split_ifs <;> decide)
          rw [List.mem_map] at hmem_x ⊢
          rcases hmem_x with ⟨q, hq, rfl⟩
          exact ⟨q, hflat ▸ List.mem_flatten.mpr ⟨slices[i], hmem_s, hq⟩, rfl⟩
        rw [ih slices[i].length hlt slices[i] (d + 1) hnot_mem_s rfl] at hci
        cases hci

private theorem exists_mem_getElem_of_mem_flatten {β : Type*} {ll : List (List β)} {a : β}
    (ha : a ∈ ll.flatten) :
    ∃ (i : ℕ) (hi : i < ll.length), a ∈ ll[i] := by
  induction ll with
  | nil => simp at ha
  | cons l ls ih =>
    simp only [List.flatten_cons, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ⟨0, by simp, ha⟩
    · rcases ih ha with ⟨k, hk, hmem⟩
      exact ⟨k + 1, by simp [hk], by simpa using hmem⟩

private theorem nodup_flatten_disjoint_getElem {β : Type*} {ll : List (List β)}
    (hnodup : ll.flatten.Nodup) {i j : ℕ} (hi : i < ll.length) (hj : j < ll.length)
    (hij : i ≠ j) {a : β} (hai : a ∈ ll[i]) :
    a ∉ ll[j] := by
  induction ll generalizing i j with
  | nil => simp at hi
  | cons l ls ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hls, hdisj⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hij rfl)
      | succ k =>
        have hk : k < ls.length := by simpa using hj
        simp only [List.getElem_cons_zero] at hai
        simp only [List.getElem_cons_succ]
        intro hak
        exact hdisj a hai a (List.mem_flatten.mpr ⟨ls[k], List.getElem_mem hk, hak⟩) rfl
    | succ m =>
      cases j with
      | zero =>
        have hm : m < ls.length := by simpa using hi
        simp only [List.getElem_cons_succ] at hai
        simp only [List.getElem_cons_zero]
        intro ha0
        exact hdisj a ha0 a (List.mem_flatten.mpr ⟨ls[m], List.getElem_mem hm, hai⟩) rfl
      | succ k =>
        simp only [List.getElem_cons_succ] at hai ⊢
        exact ih hls (by simpa using hi) (by simpa using hj) (by omega) hai

private theorem flatten_map_map {β γ : Type*} (f : β → γ) (ll : List (List β)) :
    (ll.map (List.map f)).flatten = ll.flatten.map f := by
  induction ll with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

/-- When `(items.map Prod.fst).Nodup`, every pair `p ∈ items` is assigned a valid digit
path in `sfcAux items maxHl d`. -/
theorem sfcAux_codeword?_spec {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) (maxHl d : ℕ) (hnodup : (items.map Prod.fst).Nodup)
    {p : α × ℝ} (hp : p ∈ items) :
    ∃ digits : List ℕ,
      (sfcAux items maxHl d).codeword? p.1 = some digits ∧
      ValidSfcDigitsFrom maxHl d digits := by
  induction nlen : items.length using Nat.strong_induction_on generalizing items d with
  | ind len ih =>
    cases items with
    | nil => simp at hp
    | cons q qs =>
      cases qs with
      | nil =>
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨[], by simp, trivial⟩
      | cons y rest =>
        rw [sfcAux_cons_cons]
        set n := if maxHl ∣ d then 3 else 4
        set slices := balancedPartition (q :: y :: rest) n
        have hn1 : 1 ≤ n := by dsimp [n]; split_ifs <;> decide
        have hflat : slices.flatten = q :: y :: rest := balancedPartition_flatten _ hn1
        have hp_flat : p ∈ slices.flatten := by simpa [hflat] using hp
        rcases exists_mem_getElem_of_mem_flatten hp_flat with ⟨i, hi, hpi⟩
        have hlen_slices : slices.length = n := balancedPartition_length _ _
        have hlt : slices[i].length < len := by
          rw [← nlen]
          exact balancedPartition_length_lt (by simp) (by dsimp [n]; split_ifs <;> decide)
            (List.getElem_mem hi)
        have hflat_fst : (slices.map (List.map Prod.fst)).flatten =
            (q :: y :: rest).map Prod.fst := by
          rw [flatten_map_map, hflat]
        have hnodup_map : (slices.map (List.map Prod.fst)).flatten.Nodup := by
          simpa [hflat_fst] using hnodup
        have hnodup_i : (slices[i].map Prod.fst).Nodup := by
          have hsub : List.Sublist (slices[i].map Prod.fst)
              (slices.map (List.map Prod.fst)).flatten := by
            have hmem_map : slices[i].map Prod.fst ∈ slices.map (List.map Prod.fst) :=
              List.mem_map.mpr ⟨slices[i], List.getElem_mem hi, rfl⟩
            exact List.sublist_flatten_of_mem hmem_map
          exact hnodup_map.sublist hsub
        rcases ih slices[i].length hlt slices[i] (d + 1) hnodup_i hpi rfl with
          ⟨r, hcw_r, hval_r⟩
        refine ⟨i :: r, ?_, ?_⟩
        · rw [SfcTree.codeword?_node_eq_some_iff]
          refine ⟨i, by simpa using hi, r, rfl, ?_, ?_⟩
          · rw [List.getElem_map]
            exact hcw_r
          · intro j hj
            rw [List.getElem_map]
            apply sfcAux_codeword?_eq_none_of_not_mem
            have hi_map : i < (slices.map (List.map Prod.fst)).length := by simpa using hi
            have hj_map : j < (slices.map (List.map Prod.fst)).length := by
              simp only [List.length_map]
              omega
            have hp1_mem : p.1 ∈ (slices.map (List.map Prod.fst))[i]'hi_map := by
              rw [List.getElem_map]
              exact List.mem_map.mpr ⟨p, hpi, rfl⟩
            have hnot_j := nodup_flatten_disjoint_getElem hnodup_map
              hi_map hj_map (by omega) hp1_mem
            simpa [List.getElem_map] using hnot_j
        · simp only [validSfcDigitsFrom_cons]
          refine ⟨?_, hval_r⟩
          have hi_n : i < n := hlen_slices ▸ hi
          dsimp [n] at hi_n
          split_ifs at hi_n ⊢ <;> exact hi_n

/-- Raw branch-index codeword assigned to symbol `x` by `sfc items maxHl`. -/
@[expose] noncomputable def sfcRawCodeword {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) (maxHl : ℕ) (x : α) : List ℕ :=
  ((sfc items maxHl).codeword? x).getD []

/-- Definitional unfolding of `sfcRawCodeword`. -/
theorem sfcRawCodeword_def {α : Type*} [DecidableEq α] (items : List (α × ℝ)) (maxHl : ℕ)
    (x : α) :
    sfcRawCodeword items maxHl x = ((sfc items maxHl).codeword? x).getD [] := rfl

/-- Constrained Shannon-Fano DNA coder mapping each symbol `x` to its transcoded nucleotide
codeword starting from initial nucleotide `init`. -/
@[expose] noncomputable def sfcCoder {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) (maxHl : ℕ) (init : Nucleotide) (x : α) : List Nucleotide :=
  sfcTranscode maxHl init (sfcRawCodeword items maxHl x)

/-- Definitional unfolding of `sfcCoder`. -/
theorem sfcCoder_def {α : Type*} [DecidableEq α] (items : List (α × ℝ)) (maxHl : ℕ)
    (init : Nucleotide) (x : α) :
    sfcCoder items maxHl init x = sfcTranscode maxHl init (sfcRawCodeword items maxHl x) := rfl

/-- `(sfcCoder items maxHl init x).length = (sfcRawCodeword items maxHl x).length`. -/
@[simp] theorem sfcCoder_length {α : Type*} [DecidableEq α] (items : List (α × ℝ)) (maxHl : ℕ)
    (init : Nucleotide) (x : α) :
    (sfcCoder items maxHl init x).length = (sfcRawCodeword items maxHl x).length :=
  sfcTranscode_length maxHl init (sfcRawCodeword items maxHl x)

/-- For every symbol `x` covered by `items` (with distinct keys), `(sfc items maxHl).codeword? x`
is `some (sfcRawCodeword items maxHl x)` and `sfcRawCodeword items maxHl x` satisfies
`ValidSfcDigits maxHl`. -/
theorem sfcRawCodeword_spec {α : Type*} [DecidableEq α] (items : List (α × ℝ)) (maxHl : ℕ)
    (hnodup : (items.map Prod.fst).Nodup) {x : α} (hmem : ∃ w, (x, w) ∈ items) :
    (sfc items maxHl).codeword? x = some (sfcRawCodeword items maxHl x) ∧
      ValidSfcDigits maxHl (sfcRawCodeword items maxHl x) := by
  rcases hmem with ⟨w, hw⟩
  rcases sfcAux_codeword?_spec items maxHl 1 hnodup hw with ⟨digits, hcw, hval⟩
  have hraw : sfcRawCodeword items maxHl x = digits := by
    simp [sfcRawCodeword, sfc, hcw]
  rw [hraw]
  exact ⟨hcw, hval⟩

/-- The raw branch-index code `sfcRawCodeword items maxHl` is prefix-free whenever
`items` has distinct symbol keys and covers every symbol in `X`. -/
theorem sfcRawCodeword_isPrefixFreeCode {X : Type*} [DecidableEq X]
    (items : List (X × ℝ)) (maxHl : ℕ)
    (hnodup : (items.map Prod.fst).Nodup)
    (hcover : ∀ x : X, ∃ w, (x, w) ∈ items) :
    InformationTheory.IsPrefixFreeCode (sfcRawCodeword items maxHl) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro x₁ x₂ hpref
  have h₁ := (sfcRawCodeword_spec items maxHl hnodup (hcover x₁)).1
  have h₂ := (sfcRawCodeword_spec items maxHl hnodup (hcover x₂)).1
  exact SfcTree.eq_of_codeword?_prefix (sfc items maxHl) h₁ h₂ hpref

/-- The constrained Shannon-Fano DNA code `sfcCoder items maxHl init` is prefix-free
whenever `items` has distinct symbol keys and covers `X`. -/
theorem sfcCoder_isPrefixFreeCode {X : Type*} [DecidableEq X]
    (items : List (X × ℝ)) (maxHl : ℕ) (init : Nucleotide)
    (hnodup : (items.map Prod.fst).Nodup)
    (hcover : ∀ x : X, ∃ w, (x, w) ∈ items) :
    InformationTheory.IsPrefixFreeCode (sfcCoder items maxHl init) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro x₁ x₂ hpref
  have hv₁ := (sfcRawCodeword_spec items maxHl hnodup (hcover x₁)).2
  have hv₂ := (sfcRawCodeword_spec items maxHl hnodup (hcover x₂)).2
  set w₁ := sfcRawCodeword items maxHl x₁
  set w₂ := sfcRawCodeword items maxHl x₂
  have hlen : w₁.length ≤ w₂.length := by
    have := hpref.length_le
    simpa [sfcCoder, w₁, w₂] using this
  have htake : w₂.take w₁.length <+: w₂ := List.take_prefix _ _
  have htrans_take :
      sfcTranscode maxHl init (w₂.take w₁.length) <+: sfcTranscode maxHl init w₂ :=
    sfcTranscode_prefix_mono maxHl init htake
  have heq :
      sfcTranscode maxHl init w₁ = sfcTranscode maxHl init (w₂.take w₁.length) :=
    list_prefix_eq_of_length_eq hpref htrans_take (by simp [hlen])
  have hw_eq : w₁ = w₂.take w₁.length :=
    sfcTranscode_injective_of_valid init hv₁ (hv₂.take w₁.length) (by simp [hlen]) heq
  have hraw_pref : w₁ <+: w₂ := hw_eq ▸ htake
  exact (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
    (sfcRawCodeword_isPrefixFreeCode items maxHl hnodup hcover)) x₁ x₂ hraw_pref

/-- On any nontrivial symbol alphabet `X`, the constrained Shannon-Fano DNA code
`sfcCoder items maxHl init` is uniquely decodable. -/
theorem sfcCoder_isUniquelyDecodableCode {X : Type*} [DecidableEq X] [Nontrivial X]
    (items : List (X × ℝ)) (maxHl : ℕ) (init : Nucleotide)
    (hnodup : (items.map Prod.fst).Nodup)
    (hcover : ∀ x : X, ∃ w, (x, w) ∈ items) :
    InformationTheory.IsUniquelyDecodableCode (sfcCoder items maxHl init) :=
  (sfcCoder_isPrefixFreeCode items maxHl init hnodup hcover).isUniquelyDecodableCode

end Papers.arxiv_2203_09988
