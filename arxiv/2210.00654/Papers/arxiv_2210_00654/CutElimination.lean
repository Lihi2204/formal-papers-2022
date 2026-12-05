module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00654.Calculi

/-!
# Cut Elimination and Pure Conservativity for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$

Formalizes under standard Lean axioms the cut-elimination theorem for pure derivability in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, together with invertibility and product-splitting
lemmas for empty and unit antecedents and pure conservativity of elementary fragments via the
subformula property, following Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus
with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023).

## Main declarations

- `Formula.size`, `Formula.size_pos`: syntactic complexity of formulas in
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `LEwuzCutFree.cut`, `LEwuzDeriv.toCutFree`, `lewuzDeriv_empty_iff_cutFree`: cut admissibility
  and cut elimination for pure $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `LEwuzCutFree.invert_mulR_nil`, `lewuzDeriv_empty_mul_nil_iff`, `lewuzDeriv_one_mul_iff`:
  invertibility and splitting of products under empty and unit antecedents.
- `LEwDeriv.empty_iff_lewuzDeriv_empty`, `LEDeriv.empty_iff_lewuzDeriv_empty`,
  `LEDwuzDeriv.empty_iff_lewuzDeriv_empty`, `LEDwDeriv.empty_iff_lewuzDeriv_empty`: pure
  conservativity of the elementary fragments over $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$.
- `LEwuzCutFreeFrom`, `not_cutElimination_hyp`: witness that cut elimination fails in general for
  derivability from non-empty hypothesis sets $\mathcal{H}$.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 231–236): cut elimination for pure derivability in
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$, failure of cut elimination from hypotheses, and
  conservativity of elementary fragments via the subformula property.
- Section 3 (`Rmod_unit_jour.tex` line 693): cut-free product splitting under empty and unit
  antecedents in the universal graph construction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Formula Complexity -/

namespace Formula

/-- Syntactic complexity (total number of atoms, constants, and connectives) of a formula. -/
def size {α : Type u} : Formula α → ℕ
  | .var _ | .zero | .one => 1
  | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.size + B.size + 1

/-- Definitional unfolding lemma for `Formula.size`. -/
theorem size_def {α : Type u} (F : Formula α) :
    F.size = match F with
      | .var _ | .zero | .one => 1
      | .mul A B | .ldiv A B | .rdiv A B | .inter A B => A.size + B.size + 1 := by
  cases F <;> rfl

@[simp] theorem size_var {α : Type u} (a : α) : (Formula.var a).size = 1 := by rw [size_def]
@[simp] theorem size_zero {α : Type u} : (Formula.zero : Formula α).size = 1 := by rw [size_def]
@[simp] theorem size_one {α : Type u} : (Formula.one : Formula α).size = 1 := by rw [size_def]
@[simp] theorem size_mul {α : Type u} (A B : Formula α) :
    (Formula.mul A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] theorem size_ldiv {α : Type u} (A B : Formula α) :
    (Formula.ldiv A B).size = A.size + B.size + 1 := by rw [size_def]
@[simp] theorem size_rdiv {α : Type u} (B A : Formula α) :
    (Formula.rdiv B A).size = B.size + A.size + 1 := by rw [size_def]
@[simp] theorem size_inter {α : Type u} (A B : Formula α) :
    (Formula.inter A B).size = A.size + B.size + 1 := by rw [size_def]

/-- Every formula has strictly positive syntactic complexity. -/
theorem size_pos {α : Type u} (F : Formula α) : 0 < F.size := by
  cases F <;> simp

end Formula

/-! ### Private List Splitting Helpers -/

private theorem append_cons_eq_append_cons {α : Type*}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List α} {a b : α} (h : Γ₁ ++ a :: Δ₁ = Γ₂ ++ b :: Δ₂) :
    (∃ M, Γ₂ = Γ₁ ++ a :: M ∧ Δ₁ = M ++ b :: Δ₂) ∨
    (Γ₁ = Γ₂ ∧ a = b ∧ Δ₁ = Δ₂) ∨
    (∃ M, Γ₁ = Γ₂ ++ b :: M ∧ Δ₂ = M ++ a :: Δ₁) := by
  induction Γ₁ generalizing Γ₂ with
  | nil =>
    cases Γ₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    | cons x Γ₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inl ⟨Γ₂', by simp [h.1], h.2⟩
  | cons x Γ₁' ih =>
    cases Γ₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr (Or.inr ⟨Γ₁', by simp [h.1], h.2.symm⟩)
    | cons y Γ₂' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨M, rfl, hΔ⟩ | ⟨rfl, hab, hΔ⟩ | ⟨M, rfl, hΔ⟩
      · exact Or.inl ⟨M, by simp [h.1], hΔ⟩
      · exact Or.inr (Or.inl ⟨by simp [h.1], hab, hΔ⟩)
      · exact Or.inr (Or.inr ⟨M, by simp [h.1], hΔ⟩)

private theorem append_eq_append_cons {α : Type*}
    {Φ Δ Γ Δ' : List α} {a : α} (h : Φ ++ Δ = Γ ++ a :: Δ') :
    (∃ M, Γ = Φ ++ M ∧ Δ = M ++ a :: Δ') ∨
    (∃ M, Φ = Γ ++ a :: M ∧ Δ' = M ++ Δ) := by
  induction Φ generalizing Γ with
  | nil => exact Or.inl ⟨Γ, rfl, by simpa using h⟩
  | cons x Φ' ih =>
    cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨Φ', by simp [h.1], h.2.symm⟩
    | cons y Γ' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
      · exact Or.inl ⟨M, by simp [h.1], hΔ⟩
      · exact Or.inr ⟨M, by simp [h.1], hΔ⟩

private theorem exists_append_of_map_eq {α : Type*} {β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} (h : Γ ++ Δ = Φ.map f) :
    ∃ Φ₁ Φ₂ : List α, Φ = Φ₁ ++ Φ₂ ∧ Γ = Φ₁.map f ∧ Δ = Φ₂.map f := by
  induction Φ generalizing Γ with
  | nil =>
    simp only [List.map_nil, List.append_eq_nil_iff] at h
    exact ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons x Φ' ih =>
    cases Γ with
    | nil => exact ⟨[], x :: Φ', rfl, rfl, by simpa using h⟩
    | cons y Γ' =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      obtain ⟨Φ₁, Φ₂, rfl, hΓ, hΔ⟩ := ih h.2
      exact ⟨x :: Φ₁, Φ₂, rfl, by simp [h.1, hΓ], hΔ⟩

private theorem exists_append_cons_of_map_eq {α : Type*} {β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} {a : β} (h : Γ ++ a :: Δ = Φ.map f) :
    ∃ Φ₁ : List α, ∃ x : α, ∃ Φ₂ : List α,
      Φ = Φ₁ ++ x :: Φ₂ ∧ Γ = Φ₁.map f ∧ a = f x ∧ Δ = Φ₂.map f := by
  obtain ⟨Φ₁, Ψ, rfl, hΓ, hΨ⟩ := exists_append_of_map_eq f h
  cases Ψ with
  | nil => simp at hΨ
  | cons x Φ₂ =>
    simp only [List.map_cons, List.cons.injEq] at hΨ
    exact ⟨Φ₁, x, Φ₂, rfl, hΓ, hΨ.1, hΨ.2⟩

/-! ### Cut Admissibility and Cut Elimination -/

private lemma cut_right {α : Type u} {A : Formula α}
    (ihSize : ∀ {A' : Formula α}, A'.size < A.size →
      ∀ {Γ Φ Δ : List (Formula α)} {C : Formula α},
        LEwuzCutFree Φ A' → LEwuzCutFree (Γ ++ A' :: Δ) C →
          LEwuzCutFree (Γ ++ Φ ++ Δ) C)
    {Φ : List (Formula α)} (d₁ : LEwuzCutFree Φ A)
    (hRight :
      (A = .one ∧ Φ = []) ∨
      (∃ X Y Φ₁ Φ₂, A = .mul X Y ∧ Φ = Φ₁ ++ Φ₂ ∧
        LEwuzCutFree Φ₁ X ∧ LEwuzCutFree Φ₂ Y) ∨
      (∃ X Y, A = .ldiv X Y ∧ LEwuzCutFree (X :: Φ) Y) ∨
      (∃ Y X, A = .rdiv Y X ∧ LEwuzCutFree (Φ ++ [X]) Y) ∨
      (∃ X Y, A = .inter X Y ∧ LEwuzCutFree Φ X ∧ LEwuzCutFree Φ Y))
    {Ψ : List (Formula α)} {C : Formula α} (d₂ : LEwuzCutFree Ψ C) :
    ∀ {Γ Δ : List (Formula α)}, Ψ = Γ ++ A :: Δ → LEwuzCutFree (Γ ++ Φ ++ Δ) C := by
  induction d₂ with
  | axId _ =>
    intro Γ Δ hΨ
    cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΨ
      rcases hΨ with ⟨rfl, rfl⟩; simpa using d₁
    | cons _ _ => simp at hΨ
  | @ldivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with
      ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ihb (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        LEwuzCutFree.ldivL d₂a (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨X', Y', h, d₁'⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : LEwuzCutFree (Φ₂ ++ Φ) Y := by
        simpa using ihSize (by simp; omega) d₂a (Γ := []) (Δ := Φ) (by simpa using d₁')
      simpa [← hΓ, List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · simpa [List.append_assoc] using
          LEwuzCutFree.ldivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M') (Δ := M) rfl) d₂b
      · have h' := ihb (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using LEwuzCutFree.ldivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) d₂a
          (by simpa [List.append_assoc] using h')
  | ldivR _ ih =>
    intro Γ Δ hΨ; exact .ldivR (ih (Γ := _ :: Γ) (Δ := Δ) (by simp [hΨ]))
  | @mulL Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.mulL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨X', Y', Φ₁, Φ₂, h, rfl, d₁a, d₁b⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have h1 : LEwuzCutFree ((Γ₂ ++ [X]) ++ Φ₂ ++ Δ₂) C :=
        ihSize (by simp; omega) d₁b (by simpa [List.append_assoc] using d₂')
      simpa [List.append_assoc] using
        ihSize (by simp; omega) d₁a (by simpa [List.append_assoc] using h1)
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.mulL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @rdivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with
      ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · have h' := ihb (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using LEwuzCutFree.rdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) d₂a
          (by simpa [List.append_assoc] using h')
      · simpa [List.append_assoc] using
          LEwuzCutFree.rdivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M) (Δ := M') rfl) d₂b
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨Y', X', h, d₁'⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : LEwuzCutFree (Φ ++ Φ₂) Y := by
        simpa [List.append_assoc] using
          ihSize (by simp; omega) d₂a (Γ := Φ) (Δ := []) (by simpa using d₁')
      simpa [List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · have h' := ihb (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.rdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) d₂a
        (by simpa [List.append_assoc] using h')
  | @rdivR _ X _ _ ih =>
    intro Γ Δ hΨ
    have h' := ih (Γ := Γ) (Δ := Δ ++ [X]) (by simp [hΨ, List.append_assoc])
    exact LEwuzCutFree.rdivR (by simpa [List.append_assoc] using h')
  | @mulR Φ₂ Δ₂ X Y d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using LEwuzCutFree.mulR d₂a (ihb (Γ := M) (Δ := Δ) rfl)
    · simpa [List.append_assoc] using LEwuzCutFree.mulR (iha (Γ := Γ) (Δ := M) rfl) d₂b
  | @interL1 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.interL1 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, d₁a, _⟩ <;> cases h
      exact ihSize (by simp; omega) d₁a d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.interL1 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @interL2 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.interL2 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, _, d₁b⟩ <;> cases h
      exact ihSize (by simp; omega) d₁b d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.interL2 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | interR _ _ iha ihb => intro Γ Δ hΨ; exact .interR (iha hΨ) (ihb hΨ)
  | @zeroL Γ₂ Δ₂ C =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using LEwuzCutFree.zeroL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · simpa [List.append_assoc] using LEwuzCutFree.zeroL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
  | @oneL Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.oneL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨_, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> try cases h
      simpa using d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzCutFree.oneL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | oneR => intro Γ Δ hΨ; cases Γ <;> cases hΨ

private lemma cut_aux {α : Type u} (n : ℕ) :
    ∀ {A : Formula α}, A.size ≤ n →
      ∀ {Γ Φ Δ : List (Formula α)} {C : Formula α},
        LEwuzCutFree Φ A → LEwuzCutFree (Γ ++ A :: Δ) C →
          LEwuzCutFree (Γ ++ Φ ++ Δ) C := by
  induction n with
  | zero => intro A hA; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le A.size_pos hA))
  | succ n ih =>
    intro A hA Γ Φ Δ C d₁ d₂
    have ihLt : ∀ {B : Formula α}, B.size ≤ n + 1 → ∀ {A' : Formula α}, A'.size < B.size →
        ∀ {Γ' Φ' Δ' : List (Formula α)} {C' : Formula α},
          LEwuzCutFree Φ' A' → LEwuzCutFree (Γ' ++ A' :: Δ') C' →
            LEwuzCutFree (Γ' ++ Φ' ++ Δ') C' :=
      fun {_} hle {_} hlt => ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
    induction d₁ generalizing Γ Δ C with
    | axId _ => simpa using d₂
    | @ldivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        LEwuzCutFree.ldivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @ldivR Φ₁ X Y d₁' _ =>
      exact cut_right (ihLt hA) (.ldivR d₁')
        (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl, d₁'⟩))) d₂ rfl
    | @mulL Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzCutFree.mulL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @rdivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        LEwuzCutFree.rdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @rdivR Φ₁ X Y d₁' _ =>
      exact cut_right (ihLt hA) (.rdivR d₁')
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, X, rfl, d₁'⟩)))) d₂ rfl
    | @mulR Φ₁ Φ₂ X Y d₁a d₁b _ _ =>
      exact cut_right (ihLt hA) (.mulR d₁a d₁b)
        (Or.inr (Or.inl ⟨X, Y, Φ₁, Φ₂, rfl, rfl, d₁a, d₁b⟩)) d₂ rfl
    | @interL1 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzCutFree.interL1 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interL2 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzCutFree.interL2 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interR Φ₁ X Y d₁a d₁b _ _ =>
      exact cut_right (ihLt hA) (.interR d₁a d₁b)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, Y, rfl, d₁a, d₁b⟩)))) d₂ rfl
    | @zeroL Γ₁ Δ₁ _ =>
      simpa [List.append_assoc] using LEwuzCutFree.zeroL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
    | @oneL Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzCutFree.oneL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | oneR =>
      exact cut_right (ihLt hA) .oneR (Or.inl ⟨rfl, rfl⟩) d₂ rfl

/-- Cut admissibility in cut-free $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEwuzCutFree.cut {α : Type u} {Γ Φ Δ : List (Formula α)} {A C : Formula α}
    (d₁ : LEwuzCutFree Φ A) (d₂ : LEwuzCutFree (Γ ++ A :: Δ) C) :
    LEwuzCutFree (Γ ++ Φ ++ Δ) C :=
  cut_aux A.size (le_refl _) d₁ d₂

/-- Cut elimination for pure derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEwuzDeriv.toCutFree {α : Type u} {Φ : List (Formula α)} {B : Formula α}
    (hd : LEwuzDeriv ∅ Φ B) : LEwuzCutFree Φ B := by
  induction hd with
  | hyp hs => exact False.elim hs
  | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact LEwuzCutFree.cut i₁ i₂
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR

/-- Pure derivability in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ coincides with
cut-free derivability. -/
theorem lewuzDeriv_empty_iff_cutFree {α : Type u} {Φ : List (Formula α)} {B : Formula α} :
    LEwuzDeriv ∅ Φ B ↔ LEwuzCutFree Φ B :=
  ⟨LEwuzDeriv.toCutFree, LEwuzCutFree.toLEwuzDeriv⟩

/-! ### Invertibility and Empty/Unit Product Splitting -/

private lemma invert_mulR_nil_aux {α : Type u} {Φ : List (Formula α)} {F B C : Formula α}
    (hd : LEwuzCutFree Φ F) (hΦ : Φ = []) (hF : F = .mul B C) :
    LEwuzCutFree [] B ∧ LEwuzCutFree [] C := by
  cases hd with
  | mulR d₁ d₂ =>
    simp only [List.append_eq_nil_iff] at hΦ
    rcases hΦ with ⟨rfl, rfl⟩
    rcases Formula.mul.inj hF with ⟨rfl, rfl⟩
    exact ⟨d₁, d₂⟩
  | axId _ => cases hΦ
  | ldivR _ | rdivR _ | interR _ _ | oneR => cases hF
  | ldivL _ _ | mulL _ | rdivL _ _ | interL1 _ | interL2 _ | zeroL | oneL _ => simp at hΦ

/-- Invertibility of $\cdot R$ under an empty antecedent in cut-free derivations. -/
theorem LEwuzCutFree.invert_mulR_nil {α : Type u} {B C : Formula α}
    (hd : LEwuzCutFree [] (.mul B C)) : LEwuzCutFree [] B ∧ LEwuzCutFree [] C :=
  invert_mulR_nil_aux hd rfl rfl

/-- Invertibility of $\mathbf{1}L$ in cut-free derivations. -/
theorem LEwuzCutFree.invert_oneL {α : Type u} {Γ Δ : List (Formula α)} {C : Formula α}
    (hd : LEwuzCutFree (Γ ++ Formula.one :: Δ) C) : LEwuzCutFree (Γ ++ Δ) C := by
  simpa using LEwuzCutFree.cut .oneR hd

/-- Invertibility of $\cdot L$ in cut-free derivations. -/
theorem LEwuzCutFree.invert_mulL {α : Type u} {Γ Δ : List (Formula α)} {A B C : Formula α}
    (hd : LEwuzCutFree (Γ ++ Formula.mul A B :: Δ) C) : LEwuzCutFree (Γ ++ A :: B :: Δ) C := by
  simpa using LEwuzCutFree.cut (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B)) hd

/-- Invertibility of $\mathbf{1}L$ for derivability from arbitrary hypotheses. -/
theorem LEwuzDeriv.invert_oneL {α : Type u} {H : Set (Sequent (Formula α))}
    {Γ Δ : List (Formula α)} {C : Formula α}
    (hd : LEwuzDeriv H (Γ ++ Formula.one :: Δ) C) : LEwuzDeriv H (Γ ++ Δ) C := by
  simpa using LEwuzDeriv.cut .oneR hd

/-- Invertibility of $\cdot L$ for derivability from arbitrary hypotheses. -/
theorem LEwuzDeriv.invert_mulL {α : Type u} {H : Set (Sequent (Formula α))}
    {Γ Δ : List (Formula α)} {A B C : Formula α}
    (hd : LEwuzDeriv H (Γ ++ Formula.mul A B :: Δ) C) : LEwuzDeriv H (Γ ++ A :: B :: Δ) C := by
  simpa using LEwuzDeriv.cut (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B)) hd

/-- Pure derivability of a product under the empty antecedent splits into its factors. -/
theorem lewuzDeriv_empty_mul_nil_iff {α : Type u} {B C : Formula α} :
    LEwuzDeriv ∅ [] (.mul B C) ↔ LEwuzDeriv ∅ [] B ∧ LEwuzDeriv ∅ [] C := by
  refine ⟨fun h => ?_, fun ⟨hB, hC⟩ => .mulR (Φ := []) (Δ := []) hB hC⟩
  have ⟨dB, dC⟩ := h.toCutFree.invert_mulR_nil
  exact ⟨dB.toLEwuzDeriv, dC.toLEwuzDeriv⟩

/-- Pure derivability of a product under the singleton unit antecedent splits into its factors. -/
theorem lewuzDeriv_one_mul_iff {α : Type u} {B C : Formula α} :
    LEwuzDeriv ∅ [.one] (.mul B C) ↔ LEwuzDeriv ∅ [.one] B ∧ LEwuzDeriv ∅ [.one] C := by
  constructor
  · intro h
    have hNil : LEwuzDeriv ∅ [] (.mul B C) := by
      simpa using LEwuzDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR h
    have ⟨hB, hC⟩ := lewuzDeriv_empty_mul_nil_iff.mp hNil
    exact ⟨.oneL (Γ := []) (Δ := []) hB, .oneL (Γ := []) (Δ := []) hC⟩
  · rintro ⟨hB, hC⟩
    have hC' : LEwuzDeriv ∅ [] C := by
      simpa using LEwuzDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR hC
    simpa using LEwuzDeriv.mulR (Φ := [.one]) (Δ := []) hB hC'

/-! ### Pure Conservativity of Elementary Fragments -/

private lemma lift_fragment {α : Type u} {F : Type u} (Deriv : List F → F → Prop)
    (toF : F → Formula α) (toF_inj : Function.Injective toF)
    (hAx : ∀ X : F, Deriv [X] X)
    (hLdivL : ∀ {Γ Φ Δ : List F} {P : F} {X Y : Formula α} {C : F},
      X.ldiv Y = toF P → (∀ P₁, X = toF P₁ → Deriv Φ P₁) →
      (∀ P₂, Y = toF P₂ → Deriv (Γ ++ P₂ :: Δ) C) → Deriv (Γ ++ Φ ++ P :: Δ) C)
    (hLdivR : ∀ {Φ : List F} {B : F} {X Y : Formula α},
      X.ldiv Y = toF B → (∀ B₁ B₂, X = toF B₁ → Y = toF B₂ → Deriv (B₁ :: Φ) B₂) → Deriv Φ B)
    (hMulL : ∀ {Γ Δ : List F} {P : F} {X Y : Formula α} {C : F},
      X.mul Y = toF P → (∀ P₁ P₂, X = toF P₁ → Y = toF P₂ → Deriv (Γ ++ P₁ :: P₂ :: Δ) C) →
      Deriv (Γ ++ P :: Δ) C)
    (hRdivL : ∀ {Γ Φ Δ : List F} {P : F} {X Y : Formula α} {C : F},
      Y.rdiv X = toF P → (∀ P₁, X = toF P₁ → Deriv Φ P₁) →
      (∀ P₂, Y = toF P₂ → Deriv (Γ ++ P₂ :: Δ) C) → Deriv (Γ ++ P :: Φ ++ Δ) C)
    (hRdivR : ∀ {Φ : List F} {B : F} {X Y : Formula α},
      Y.rdiv X = toF B → (∀ B₁ B₂, X = toF B₁ → Y = toF B₂ → Deriv (Φ ++ [B₁]) B₂) → Deriv Φ B)
    (hMulR : ∀ {Φ₁ Φ₂ : List F} {B : F} {X Y : Formula α},
      X.mul Y = toF B → (∀ B₁, X = toF B₁ → Deriv Φ₁ B₁) →
      (∀ B₂, Y = toF B₂ → Deriv Φ₂ B₂) → Deriv (Φ₁ ++ Φ₂) B)
    (hInterL1 : ∀ {Γ Δ : List F} {P : F} {X Y : Formula α} {C : F},
      X.inter Y = toF P → (∀ P₁, X = toF P₁ → Deriv (Γ ++ P₁ :: Δ) C) → Deriv (Γ ++ P :: Δ) C)
    (hInterL2 : ∀ {Γ Δ : List F} {P : F} {X Y : Formula α} {C : F},
      X.inter Y = toF P → (∀ P₂, Y = toF P₂ → Deriv (Γ ++ P₂ :: Δ) C) → Deriv (Γ ++ P :: Δ) C)
    (hInterR : ∀ {Φ : List F} {B : F} {X Y : Formula α},
      X.inter Y = toF B → (∀ B₁, X = toF B₁ → Deriv Φ B₁) →
      (∀ B₂, Y = toF B₂ → Deriv Φ B₂) → Deriv Φ B)
    (hZeroL : ∀ {Γ Δ : List F} {P C : F}, Formula.zero = toF P → Deriv (Γ ++ P :: Δ) C)
    (hOneL : ∀ {Γ Δ : List F} {P C : F},
      Formula.one = toF P → Deriv (Γ ++ Δ) C → Deriv (Γ ++ P :: Δ) C)
    (hOneR : ∀ {B : F}, Formula.one = toF B → Deriv [] B)
    {Ψ : List (Formula α)} {E : Formula α} (hd : LEwuzCutFree Ψ E) :
    ∀ {Φ : List F} {B : F}, Ψ = Φ.map toF → E = toF B → Deriv Φ B := by
  induction hd with
  | axId _ =>
    intro Φ B hΨ hF
    rcases Φ with _ | ⟨X, _ | _⟩ <;> simp at hΨ
    obtain rfl := toF_inj (hΨ.symm.trans hF); exact hAx X
  | ldivL _ _ iha ihb =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁₂, P, Φ₃, rfl, h₁₂, hP, h₃⟩ := exists_append_cons_of_map_eq toF hΨ
    obtain ⟨ΦΓ, Φ₀, rfl, hΓ, h₀⟩ := exists_append_of_map_eq toF h₁₂
    simpa [List.append_assoc] using
      hLdivL hP (fun _ h₁ => iha h₀ h₁) (fun _ h₂ => ihb (by simp [hΓ, h₂, h₃]) hF)
  | ldivR _ ih =>
    intro Φ B hΨ hF
    exact hLdivR hF fun _ _ h₁ h₂ => ih (by simp [hΨ, h₁]) h₂
  | mulL _ ih =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq toF hΨ
    exact hMulL hP fun _ _ h₁' h₂' => ih (by simp [h₁, h₁', h₂', h₂]) hF
  | rdivL _ _ iha ihb =>
    intro Φ B hΨ hF; rw [List.append_assoc] at hΨ
    obtain ⟨ΦΓ, P, Φ₂₃, rfl, hΓ, hP, h₂₃⟩ := exists_append_cons_of_map_eq toF hΨ
    obtain ⟨Φ₀, Φ₃, rfl, h₀, h₃⟩ := exists_append_of_map_eq toF h₂₃
    simpa [List.append_assoc] using
      hRdivL hP (fun _ h₁ => iha h₀ h₁) (fun _ h₂ => ihb (by simp [hΓ, h₂, h₃]) hF)
  | rdivR _ ih =>
    intro Φ B hΨ hF
    exact hRdivR hF fun _ _ h₁ h₂ => ih (by simp [hΨ, h₁]) h₂
  | mulR _ _ iha ihb =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁, Φ₂, rfl, h₁, h₂⟩ := exists_append_of_map_eq toF hΨ
    exact hMulR hF (fun _ h₁' => iha h₁ h₁') (fun _ h₂' => ihb h₂ h₂')
  | interL1 _ ih =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq toF hΨ
    exact hInterL1 hP fun _ h₁' => ih (by simp [h₁, h₁', h₂]) hF
  | interL2 _ ih =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq toF hΨ
    exact hInterL2 hP fun _ h₂' => ih (by simp [h₁, h₂', h₂]) hF
  | interR _ _ iha ihb =>
    intro Φ B hΨ hF
    exact hInterR hF (fun _ h₁ => iha hΨ h₁) (fun _ h₂ => ihb hΨ h₂)
  | zeroL =>
    intro Φ B hΨ _
    obtain ⟨Φ₁, P, Φ₂, rfl, _, hP, _⟩ := exists_append_cons_of_map_eq toF hΨ
    exact hZeroL hP
  | oneL _ ih =>
    intro Φ B hΨ hF
    obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq toF hΨ
    exact hOneL hP (ih (by simp [h₁, h₂]) hF)
  | oneR =>
    intro Φ B hΨ hF
    cases Φ with
    | nil => exact hOneR hF
    | cons _ _ => simp at hΨ

/-- Pure conservativity of $\mathbf{L}^\Lambda\wedge$ inside
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEwDeriv.empty_iff_lewuzDeriv_empty {α : Type u}
    {Φ : List (ConstFreeFormula α)} {B : ConstFreeFormula α} :
    LEwDeriv ∅ Φ B ↔ LEwuzDeriv ∅ (Φ.map ConstFreeFormula.toFormula) B.toFormula := by
  refine ⟨fun hd => by simpa using hd.toLEwuzDeriv, fun hd => ?_⟩
  refine lift_fragment (LEwDeriv ∅) ConstFreeFormula.toFormula
    ConstFreeFormula.toFormula_injective .axId ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hd.toCutFree rfl rfl
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | ldiv P₁ P₂ => cases hP; exact .ldivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | ldiv B₁ B₂ => cases hF; exact .ldivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP h
    cases P with | mul P₁ P₂ => cases hP; exact .mulL (h P₁ P₂ rfl rfl) | _ => simp at hP
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | rdiv P₂ P₁ => cases hP; exact .rdivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | rdiv B₂ B₁ => cases hF; exact .rdivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ B _ _ hF h₁ h₂
    cases B with | mul B₁ B₂ => cases hF; exact .mulR (h₁ B₁ rfl) (h₂ B₂ rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP h
    cases P with | inter P₁ _ => cases hP; exact .interL1 (h P₁ rfl) | _ => simp at hP
  · intro _ _ P _ _ _ hP h
    cases P with | inter _ P₂ => cases hP; exact .interL2 (h P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h₁ h₂
    cases B with
    | inter B₁ B₂ => cases hF; exact .interR (h₁ B₁ rfl) (h₂ B₂ rfl)
    | _ => simp at hF
  · intro _ _ P _ hP; cases P <;> simp at hP
  · intro _ _ P _ hP _; cases P <;> simp at hP
  · intro B hF; cases B <;> simp at hF

/-- Pure conservativity of $\mathbf{L}^\Lambda$ inside
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEDeriv.empty_iff_lewuzDeriv_empty {α : Type u}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} :
    LEDeriv ∅ Φ B ↔ LEwuzDeriv ∅ (Φ.map LambekFormula.toFormula) B.toFormula := by
  refine ⟨fun hd => by simpa using hd.toLEwuzDeriv, fun hd => ?_⟩
  refine lift_fragment (LEDeriv ∅) LambekFormula.toFormula
    LambekFormula.toFormula_injective .axId ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hd.toCutFree rfl rfl
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | ldiv P₁ P₂ => cases hP; exact .ldivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | ldiv B₁ B₂ => cases hF; exact .ldivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP h
    cases P with | mul P₁ P₂ => cases hP; exact .mulL (h P₁ P₂ rfl rfl) | _ => simp at hP
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | rdiv P₂ P₁ => cases hP; exact .rdivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | rdiv B₂ B₁ => cases hF; exact .rdivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ B _ _ hF h₁ h₂
    cases B with | mul B₁ B₂ => cases hF; exact .mulR (h₁ B₁ rfl) (h₂ B₂ rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP _; cases P <;> simp at hP
  · intro _ _ P _ _ _ hP _; cases P <;> simp at hP
  · intro _ B _ _ hF _ _; cases B <;> simp at hF
  · intro _ _ P _ hP; cases P <;> simp at hP
  · intro _ _ P _ hP _; cases P <;> simp at hP
  · intro B hF; cases B <;> simp at hF

/-- Pure conservativity of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$
inside $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEDwuzDeriv.empty_iff_lewuzDeriv_empty {α : Type u}
    {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α} :
    LEDwuzDeriv ∅ Φ B ↔ LEwuzDeriv ∅ (Φ.map ProdFreeFormula.toFormula) B.toFormula := by
  refine ⟨fun hd => by simpa using hd.toLEwuzDeriv, fun hd => ?_⟩
  refine lift_fragment (LEDwuzDeriv ∅) ProdFreeFormula.toFormula
    ProdFreeFormula.toFormula_injective .axId ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hd.toCutFree rfl rfl
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | ldiv P₁ P₂ => cases hP; exact .ldivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | ldiv B₁ B₂ => cases hF; exact .ldivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP _; cases P <;> simp at hP
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | rdiv P₂ P₁ => cases hP; exact .rdivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | rdiv B₂ B₁ => cases hF; exact .rdivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ B _ _ hF _ _; cases B <;> simp at hF
  · intro _ _ P _ _ _ hP h
    cases P with | inter P₁ _ => cases hP; exact .interL1 (h P₁ rfl) | _ => simp at hP
  · intro _ _ P _ _ _ hP h
    cases P with | inter _ P₂ => cases hP; exact .interL2 (h P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h₁ h₂
    cases B with
    | inter B₁ B₂ => cases hF; exact .interR (h₁ B₁ rfl) (h₂ B₂ rfl)
    | _ => simp at hF
  · intro _ _ P _ hP; cases P with | zero => exact .zeroL | _ => simp at hP
  · intro _ _ P _ hP h; cases P with | one => exact .oneL h | _ => simp at hP
  · intro B hF; cases B with | one => exact .oneR | _ => simp at hF

/-- Pure conservativity of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ inside
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem LEDwDeriv.empty_iff_lewuzDeriv_empty {α : Type u}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} :
    LEDwDeriv ∅ Φ B ↔ LEwuzDeriv ∅ (Φ.map ProdConstFreeFormula.toFormula) B.toFormula := by
  refine ⟨fun hd => by simpa using hd.toLEwuzDeriv, fun hd => ?_⟩
  refine lift_fragment (LEDwDeriv ∅) ProdConstFreeFormula.toFormula
    ProdConstFreeFormula.toFormula_injective .axId ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hd.toCutFree rfl rfl
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | ldiv P₁ P₂ => cases hP; exact .ldivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | ldiv B₁ B₂ => cases hF; exact .ldivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ P _ _ _ hP _; cases P <;> simp at hP
  · intro _ _ _ P _ _ _ hP h₁ h₂
    cases P with | rdiv P₂ P₁ => cases hP; exact .rdivL (h₁ P₁ rfl) (h₂ P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h
    cases B with | rdiv B₂ B₁ => cases hF; exact .rdivR (h B₁ B₂ rfl rfl) | _ => simp at hF
  · intro _ _ B _ _ hF _ _; cases B <;> simp at hF
  · intro _ _ P _ _ _ hP h
    cases P with | inter P₁ _ => cases hP; exact .interL1 (h P₁ rfl) | _ => simp at hP
  · intro _ _ P _ _ _ hP h
    cases P with | inter _ P₂ => cases hP; exact .interL2 (h P₂ rfl) | _ => simp at hP
  · intro _ B _ _ hF h₁ h₂
    cases B with
    | inter B₁ B₂ => cases hF; exact .interR (h₁ B₁ rfl) (h₂ B₂ rfl)
    | _ => simp at hF
  · intro _ _ P _ hP; cases P <;> simp at hP
  · intro _ _ P _ hP _; cases P <;> simp at hP
  · intro B hF; cases B <;> simp at hF

/-! ### Failure of Cut Elimination from Hypotheses -/

/-- Cut-free derivability from hypotheses $\mathcal{H}$ in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (same rules as `LEwuzDeriv H` minus `cut`). -/
inductive LEwuzCutFreeFrom {α : Type u} (H : Set (Sequent (Formula α))) :
    List (Formula α) → Formula α → Prop where
  | hyp {s : Sequent (Formula α)} (hs : s ∈ H) : LEwuzCutFreeFrom H s.antecedent s.succedent
  | axId (A : Formula α) : LEwuzCutFreeFrom H [A] A
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFreeFrom H Φ A → LEwuzCutFreeFrom H (Γ ++ B :: Δ) C →
      LEwuzCutFreeFrom H (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFreeFrom H (A :: Φ) B → LEwuzCutFreeFrom H Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFreeFrom H (Γ ++ A :: B :: Δ) C →
      LEwuzCutFreeFrom H (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFreeFrom H Φ A → LEwuzCutFreeFrom H (Γ ++ B :: Δ) C →
      LEwuzCutFreeFrom H (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFreeFrom H (Φ ++ [A]) B → LEwuzCutFreeFrom H Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFreeFrom H Φ A → LEwuzCutFreeFrom H Δ B →
      LEwuzCutFreeFrom H (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFreeFrom H (Γ ++ A :: Δ) C →
      LEwuzCutFreeFrom H (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzCutFreeFrom H (Γ ++ B :: Δ) C →
      LEwuzCutFreeFrom H (Γ ++ Formula.inter A B :: Δ) C
  | interR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzCutFreeFrom H Φ A → LEwuzCutFreeFrom H Φ B →
      LEwuzCutFreeFrom H Φ (Formula.inter A B)
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzCutFreeFrom H (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzCutFreeFrom H (Γ ++ Δ) C → LEwuzCutFreeFrom H (Γ ++ Formula.one :: Δ) C
  | oneR : LEwuzCutFreeFrom H [] Formula.one

/-- Cut elimination fails in general for derivability from hypotheses (`Rmod_unit_jour.tex` line
231): with $\mathcal{H} = \{\Lambda \to a, a \to b\}$ ($a \neq b$), $\Lambda \to b$ is derivable
with `cut`, yet has no cut-free proof from $\mathcal{H}$. -/
theorem not_cutElimination_hyp {α : Type u} {a b : α} (hab : a ≠ b) :
    let H : Set (Sequent (Formula α)) := {⟨[], .var a⟩, ⟨[.var a], .var b⟩}
    LEwuzDeriv H [] (.var b) ∧ ¬ LEwuzCutFreeFrom H [] (.var b) := by
  intro H
  refine ⟨LEwuzDeriv.cut (Γ := []) (Δ := []) (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_⟩
  suffices h : ∀ Φ C, LEwuzCutFreeFrom H Φ C → Φ = [] → C = .var b → False from
    fun hcf => h [] (.var b) hcf rfl rfl
  intro Φ C hcf hΦ hC
  cases hcf with
  | hyp hs =>
    rcases hs with h1 | h2
    · rw [h1] at hC
      exact hab (Formula.var.inj hC)
    · rw [h2] at hΦ
      cases hΦ
  | axId _ => simp_all
  | ldivL _ _ => simp_all
  | ldivR _ => simp_all
  | mulL _ => simp_all
  | rdivL _ _ => simp_all
  | rdivR _ => simp_all
  | mulR _ _ => simp_all
  | interL1 _ => simp_all
  | interL2 _ => simp_all
  | interR _ _ => simp_all
  | zeroL => simp_all
  | oneL _ => simp_all
  | oneR => simp_all

end Papers.arxiv_2210_00654
