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

public import Papers.arxiv_2210_00654.CutElimination
public import Papers.arxiv_2210_00654.NonstandardConstants

/-!
# Counterexample to Strong Completeness for $\mathbf{L}^\Lambda\wedge$ and
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$

Formalizes under standard Lean axioms Section 4 (`Rmod_unit_jour.tex` lines 708–798, Theorem 4.1
`Th:counterexample`) of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with
Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023), showing that Mikulás's
sequent entailment holds in all square R-models (and non-standard square R-models) yet fails to be
derivable in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ and $\mathbf{L}^\Lambda\wedge$.

## Main declarations

- `counterHypCF`, `counterGoalCF`, `counterHyp`, `counterGoal`: the hypothesis sequent
  $a \backslash a \to b \cdot c$ and goal sequent
  $d \to d \cdot b \cdot ((c \cdot b) \wedge (a \backslash a)) \cdot c$.
- `counterexample_square_satisfied`, `counterexample_squareSemanticallyEntails`,
  `counterexample_nonstd_satisfied`, `counterexample_nonstdSemanticallyEntails`: semantic validity
  of the entailment across all `SquareRModel` and `NonstdSquareRModel`.
- `LEwuzbcDeriv`, `LEwuzbcCutFree`, `lewuzbcDeriv_iff_lewuzDeriv_bcMul`, `LEwuzbcCutFree.cut`,
  `LEwuzbcDeriv.toCutFree`: auxiliary calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$
  equivalent to $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ with hypothesis $\Lambda \to b
  \cdot c$, together with its cut-elimination theorem.
- `IsBCList`, `IsBCList.eq_nil_or_head_eq`: Dyck-word closure and head invariant for antecedents
  derived from $\Lambda$ via the $bc$ rule.
- `not_lewuzDeriv_counterexample`, `not_lewDeriv_counterexample`, `thm_4_1_counterexample`,
  `not_lewIsStronglyComplete`, `not_nonstdLEwuzIsStronglyComplete`: refutation of derivability
  and failure of strong completeness for $\mathbf{L}^\Lambda\wedge$ (w.r.t. square R-models) and
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (w.r.t. non-standard square R-models).

## Source correspondence

- Section 4 (`Rmod_unit_jour.tex` lines 708–798): Theorem 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u w

/-! ### Counterexample Sequents and Semantic Entailment -/

/-- Constant-free hypothesis sequent $a \backslash a \to b \cdot c$ of Theorem 4.1. -/
def counterHypCF {α : Type u} (a b c : α) : Sequent (ConstFreeFormula α) :=
  ⟨[.ldiv (.var a) (.var a)], .mul (.var b) (.var c)⟩

/-- Unfolding lemma for `counterHypCF`. -/
theorem counterHypCF_def {α : Type u} (a b c : α) :
    counterHypCF a b c = ⟨[.ldiv (.var a) (.var a)], .mul (.var b) (.var c)⟩ := by
  rw [counterHypCF]

/-- Constant-free goal sequent
$d \to d \cdot b \cdot ((c \cdot b) \wedge (a \backslash a)) \cdot c$ of Theorem 4.1. -/
def counterGoalCF {α : Type u} (a b c d : α) : Sequent (ConstFreeFormula α) :=
  ⟨[.var d],
    .mul (.mul (.mul (.var d) (.var b))
      (.inter (.mul (.var c) (.var b)) (.ldiv (.var a) (.var a)))) (.var c)⟩

/-- Unfolding lemma for `counterGoalCF`. -/
theorem counterGoalCF_def {α : Type u} (a b c d : α) :
    counterGoalCF a b c d =
      ⟨[.var d],
        .mul (.mul (.mul (.var d) (.var b))
          (.inter (.mul (.var c) (.var b)) (.ldiv (.var a) (.var a)))) (.var c)⟩ := by
  rw [counterGoalCF]

/-- Hypothesis sequent $a \backslash a \to b \cdot c$ embedded into `Formula α`. -/
def counterHyp {α : Type u} (a b c : α) : Sequent (Formula α) :=
  (counterHypCF a b c).map ConstFreeFormula.toFormula

/-- Unfolding lemma expressing `counterHyp` as the image of `counterHypCF`. -/
theorem counterHyp_def {α : Type u} (a b c : α) :
    counterHyp a b c = (counterHypCF a b c).map ConstFreeFormula.toFormula := by
  rw [counterHyp]

/-- Explicit unfolding of `counterHyp` in `Formula α`. -/
theorem counterHyp_eq {α : Type u} (a b c : α) :
    counterHyp a b c = ⟨[.ldiv (.var a) (.var a)], .mul (.var b) (.var c)⟩ := by
  rw [counterHyp_def, counterHypCF_def]
  rfl

/-- Goal sequent $d \to d \cdot b \cdot ((c \cdot b) \wedge (a \backslash a)) \cdot c$
embedded into `Formula α`. -/
def counterGoal {α : Type u} (a b c d : α) : Sequent (Formula α) :=
  (counterGoalCF a b c d).map ConstFreeFormula.toFormula

/-- Unfolding lemma expressing `counterGoal` as the image of `counterGoalCF`. -/
theorem counterGoal_def {α : Type u} (a b c d : α) :
    counterGoal a b c d = (counterGoalCF a b c d).map ConstFreeFormula.toFormula := by
  rw [counterGoal]

/-- Explicit unfolding of `counterGoal` in `Formula α`. -/
theorem counterGoal_eq {α : Type u} (a b c d : α) :
    counterGoal a b c d =
      ⟨[.var d],
        .mul (.mul (.mul (.var d) (.var b))
          (.inter (.mul (.var c) (.var b)) (.ldiv (.var a) (.var a)))) (.var c)⟩ := by
  rw [counterGoal_def, counterGoalCF_def]
  rfl

/-- Semantic validity of Mikulás's entailment in any `SquareRModel α W`. -/
theorem counterexample_square_satisfied {α : Type u} {W : Type w} (M : SquareRModel α W)
    (a b c d : α) :
    M.SatisfiesSequent (counterHypCF a b c) → M.SatisfiesSequent (counterGoalCF a b c d) := by
  rw [SquareRModel.satisfiesSequent_iff, SquareRModel.satisfiesSequent_iff,
    counterHypCF_def, counterGoalCF_def,
    evalAntecedentSquare_singleton, evalAntecedentSquare_singleton,
    M.val_ldiv, M.val_mul]
  intro hHyp ⟨x, y⟩ hxy
  have hyy : (y, y) ∈ SetRel.comp (M.val (.var b)) (M.val (.var c)) :=
    hHyp (id_subset_sqLdiv_self (M.val (.var a)) (SetRel.mem_id.mpr rfl))
  rcases hyy with ⟨z, hyz, hzy⟩
  have hzz_cb : (z, z) ∈ SetRel.comp (M.val (.var c)) (M.val (.var b)) := ⟨y, hzy, hyz⟩
  have hzz_aa : (z, z) ∈ sqLdiv (M.val (.var a)) (M.val (.var a)) :=
    id_subset_sqLdiv_self (M.val (.var a)) (SetRel.mem_id.mpr rfl)
  have hzz_int : (z, z) ∈
      M.val (.inter (.mul (.var c) (.var b)) (.ldiv (.var a) (.var a))) := by
    rw [M.val_inter, M.val_mul, M.val_ldiv]
    exact ⟨hzz_cb, hzz_aa⟩
  rw [M.val_mul, M.val_mul, M.val_mul]
  exact ⟨z, ⟨z, ⟨y, hxy, hyz⟩, hzz_int⟩, hzy⟩

/-- Semantic entailment `{counterHypCF a b c} ⊨ counterGoalCF a b c d` over all square
R-models. -/
theorem counterexample_squareSemanticallyEntails {α : Type u} (a b c d : α) :
    SquareSemanticallyEntails {counterHypCF a b c} (counterGoalCF a b c d) := by
  rw [squareSemanticallyEntails_iff]
  intro W M hM
  exact counterexample_square_satisfied M a b c d (hM _ (Set.mem_singleton _))

/-- Semantic validity of Mikulás's entailment in any `NonstdSquareRModel α W`. -/
theorem counterexample_nonstd_satisfied {α : Type u} {W : Type w} (M : NonstdSquareRModel α W)
    (a b c d : α) :
    M.SatisfiesSequent (counterHyp a b c) → M.SatisfiesSequent (counterGoal a b c d) := by
  rw [counterHyp_def, counterGoal_def,
    ← NonstdSquareRModel.satisfiesSequent_toSquareRModel_iff,
    ← NonstdSquareRModel.satisfiesSequent_toSquareRModel_iff]
  exact counterexample_square_satisfied M.toSquareRModel a b c d

/-- Semantic entailment `{counterHyp a b c} ⊨ counterGoal a b c d` over all non-standard
square R-models. -/
theorem counterexample_nonstdSemanticallyEntails {α : Type u} (a b c d : α) :
    NonstdSemanticallyEntails {counterHyp a b c} (counterGoal a b c d) := by
  rw [nonstdSemanticallyEntails_iff]
  intro W M hM
  exact counterexample_nonstd_satisfied M a b c d (hM _ (Set.mem_singleton _))

/-! ### Auxiliary Calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$ and Cut Elimination -/

/-- Auxiliary Gentzen calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$ extending pure
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ with the $bc$ rule removing consecutive atoms
$b, c$ from the antecedent. -/
inductive LEwuzbcDeriv {α : Type u} (b c : α) : List (Formula α) → Formula α → Prop where
  | axId (A : Formula α) : LEwuzbcDeriv b c [A] A
  | cut {Γ Φ Δ : List (Formula α)} {A C : Formula α} :
      LEwuzbcDeriv b c Φ A → LEwuzbcDeriv b c (Γ ++ A :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcDeriv b c Φ A → LEwuzbcDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcDeriv b c (A :: Φ) B → LEwuzbcDeriv b c Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcDeriv b c (Γ ++ A :: B :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcDeriv b c Φ A → LEwuzbcDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcDeriv b c (Φ ++ [A]) B → LEwuzbcDeriv b c Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      LEwuzbcDeriv b c Φ A → LEwuzbcDeriv b c Δ B →
      LEwuzbcDeriv b c (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcDeriv b c (Γ ++ A :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcDeriv b c (Γ ++ Formula.inter A B :: Δ) C
  | interR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcDeriv b c Φ A → LEwuzbcDeriv b c Φ B →
      LEwuzbcDeriv b c Φ (Formula.inter A B)
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzbcDeriv b c (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzbcDeriv b c (Γ ++ Δ) C → LEwuzbcDeriv b c (Γ ++ Formula.one :: Δ) C
  | oneR : LEwuzbcDeriv b c [] Formula.one
  | bc {Γ Δ : List (Formula α)} {F : Formula α} :
      LEwuzbcDeriv b c (Γ ++ .var b :: .var c :: Δ) F → LEwuzbcDeriv b c (Γ ++ Δ) F

/-- Cut-free fragment of the auxiliary calculus
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$. -/
inductive LEwuzbcCutFree {α : Type u} (b c : α) : List (Formula α) → Formula α → Prop where
  | axId (A : Formula α) : LEwuzbcCutFree b c [A] A
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcCutFree b c Φ A → LEwuzbcCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcCutFree b c (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcCutFree b c (A :: Φ) B → LEwuzbcCutFree b c Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcCutFree b c (Γ ++ A :: B :: Δ) C →
      LEwuzbcCutFree b c (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcCutFree b c Φ A → LEwuzbcCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcCutFree b c (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcCutFree b c (Φ ++ [A]) B → LEwuzbcCutFree b c Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      LEwuzbcCutFree b c Φ A → LEwuzbcCutFree b c Δ B →
      LEwuzbcCutFree b c (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcCutFree b c (Γ ++ A :: Δ) C →
      LEwuzbcCutFree b c (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      LEwuzbcCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcCutFree b c (Γ ++ Formula.inter A B :: Δ) C
  | interR {Φ : List (Formula α)} {A B : Formula α} :
      LEwuzbcCutFree b c Φ A → LEwuzbcCutFree b c Φ B →
      LEwuzbcCutFree b c Φ (Formula.inter A B)
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzbcCutFree b c (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      LEwuzbcCutFree b c (Γ ++ Δ) C → LEwuzbcCutFree b c (Γ ++ Formula.one :: Δ) C
  | oneR : LEwuzbcCutFree b c [] Formula.one
  | bc {Γ Δ : List (Formula α)} {F : Formula α} :
      LEwuzbcCutFree b c (Γ ++ .var b :: .var c :: Δ) F → LEwuzbcCutFree b c (Γ ++ Δ) F

/-- Embedding of cut-free `LEwuzbcCutFree` derivations into `LEwuzbcDeriv`. -/
theorem LEwuzbcCutFree.toLEwuzbcDeriv {α : Type u} {b c : α} {Φ : List (Formula α)}
    {B : Formula α} (hd : LEwuzbcCutFree b c Φ B) : LEwuzbcDeriv b c Φ B := by
  induction hd with
  | axId A => exact .axId A
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih
  | oneR => exact .oneR
  | bc _ ih => exact .bc ih

/-- Equivalence between `LEwuzbcDeriv b c` and derivability in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ from the hypothesis $\Lambda \to b \cdot c$. -/
theorem lewuzbcDeriv_iff_lewuzDeriv_bcMul {α : Type u} (b c : α)
    {Φ : List (Formula α)} {F : Formula α} :
    LEwuzbcDeriv b c Φ F ↔ LEwuzDeriv {⟨[], .mul (.var b) (.var c)⟩} Φ F := by
  constructor
  · intro hd
    induction hd with
    | axId A => exact .axId A
    | cut _ _ i₁ i₂ => exact .cut i₁ i₂
    | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
    | ldivR _ ih => exact .ldivR ih
    | mulL _ ih => exact .mulL ih
    | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
    | rdivR _ ih => exact .rdivR ih
    | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
    | interL1 _ ih => exact .interL1 ih
    | interL2 _ ih => exact .interL2 ih
    | interR _ _ i₁ i₂ => exact .interR i₁ i₂
    | zeroL => exact .zeroL
    | oneL _ ih => exact .oneL ih
    | oneR => exact .oneR
    | @bc Γ Δ _ _ ih =>
      simpa using LEwuzDeriv.cut (Γ := Γ) (Φ := []) (Δ := Δ)
        (.hyp (Set.mem_singleton _)) (.mulL ih)
  · intro hd
    induction hd with
    | @hyp s hs =>
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact .bc (Γ := []) (Δ := [])
        (.mulR (Φ := [.var b]) (Δ := [.var c]) (.axId (.var b)) (.axId (.var c)))
    | axId A => exact .axId A
    | cut _ _ i₁ i₂ => exact .cut i₁ i₂
    | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
    | ldivR _ ih => exact .ldivR ih
    | mulL _ ih => exact .mulL ih
    | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
    | rdivR _ ih => exact .rdivR ih
    | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
    | interL1 _ ih => exact .interL1 ih
    | interL2 _ ih => exact .interL2 ih
    | interR _ _ i₁ i₂ => exact .interR i₁ i₂
    | zeroL => exact .zeroL
    | oneL _ ih => exact .oneL ih
    | oneR => exact .oneR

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

private lemma bc_cut_right {α : Type u} {b c : α} {A : Formula α}
    (ihSize : ∀ {A' : Formula α}, A'.size < A.size →
      ∀ {Γ Φ Δ : List (Formula α)} {C : Formula α},
        LEwuzbcCutFree b c Φ A' → LEwuzbcCutFree b c (Γ ++ A' :: Δ) C →
          LEwuzbcCutFree b c (Γ ++ Φ ++ Δ) C)
    {Φ : List (Formula α)} (d₁ : LEwuzbcCutFree b c Φ A)
    (hRight :
      (A = .one ∧ Φ = []) ∨
      (∃ X Y Φ₁ Φ₂, A = .mul X Y ∧ Φ = Φ₁ ++ Φ₂ ∧
        LEwuzbcCutFree b c Φ₁ X ∧ LEwuzbcCutFree b c Φ₂ Y) ∨
      (∃ X Y, A = .ldiv X Y ∧ LEwuzbcCutFree b c (X :: Φ) Y) ∨
      (∃ Y X, A = .rdiv Y X ∧ LEwuzbcCutFree b c (Φ ++ [X]) Y) ∨
      (∃ X Y, A = .inter X Y ∧ LEwuzbcCutFree b c Φ X ∧ LEwuzbcCutFree b c Φ Y))
    {Ψ : List (Formula α)} {C : Formula α} (d₂ : LEwuzbcCutFree b c Ψ C) :
    ∀ {Γ Δ : List (Formula α)}, Ψ = Γ ++ A :: Δ → LEwuzbcCutFree b c (Γ ++ Φ ++ Δ) C := by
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
        LEwuzbcCutFree.ldivL d₂a (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨X', Y', h, d₁'⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : LEwuzbcCutFree b c (Φ₂ ++ Φ) Y := by
        simpa using ihSize (by simp; omega) d₂a (Γ := []) (Δ := Φ) (by simpa using d₁')
      simpa [← hΓ, List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · simpa [List.append_assoc] using
          LEwuzbcCutFree.ldivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M') (Δ := M) rfl) d₂b
      · have h' := ihb (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using LEwuzbcCutFree.ldivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) d₂a
          (by simpa [List.append_assoc] using h')
  | ldivR _ ih =>
    intro Γ Δ hΨ; exact .ldivR (ih (Γ := _ :: Γ) (Δ := Δ) (by simp [hΨ]))
  | @mulL Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.mulL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨X', Y', Φ₁, Φ₂, h, rfl, d₁a, d₁b⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      have h1 : LEwuzbcCutFree b c ((Γ₂ ++ [X]) ++ Φ₂ ++ Δ₂) C :=
        ihSize (by simp; omega) d₁b (by simpa [List.append_assoc] using d₂')
      simpa [List.append_assoc] using
        ihSize (by simp; omega) d₁a (by simpa [List.append_assoc] using h1)
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.mulL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @rdivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with
      ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · have h' := ihb (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using LEwuzbcCutFree.rdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) d₂a
          (by simpa [List.append_assoc] using h')
      · simpa [List.append_assoc] using
          LEwuzbcCutFree.rdivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M) (Δ := M') rfl) d₂b
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨Y', X', h, d₁'⟩ | ⟨_, _, h, _⟩ <;> cases h
      have hMid : LEwuzbcCutFree b c (Φ ++ Φ₂) Y := by
        simpa [List.append_assoc] using
          ihSize (by simp; omega) d₂a (Γ := Φ) (Δ := []) (by simpa using d₁')
      simpa [List.append_assoc] using ihSize (by simp; omega) hMid d₂b
    · have h' := ihb (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.rdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) d₂a
        (by simpa [List.append_assoc] using h')
  | @rdivR _ X _ _ ih =>
    intro Γ Δ hΨ
    have h' := ih (Γ := Γ) (Δ := Δ ++ [X]) (by simp [hΨ, List.append_assoc])
    exact LEwuzbcCutFree.rdivR (by simpa [List.append_assoc] using h')
  | @mulR Φ₂ Δ₂ X Y d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using LEwuzbcCutFree.mulR d₂a (ihb (Γ := M) (Δ := Δ) rfl)
    · simpa [List.append_assoc] using LEwuzbcCutFree.mulR (iha (Γ := Γ) (Δ := M) rfl) d₂b
  | @interL1 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ X :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.interL1 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, d₁a, _⟩ <;> cases h
      exact ihSize (by simp; omega) d₁a d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ X :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.interL1 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | @interL2 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.interL2 (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨X', Y', h, _, d₁b⟩ <;> cases h
      exact ihSize (by simp; omega) d₁b d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.interL2 (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | interR _ _ iha ihb => intro Γ Δ hΨ; exact .interR (iha hΨ) (ihb hΨ)
  | @zeroL Γ₂ Δ₂ C =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using LEwuzbcCutFree.zeroL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
    · subst hEq
      rcases hRight with ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · simpa [List.append_assoc] using LEwuzbcCutFree.zeroL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
  | @oneL Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.oneL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · subst hEq
      rcases hRight with ⟨_, rfl⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> try cases h
      simpa using d₂'
    · have h' := ih (Γ := Γ) (Δ := M ++ Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.oneL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')
  | oneR => intro Γ Δ hΨ; cases Γ <;> cases hΨ
  | @bc Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ .var b :: .var c :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.bc (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · have h' := ih (Γ := Γ) (Δ := M ++ .var b :: .var c :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using LEwuzbcCutFree.bc (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')

private lemma bc_cut_aux {α : Type u} {b c : α} (n : ℕ) :
    ∀ {A : Formula α}, A.size ≤ n →
      ∀ {Γ Φ Δ : List (Formula α)} {C : Formula α},
        LEwuzbcCutFree b c Φ A → LEwuzbcCutFree b c (Γ ++ A :: Δ) C →
          LEwuzbcCutFree b c (Γ ++ Φ ++ Δ) C := by
  induction n with
  | zero => intro A hA; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le A.size_pos hA))
  | succ n ih =>
    intro A hA Γ Φ Δ C d₁ d₂
    have ihLt : ∀ {B : Formula α}, B.size ≤ n + 1 → ∀ {A' : Formula α}, A'.size < B.size →
        ∀ {Γ' Φ' Δ' : List (Formula α)} {C' : Formula α},
          LEwuzbcCutFree b c Φ' A' → LEwuzbcCutFree b c (Γ' ++ A' :: Δ') C' →
            LEwuzbcCutFree b c (Γ' ++ Φ' ++ Δ') C' :=
      fun {_} hle {_} hlt => ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
    induction d₁ generalizing Γ Δ C with
    | axId _ => simpa using d₂
    | @ldivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.ldivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @ldivR Φ₁ X Y d₁' _ =>
      exact bc_cut_right (ihLt hA) (.ldivR d₁')
        (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl, d₁'⟩))) d₂ rfl
    | @mulL Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.mulL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @rdivL Γ₁ Φ₁ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.rdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
          (by simpa [List.append_assoc] using ihb hA d₂)
    | @rdivR Φ₁ X Y d₁' _ =>
      exact bc_cut_right (ihLt hA) (.rdivR d₁')
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, X, rfl, d₁'⟩)))) d₂ rfl
    | @mulR Φ₁ Φ₂ X Y d₁a d₁b _ _ =>
      exact bc_cut_right (ihLt hA) (.mulR d₁a d₁b)
        (Or.inr (Or.inl ⟨X, Y, Φ₁, Φ₂, rfl, rfl, d₁a, d₁b⟩)) d₂ rfl
    | @interL1 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.interL1 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interL2 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.interL2 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interR Φ₁ X Y d₁a d₁b _ _ =>
      exact bc_cut_right (ihLt hA) (.interR d₁a d₁b)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, Y, rfl, d₁a, d₁b⟩)))) d₂ rfl
    | @zeroL Γ₁ Δ₁ _ =>
      simpa [List.append_assoc] using LEwuzbcCutFree.zeroL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
    | @oneL Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.oneL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)
    | oneR =>
      exact bc_cut_right (ihLt hA) .oneR (Or.inl ⟨rfl, rfl⟩) d₂ rfl
    | @bc Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using
        LEwuzbcCutFree.bc (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
          (by simpa [List.append_assoc] using ih₁ hA d₂)

/-- Cut admissibility in cut-free $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$. -/
theorem LEwuzbcCutFree.cut {α : Type u} {b c : α} {Γ Φ Δ : List (Formula α)} {A C : Formula α}
    (d₁ : LEwuzbcCutFree b c Φ A) (d₂ : LEwuzbcCutFree b c (Γ ++ A :: Δ) C) :
    LEwuzbcCutFree b c (Γ ++ Φ ++ Δ) C :=
  bc_cut_aux A.size (le_refl _) d₁ d₂

/-- Cut elimination for the auxiliary calculus
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$. -/
theorem LEwuzbcDeriv.toCutFree {α : Type u} {b c : α} {Φ : List (Formula α)} {B : Formula α}
    (hd : LEwuzbcDeriv b c Φ B) : LEwuzbcCutFree b c Φ B := by
  induction hd with
  | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact LEwuzbcCutFree.cut i₁ i₂
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih
  | oneR => exact .oneR
  | bc _ ih => exact .bc ih

/-- Equivalence between `LEwuzbcDeriv` and cut-free `LEwuzbcCutFree`. -/
theorem lewuzbcDeriv_iff_cutFree {α : Type u} (b c : α) {Φ : List (Formula α)} {B : Formula α} :
    LEwuzbcDeriv b c Φ B ↔ LEwuzbcCutFree b c Φ B :=
  ⟨LEwuzbcDeriv.toCutFree, LEwuzbcCutFree.toLEwuzbcDeriv⟩

/-! ### Dyck Head Invariant, Cut-Free Proof Search, and Strong Incompleteness -/

/-- Closure of the empty antecedent under inserting consecutive atoms $b, c$ (Dyck words over
$(b, c)$). -/
inductive IsBCList {α : Type u} (b c : α) : List (Formula α) → Prop where
  | nil : IsBCList b c []
  | insert {Γ Δ : List (Formula α)} :
      IsBCList b c (Γ ++ Δ) → IsBCList b c (Γ ++ .var b :: .var c :: Δ)

/-- Dyck head invariant: every list in `IsBCList b c` is either empty or starts with `b`. -/
theorem IsBCList.eq_nil_or_head_eq {α : Type u} {b c : α} {L : List (Formula α)}
    (h : IsBCList b c L) : L = [] ∨ L.head? = some (.var b) := by
  induction h with
  | nil => exact Or.inl rfl
  | @insert Γ Δ _ ih =>
    right
    cases Γ with
    | nil => rfl
    | cons x Γ' =>
      rcases ih with hNil | hHead
      · cases hNil
      · simpa using hHead

private def IsVarList {α : Type u} (L : List (Formula α)) : Prop :=
  ∀ A ∈ L, ∃ a : α, A = .var a

private lemma isVarList_nil {α : Type u} : IsVarList ([] : List (Formula α)) :=
  fun _ h => absurd h List.not_mem_nil

private lemma isVarList_append_left {α : Type u} {Φ Δ : List (Formula α)}
    (h : IsVarList (Φ ++ Δ)) : IsVarList Φ :=
  fun X hX => h X (List.mem_append_left Δ hX)

private lemma isVarList_append_right {α : Type u} {Φ Δ : List (Formula α)}
    (h : IsVarList (Φ ++ Δ)) : IsVarList Δ :=
  fun X hX => h X (List.mem_append_right Φ hX)

private lemma isVarList_insert_bc {α : Type u} (b c : α) {Γ Δ : List (Formula α)}
    (h : IsVarList (Γ ++ Δ)) : IsVarList (Γ ++ .var b :: .var c :: Δ) := by
  intro X hX
  simp only [List.mem_append, List.mem_cons] at hX
  rcases hX with hΓ | rfl | rfl | hΔ
  · exact h X (List.mem_append_left Δ hΓ)
  · exact ⟨b, rfl⟩
  · exact ⟨c, rfl⟩
  · exact h X (List.mem_append_right Γ hΔ)

private lemma isBCList_isVarList {α : Type u} {b c : α} {L : List (Formula α)}
    (h : IsBCList b c L) : IsVarList L := by
  induction h with
  | nil => exact isVarList_nil
  | insert _ ih => exact isVarList_insert_bc b c ih

private lemma lewuzbcCutFree_one_eq_nil_aux {α : Type u} {b c : α}
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .one → L = [] := by
  intro hL hF
  induction hd with
  | axId A =>
    rcases hL A (by simp) with ⟨_, hv⟩
    cases hF; cases hv
  | @ldivL _ _ _ A B _ _ _ => rcases hL (.ldiv A B) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ A B _ _ => rcases hL (.mul A B) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ A B _ _ _ => rcases hL (.rdiv B A) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | mulR _ _ | interR _ _ => cases hF
  | oneR => rfl
  | bc _ ih =>
    have hBad := ih (isVarList_insert_bc b c hL) hF
    simp at hBad

private lemma lewuzbcCutFree_var_eq_singleton_aux {α : Type u} {b c : α} (x : α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .var x → L = [.var x] := by
  intro hL hF
  induction hd with
  | axId A => subst hF; rfl
  | @ldivL _ _ _ A B _ _ _ => rcases hL (.ldiv A B) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ A B _ _ => rcases hL (.mul A B) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ A B _ _ _ => rcases hL (.rdiv B A) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | mulR _ _ | interR _ _ | oneR => cases hF
  | @bc Γ Δ _ _ ih =>
    have hEq := ih (isVarList_insert_bc b c hL) hF
    have hLen := congrArg List.length hEq
    simp only [List.length_append, List.length_cons, List.length_nil] at hLen
    omega

private lemma lewuzbcCutFree_inter_inv_aux {α : Type u} {b c : α} (A B : Formula α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .inter A B →
      ∃ L₀, IsVarList L₀ ∧ LEwuzbcCutFree b c L₀ A ∧ LEwuzbcCutFree b c L₀ B := by
  intro hL hF
  induction hd with
  | axId C =>
    rcases hL C (by simp) with ⟨_, hv⟩
    cases hF; cases hv
  | @ldivL _ _ _ X Y _ _ _ => rcases hL (.ldiv X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ X Y _ _ => rcases hL (.mul X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ X Y _ _ _ => rcases hL (.rdiv Y X) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | mulR _ _ | oneR => cases hF
  | interR dA dB =>
    rcases Formula.inter.inj hF with ⟨rfl, rfl⟩
    exact ⟨_, hL, dA, dB⟩
  | bc _ ih => exact ih (isVarList_insert_bc b c hL) hF

private lemma lewuzbcCutFree_mul_inv_aux {α : Type u} {b c : α} (A B : Formula α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .mul A B →
      ∃ Φ Ψ, IsVarList Φ ∧ IsVarList Ψ ∧
        LEwuzbcCutFree b c Φ A ∧ LEwuzbcCutFree b c Ψ B := by
  intro hL hF
  induction hd with
  | axId C =>
    rcases hL C (by simp) with ⟨_, hv⟩
    cases hF; cases hv
  | @ldivL _ _ _ X Y _ _ _ => rcases hL (.ldiv X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ X Y _ _ => rcases hL (.mul X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ X Y _ _ _ => rcases hL (.rdiv Y X) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | interR _ _ | oneR => cases hF
  | mulR dA dB =>
    rcases Formula.mul.inj hF with ⟨rfl, rfl⟩
    exact ⟨_, _, isVarList_append_left hL, isVarList_append_right hL, dA, dB⟩
  | bc _ ih => exact ih (isVarList_insert_bc b c hL) hF

private lemma not_lewuzbcCutFree_mul_cb_aux {α : Type u} {b c : α} (hbc : b ≠ c)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsBCList b c L → F = .mul (.var c) (.var b) → False := by
  intro hBC hF
  induction hd with
  | axId C =>
    rcases isBCList_isVarList hBC C (by simp) with ⟨_, hv⟩
    cases hF; cases hv
  | @ldivL _ _ _ X Y _ _ _ =>
    rcases isBCList_isVarList hBC (.ldiv X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ X Y _ _ =>
    rcases isBCList_isVarList hBC (.mul X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ X Y _ _ _ =>
    rcases isBCList_isVarList hBC (.rdiv Y X) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ X Y _ _ =>
    rcases isBCList_isVarList hBC (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ X Y _ _ =>
    rcases isBCList_isVarList hBC (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases isBCList_isVarList hBC .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases isBCList_isVarList hBC .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | interR _ _ | oneR => cases hF
  | @mulR Φ Δ _ _ dC _ _ _ =>
    rcases Formula.mul.inj hF with ⟨rfl, rfl⟩
    have hΦ : Φ = [.var c] :=
      lewuzbcCutFree_var_eq_singleton_aux c dC
        (isVarList_append_left (isBCList_isVarList hBC)) rfl
    rw [hΦ] at hBC
    rcases hBC.eq_nil_or_head_eq with hNil | hHead
    · simp at hNil
    · simp only [List.singleton_append, List.head?_cons, Option.some.injEq,
        Formula.var.injEq] at hHead
      exact hbc hHead.symm
  | bc _ ih => exact ih (.insert hBC) hF

private lemma not_lewuzbcCutFree_reduced_goal {α : Type u} {b c : α} (hbc : b ≠ c) :
    ¬ LEwuzbcCutFree b c []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) := by
  intro hd
  obtain ⟨L₁, _, hL₁, _, d₁, _⟩ := lewuzbcCutFree_mul_inv_aux _ _ hd isVarList_nil rfl
  obtain ⟨_, M₂, _, hM₂, _, d₂⟩ := lewuzbcCutFree_mul_inv_aux _ _ d₁ hL₁ rfl
  obtain ⟨L₀, hL₀, dCB, dOne⟩ := lewuzbcCutFree_inter_inv_aux _ _ d₂ hM₂ rfl
  have hNil : L₀ = [] := lewuzbcCutFree_one_eq_nil_aux dOne hL₀ rfl
  rw [hNil] at dCB
  exact not_lewuzbcCutFree_mul_cb_aux hbc dCB .nil rfl

private lemma subst_var {α : Type u} (σ : α → Formula α) (x : α) :
    (Formula.var x).subst σ = σ x := by rw [Formula.subst_def]
private lemma subst_one {α : Type u} (σ : α → Formula α) :
    (Formula.one : Formula α).subst σ = .one := by rw [Formula.subst_def]
private lemma subst_mul {α : Type u} (σ : α → Formula α) (A B : Formula α) :
    (Formula.mul A B).subst σ = .mul (A.subst σ) (B.subst σ) := by rw [Formula.subst_def]
private lemma subst_ldiv {α : Type u} (σ : α → Formula α) (A B : Formula α) :
    (Formula.ldiv A B).subst σ = .ldiv (A.subst σ) (B.subst σ) := by rw [Formula.subst_def]
private lemma subst_inter {α : Type u} (σ : α → Formula α) (A B : Formula α) :
    (Formula.inter A B).subst σ = .inter (A.subst σ) (B.subst σ) := by rw [Formula.subst_def]

/-- Non-derivability of Mikulás's sequent from $a \backslash a \to b \cdot c$ in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ when $a, b, c, d$ are pairwise distinct. -/
theorem not_lewuzDeriv_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwuzDeriv {counterHyp a b c} (counterGoal a b c d).antecedent
      (counterGoal a b c d).succedent := by
  classical
  intro hd
  let σa : α → Formula α := fun x => if x = a then .one else .var x
  have hσa : σa a = .one := by simp [σa]
  have hσb : σa b = .var b := by simp [σa, hab.symm]
  have hσc : σa c = .var c := by simp [σa, hac.symm]
  have hσd : σa d = .var d := by simp [σa, had.symm]
  have hd1 := hd.subst σa
  rw [counterGoal_eq, counterHyp_eq] at hd1
  simp only [Set.image_singleton, Sequent.map_def, List.map_cons, List.map_nil,
    subst_var, subst_mul, subst_ldiv, subst_inter, hσa, hσb, hσc, hσd] at hd1
  let σd : α → Formula α := fun x => if x = d then .one else .var x
  have hτb : σd b = .var b := by simp [σd, hbd]
  have hτc : σd c = .var c := by simp [σd, hcd]
  have hτd : σd d = .one := by simp [σd]
  have hdSubst := hd1.subst σd
  simp only [Set.image_singleton, Sequent.map_def, List.map_cons, List.map_nil,
    subst_var, subst_one, subst_mul, subst_ldiv, subst_inter, hτb, hτc, hτd] at hdSubst
  let Hbc : Set (Sequent (Formula α)) := {⟨[], .mul (.var b) (.var c)⟩}
  have hdHbc : LEwuzDeriv Hbc [.one]
      (.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)) := by
    refine hdSubst.of_forall_hyp ?_
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    rw [hs]
    exact .ldivL (Γ := []) (Φ := []) (Δ := []) .oneR
      (.oneL (Γ := []) (Δ := []) (.hyp (Set.mem_singleton _)))
  have hNil : LEwuzDeriv Hbc []
      (.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)) := by
    simpa using LEwuzDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR hdHbc
  have hLdivOne : LEwuzDeriv Hbc [.ldiv .one .one] .one :=
    .ldivL (Γ := []) (Φ := []) (Δ := []) .oneR (.axId .one)
  have hInter : LEwuzDeriv Hbc
      [.inter (.mul (.var c) (.var b)) (.ldiv .one .one)]
      (.inter (.mul (.var c) (.var b)) .one) :=
    .interR (.interL1 (Γ := []) (Δ := []) (.axId _))
      (.interL2 (Γ := []) (Δ := []) hLdivOne)
  have hSimp : LEwuzDeriv Hbc
      [.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)]
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) :=
    LEwuzDeriv.mul_mono
      (LEwuzDeriv.mul_mono (LEwuzDeriv.one_mul_to (.var b)) hInter)
      (.axId (.var c))
  have hReduced : LEwuzDeriv Hbc []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) := by
    simpa using LEwuzDeriv.cut (Γ := []) (Φ := []) (Δ := []) hNil hSimp
  have hbcDeriv : LEwuzbcDeriv b c []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) :=
    (lewuzbcDeriv_iff_lewuzDeriv_bcMul b c).mpr hReduced
  exact not_lewuzbcCutFree_reduced_goal hbc hbcDeriv.toCutFree

/-- Non-derivability of Mikulás's sequent from $a \backslash a \to b \cdot c$ in
$\mathbf{L}^\Lambda\wedge$ when $a, b, c, d$ are pairwise distinct. -/
theorem not_lewDeriv_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwDeriv {counterHypCF a b c} (counterGoalCF a b c d).antecedent
      (counterGoalCF a b c d).succedent := by
  intro hd
  have hUz := hd.toLEwuzDeriv
  rw [Set.image_singleton, ← counterHyp_def] at hUz
  exact not_lewuzDeriv_counterexample hab hac had hbc hbd hcd hUz

/-- Theorem 4.1 (`Th:counterexample`): for pairwise distinct $a, b, c, d$, Mikulás's entailment
holds semantically over all square R-models, yet fails to be derivable in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem thm_4_1_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    SquareSemanticallyEntails {counterHypCF a b c} (counterGoalCF a b c d) ∧
    ¬ LEwuzDeriv {counterHyp a b c} (counterGoal a b c d).antecedent
      (counterGoal a b c d).succedent :=
  ⟨counterexample_squareSemanticallyEntails a b c d,
   not_lewuzDeriv_counterexample hab hac had hbc hbd hcd⟩

/-- Failure of strong completeness of $\mathbf{L}^\Lambda\wedge$ w.r.t. square R-models
whenever the variable alphabet `α` contains four pairwise distinct elements. -/
theorem not_lewIsStronglyComplete {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwIsStronglyComplete α := by
  intro hComp
  refine not_lewDeriv_counterexample hab hac had hbc hbd hcd ?_
  refine hComp {counterHypCF a b c} (counterGoalCF a b c d) ?_
  have hEnt := counterexample_squareSemanticallyEntails a b c d
  rw [squareSemanticallyEntails_iff] at hEnt
  intro ⟨W, M⟩ _ hM
  exact hEnt W M hM

/-- Failure of strong completeness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t.
non-standard square R-models whenever `α` contains four pairwise distinct elements. -/
theorem not_nonstdLEwuzIsStronglyComplete {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ NonstdLEwuzIsStronglyComplete α := by
  rw [nonstdLEwuzIsStronglyComplete_iff]
  intro hComp
  exact not_lewuzDeriv_counterexample hab hac had hbc hbd hcd
    (hComp {counterHyp a b c} (counterGoal a b c d)
      (counterexample_nonstdSemanticallyEntails a b c d))

end Papers.arxiv_2210_00654
