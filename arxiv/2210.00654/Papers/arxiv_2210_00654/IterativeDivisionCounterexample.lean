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

public import Papers.arxiv_2210_00654.IterativeDivision
public import Papers.arxiv_2210_00654.StrongCounterexample

/-!
# Strong Incompleteness for Iterative-Division Calculi

Formalizes under standard Lean axioms the failure of strong completeness asserted in Section 5
(`Rmod_unit_jour.tex` lines 848–849) of Stepan L. Kuznetsov, *Relational Models for the Lambek
Calculus with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023) for both
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$.

By embedding Mikulás's Section 4 counterexample sequents into `ItDFormula α` and
`ConstFreeItDFormula α`, reducing semantics along `ItDNonstdSquareRModel.toNonstdSquareRModel`
and `ItDSquareRModel.toSquareRModel`, proving cut elimination for the auxiliary calculus
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$, and projecting cut-free
derivations of iterative-division-free sequents into `LEwuzbcCutFree`, we prove:

- `counterexample_itDNonstdSemanticallyEntails`, `counterexample_itDSquareSemanticallyEntails`:
  Mikulás's entailment holds across all `ItDNonstdSquareRModel` and `ItDSquareRModel`.
- `LEwuzbcItDDeriv`, `LEwuzbcItDCutFree`, `LEwuzbcItDCutFree.cut`, `LEwuzbcItDDeriv.toCutFree`:
  auxiliary $bc$-calculus for iterative divisions and its cut-elimination theorem.
- `lewuzbcItDCutFree_of_map`: syntactic conservativity of cut-free
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$ over
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}bc$.
- `not_lewuzItDDeriv_counterexample`, `not_lewItDDeriv_counterexample`,
  `not_nonstdLEwuzItDIsStronglyComplete`, `not_lewItDIsStronglyComplete`: refutation of strong
  completeness for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
  $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ whenever `α` contains four distinct atoms.

## Source correspondence

- Section 5 (`Rmod_unit_jour.tex` lines 848–849): failure of strong completeness for
  $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ and
  $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ via Theorem 4.1 (`Th:counterexample`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u w

/-! ### Embeddings, Substitution, and Counterexample Sequents -/

/-- Canonical embedding of `ConstFreeFormula α` into `ConstFreeItDFormula α`. -/
def ConstFreeFormula.toConstFreeItDFormula {α : Type u} :
    ConstFreeFormula α → ConstFreeItDFormula α
  | .var a => .var a
  | .mul A B => .mul A.toConstFreeItDFormula B.toConstFreeItDFormula
  | .ldiv A B => .ldiv A.toConstFreeItDFormula B.toConstFreeItDFormula
  | .rdiv B A => .rdiv B.toConstFreeItDFormula A.toConstFreeItDFormula
  | .inter A B => .inter A.toConstFreeItDFormula B.toConstFreeItDFormula

namespace ConstFreeFormula

/-- Definitional specification of `ConstFreeFormula.toConstFreeItDFormula`. -/
theorem toConstFreeItDFormula_def {α : Type u} (F : ConstFreeFormula α) :
    F.toConstFreeItDFormula = match F with
      | .var a => .var a
      | .mul A B => .mul A.toConstFreeItDFormula B.toConstFreeItDFormula
      | .ldiv A B => .ldiv A.toConstFreeItDFormula B.toConstFreeItDFormula
      | .rdiv B A => .rdiv B.toConstFreeItDFormula A.toConstFreeItDFormula
      | .inter A B => .inter A.toConstFreeItDFormula B.toConstFreeItDFormula := by
  cases F <;> rfl

@[simp, grind =] lemma toConstFreeItDFormula_var {α : Type u} (a : α) :
    (var a).toConstFreeItDFormula = .var a := by rw [toConstFreeItDFormula_def]
@[simp, grind =] lemma toConstFreeItDFormula_mul {α : Type u} (A B : ConstFreeFormula α) :
    (mul A B).toConstFreeItDFormula = .mul A.toConstFreeItDFormula B.toConstFreeItDFormula := by
  rw [toConstFreeItDFormula_def]
@[simp, grind =] lemma toConstFreeItDFormula_ldiv {α : Type u} (A B : ConstFreeFormula α) :
    (ldiv A B).toConstFreeItDFormula = .ldiv A.toConstFreeItDFormula B.toConstFreeItDFormula := by
  rw [toConstFreeItDFormula_def]
@[simp, grind =] lemma toConstFreeItDFormula_rdiv {α : Type u} (B A : ConstFreeFormula α) :
    (rdiv B A).toConstFreeItDFormula = .rdiv B.toConstFreeItDFormula A.toConstFreeItDFormula := by
  rw [toConstFreeItDFormula_def]
@[simp, grind =] lemma toConstFreeItDFormula_inter {α : Type u} (A B : ConstFreeFormula α) :
    (inter A B).toConstFreeItDFormula =
      .inter A.toConstFreeItDFormula B.toConstFreeItDFormula := by
  rw [toConstFreeItDFormula_def]

/-- Compatibility of `toConstFreeItDFormula` with embeddings into `ItDFormula α`. -/
theorem toItDFormula_toConstFreeItDFormula {α : Type u} (F : ConstFreeFormula α) :
    F.toConstFreeItDFormula.toItDFormula = F.toFormula.toItDFormula := by
  induction F <;> simp [*]

end ConstFreeFormula

/-- Simultaneous variable substitution on `ItDFormula α`. -/
def ItDFormula.subst {α : Type u} (σ : α → ItDFormula α) : ItDFormula α → ItDFormula α
  | .var a => σ a | .zero => .zero | .one => .one
  | .mul A B => .mul (A.subst σ) (B.subst σ)
  | .ldiv A B => .ldiv (A.subst σ) (B.subst σ)
  | .rdiv B A => .rdiv (B.subst σ) (A.subst σ)
  | .inter A B => .inter (A.subst σ) (B.subst σ)
  | .iterLdiv A B => .iterLdiv (A.subst σ) (B.subst σ)
  | .iterRdiv B A => .iterRdiv (B.subst σ) (A.subst σ)

namespace ItDFormula

/-- Definitional specification of `ItDFormula.subst`. -/
theorem subst_def {α : Type u} (σ : α → ItDFormula α) (F : ItDFormula α) :
    F.subst σ = match F with
      | .var a => σ a | .zero => .zero | .one => .one
      | .mul A B => .mul (A.subst σ) (B.subst σ)
      | .ldiv A B => .ldiv (A.subst σ) (B.subst σ)
      | .rdiv B A => .rdiv (B.subst σ) (A.subst σ)
      | .inter A B => .inter (A.subst σ) (B.subst σ)
      | .iterLdiv A B => .iterLdiv (A.subst σ) (B.subst σ)
      | .iterRdiv B A => .iterRdiv (B.subst σ) (A.subst σ) := by cases F <;> rfl

@[simp] lemma subst_var {α : Type u} (σ : α → ItDFormula α) (a : α) :
    (var a).subst σ = σ a := by rw [subst_def]
@[simp] lemma subst_zero {α : Type u} (σ : α → ItDFormula α) :
    (zero : ItDFormula α).subst σ = .zero := by rw [subst_def]
@[simp] lemma subst_one {α : Type u} (σ : α → ItDFormula α) :
    (one : ItDFormula α).subst σ = .one := by rw [subst_def]
@[simp] lemma subst_mul {α : Type u} (σ : α → ItDFormula α) (A B : ItDFormula α) :
    (mul A B).subst σ = .mul (A.subst σ) (B.subst σ) := by rw [subst_def]
@[simp] lemma subst_ldiv {α : Type u} (σ : α → ItDFormula α) (A B : ItDFormula α) :
    (ldiv A B).subst σ = .ldiv (A.subst σ) (B.subst σ) := by rw [subst_def]
@[simp] lemma subst_rdiv {α : Type u} (σ : α → ItDFormula α) (B A : ItDFormula α) :
    (rdiv B A).subst σ = .rdiv (B.subst σ) (A.subst σ) := by rw [subst_def]
@[simp] lemma subst_inter {α : Type u} (σ : α → ItDFormula α) (A B : ItDFormula α) :
    (inter A B).subst σ = .inter (A.subst σ) (B.subst σ) := by rw [subst_def]
@[simp] lemma subst_iterLdiv {α : Type u} (σ : α → ItDFormula α) (A B : ItDFormula α) :
    (iterLdiv A B).subst σ = .iterLdiv (A.subst σ) (B.subst σ) := by rw [subst_def]
@[simp] lemma subst_iterRdiv {α : Type u} (σ : α → ItDFormula α) (B A : ItDFormula α) :
    (iterRdiv B A).subst σ = .iterRdiv (B.subst σ) (A.subst σ) := by rw [subst_def]

end ItDFormula

namespace LEwuzItDDeriv

/-- Substitution invariance of `LEwuzItDDeriv`. -/
theorem subst {α : Type u} {H : Set (Sequent (ItDFormula α))} {Φ : List (ItDFormula α)}
    {B : ItDFormula α} (σ : α → ItDFormula α) (hd : LEwuzItDDeriv H Φ B) :
    LEwuzItDDeriv (Sequent.map (ItDFormula.subst σ) '' H) (Φ.map (ItDFormula.subst σ))
      (B.subst σ) := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId (A.subst σ)
  | cut _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_ldiv] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR (by simpa using ih)
  | mulL _ ih =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_mul] at ih ⊢; exact .mulL ih
  | rdivL _ _ i₁ i₂ =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_rdiv] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR (by simpa [List.map_append] using ih)
  | mulR _ _ i₁ i₂ => simpa [List.map_append] using LEwuzItDDeriv.mulR i₁ i₂
  | interL1 _ ih =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_inter] at ih ⊢; exact .interL1 ih
  | interL2 _ ih =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_inter] at ih ⊢; exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => simpa [List.map_append, List.map_cons] using LEwuzItDDeriv.zeroL
  | oneL _ ih =>
    simp only [List.map_append, List.map_cons, ItDFormula.subst_one] at ih ⊢; exact .oneL ih
  | oneR => exact .oneR
  | iterLdivL Φs _ _ i₁ i₂ =>
    let Φs' := Φs.map (List.map (ItDFormula.subst σ))
    simp only [List.map_append, List.map_cons, ItDFormula.subst_iterLdiv] at i₂ ⊢
    rw [show Φs.flatten.map (ItDFormula.subst σ) = Φs'.flatten by simp [Φs', List.map_flatten]]
    exact .iterLdivL Φs' (fun i => by simpa [Φs'] using i₁ ⟨i.val, by simpa [Φs'] using i.isLt⟩)
      i₂
  | iterLdivR _ ih =>
    simpa using LEwuzItDDeriv.iterLdivR fun n => by
      simpa [List.map_append, List.map_replicate] using ih n
  | iterRdivL Φs _ _ i₁ i₂ =>
    let Φs' := Φs.map (List.map (ItDFormula.subst σ))
    simp only [List.map_append, List.map_cons, ItDFormula.subst_iterRdiv] at i₂ ⊢
    rw [show Φs.flatten.map (ItDFormula.subst σ) = Φs'.flatten by simp [Φs', List.map_flatten]]
    exact .iterRdivL Φs' (fun i => by simpa [Φs'] using i₁ ⟨i.val, by simpa [Φs'] using i.isLt⟩)
      i₂
  | iterRdivR _ ih =>
    simpa using LEwuzItDDeriv.iterRdivR fun n => by
      simpa [List.map_append, List.map_replicate] using ih n

/-- Replacing hypotheses by derivable sequents in `LEwuzItDDeriv`. -/
theorem of_forall_hyp {α : Type u} {H H' : Set (Sequent (ItDFormula α))}
    (hH : ∀ s ∈ H, LEwuzItDDeriv H' s.antecedent s.succedent)
    {Φ : List (ItDFormula α)} {B : ItDFormula α} (hd : LEwuzItDDeriv H Φ B) :
    LEwuzItDDeriv H' Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs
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
  | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂
  | iterLdivR _ ih => exact .iterLdivR ih
  | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂
  | iterRdivR _ ih => exact .iterRdivR ih

end LEwuzItDDeriv

/-- Reduct of a constant-free iterative-division square R-model to a `SquareRModel`. -/
def ItDSquareRModel.toSquareRModel {α : Type u} {W : Type w} (M : ItDSquareRModel α W) :
    SquareRModel α W where
  nonempty := M.nonempty
  val A := M.val A.toConstFreeItDFormula
  val_mul A B := by simp [M.val_mul]
  val_ldiv A B := by simp [M.val_ldiv]
  val_rdiv B A := by simp [M.val_rdiv]
  val_inter A B := by simp [M.val_inter]

@[simp, grind =] lemma ItDSquareRModel.toSquareRModel_val {α : Type u} {W : Type w}
    (M : ItDSquareRModel α W) (A : ConstFreeFormula α) :
    M.toSquareRModel.val A = M.val A.toConstFreeItDFormula := by
  rw [ItDSquareRModel.toSquareRModel]

lemma ItDSquareRModel.satisfiesSequent_toSquareRModel_iff {α : Type u} {W : Type w}
    (M : ItDSquareRModel α W) (s : Sequent (ConstFreeFormula α)) :
    M.toSquareRModel.SatisfiesSequent s ↔
      M.SatisfiesSequent (s.map ConstFreeFormula.toConstFreeItDFormula) := by
  simp only [SquareRModel.satisfiesSequent_iff, ItDSquareRModel.satisfiesSequent_iff,
    Sequent.map_antecedent, Sequent.map_succedent, evalAntecedentSquare_map]
  have hFun : M.toSquareRModel.val = M.val ∘ ConstFreeFormula.toConstFreeItDFormula :=
    funext fun A => M.toSquareRModel_val A
  rw [hFun]; rfl

/-- Counterexample hypothesis sequent $a \backslash a \to b \cdot c$ in `ItDFormula α`. -/
def counterHypItD {α : Type u} (a b c : α) : Sequent (ItDFormula α) :=
  (counterHyp a b c).map Formula.toItDFormula

theorem counterHypItD_def {α : Type u} (a b c : α) :
    counterHypItD a b c = (counterHyp a b c).map Formula.toItDFormula := by rw [counterHypItD]

theorem counterHypItD_eq {α : Type u} (a b c : α) :
    counterHypItD a b c = ⟨[.ldiv (.var a) (.var a)], .mul (.var b) (.var c)⟩ := by
  rw [counterHypItD_def, counterHyp_eq]; simp [Sequent.map_def]

/-- Counterexample goal sequent in `ItDFormula α`. -/
def counterGoalItD {α : Type u} (a b c d : α) : Sequent (ItDFormula α) :=
  (counterGoal a b c d).map Formula.toItDFormula

theorem counterGoalItD_def {α : Type u} (a b c d : α) :
    counterGoalItD a b c d = (counterGoal a b c d).map Formula.toItDFormula := by
  rw [counterGoalItD]

theorem counterGoalItD_eq {α : Type u} (a b c d : α) :
    counterGoalItD a b c d =
      ⟨[.var d],
        .mul (.mul (.mul (.var d) (.var b))
          (.inter (.mul (.var c) (.var b)) (.ldiv (.var a) (.var a)))) (.var c)⟩ := by
  rw [counterGoalItD_def, counterGoal_eq]; simp [Sequent.map_def]

/-- Constant-free counterexample hypothesis sequent in `ConstFreeItDFormula α`. -/
def counterHypCFItD {α : Type u} (a b c : α) : Sequent (ConstFreeItDFormula α) :=
  (counterHypCF a b c).map ConstFreeFormula.toConstFreeItDFormula

theorem counterHypCFItD_def {α : Type u} (a b c : α) :
    counterHypCFItD a b c = (counterHypCF a b c).map ConstFreeFormula.toConstFreeItDFormula := by
  rw [counterHypCFItD]

theorem counterHypCFItD_map_toItDFormula {α : Type u} (a b c : α) :
    (counterHypCFItD a b c).map ConstFreeItDFormula.toItDFormula = counterHypItD a b c := by
  rw [counterHypCFItD_def, counterHypItD_def, counterHyp_def]
  simp [Sequent.map_def, counterHypCF_def]

/-- Constant-free counterexample goal sequent in `ConstFreeItDFormula α`. -/
def counterGoalCFItD {α : Type u} (a b c d : α) : Sequent (ConstFreeItDFormula α) :=
  (counterGoalCF a b c d).map ConstFreeFormula.toConstFreeItDFormula

theorem counterGoalCFItD_def {α : Type u} (a b c d : α) :
    counterGoalCFItD a b c d =
      (counterGoalCF a b c d).map ConstFreeFormula.toConstFreeItDFormula := by
  rw [counterGoalCFItD]

theorem counterGoalCFItD_map_toItDFormula {α : Type u} (a b c d : α) :
    (counterGoalCFItD a b c d).map ConstFreeItDFormula.toItDFormula = counterGoalItD a b c d := by
  rw [counterGoalCFItD_def, counterGoalItD_def, counterGoal_def]
  simp [Sequent.map_def, counterGoalCF_def]

/-- Semantic validity of Mikulás's entailment in all `ItDNonstdSquareRModel`. -/
theorem counterexample_itDNonstd_satisfied {α : Type u} {W : Type w}
    (M : ItDNonstdSquareRModel α W) (a b c d : α) :
    M.SatisfiesSequent (counterHypItD a b c) → M.SatisfiesSequent (counterGoalItD a b c d) := by
  rw [counterHypItD_def, counterGoalItD_def,
    ← ItDNonstdSquareRModel.satisfiesSequent_toNonstdSquareRModel_iff,
    ← ItDNonstdSquareRModel.satisfiesSequent_toNonstdSquareRModel_iff]
  exact counterexample_nonstd_satisfied M.toNonstdSquareRModel a b c d

/-- Semantic entailment `{counterHypItD a b c} ⊨ counterGoalItD a b c d` over all
`ItDNonstdSquareRModel`. -/
theorem counterexample_itDNonstdSemanticallyEntails {α : Type u} (a b c d : α) :
    ItDNonstdSemanticallyEntails {counterHypItD a b c} (counterGoalItD a b c d) := by
  rw [itDNonstdSemanticallyEntails_iff]
  intro W M hM
  exact counterexample_itDNonstd_satisfied M a b c d (hM _ (Set.mem_singleton _))

/-- Semantic validity of Mikulás's entailment in all `ItDSquareRModel`. -/
theorem counterexample_itDSquare_satisfied {α : Type u} {W : Type w}
    (M : ItDSquareRModel α W) (a b c d : α) :
    M.SatisfiesSequent (counterHypCFItD a b c) →
      M.SatisfiesSequent (counterGoalCFItD a b c d) := by
  rw [counterHypCFItD_def, counterGoalCFItD_def,
    ← ItDSquareRModel.satisfiesSequent_toSquareRModel_iff,
    ← ItDSquareRModel.satisfiesSequent_toSquareRModel_iff]
  exact counterexample_square_satisfied M.toSquareRModel a b c d

/-- Semantic entailment `{counterHypCFItD a b c} ⊨ counterGoalCFItD a b c d` over all
`ItDSquareRModel`. -/
theorem counterexample_itDSquareSemanticallyEntails {α : Type u} (a b c d : α) :
    ItDSquareSemanticallyEntails {counterHypCFItD a b c} (counterGoalCFItD a b c d) := by
  rw [itDSquareSemanticallyEntails_iff]
  intro W M hM
  exact counterexample_itDSquare_satisfied M a b c d (hM _ (Set.mem_singleton _))

/-! ### Auxiliary Calculus $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$ and
Cut Elimination -/

/-- Auxiliary infinitary calculus
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$. -/
inductive LEwuzbcItDDeriv {α : Type u} (b c : α) : List (ItDFormula α) → ItDFormula α → Prop where
  | axId (A : ItDFormula α) : LEwuzbcItDDeriv b c [A] A
  | cut {Γ Φ Δ : List (ItDFormula α)} {A C : ItDFormula α} :
      LEwuzbcItDDeriv b c Φ A → LEwuzbcItDDeriv b c (Γ ++ A :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDDeriv b c Φ A → LEwuzbcItDDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ Φ ++ ItDFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDDeriv b c (A :: Φ) B → LEwuzbcItDDeriv b c Φ (ItDFormula.ldiv A B)
  | mulL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ A :: B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDDeriv b c Φ A → LEwuzbcItDDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDDeriv b c (Φ ++ [A]) B → LEwuzbcItDDeriv b c Φ (ItDFormula.rdiv B A)
  | mulR {Φ Δ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDDeriv b c Φ A → LEwuzbcItDDeriv b c Δ B →
      LEwuzbcItDDeriv b c (Φ ++ Δ) (ItDFormula.mul A B)
  | interL1 {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ A :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.inter A B :: Δ) C
  | interR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDDeriv b c Φ A → LEwuzbcItDDeriv b c Φ B →
      LEwuzbcItDDeriv b c Φ (ItDFormula.inter A B)
  | zeroL {Γ Δ : List (ItDFormula α)} {C : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.zero :: Δ) C
  | oneL {Γ Δ : List (ItDFormula α)} {C : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ Δ) C → LEwuzbcItDDeriv b c (Γ ++ ItDFormula.one :: Δ) C
  | oneR : LEwuzbcItDDeriv b c [] ItDFormula.one
  | iterLdivL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α}
      (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzbcItDDeriv b c Φs[i] A) →
      LEwuzbcItDDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ Φs.flatten ++ ItDFormula.iterLdiv A B :: Δ) C
  | iterLdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      (∀ n : ℕ, LEwuzbcItDDeriv b c (List.replicate n A ++ Φ) B) →
      LEwuzbcItDDeriv b c Φ (ItDFormula.iterLdiv A B)
  | iterRdivL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α}
      (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzbcItDDeriv b c Φs[i] A) →
      LEwuzbcItDDeriv b c (Γ ++ B :: Δ) C →
      LEwuzbcItDDeriv b c (Γ ++ ItDFormula.iterRdiv B A :: Φs.flatten ++ Δ) C
  | iterRdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      (∀ n : ℕ, LEwuzbcItDDeriv b c (Φ ++ List.replicate n A) B) →
      LEwuzbcItDDeriv b c Φ (ItDFormula.iterRdiv B A)
  | bc {Γ Δ : List (ItDFormula α)} {F : ItDFormula α} :
      LEwuzbcItDDeriv b c (Γ ++ .var b :: .var c :: Δ) F → LEwuzbcItDDeriv b c (Γ ++ Δ) F

/-- Cut-free fragment of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$. -/
inductive LEwuzbcItDCutFree {α : Type u} (b c : α) :
    List (ItDFormula α) → ItDFormula α → Prop where
  | axId (A : ItDFormula α) : LEwuzbcItDCutFree b c [A] A
  | ldivL {Γ Φ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDCutFree b c Φ A → LEwuzbcItDCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ Φ ++ ItDFormula.ldiv A B :: Δ) C
  | ldivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDCutFree b c (A :: Φ) B → LEwuzbcItDCutFree b c Φ (ItDFormula.ldiv A B)
  | mulL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ A :: B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDCutFree b c Φ A → LEwuzbcItDCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDCutFree b c (Φ ++ [A]) B → LEwuzbcItDCutFree b c Φ (ItDFormula.rdiv B A)
  | mulR {Φ Δ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDCutFree b c Φ A → LEwuzbcItDCutFree b c Δ B →
      LEwuzbcItDCutFree b c (Φ ++ Δ) (ItDFormula.mul A B)
  | interL1 {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ A :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.inter A B :: Δ) C
  | interR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      LEwuzbcItDCutFree b c Φ A → LEwuzbcItDCutFree b c Φ B →
      LEwuzbcItDCutFree b c Φ (ItDFormula.inter A B)
  | zeroL {Γ Δ : List (ItDFormula α)} {C : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.zero :: Δ) C
  | oneL {Γ Δ : List (ItDFormula α)} {C : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ Δ) C → LEwuzbcItDCutFree b c (Γ ++ ItDFormula.one :: Δ) C
  | oneR : LEwuzbcItDCutFree b c [] ItDFormula.one
  | iterLdivL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α}
      (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzbcItDCutFree b c Φs[i] A) →
      LEwuzbcItDCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ Φs.flatten ++ ItDFormula.iterLdiv A B :: Δ) C
  | iterLdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      (∀ n : ℕ, LEwuzbcItDCutFree b c (List.replicate n A ++ Φ) B) →
      LEwuzbcItDCutFree b c Φ (ItDFormula.iterLdiv A B)
  | iterRdivL {Γ Δ : List (ItDFormula α)} {A B C : ItDFormula α}
      (Φs : List (List (ItDFormula α))) :
      (∀ i : Fin Φs.length, LEwuzbcItDCutFree b c Φs[i] A) →
      LEwuzbcItDCutFree b c (Γ ++ B :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ ItDFormula.iterRdiv B A :: Φs.flatten ++ Δ) C
  | iterRdivR {Φ : List (ItDFormula α)} {A B : ItDFormula α} :
      (∀ n : ℕ, LEwuzbcItDCutFree b c (Φ ++ List.replicate n A) B) →
      LEwuzbcItDCutFree b c Φ (ItDFormula.iterRdiv B A)
  | bc {Γ Δ : List (ItDFormula α)} {F : ItDFormula α} :
      LEwuzbcItDCutFree b c (Γ ++ .var b :: .var c :: Δ) F → LEwuzbcItDCutFree b c (Γ ++ Δ) F

/-- Embedding of `LEwuzbcItDCutFree` into `LEwuzbcItDDeriv`. -/
theorem LEwuzbcItDCutFree.toLEwuzbcItDDeriv {α : Type u} {b c : α} {Φ : List (ItDFormula α)}
    {B : ItDFormula α} (hd : LEwuzbcItDCutFree b c Φ B) : LEwuzbcItDDeriv b c Φ B := by
  induction hd with
  | axId A => exact .axId A | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | interR _ _ i₁ i₂ => exact .interR i₁ i₂
  | zeroL => exact .zeroL | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂ | iterLdivR _ ih => exact .iterLdivR ih
  | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂ | iterRdivR _ ih => exact .iterRdivR ih
  | bc _ ih => exact .bc ih

/-- Equivalence between `LEwuzbcItDDeriv b c` and `LEwuzItDDeriv` from hypothesis
$\Lambda \to b \cdot c$. -/
theorem lewuzbcItDDeriv_iff_lewuzItDDeriv_bcMul {α : Type u} (b c : α)
    {Φ : List (ItDFormula α)} {F : ItDFormula α} :
    LEwuzbcItDDeriv b c Φ F ↔ LEwuzItDDeriv {⟨[], .mul (.var b) (.var c)⟩} Φ F := by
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
    | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂
    | iterLdivR _ ih => exact .iterLdivR ih
    | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂
    | iterRdivR _ ih => exact .iterRdivR ih
    | @bc Γ Δ _ _ ih =>
      simpa using LEwuzItDDeriv.cut (Γ := Γ) (Φ := []) (Δ := Δ)
        (.hyp (Set.mem_singleton _)) (.mulL ih)
  · intro hd
    induction hd with
    | @hyp s hs =>
      rw [Set.mem_singleton_iff] at hs; rw [hs]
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
    | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂
    | iterLdivR _ ih => exact .iterLdivR ih
    | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂
    | iterRdivR _ ih => exact .iterRdivR ih

private theorem append_cons_eq_append_cons {α : Type*}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List α} {a b : α} (h : Γ₁ ++ a :: Δ₁ = Γ₂ ++ b :: Δ₂) :
    (∃ M, Γ₂ = Γ₁ ++ a :: M ∧ Δ₁ = M ++ b :: Δ₂) ∨
    (Γ₁ = Γ₂ ∧ a = b ∧ Δ₁ = Δ₂) ∨
    (∃ M, Γ₁ = Γ₂ ++ b :: M ∧ Δ₂ = M ++ a :: Δ₁) := by
  rcases List.append_eq_append_iff.mp h with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
  · cases M with
    | nil => simp only [List.nil_append, List.cons.injEq] at hΔ; exact Or.inr (Or.inl ⟨by simp, hΔ⟩)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ; exact Or.inl ⟨_, by simp [hΔ.1], hΔ.2⟩
  · cases M with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΔ
      exact Or.inr (Or.inl ⟨by simp, hΔ.1.symm, hΔ.2.symm⟩)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ
      exact Or.inr (Or.inr ⟨_, by simp [hΔ.1], hΔ.2⟩)

private theorem append_eq_append_cons {α : Type*} {Φ Δ Γ Δ' : List α} {a : α}
    (h : Φ ++ Δ = Γ ++ a :: Δ') :
    (∃ M, Γ = Φ ++ M ∧ Δ = M ++ a :: Δ') ∨ (∃ M, Φ = Γ ++ a :: M ∧ Δ' = M ++ Δ) := by
  rcases List.append_eq_append_iff.mp h with ⟨M, rfl, hΔ⟩ | ⟨M, rfl, hΔ⟩
  · exact Or.inl ⟨M, rfl, hΔ⟩
  · cases M with
    | nil => exact Or.inl ⟨[], by simp, by simpa using hΔ.symm⟩
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hΔ; exact Or.inr ⟨_, by simp [hΔ.1], hΔ.2⟩

private theorem exists_flatten_split {β : Type*} {Φs : List (List β)} {L₀ R₀ : List β} {a : β}
    (h : Φs.flatten = L₀ ++ a :: R₀) :
    ∃ (Φs₁ : List (List β)) (P : List β) (Φs₂ : List (List β)) (L R : List β),
      Φs = Φs₁ ++ P :: Φs₂ ∧ P = L ++ a :: R ∧ L₀ = Φs₁.flatten ++ L ∧ R₀ = R ++ Φs₂.flatten := by
  induction Φs generalizing L₀ with
  | nil => simp at h
  | cons P₀ Φs' ih =>
    rw [List.flatten_cons] at h
    rcases append_eq_append_cons h with ⟨M, rfl, hRest⟩ | ⟨M, hP₀, hRest⟩
    · obtain ⟨Φs₁, P, Φs₂, L, R, rfl, hP, rfl, rfl⟩ := ih hRest
      exact ⟨P₀ :: Φs₁, P, Φs₂, L, R, rfl, hP, by simp [List.append_assoc], rfl⟩
    · exact ⟨[], P₀, Φs', L₀, M, rfl, hP₀, rfl, hRest⟩

private lemma forall_fin_iff_forall_mem {β : Type*} {Q : List β → Prop} (L : List (List β)) :
    (∀ i : Fin L.length, Q L[i]) ↔ ∀ x ∈ L, Q x :=
  ⟨fun h _ hx => let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx; he ▸ h ⟨i, hi⟩,
   fun h i => h L[i] (List.getElem_mem i.isLt)⟩

private theorem exists_append_cons_of_map_eq {α β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} {a : β} (h : Γ ++ a :: Δ = Φ.map f) :
    ∃ Φ₁ : List α, ∃ x : α, ∃ Φ₂ : List α,
      Φ = Φ₁ ++ x :: Φ₂ ∧ Γ = Φ₁.map f ∧ a = f x ∧ Δ = Φ₂.map f := by
  obtain ⟨Φ₁, Ψ, rfl, hΓ, hΨ⟩ := List.map_eq_append_iff.mp h.symm
  cases Ψ with | nil => simp at hΨ | cons x Φ₂ =>
    simp only [List.map_cons, List.cons.injEq] at hΨ
    exact ⟨Φ₁, x, Φ₂, rfl, hΓ.symm, hΨ.1.symm, hΨ.2.symm⟩

private lemma bc_multi_cut_iter {α : Type u} {b c : α} {X Y : ItDFormula α}
    (ihX : ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α},
      LEwuzbcItDCutFree b c Φ X → LEwuzbcItDCutFree b c (Γ ++ X :: Δ) C →
      LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C)
    (Φs : List (List (ItDFormula α))) (hΦs : ∀ Q ∈ Φs, LEwuzbcItDCutFree b c Q X) :
    ∀ {Ψ₁ Ψ₂ : List (ItDFormula α)},
      LEwuzbcItDCutFree b c (Ψ₁ ++ List.replicate Φs.length X ++ Ψ₂) Y →
      LEwuzbcItDCutFree b c (Ψ₁ ++ Φs.flatten ++ Ψ₂) Y := by
  induction Φs with
  | nil => intro Ψ₁ Ψ₂ hBase; simpa using hBase
  | cons P Φs' ih =>
    intro Ψ₁ Ψ₂ hBase
    have hBase' : LEwuzbcItDCutFree b c (Ψ₁ ++ X :: (List.replicate Φs'.length X ++ Ψ₂)) Y := by
      simpa [List.length_cons, List.replicate_succ, List.append_assoc] using hBase
    have hStep : LEwuzbcItDCutFree b c ((Ψ₁ ++ P) ++ List.replicate Φs'.length X ++ Ψ₂) Y := by
      simpa [List.append_assoc] using ihX (hΦs P List.mem_cons_self) hBase'
    simpa [List.flatten_cons, List.append_assoc] using
      ih (fun Q hQ => hΦs Q (List.mem_cons_of_mem P hQ)) hStep

private lemma bc_cut_iter_premises {α : Type u} {b c : α} {A X : ItDFormula α}
    {Φ M' M : List (ItDFormula α)} (Φs : List (List (ItDFormula α)))
    (h₁ : ∀ i : Fin Φs.length, LEwuzbcItDCutFree b c Φs[i] X)
    (ih₁ : ∀ (i : Fin Φs.length) {Γ Δ : List (ItDFormula α)},
      Φs[i] = Γ ++ A :: Δ → LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) X)
    (hSplit : Φs.flatten = M' ++ A :: M) :
    ∃ Φs' : List (List (ItDFormula α)),
      Φs'.flatten = M' ++ Φ ++ M ∧ ∀ i : Fin Φs'.length, LEwuzbcItDCutFree b c Φs'[i] X := by
  obtain ⟨Φs₁, P, Φs₂, L, R, hEq, hP, hM', hM⟩ := exists_flatten_split hSplit
  refine ⟨Φs₁ ++ (L ++ Φ ++ R) :: Φs₂, by simp [hM', hM, List.append_assoc], ?_⟩
  refine (forall_fin_iff_forall_mem
    (Q := fun Q => LEwuzbcItDCutFree b c Q X) _).mpr fun Q hQ => ?_
  simp only [List.mem_append, List.mem_cons] at hQ
  rcases hQ with hQ | rfl | hQ
  · exact (forall_fin_iff_forall_mem
      (Q := fun Q => LEwuzbcItDCutFree b c Q X) Φs).mp h₁ Q (hEq ▸ by simp [hQ])
  · exact ih₁ ⟨Φs₁.length, by rw [hEq]; simp⟩ (by rw [← hP]; simp [hEq])
  · exact (forall_fin_iff_forall_mem
      (Q := fun Q => LEwuzbcItDCutFree b c Q X) Φs).mp h₁ Q (hEq ▸ by simp [hQ])

private inductive BcRightCase {α : Type u} (b c : α) (Φ : List (ItDFormula α)) :
    ItDFormula α → Prop where
  | one : Φ = [] → BcRightCase b c Φ .one
  | mul {X Y} (Φ₁ Φ₂) : Φ = Φ₁ ++ Φ₂ → LEwuzbcItDCutFree b c Φ₁ X →
      LEwuzbcItDCutFree b c Φ₂ Y → BcRightCase b c Φ (.mul X Y)
  | ldiv {X Y} : LEwuzbcItDCutFree b c (X :: Φ) Y → BcRightCase b c Φ (.ldiv X Y)
  | rdiv {Y X} : LEwuzbcItDCutFree b c (Φ ++ [X]) Y → BcRightCase b c Φ (.rdiv Y X)
  | inter {X Y} : LEwuzbcItDCutFree b c Φ X → LEwuzbcItDCutFree b c Φ Y →
      BcRightCase b c Φ (.inter X Y)
  | iterLdiv {X Y} : (∀ n : ℕ, LEwuzbcItDCutFree b c (List.replicate n X ++ Φ) Y) →
      BcRightCase b c Φ (.iterLdiv X Y)
  | iterRdiv {Y X} : (∀ n : ℕ, LEwuzbcItDCutFree b c (Φ ++ List.replicate n X) Y) →
      BcRightCase b c Φ (.iterRdiv Y X)

private lemma bc_cut_left_nonprinc {α : Type u} {b c : α} {Φ ins₁ : List (ItDFormula α)}
    {x A C : ItDFormula α} {Γ₂ Δ₂ Γ Δ : List (ItDFormula α)}
    (ih : ∀ {Γ' Δ' : List (ItDFormula α)},
      Γ₂ ++ ins₁ ++ Δ₂ = Γ' ++ A :: Δ' → LEwuzbcItDCutFree b c (Γ' ++ Φ ++ Δ') C)
    (hrule : ∀ {Γ' Δ' : List (ItDFormula α)},
      LEwuzbcItDCutFree b c (Γ' ++ ins₁ ++ Δ') C → LEwuzbcItDCutFree b c (Γ' ++ x :: Δ') C)
    (hPrinc : x = A → LEwuzbcItDCutFree b c (Γ₂ ++ Φ ++ Δ₂) C)
    (hΨ : Γ₂ ++ x :: Δ₂ = Γ ++ A :: Δ) : LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C := by
  rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
  · have h' := ih (Γ' := Γ₂ ++ ins₁ ++ M) (Δ' := Δ) (by simp [List.append_assoc])
    simpa [List.append_assoc] using hrule (Γ' := Γ₂) (Δ' := M ++ Φ ++ Δ)
      (by simpa [List.append_assoc] using h')
  · exact hPrinc hEq
  · have h' := ih (Γ' := Γ) (Δ' := M ++ ins₁ ++ Δ₂) (by simp [List.append_assoc])
    simpa [List.append_assoc] using hrule (Γ' := Γ ++ Φ ++ M) (Δ' := Δ₂)
      (by simpa [List.append_assoc] using h')

private lemma itDSize_mul {α : Type u} (A B : ItDFormula α) :
    (ItDFormula.mul A B).size = A.size + B.size + 1 := by rw [ItDFormula.size_def]
private lemma itDSize_ldiv {α : Type u} (A B : ItDFormula α) :
    (ItDFormula.ldiv A B).size = A.size + B.size + 1 := by rw [ItDFormula.size_def]
private lemma itDSize_rdiv {α : Type u} (B A : ItDFormula α) :
    (ItDFormula.rdiv B A).size = B.size + A.size + 1 := by rw [ItDFormula.size_def]
private lemma itDSize_inter {α : Type u} (A B : ItDFormula α) :
    (ItDFormula.inter A B).size = A.size + B.size + 1 := by rw [ItDFormula.size_def]
private lemma itDSize_iterLdiv {α : Type u} (A B : ItDFormula α) :
    (ItDFormula.iterLdiv A B).size = A.size + B.size + 1 := by rw [ItDFormula.size_def]
private lemma itDSize_iterRdiv {α : Type u} (B A : ItDFormula α) :
    (ItDFormula.iterRdiv B A).size = B.size + A.size + 1 := by rw [ItDFormula.size_def]

open LEwuzbcItDCutFree in
private lemma bc_cut_right {α : Type u} {b c : α} {A : ItDFormula α}
    (ihSize : ∀ {A' : ItDFormula α}, A'.size < A.size →
      ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α},
        LEwuzbcItDCutFree b c Φ A' → LEwuzbcItDCutFree b c (Γ ++ A' :: Δ) C →
        LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C)
    {Φ : List (ItDFormula α)} (d₁ : LEwuzbcItDCutFree b c Φ A) (hRight : BcRightCase b c Φ A)
    {Ψ : List (ItDFormula α)} {C : ItDFormula α} (d₂ : LEwuzbcItDCutFree b c Ψ C) :
    ∀ {Γ Δ : List (ItDFormula α)}, Ψ = Γ ++ A :: Δ → LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C := by
  induction d₂ with
  | axId _ => intro Γ Δ hΨ; cases Γ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hΨ; rcases hΨ with ⟨rfl, rfl⟩
      simpa using d₁
    | cons _ _ => simp at hΨ
  | @ldivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ihb (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using ldivL d₂a (by simpa [List.append_assoc] using h')
    · subst hEq; rcases hRight with _ | _ | ⟨d₁'⟩
      have hMid : LEwuzbcItDCutFree b c (Φ₂ ++ Φ) Y := by
        simpa using ihSize (by rw [itDSize_ldiv]; omega) d₂a (Γ := []) (Δ := Φ)
          (by simpa using d₁')
      simpa [← hΓ, List.append_assoc] using ihSize (by rw [itDSize_ldiv]; omega) hMid d₂b
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · simpa [List.append_assoc] using
          ldivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M') (Δ := M) rfl) d₂b
      · have h' := ihb (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          ldivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) d₂a (by simpa [List.append_assoc] using h')
  | ldivR _ ih => intro Γ Δ hΨ; exact .ldivR (ih (Γ := _ :: Γ) (Δ := Δ) (by simp [hΨ]))
  | @mulL Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine bc_cut_left_nonprinc (ins₁ := [X, Y])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => mulL (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | ⟨_, Φ₂, rfl, d₁a, d₁b⟩
    have h1 := ihSize (by rw [itDSize_mul]; omega) d₁b (Γ := Γ₂ ++ [X]) (Δ := Δ₂)
      (by simpa [List.append_assoc] using d₂')
    simpa [List.append_assoc] using ihSize (by rw [itDSize_mul]; omega) d₁a (Γ := Γ₂)
      (Δ := Φ₂ ++ Δ₂) (by simpa [List.append_assoc] using h1)
  | @rdivL Γ₂ Φ₂ Δ₂ X Y C d₂a d₂b iha ihb =>
    intro Γ Δ hΨ; rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', rfl, rfl⟩
      · have h' := ihb (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          rdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) d₂a (by simpa [List.append_assoc] using h')
      · simpa [List.append_assoc] using
          rdivL (Γ := Γ₂) (Δ := Δ₂) (iha (Γ := M) (Δ := M') rfl) d₂b
    · subst hEq; rcases hRight with _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzbcItDCutFree b c (Φ ++ Φ₂) Y := by
        simpa [List.append_assoc] using ihSize (by rw [itDSize_rdiv]; omega) d₂a (Γ := Φ) (Δ := [])
          (by simpa using d₁')
      simpa [List.append_assoc] using ihSize (by rw [itDSize_rdiv]; omega) hMid d₂b
    · have h' := ihb (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        rdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) d₂a (by simpa [List.append_assoc] using h')
  | @rdivR _ X _ _ ih =>
    intro Γ Δ hΨ; have h' := ih (Γ := Γ) (Δ := Δ ++ [X]) (by simp [hΨ, List.append_assoc])
    exact .rdivR (by simpa [List.append_assoc] using h')
  | @mulR Φ₂ Δ₂ X Y d₂a d₂b iha ihb =>
    intro Γ Δ hΨ; rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using mulR d₂a (ihb (Γ := M) (Δ := Δ) rfl)
    · simpa [List.append_assoc] using mulR (iha (Γ := Γ) (Δ := M) rfl) d₂b
  | @interL1 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine bc_cut_left_nonprinc (ins₁ := [X])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => interL1 (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | _ | _ | _ | ⟨d₁a, _⟩
    exact ihSize (by rw [itDSize_inter]; omega) d₁a d₂'
  | @interL2 Γ₂ Δ₂ X Y C d₂' ih =>
    intro Γ Δ hΨ
    refine bc_cut_left_nonprinc (ins₁ := [Y])
      (fun h => ih (by simpa [List.append_assoc] using h))
      (fun h => interL2 (by simpa [List.append_assoc] using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with _ | _ | _ | _ | ⟨_, d₁b⟩
    exact ihSize (by rw [itDSize_inter]; omega) d₁b d₂'
  | interR _ _ iha ihb => intro Γ Δ hΨ; exact .interR (iha hΨ) (ihb hΨ)
  | @zeroL Γ₂ Δ₂ C =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨_, hEq, _⟩ | ⟨M, rfl, rfl⟩
    · simpa [List.append_assoc] using zeroL (Γ := Γ₂) (Δ := M ++ Φ ++ Δ) (C := C)
    · subst hEq; cases hRight
    · simpa [List.append_assoc] using zeroL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) (C := C)
  | @oneL Γ₂ Δ₂ C d₂' ih =>
    intro Γ Δ hΨ
    refine bc_cut_left_nonprinc (ins₁ := [])
      (fun h => ih (by simpa using h)) (fun h => oneL (by simpa using h)) (fun hEq => ?_) hΨ
    subst hEq; rcases hRight with ⟨hΦ⟩; subst hΦ; simpa using d₂'
  | oneR => intro Γ Δ hΨ; cases Γ <;> cases hΨ
  | @iterLdivL Γ₂ Δ₂ X Y C Φs h₁ h₂ ih₁ ih₂ =>
    intro Γ Δ hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨hΓ, hEq, rfl⟩ | ⟨M, hLeft, rfl⟩
    · have h' := ih₂ (Γ := Γ₂ ++ Y :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using iterLdivL Φs h₁ (by simpa [List.append_assoc] using h')
    · subst hEq; rcases hRight with _ | _ | _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzbcItDCutFree b c (Φs.flatten ++ Φ) Y := by
        simpa using bc_multi_cut_iter (ihSize (by rw [itDSize_iterLdiv]; omega)) Φs
          ((forall_fin_iff_forall_mem (Q := fun Q => LEwuzbcItDCutFree b c Q X) Φs).mp h₁)
          (Ψ₁ := []) (Ψ₂ := Φ) (by simpa using d₁' Φs.length)
      simpa [← hΓ, List.append_assoc] using ihSize (by rw [itDSize_iterLdiv]; omega) hMid h₂
    · rcases append_eq_append_cons hLeft with ⟨M', rfl, hSplit⟩ | ⟨M', rfl, rfl⟩
      · obtain ⟨Φs', hFlat, hAll'⟩ := bc_cut_iter_premises Φs h₁ ih₁ hSplit
        have hEqAnt : Γ₂ ++ Φs'.flatten ++ ItDFormula.iterLdiv X Y :: Δ₂ =
            (Γ₂ ++ M') ++ Φ ++ (M ++ ItDFormula.iterLdiv X Y :: Δ₂) := by
          rw [hFlat]; simp [List.append_assoc]
        exact hEqAnt ▸ iterLdivL Φs' hAll' h₂
      · have h' := ih₂ (Γ := Γ) (Δ := M' ++ Y :: Δ₂) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          iterLdivL (Γ := Γ ++ Φ ++ M') (Δ := Δ₂) Φs h₁ (by simpa [List.append_assoc] using h')
  | @iterLdivR _ X _ _ ih =>
    intro Γ Δ hΨ; exact .iterLdivR fun n => by
      simpa [List.append_assoc] using
        ih n (Γ := List.replicate n X ++ Γ) (Δ := Δ) (by simp [hΨ, List.append_assoc])
  | @iterRdivL Γ₂ Δ₂ X Y C Φs h₁ h₂ ih₁ ih₂ =>
    intro Γ Δ hΨ; rw [List.append_assoc] at hΨ
    rcases append_cons_eq_append_cons hΨ with ⟨M, rfl, hRightEq⟩ | ⟨rfl, hEq, rfl⟩ | ⟨M, rfl, rfl⟩
    · rcases append_eq_append_cons hRightEq with ⟨M', rfl, rfl⟩ | ⟨M', hSplit, rfl⟩
      · have h' := ih₂ (Γ := Γ₂ ++ Y :: M') (Δ := Δ) (by simp [List.append_assoc])
        simpa [List.append_assoc] using
          iterRdivL (Γ := Γ₂) (Δ := M' ++ Φ ++ Δ) Φs h₁ (by simpa [List.append_assoc] using h')
      · obtain ⟨Φs', hFlat, hAll'⟩ := bc_cut_iter_premises Φs h₁ ih₁ hSplit
        have hEqAnt : Γ₂ ++ ItDFormula.iterRdiv Y X :: Φs'.flatten ++ Δ₂ =
            (Γ₂ ++ ItDFormula.iterRdiv Y X :: M) ++ Φ ++ (M' ++ Δ₂) := by
          rw [List.append_assoc, hFlat]; simp [List.append_assoc]
        exact hEqAnt ▸ iterRdivL Φs' hAll' h₂
    · subst hEq; rcases hRight with _ | _ | _ | _ | _ | _ | ⟨d₁'⟩
      have hMid : LEwuzbcItDCutFree b c (Φ ++ Φs.flatten) Y := by
        simpa using bc_multi_cut_iter (ihSize (by rw [itDSize_iterRdiv]; omega)) Φs
          ((forall_fin_iff_forall_mem (Q := fun Q => LEwuzbcItDCutFree b c Q X) Φs).mp h₁)
          (Ψ₁ := Φ) (Ψ₂ := []) (by simpa using d₁' Φs.length)
      simpa [List.append_assoc] using ihSize (by rw [itDSize_iterRdiv]; omega) hMid h₂
    · have h' := ih₂ (Γ := Γ) (Δ := M ++ Y :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using
        iterRdivL (Γ := Γ ++ Φ ++ M) (Δ := Δ₂) Φs h₁ (by simpa [List.append_assoc] using h')
  | @iterRdivR _ X _ _ ih =>
    intro Γ Δ hΨ; exact .iterRdivR fun n => by
      simpa [List.append_assoc] using
        ih n (Γ := Γ) (Δ := Δ ++ List.replicate n X) (by simp [hΨ, List.append_assoc])
  | @bc Γ₂ Δ₂ C _ ih =>
    intro Γ Δ hΨ
    rcases append_eq_append_cons hΨ with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
    · have h' := ih (Γ := Γ₂ ++ .var b :: .var c :: M) (Δ := Δ) (by simp [List.append_assoc])
      simpa [List.append_assoc] using bc (Γ := Γ₂) (Δ := M ++ Φ ++ Δ)
        (by simpa [List.append_assoc] using h')
    · have h' := ih (Γ := Γ) (Δ := M ++ .var b :: .var c :: Δ₂) (by simp [List.append_assoc])
      simpa [List.append_assoc] using bc (Γ := Γ ++ Φ ++ M) (Δ := Δ₂)
        (by simpa [List.append_assoc] using h')

open LEwuzbcItDCutFree in
private lemma bc_cut_aux {α : Type u} {b c : α} (n : ℕ) :
    ∀ {A : ItDFormula α}, A.size ≤ n →
      ∀ {Γ Φ Δ : List (ItDFormula α)} {C : ItDFormula α},
        LEwuzbcItDCutFree b c Φ A → LEwuzbcItDCutFree b c (Γ ++ A :: Δ) C →
        LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C := by
  induction n with
  | zero => intro A hA; exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le A.size_pos hA))
  | succ n ih =>
    intro A hA Γ Φ Δ C d₁ d₂
    have ihLt : ∀ {B : ItDFormula α}, B.size ≤ n + 1 → ∀ {A' : ItDFormula α}, A'.size < B.size →
        ∀ {Γ' Φ' Δ' : List (ItDFormula α)} {C' : ItDFormula α}, LEwuzbcItDCutFree b c Φ' A' →
          LEwuzbcItDCutFree b c (Γ' ++ A' :: Δ') C' →
          LEwuzbcItDCutFree b c (Γ' ++ Φ' ++ Δ') C' :=
      fun {_} hle {_} hlt => ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))
    induction d₁ generalizing Γ Δ C with
    | axId _ => simpa using d₂
    | @ldivL Γ₁ _ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using ldivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | ldivR d₁' => exact bc_cut_right (ihLt hA) (.ldivR d₁') (.ldiv d₁') d₂ rfl
    | @mulL Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using mulL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @rdivL Γ₁ _ Δ₁ _ _ _ d₁a _ _ ihb =>
      simpa [List.append_assoc] using rdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | rdivR d₁' => exact bc_cut_right (ihLt hA) (.rdivR d₁') (.rdiv d₁') d₂ rfl
    | mulR d₁a d₁b =>
      exact bc_cut_right (ihLt hA) (.mulR d₁a d₁b) (.mul _ _ rfl d₁a d₁b) d₂ rfl
    | @interL1 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using interL1 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | @interL2 Γ₁ Δ₁ _ _ _ _ ih₁ =>
      simpa [List.append_assoc] using interL2 (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | interR d₁a d₁b => exact bc_cut_right (ihLt hA) (.interR d₁a d₁b) (.inter d₁a d₁b) d₂ rfl
    | @zeroL Γ₁ Δ₁ _ => simpa [List.append_assoc] using zeroL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
    | @oneL Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using oneL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)
    | oneR => exact bc_cut_right (ihLt hA) .oneR (.one rfl) d₂ rfl
    | @iterLdivL Γ₁ Δ₁ _ _ _ Φs d₁a _ _ ihb =>
      simpa [List.append_assoc] using iterLdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) Φs d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | iterLdivR d₁' => exact bc_cut_right (ihLt hA) (.iterLdivR d₁') (.iterLdiv d₁') d₂ rfl
    | @iterRdivL Γ₁ Δ₁ _ _ _ Φs d₁a _ _ ihb =>
      simpa [List.append_assoc] using iterRdivL (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ) Φs d₁a
        (by simpa [List.append_assoc] using ihb hA d₂)
    | iterRdivR d₁' => exact bc_cut_right (ihLt hA) (.iterRdivR d₁') (.iterRdiv d₁') d₂ rfl
    | @bc Γ₁ Δ₁ _ _ ih₁ =>
      simpa [List.append_assoc] using bc (Γ := Γ ++ Γ₁) (Δ := Δ₁ ++ Δ)
        (by simpa [List.append_assoc] using ih₁ hA d₂)

/-- Cut admissibility in cut-free $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$. -/
theorem LEwuzbcItDCutFree.cut {α : Type u} {b c : α} {Γ Φ Δ : List (ItDFormula α)}
    {A C : ItDFormula α} (d₁ : LEwuzbcItDCutFree b c Φ A)
    (d₂ : LEwuzbcItDCutFree b c (Γ ++ A :: Δ) C) : LEwuzbcItDCutFree b c (Γ ++ Φ ++ Δ) C :=
  bc_cut_aux A.size (le_refl _) d₁ d₂

/-- Cut elimination for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}bc$. -/
theorem LEwuzbcItDDeriv.toCutFree {α : Type u} {b c : α} {Φ : List (ItDFormula α)}
    {B : ItDFormula α} (hd : LEwuzbcItDDeriv b c Φ B) : LEwuzbcItDCutFree b c Φ B := by
  induction hd with
  | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact LEwuzbcItDCutFree.cut i₁ i₂
  | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂ | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => exact .mulL ih | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂
  | rdivR _ ih => exact .rdivR ih | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂
  | interL1 _ ih => exact .interL1 ih | interL2 _ ih => exact .interL2 ih
  | interR _ _ i₁ i₂ => exact .interR i₁ i₂ | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR
  | iterLdivL Φs _ _ i₁ i₂ => exact .iterLdivL Φs i₁ i₂ | iterLdivR _ ih => exact .iterLdivR ih
  | iterRdivL Φs _ _ i₁ i₂ => exact .iterRdivL Φs i₁ i₂ | iterRdivR _ ih => exact .iterRdivR ih
  | bc _ ih => exact .bc ih

/-- Equivalence between `LEwuzbcItDDeriv` and `LEwuzbcItDCutFree`. -/
theorem lewuzbcItDDeriv_iff_cutFree {α : Type u} (b c : α) {Φ : List (ItDFormula α)}
    {B : ItDFormula α} : LEwuzbcItDDeriv b c Φ B ↔ LEwuzbcItDCutFree b c Φ B :=
  ⟨LEwuzbcItDDeriv.toCutFree, LEwuzbcItDCutFree.toLEwuzbcItDDeriv⟩

/-! ### Projection to `LEwuzbcCutFree` and Strong Incompleteness -/

/-- Cut-free conservativity of `LEwuzbcItDCutFree` over `LEwuzbcCutFree` on iterative-division-free
sequents. -/
theorem lewuzbcItDCutFree_of_map {α : Type u} {b c : α} {Ψ : List (ItDFormula α)}
    {E : ItDFormula α} (hd : LEwuzbcItDCutFree b c Ψ E) :
    ∀ {Φ : List (Formula α)} {B : Formula α},
      Ψ = Φ.map Formula.toItDFormula → E = B.toItDFormula → LEwuzbcCutFree b c Φ B := by
  induction hd with
  | axId _ =>
    intro Φ B hΨ hE; rcases Φ with _ | ⟨X, _ | _⟩ <;> simp at hΨ
    obtain rfl := Formula.toItDFormula_injective (hΨ.symm.trans hE); exact .axId X
  | ldivL _ _ iha ihb =>
    intro Φ B hΨ hE; obtain ⟨Φ₁₂, P, Φ₃, rfl, h₁₂, hP, h₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨ΦΓ, Φ₀, rfl, hΓ, h₀⟩ := List.map_eq_append_iff.mp h₁₂.symm
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    simpa [List.append_assoc] using
      LEwuzbcCutFree.ldivL (iha h₀.symm rfl) (ihb (by simp [hΓ, h₃]) hE)
  | ldivR _ ih =>
    intro Φ B hΨ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
    exact .ldivR (ih (by simp [hΨ]) rfl)
  | mulL _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    exact .mulL (ih (by simp [h₁, h₂]) hE)
  | rdivL _ _ iha ihb =>
    intro Φ B hΨ hE; rw [List.append_assoc] at hΨ
    obtain ⟨ΦΓ, P, Φ₂₃, rfl, hΓ, hP, h₂₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨Φ₀, Φ₃, rfl, h₀, h₃⟩ := List.map_eq_append_iff.mp h₂₃.symm
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    simpa [List.append_assoc] using
      LEwuzbcCutFree.rdivL (iha h₀.symm rfl) (ihb (by simp [hΓ, h₃]) hE)
  | rdivR _ ih =>
    intro Φ B hΨ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
    exact .rdivR (ih (by simp [hΨ]) rfl)
  | mulR _ _ iha ihb =>
    intro Φ B hΨ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
    obtain ⟨Φ₁, Φ₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hΨ.symm
    exact .mulR (iha h₁.symm rfl) (ihb h₂.symm rfl)
  | interL1 _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    exact .interL1 (ih (by simp [h₁, h₂]) hE)
  | interL2 _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    exact .interL2 (ih (by simp [h₁, h₂]) hE)
  | interR _ _ iha ihb =>
    intro Φ B hΨ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
    exact .interR (iha hΨ rfl) (ihb hΨ rfl)
  | zeroL =>
    intro Φ _ hΨ _; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    exact .zeroL
  | oneL _ ih =>
    intro Φ B hΨ hE; obtain ⟨Φ₁, P, Φ₂, rfl, h₁, hP, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
    exact .oneL (ih (by simp [h₁, h₂]) hE)
  | oneR =>
    intro Φ B hΨ hE; cases Φ with
    | nil =>
      cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
        Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
        Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
      exact .oneR
    | cons _ _ => simp at hΨ
  | iterLdivL Φs _ _ =>
    intro Φ _ hΨ _
    obtain ⟨_, P, _, _, _, hP, _⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
  | iterLdivR _ =>
    intro _ B _ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
  | iterRdivL _ _ _ =>
    intro Φ _ hΨ _; rw [List.append_assoc] at hΨ
    obtain ⟨_, P, _, _, _, hP, _⟩ := exists_append_cons_of_map_eq _ hΨ
    cases P <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hP <;> cases hP
  | iterRdivR _ =>
    intro _ B _ hE
    cases B <;> simp only [Formula.toItDFormula_var, Formula.toItDFormula_zero,
      Formula.toItDFormula_one, Formula.toItDFormula_mul, Formula.toItDFormula_ldiv,
      Formula.toItDFormula_rdiv, Formula.toItDFormula_inter] at hE <;> cases hE
  | bc _ ih =>
    intro Φ B hΨ hE
    obtain ⟨Φ₁, Φ₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hΨ.symm
    exact .bc (ih (by simp [h₁, h₂]) hE)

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
  intro X hX; simp only [List.mem_append, List.mem_cons] at hX
  rcases hX with hΓ | rfl | rfl | hΔ
  · exact h X (List.mem_append_left Δ hΓ)
  · exact ⟨b, rfl⟩
  · exact ⟨c, rfl⟩
  · exact h X (List.mem_append_right Γ hΔ)

private lemma isBCList_isVarList {α : Type u} {b c : α} {L : List (Formula α)}
    (h : IsBCList b c L) : IsVarList L := by
  induction h with | nil => exact isVarList_nil | insert _ ih => exact isVarList_insert_bc b c ih

private lemma lewuzbcCutFree_one_eq_nil_aux {α : Type u} {b c : α}
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .one → L = [] := by
  intro hL hF; induction hd with
  | axId A => rcases hL A (by simp) with ⟨_, hv⟩; cases hF; cases hv
  | @ldivL _ _ _ A B _ _ _ => rcases hL (.ldiv A B) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ A B _ _ => rcases hL (.mul A B) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ A B _ _ _ => rcases hL (.rdiv B A) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ A B _ _ => rcases hL (.inter A B) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | mulR _ _ | interR _ _ => cases hF
  | oneR => rfl
  | bc _ ih => have hBad := ih (isVarList_insert_bc b c hL) hF; simp at hBad

private lemma lewuzbcCutFree_var_eq_singleton_aux {α : Type u} {b c : α} (x : α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .var x → L = [.var x] := by
  intro hL hF; induction hd with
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
    simp only [List.length_append, List.length_cons, List.length_nil] at hLen; omega

private lemma lewuzbcCutFree_inter_inv_aux {α : Type u} {b c : α} (A B : Formula α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .inter A B →
      ∃ L₀, IsVarList L₀ ∧ LEwuzbcCutFree b c L₀ A ∧ LEwuzbcCutFree b c L₀ B := by
  intro hL hF; induction hd with
  | axId C => rcases hL C (by simp) with ⟨_, hv⟩; cases hF; cases hv
  | @ldivL _ _ _ X Y _ _ _ => rcases hL (.ldiv X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @mulL _ _ X Y _ _ => rcases hL (.mul X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @rdivL _ _ _ X Y _ _ _ => rcases hL (.rdiv Y X) (by simp) with ⟨_, hv⟩; cases hv
  | @interL1 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | @interL2 _ _ X Y _ _ => rcases hL (.inter X Y) (by simp) with ⟨_, hv⟩; cases hv
  | zeroL => rcases hL .zero (by simp) with ⟨_, hv⟩; cases hv
  | oneL _ => rcases hL .one (by simp) with ⟨_, hv⟩; cases hv
  | ldivR _ | rdivR _ | mulR _ _ | oneR => cases hF
  | interR dA dB => rcases Formula.inter.inj hF with ⟨rfl, rfl⟩; exact ⟨_, hL, dA, dB⟩
  | bc _ ih => exact ih (isVarList_insert_bc b c hL) hF

private lemma lewuzbcCutFree_mul_inv_aux {α : Type u} {b c : α} (A B : Formula α)
    {L : List (Formula α)} {F : Formula α} (hd : LEwuzbcCutFree b c L F) :
    IsVarList L → F = .mul A B →
      ∃ Φ Ψ, IsVarList Φ ∧ IsVarList Ψ ∧ LEwuzbcCutFree b c Φ A ∧ LEwuzbcCutFree b c Ψ B := by
  intro hL hF; induction hd with
  | axId C => rcases hL C (by simp) with ⟨_, hv⟩; cases hF; cases hv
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
  intro hBC hF; induction hd with
  | axId C => rcases isBCList_isVarList hBC C (by simp) with ⟨_, hv⟩; cases hF; cases hv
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
      lewuzbcCutFree_var_eq_singleton_aux c dC (isVarList_append_left (isBCList_isVarList hBC)) rfl
    rw [hΦ] at hBC
    rcases hBC.eq_nil_or_head_eq with hNil | hHead
    · simp at hNil
    · simp only [List.singleton_append, List.head?_cons, Option.some.injEq,
        Formula.var.injEq] at hHead
      exact hbc hHead.symm
  | bc _ ih => exact ih (.insert hBC) hF

private lemma not_lewuzbcCutFree_reduced_goal_itd {α : Type u} {b c : α} (hbc : b ≠ c) :
    ¬ LEwuzbcCutFree b c []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) := by
  intro hd
  obtain ⟨L₁, _, hL₁, _, d₁, _⟩ := lewuzbcCutFree_mul_inv_aux _ _ hd isVarList_nil rfl
  obtain ⟨_, M₂, _, hM₂, _, d₂⟩ := lewuzbcCutFree_mul_inv_aux _ _ d₁ hL₁ rfl
  obtain ⟨L₀, hL₀, dCB, dOne⟩ := lewuzbcCutFree_inter_inv_aux _ _ d₂ hM₂ rfl
  rw [lewuzbcCutFree_one_eq_nil_aux dOne hL₀ rfl] at dCB
  exact not_lewuzbcCutFree_mul_cb_aux hbc dCB .nil rfl

/-- Non-derivability of Mikulás's sequent from $a \backslash a \to b \cdot c$ in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$ when $a, b, c, d$ are pairwise
distinct (`Rmod_unit_jour.tex` line 848). -/
theorem not_lewuzItDDeriv_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwuzItDDeriv {counterHypItD a b c} (counterGoalItD a b c d).antecedent
      (counterGoalItD a b c d).succedent := by
  classical
  intro hd
  let σa : α → ItDFormula α := fun x => if x = a then .one else .var x
  have hσa : σa a = .one := by simp [σa]
  have hσb : σa b = .var b := by simp [σa, hab.symm]
  have hσc : σa c = .var c := by simp [σa, hac.symm]
  have hσd : σa d = .var d := by simp [σa, had.symm]
  have hd1 := hd.subst σa
  rw [counterGoalItD_eq, counterHypItD_eq] at hd1
  simp only [Set.image_singleton, Sequent.map_def, List.map_cons, List.map_nil,
    ItDFormula.subst_var, ItDFormula.subst_mul, ItDFormula.subst_ldiv, ItDFormula.subst_inter,
    hσa, hσb, hσc, hσd] at hd1
  let σd : α → ItDFormula α := fun x => if x = d then .one else .var x
  have hτb : σd b = .var b := by simp [σd, hbd]
  have hτc : σd c = .var c := by simp [σd, hcd]
  have hτd : σd d = .one := by simp [σd]
  have hdSubst := hd1.subst σd
  simp only [Set.image_singleton, Sequent.map_def, List.map_cons, List.map_nil,
    ItDFormula.subst_var, ItDFormula.subst_one, ItDFormula.subst_mul, ItDFormula.subst_ldiv,
    ItDFormula.subst_inter, hτb, hτc, hτd] at hdSubst
  let Hbc : Set (Sequent (ItDFormula α)) := {⟨[], .mul (.var b) (.var c)⟩}
  have hdHbc : LEwuzItDDeriv Hbc [.one]
      (.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)) := by
    refine hdSubst.of_forall_hyp ?_
    intro s hs; rw [Set.mem_singleton_iff] at hs; rw [hs]
    exact .ldivL (Γ := []) (Φ := []) (Δ := []) .oneR
      (.oneL (Γ := []) (Δ := []) (.hyp (Set.mem_singleton _)))
  have hNil : LEwuzItDDeriv Hbc []
      (.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)) := by
    simpa using LEwuzItDDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR hdHbc
  have hLdivOne : LEwuzItDDeriv Hbc [.ldiv .one .one] .one :=
    .ldivL (Γ := []) (Φ := []) (Δ := []) .oneR (.axId .one)
  have hInter : LEwuzItDDeriv Hbc
      [.inter (.mul (.var c) (.var b)) (.ldiv .one .one)]
      (.inter (.mul (.var c) (.var b)) .one) :=
    .interR (.interL1 (Γ := []) (Δ := []) (.axId _)) (.interL2 (Γ := []) (Δ := []) hLdivOne)
  have hSimp : LEwuzItDDeriv Hbc
      [.mul (.mul (.mul .one (.var b))
        (.inter (.mul (.var c) (.var b)) (.ldiv .one .one))) (.var c)]
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) :=
    LEwuzItDDeriv.mul_mono
      (LEwuzItDDeriv.mul_mono (LEwuzItDDeriv.one_mul_to (.var b)) hInter) (.axId (.var c))
  have hReduced : LEwuzItDDeriv Hbc []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) := by
    simpa using LEwuzItDDeriv.cut (Γ := []) (Φ := []) (Δ := []) hNil hSimp
  have hbcDeriv : LEwuzbcItDDeriv b c []
      (.mul (.mul (.var b) (.inter (.mul (.var c) (.var b)) .one)) (.var c)) :=
    (lewuzbcItDDeriv_iff_lewuzItDDeriv_bcMul b c).mpr hReduced
  exact not_lewuzbcCutFree_reduced_goal_itd hbc
    (lewuzbcItDCutFree_of_map hbcDeriv.toCutFree (by simp) (by simp))

/-- Non-derivability of Mikulás's sequent from $a \backslash a \to b \cdot c$ in
$\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ when $a, b, c, d$ are pairwise distinct. -/
theorem not_lewItDDeriv_counterexample {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwItDDeriv {counterHypCFItD a b c} (counterGoalCFItD a b c d).antecedent
      (counterGoalCFItD a b c d).succedent := by
  intro hd
  have hUz := hd.toLEwuzItDDeriv
  rw [Set.image_singleton, counterHypCFItD_map_toItDFormula,
    ← Sequent.map_antecedent ConstFreeItDFormula.toItDFormula,
    ← Sequent.map_succedent ConstFreeItDFormula.toItDFormula,
    counterGoalCFItD_map_toItDFormula] at hUz
  exact not_lewuzItDDeriv_counterexample hab hac had hbc hbd hcd hUz

/-- Failure of strong completeness for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}\mathrm{ItD}$
w.r.t. non-standard square R-models (`Rmod_unit_jour.tex` line 848). -/
theorem not_nonstdLEwuzItDIsStronglyComplete {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ NonstdLEwuzItDIsStronglyComplete α := by
  rw [nonstdLEwuzItDIsStronglyComplete_iff]
  intro hComp
  exact not_lewuzItDDeriv_counterexample hab hac had hbc hbd hcd
    (hComp {counterHypItD a b c} (counterGoalItD a b c d)
      (counterexample_itDNonstdSemanticallyEntails a b c d))

/-- Failure of strong completeness for $\mathbf{L}^\Lambda\wedge\mathrm{ItD}$ w.r.t. standard
square R-models (`Rmod_unit_jour.tex` lines 848–849). -/
theorem not_lewItDIsStronglyComplete {α : Type u} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ LEwItDIsStronglyComplete α := by
  rw [lewItDIsStronglyComplete_iff]
  intro hComp
  exact not_lewItDDeriv_counterexample hab hac had hbc hbd hcd
    (hComp {counterHypCFItD a b c} (counterGoalCFItD a b c d)
      (counterexample_itDSquareSemanticallyEntails a b c d))

end Papers.arxiv_2210_00654
