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

public import Papers.arxiv_2210_00654.GraphConstruction
public import Papers.arxiv_2210_00654.NonstandardConstants
public import Papers.arxiv_2210_00654.StrongConservativity

/-!
# Strong Completeness Without Product

Formalizes under standard Lean axioms Section 7 of Stepan L. Kuznetsov, *Relational Models for
the Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023):
product-free closed relation families, relaxed unit and zero laws (Lemma 7.1 `Lm:zerozero2` and
Corollary 7.2 `Cor:zerozero2`), product-free non-standard square R-models and strong soundness of
$\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ (Proposition 7.3), failure of weak
soundness for $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ on product-free closed families via
the product order on $\mathbb{Z} \times \mathbb{Z}$, the $\mathcal{H}$-universal model from
Lemma 7.5 (`Lm:graphH`), strong completeness of
$\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ (Theorem 7.4 `Th:strong`), and
strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ with respect to standard square
R-models (Theorem 7.6).

## Main declarations

- `IsProdFreeRelClosed`, `isRelClosed_imp_isProdFreeRelClosed`,
  `familyUnit_subset_iff_id_subset_of_prodFree`: product-free closed relation families and
  relaxed unit laws (`Lm:deltaunit`).
- `familyZero_comp_subset`, `comp_familyZero_subset`, `evalAntecedentSquare_mem_zero_subset`:
  relaxed zero laws (Lemma 7.1 `Lm:zerozero2` and Corollary 7.2 `Cor:zerozero2`).
- `ProdFreeNonstdSquareRModel`, `LEDwuzDeriv.sound`, `ledwuz_isStronglySound`: product-free
  non-standard square R-models and strong soundness (Proposition 7.3).
- `prodOrderLe`, `prodOrderLt`, `prodOrderFamily`, `not_lewuz_weaklySound_on_prodFreeNonstd`:
  counterexample over $\mathbb{Z} \times \mathbb{Z}$ showing $\mathbf{0} \to \mathbf{0} \cdot r$
  fails weak soundness on product-free closed families.
- `hUnivVal`, `hUnivFamily`, `hUnivModel`, `ledwuz_isStronglyComplete`: the
  $\mathcal{H}$-universal model via `exists_finiteRelGraph_noCdot2` (`Lm:graphH`) and strong
  completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ (Theorem 7.4
  `Th:strong`).
- `ledw_isStronglyComplete`, `ledw_entails_iff_deriv`: strong completeness of
  $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ w.r.t. standard square R-models (Theorem 7.6).

## Source correspondence

- Section 7 (`Rmod_unit_jour.tex` lines 974–1089): Lemma 7.1 (`Lm:zerozero2`), Corollary 7.2
  (`Cor:zerozero2`), Proposition 7.3, line 1009 counterexample, Theorem 7.4 (`Th:strong`),
  Lemma 7.5 (`Lm:graphH`), and Theorem 7.6.

## Formalization Notes

- Erratum 3 (`Lm:graphH`, `Rmod_unit_jour.tex` lines 1023–1037), proved in `GraphConstruction`:
  the literal unrelativized `Aprev`/`Asucc` quantifiers are refutable
  (`not_nonempty_literalGraphH`); Theorem 7.4 uses the repaired finite-set-relativized graph
  `exists_finiteRelGraph_noCdot2`.
-/

public section

namespace Papers.arxiv_2210_00654

universe u v w

/-! ### Product-Free Closed Families and Relaxed Algebraic Laws -/

/-- A family $\mathcal{A} \subseteq \mathcal{P}(W \times W)$ closed under left division
$\backslash$, right division $/$, and intersection $\cap$, without composition closure. -/
structure IsProdFreeRelClosed {W : Type w} (F : Set (SetRel W W)) : Prop where
  /-- Closure under square left relational division $\backslash$. -/
  sqLdiv_mem : ∀ {R S : SetRel W W}, R ∈ F → S ∈ F → sqLdiv R S ∈ F
  /-- Closure under square right relational division $/$. -/
  sqRdiv_mem : ∀ {S R : SetRel W W}, S ∈ F → R ∈ F → sqRdiv S R ∈ F
  /-- Closure under binary intersection $\cap$. -/
  inter_mem : ∀ {R S : SetRel W W}, R ∈ F → S ∈ F → R ∩ S ∈ F

/-- Characterization of `IsProdFreeRelClosed`. -/
lemma isProdFreeRelClosed_iff {W : Type w} (F : Set (SetRel W W)) :
    IsProdFreeRelClosed F ↔
      (∀ {R S : SetRel W W}, R ∈ F → S ∈ F → sqLdiv R S ∈ F) ∧
      (∀ {S R : SetRel W W}, S ∈ F → R ∈ F → sqRdiv S R ∈ F) ∧
      (∀ {R S : SetRel W W}, R ∈ F → S ∈ F → R ∩ S ∈ F) :=
  ⟨fun h => ⟨h.sqLdiv_mem, h.sqRdiv_mem, h.inter_mem⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Every fully closed family `IsRelClosed F` is in particular `IsProdFreeRelClosed F`. -/
theorem isRelClosed_imp_isProdFreeRelClosed {W : Type w} {F : Set (SetRel W W)}
    (hF : IsRelClosed F) : IsProdFreeRelClosed F :=
  ⟨hF.sqLdiv_mem, hF.sqRdiv_mem, hF.inter_mem⟩

/-- Right division law for the $\mathcal{A}$-unit without composition closure:
$R / U_{\mathcal{A}} = R$ for $R \in \mathcal{A}$. -/
theorem sqRdiv_familyUnit_of_prodFree {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsProdFreeRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) :
    sqRdiv R UA = R := by
  refine Set.Subset.antisymm ?_ (comp_subset_iff_subset_sqRdiv.mp (hU.comp_right hR).subset)
  rw [← hU.comp_right (hF.sqRdiv_mem hR hU.mem)]; exact sqRdiv_comp_subset R UA

/-- Left division law for the $\mathcal{A}$-unit without composition closure:
$U_{\mathcal{A}} \backslash R = R$ for $R \in \mathcal{A}$. -/
theorem sqLdiv_familyUnit_of_prodFree {W : Type w} {F : Set (SetRel W W)} {UA R : SetRel W W}
    (hF : IsProdFreeRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) :
    sqLdiv UA R = R := by
  refine Set.Subset.antisymm ?_ (comp_subset_iff_subset_sqLdiv.mp (hU.comp_left hR).subset)
  rw [← hU.comp_left (hF.sqLdiv_mem hU.mem hR)]; exact comp_sqLdiv_subset UA R

/-- Relaxed unit-inclusion equivalence without composition closure: for $R \in \mathcal{A}$,
$U_{\mathcal{A}} \subseteq R$ iff $\delta \subseteq R$. -/
theorem familyUnit_subset_iff_id_subset_of_prodFree {W : Type w} {F : Set (SetRel W W)}
    {UA R : SetRel W W} (hF : IsProdFreeRelClosed F) (hU : IsFamilyUnit F UA) (hR : R ∈ F) :
    UA ⊆ R ↔ SetRel.id ⊆ R := by
  rw [← SetRel.id_comp UA, comp_subset_iff_subset_sqRdiv,
    sqRdiv_familyUnit_of_prodFree hF hU hR]

/-- Relaxed diagonal containment in the $\mathcal{A}$-unit: $\delta \subseteq U_{\mathcal{A}}$. -/
theorem id_subset_familyUnit_of_prodFree {W : Type w} {F : Set (SetRel W W)} {UA : SetRel W W}
    (hF : IsProdFreeRelClosed F) (hU : IsFamilyUnit F UA) : SetRel.id ⊆ UA :=
  (familyUnit_subset_iff_id_subset_of_prodFree hF hU hU.mem).mp Set.Subset.rfl

/-- Relaxed left zero-absorption inclusion: $Z_{\mathcal{A}} \circ R \subseteq Z_{\mathcal{A}}$
for any $R \in \mathcal{A}$ without requiring composition closure. -/
theorem familyZero_comp_subset {W : Type w} {F : Set (SetRel W W)} {ZA R : SetRel W W}
    (hF : IsProdFreeRelClosed F) (hZ : IsFamilyZero F ZA) (hR : R ∈ F) :
    SetRel.comp ZA R ⊆ ZA :=
  comp_subset_iff_subset_sqRdiv.mpr (hZ.subset_mem (hF.sqRdiv_mem hZ.mem hR))

/-- Relaxed right zero-absorption inclusion: $R \circ Z_{\mathcal{A}} \subseteq Z_{\mathcal{A}}$
for any $R \in \mathcal{A}$ without requiring composition closure. -/
theorem comp_familyZero_subset {W : Type w} {F : Set (SetRel W W)} {ZA R : SetRel W W}
    (hF : IsProdFreeRelClosed F) (hZ : IsFamilyZero F ZA) (hR : R ∈ F) :
    SetRel.comp R ZA ⊆ ZA :=
  comp_subset_iff_subset_sqLdiv.mpr (hZ.subset_mem (hF.sqLdiv_mem hR hZ.mem))

private lemma familyZero_comp_evalAntecedent_subset {W : Type w} {F : Set (SetRel W W)}
    (hF : IsProdFreeRelClosed F) {ZA : SetRel W W} (hZ : IsFamilyZero F ZA) :
    ∀ {L : List (SetRel W W)}, (∀ S ∈ L, S ∈ F) →
      SetRel.comp ZA (evalAntecedentSquare (id : SetRel W W → SetRel W W) L) ⊆ ZA
  | [], _ => by rw [evalAntecedentSquare_nil, SetRel.comp_id]
  | S :: L, hL => by
    rw [evalAntecedentSquare_cons, ← SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_left
      (familyZero_comp_subset hF hZ (hL S (List.mem_cons_self ..)))).trans
      (familyZero_comp_evalAntecedent_subset hF hZ fun R hR => hL R (List.mem_cons_of_mem _ hR))

/-- Any composition $R_1 \circ \dots \circ R_m \circ Z_{\mathcal{A}} \circ S_1 \circ \dots
\circ S_k$ of relations from a product-free closed family `F` around `ZA` is a subset of `ZA`. -/
theorem evalAntecedentSquare_mem_zero_subset {W : Type w} {F : Set (SetRel W W)}
    (hF : IsProdFreeRelClosed F) {ZA : SetRel W W} (hZ : IsFamilyZero F ZA) :
    ∀ {L₁ L₂ : List (SetRel W W)}, (∀ R ∈ L₁, R ∈ F) → (∀ S ∈ L₂, S ∈ F) →
      evalAntecedentSquare (id : SetRel W W → SetRel W W) (L₁ ++ ZA :: L₂) ⊆ ZA
  | [], L₂, _, h₂ => by
    rw [List.nil_append, evalAntecedentSquare_cons]
    exact familyZero_comp_evalAntecedent_subset hF hZ h₂
  | R :: L₁, L₂, h₁, h₂ => by
    rw [List.cons_append, evalAntecedentSquare_cons]
    exact (SetRel.comp_subset_comp_right (evalAntecedentSquare_mem_zero_subset hF hZ
      (fun T hT => h₁ T (List.mem_cons_of_mem _ hT)) h₂)).trans
      (comp_familyZero_subset hF hZ (h₁ R (List.mem_cons_self ..)))

/-! ### Product-Free Non-Standard Square R-Models and Soundness -/

/-- A product-free non-standard square R-model
$\mathcal{M}^{\mathcal{A}} = (W, \mathcal{A}, U_{\mathcal{A}}, Z_{\mathcal{A}}, v)$, where
$\mathcal{A}$ is closed under $\backslash$, $/$, and $\cap$ (not necessarily $\circ$). -/
structure ProdFreeNonstdSquareRModel (α : Type u) (W : Type w) : Type (max u w) where
  /-- Non-emptiness of `W`. -/ nonempty : Nonempty W
  /-- Relation family $\mathcal{A}$. -/ family : Set (SetRel W W)
  /-- Closure under $\backslash$, $/$, $\cap$. -/ prodFreeClosed : IsProdFreeRelClosed family
  /-- Distinguished $\mathcal{A}$-unit $U_{\mathcal{A}}$. -/ unitRel : SetRel W W
  /-- `unitRel` is an $\mathcal{A}$-unit. -/ unitRel_isUnit : IsFamilyUnit family unitRel
  /-- Distinguished $\mathcal{A}$-zero $Z_{\mathcal{A}}$. -/ zeroRel : SetRel W W
  /-- `zeroRel` is an $\mathcal{A}$-zero. -/ zeroRel_isZero : IsFamilyZero family zeroRel
  /-- Valuation on product-free formulas. -/ val : ProdFreeFormula α → SetRel W W
  /-- Valuation lands in `family`. -/ val_mem : ∀ A : ProdFreeFormula α, val A ∈ family
  /-- Valuation of $A \backslash B$. -/
  val_ldiv : ∀ A B : ProdFreeFormula α, val (.ldiv A B) = sqLdiv (val A) (val B)
  /-- Valuation of $B / A$. -/
  val_rdiv : ∀ B A : ProdFreeFormula α, val (.rdiv B A) = sqRdiv (val B) (val A)
  /-- Valuation of $A \wedge B$. -/
  val_inter : ∀ A B : ProdFreeFormula α, val (.inter A B) = val A ∩ val B
  /-- Valuation of $\mathbf{1}$. -/ val_one : val .one = unitRel
  /-- Valuation of $\mathbf{0}$. -/ val_zero : val .zero = zeroRel

namespace ProdFreeNonstdSquareRModel

attribute [scoped simp, scoped grind =] val_ldiv val_rdiv val_inter val_one val_zero

/-- Extensionality for `ProdFreeNonstdSquareRModel`. -/
@[ext] lemma ext {α : Type u} {W : Type w} {M₁ M₂ : ProdFreeNonstdSquareRModel α W}
    (hF : M₁.family = M₂.family) (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  have hU : M₁.unitRel = M₂.unitRel := by rw [← M₁.val_one, ← M₂.val_one, hval]
  have hZ : M₁.zeroRel = M₂.zeroRel := by rw [← M₁.val_zero, ← M₂.val_zero, hval]
  cases M₁; cases M₂; simp only [] at hF hU hZ hval; subst hF hU hZ hval; rfl

/-- Truth of a product-free sequent $\Phi \to B$ in a `ProdFreeNonstdSquareRModel α W`. -/
def SatisfiesSequent {α : Type u} {W : Type w} (M : ProdFreeNonstdSquareRModel α W)
    (s : Sequent (ProdFreeFormula α)) : Prop :=
  evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent

/-- Definitional unfolding lemma for `ProdFreeNonstdSquareRModel.SatisfiesSequent`. -/
lemma satisfiesSequent_def {α : Type u} {W : Type w} (M : ProdFreeNonstdSquareRModel α W)
    (s : Sequent (ProdFreeFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent :=
  Iff.rfl

/-- Characterization of sequent truth in a `ProdFreeNonstdSquareRModel`. -/
@[simp, grind =] lemma satisfiesSequent_iff {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) (s : Sequent (ProdFreeFormula α)) :
    M.SatisfiesSequent s ↔ evalAntecedentSquare M.val s.antecedent ⊆ M.val s.succedent :=
  Iff.rfl

/-- Empty-antecedent truth in a `ProdFreeNonstdSquareRModel` reduces to
$\delta \subseteq v(B)$. -/
lemma satisfiesSequent_empty {α : Type u} {W : Type w} (M : ProdFreeNonstdSquareRModel α W)
    (B : ProdFreeFormula α) : M.SatisfiesSequent ⟨[], B⟩ ↔ SetRel.id ⊆ M.val B := by
  rw [satisfiesSequent_iff, evalAntecedentSquare_nil]

/-- Currying invariance for sequent satisfaction in a `ProdFreeNonstdSquareRModel`. -/
theorem satisfiesSequent_curryLeft_iff {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) (Φ : List (ProdFreeFormula α))
    (B : ProdFreeFormula α) :
    M.SatisfiesSequent ⟨Φ, B⟩ ↔
      M.SatisfiesSequent ⟨[], ProdFreeFormula.curryLeft Φ B⟩ := by
  induction Φ generalizing B with
  | nil => rfl
  | cons A Φ ih =>
    rw [ProdFreeFormula.curryLeft_cons, ← ih]
    simp only [satisfiesSequent_iff, evalAntecedentSquare_cons, M.val_ldiv,
      comp_subset_iff_subset_sqLdiv]

/-- Zero-absorption inclusion for antecedents containing $\mathbf{0}$. -/
lemma evalAntecedentSquare_append_zero_subset {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) (Γ Δ : List (ProdFreeFormula α)) :
    evalAntecedentSquare M.val (Γ ++ .zero :: Δ) ⊆ M.zeroRel := by
  have hMap := evalAntecedentSquare_map (id : SetRel W W → SetRel W W) M.val (Γ ++ .zero :: Δ)
  rw [Function.id_comp] at hMap; rw [← hMap]
  simp only [List.map_append, List.map_cons, M.val_zero]
  refine evalAntecedentSquare_mem_zero_subset M.prodFreeClosed M.zeroRel_isZero ?_ ?_ <;>
    · rintro _ h; obtain ⟨A, _, rfl⟩ := List.mem_map.mp h; exact M.val_mem A

private lemma evalAntecedentSquare_append_one_left {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) :
    ∀ {Γ : List (ProdFreeFormula α)}, Γ ≠ [] →
      evalAntecedentSquare M.val (Γ ++ [.one]) = evalAntecedentSquare M.val Γ
  | [], hne => absurd rfl hne
  | [G], _ => by
    rw [List.singleton_append, evalAntecedentSquare_cons, evalAntecedentSquare_cons,
      evalAntecedentSquare_nil, evalAntecedentSquare_singleton, M.val_one, SetRel.comp_id,
      M.unitRel_isUnit.comp_right (M.val_mem G)]
  | G₁ :: G₂ :: Γ, _ => by
    rw [List.cons_append, evalAntecedentSquare_cons, evalAntecedentSquare_cons,
      evalAntecedentSquare_append_one_left M (List.cons_ne_nil G₂ Γ)]

/-- Eliminating $\mathbf{1}$ from a non-empty surrounding antecedent in a
`ProdFreeNonstdSquareRModel`. -/
lemma evalAntecedentSquare_append_one_of_ne {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) {Γ Δ : List (ProdFreeFormula α)}
    (hne : Γ ≠ [] ∨ Δ ≠ []) :
    evalAntecedentSquare M.val (Γ ++ .one :: Δ) = evalAntecedentSquare M.val (Γ ++ Δ) := by
  cases Δ with
  | nil =>
    rw [List.append_nil]; exact evalAntecedentSquare_append_one_left M (hne.resolve_right (· rfl))
  | cons D Δ' =>
    rw [evalAntecedentSquare_append, evalAntecedentSquare_append, evalAntecedentSquare_cons,
      evalAntecedentSquare_cons, M.val_one,
      ← SetRel.comp_assoc M.unitRel (M.val D) (evalAntecedentSquare M.val Δ'),
      M.unitRel_isUnit.comp_left (M.val_mem D)]

end ProdFreeNonstdSquareRModel

/-- Semantic entailment for $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ over
product-free non-standard square R-models. -/
def ProdFreeNonstdSemanticallyEntails {α : Type u}
    (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)) : Prop :=
  SemanticallyEntails (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) H s

/-- Definitional unfolding lemma for `ProdFreeNonstdSemanticallyEntails`. -/
lemma prodFreeNonstdSemanticallyEntails_def {α : Type u}
    (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)) :
    ProdFreeNonstdSemanticallyEntails H s ↔
      SemanticallyEntails (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
        (fun M t => M.2.SatisfiesSequent t) H s := Iff.rfl

/-- Characterization of `ProdFreeNonstdSemanticallyEntails`. -/
@[simp, grind =] lemma prodFreeNonstdSemanticallyEntails_iff {α : Type u}
    (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)) :
    ProdFreeNonstdSemanticallyEntails H s ↔
      ∀ (W : Type u) (M : ProdFreeNonstdSquareRModel α W),
        (∀ h ∈ H, M.SatisfiesSequent h) → M.SatisfiesSequent s := by
  rw [prodFreeNonstdSemanticallyEntails_def, semanticallyEntails_iff, Sigma.forall]; simp

/-- Strong soundness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
def ProdFreeNonstdLEDwuzIsStronglySound (α : Type u) : Prop :=
  IsStronglySound (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEDwuzDeriv H s.antecedent s.succedent)

/-- Characterization of `ProdFreeNonstdLEDwuzIsStronglySound`. -/
@[simp, grind =] lemma prodFreeNonstdLEDwuzIsStronglySound_iff (α : Type u) :
    ProdFreeNonstdLEDwuzIsStronglySound α ↔
      ∀ (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)),
        LEDwuzDeriv H s.antecedent s.succedent → ProdFreeNonstdSemanticallyEntails H s := Iff.rfl

/-- Strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
def ProdFreeNonstdLEDwuzIsStronglyComplete (α : Type u) : Prop :=
  IsStronglyComplete (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEDwuzDeriv H s.antecedent s.succedent)

/-- Characterization of `ProdFreeNonstdLEDwuzIsStronglyComplete`. -/
@[simp, grind =] lemma prodFreeNonstdLEDwuzIsStronglyComplete_iff (α : Type u) :
    ProdFreeNonstdLEDwuzIsStronglyComplete α ↔
      ∀ (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)),
        ProdFreeNonstdSemanticallyEntails H s → LEDwuzDeriv H s.antecedent s.succedent := Iff.rfl

/-- Weak soundness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
def ProdFreeNonstdLEDwuzIsWeaklySound (α : Type u) : Prop :=
  IsWeaklySound (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEDwuzDeriv H s.antecedent s.succedent)

/-- Characterization of `ProdFreeNonstdLEDwuzIsWeaklySound`. -/
@[simp, grind =] lemma prodFreeNonstdLEDwuzIsWeaklySound_iff (α : Type u) :
    ProdFreeNonstdLEDwuzIsWeaklySound α ↔ ∀ (s : Sequent (ProdFreeFormula α)),
      LEDwuzDeriv ∅ s.antecedent s.succedent →
      ∀ (W : Type u) (M : ProdFreeNonstdSquareRModel α W), M.SatisfiesSequent s := by
  simp only [ProdFreeNonstdLEDwuzIsWeaklySound, isWeaklySound_iff, Set.mem_univ,
    forall_true_left, Sigma.forall]

/-- Weak completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
def ProdFreeNonstdLEDwuzIsWeaklyComplete (α : Type u) : Prop :=
  IsWeaklyComplete (Mod := Σ W : Type u, ProdFreeNonstdSquareRModel α W) Set.univ
    (fun M t => M.2.SatisfiesSequent t) (fun H s => LEDwuzDeriv H s.antecedent s.succedent)

/-- Characterization of `ProdFreeNonstdLEDwuzIsWeaklyComplete`. -/
@[simp, grind =] lemma prodFreeNonstdLEDwuzIsWeaklyComplete_iff (α : Type u) :
    ProdFreeNonstdLEDwuzIsWeaklyComplete α ↔ ∀ (s : Sequent (ProdFreeFormula α)),
      (∀ (W : Type u) (M : ProdFreeNonstdSquareRModel α W), M.SatisfiesSequent s) →
      LEDwuzDeriv ∅ s.antecedent s.succedent := by
  simp only [ProdFreeNonstdLEDwuzIsWeaklyComplete, isWeaklyComplete_iff, Set.mem_univ,
    forall_true_left, Sigma.forall]

/-- Universe-polymorphic strong soundness of `LEDwuzDeriv` in any
`ProdFreeNonstdSquareRModel`. -/
theorem LEDwuzDeriv.sound {α : Type u} {W : Type w} (M : ProdFreeNonstdSquareRModel α W)
    {H : Set (Sequent (ProdFreeFormula α))} (hSat : ∀ s ∈ H, M.SatisfiesSequent s)
    {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α} (hd : LEDwuzDeriv H Φ B) :
    M.SatisfiesSequent ⟨Φ, B⟩ := by
  rw [ProdFreeNonstdSquareRModel.satisfiesSequent_iff]
  induction hd with
  | hyp hs => exact hSat _ hs
  | axId A => rw [evalAntecedentSquare_singleton]
  | cut _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons] at ih₂ ⊢
    rw [SetRel.comp_assoc]
    exact (SetRel.comp_subset_comp_right (SetRel.comp_subset_comp_left ih₁)).trans ih₂
  | @ldivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_ldiv] at ih₂ ⊢
    rw [SetRel.comp_assoc]; refine (SetRel.comp_subset_comp_right ?_).trans ih₂
    rw [← SetRel.comp_assoc]
    exact SetRel.comp_subset_comp_left
      ((SetRel.comp_subset_comp_left ih₁).trans (comp_sqLdiv_subset (M.val A) (M.val B)))
  | ldivR _ ih =>
    rw [evalAntecedentSquare_cons] at ih; rw [M.val_ldiv]
    exact comp_subset_iff_subset_sqLdiv.mp ih
  | @rdivL Γ Φ Δ A B C _ _ ih₁ ih₂ =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_rdiv] at ih₂ ⊢
    rw [SetRel.comp_assoc, SetRel.comp_assoc]; refine (SetRel.comp_subset_comp_right ?_).trans ih₂
    rw [← SetRel.comp_assoc]
    exact SetRel.comp_subset_comp_left
      ((SetRel.comp_subset_comp_right ih₁).trans (sqRdiv_comp_subset (M.val B) (M.val A)))
  | rdivR _ ih =>
    rw [evalAntecedentSquare_append, evalAntecedentSquare_singleton] at ih
    rw [M.val_rdiv]; exact comp_subset_iff_subset_sqRdiv.mp ih
  | interL1 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_left)).trans ih
  | interL2 _ ih =>
    simp only [evalAntecedentSquare_append, evalAntecedentSquare_cons, M.val_inter] at ih ⊢
    exact (SetRel.comp_subset_comp_right
      (SetRel.comp_subset_comp_left Set.inter_subset_right)).trans ih
  | interR _ _ ih₁ ih₂ => rw [M.val_inter]; exact Set.subset_inter ih₁ ih₂
  | @zeroL Γ Δ C =>
    exact (M.evalAntecedentSquare_append_zero_subset Γ Δ).trans
      (M.zeroRel_isZero.subset_mem (M.val_mem C))
  | @oneL Γ Δ C _ ih =>
    by_cases hne : Γ ≠ [] ∨ Δ ≠ []
    · rw [M.evalAntecedentSquare_append_one_of_ne hne]; exact ih
    · push Not at hne; rcases hne with ⟨rfl, rfl⟩
      simp only [List.nil_append, evalAntecedentSquare_singleton, evalAntecedentSquare_nil,
        M.val_one] at ih ⊢
      exact (familyUnit_subset_iff_id_subset_of_prodFree M.prodFreeClosed M.unitRel_isUnit
        (M.val_mem C)).mpr ih
  | oneR =>
    rw [evalAntecedentSquare_nil, M.val_one]
    exact id_subset_familyUnit_of_prodFree M.prodFreeClosed M.unitRel_isUnit

/-- Strong soundness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
theorem ledwuz_isStronglySound (α : Type u) : ProdFreeNonstdLEDwuzIsStronglySound α := by
  rw [prodFreeNonstdLEDwuzIsStronglySound_iff]; intro H s hd
  rw [prodFreeNonstdSemanticallyEntails_iff]; intro W M hSat; exact hd.sound M hSat

/-- Weak soundness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
theorem ledwuz_isWeaklySound (α : Type u) : ProdFreeNonstdLEDwuzIsWeaklySound α :=
  (ledwuz_isStronglySound α).isWeaklySound

/-! ### Counterexample to Weak Soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ -/

/-- Componentwise partial order $\le$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def prodOrderLe : SetRel (ℤ × ℤ) (ℤ × ℤ) :=
  { p | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 }

/-- Definitional unfolding lemma for `prodOrderLe`. -/
lemma prodOrderLe_def :
    prodOrderLe = { p : (ℤ × ℤ) × (ℤ × ℤ) | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 } := by
  rw [prodOrderLe]

/-- Membership characterization for `prodOrderLe`. -/
@[simp, grind =] lemma mem_prodOrderLe (u v : ℤ × ℤ) :
    (u, v) ∈ prodOrderLe ↔ u.1 ≤ v.1 ∧ u.2 ≤ v.2 := by rw [prodOrderLe]; rfl

/-- Strict componentwise partial order $<$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def prodOrderLt : SetRel (ℤ × ℤ) (ℤ × ℤ) :=
  { p | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ p.1 ≠ p.2 }

/-- Definitional unfolding lemma for `prodOrderLt`. -/
lemma prodOrderLt_def :
    prodOrderLt = { p : (ℤ × ℤ) × (ℤ × ℤ) | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ p.1 ≠ p.2 } := by
  rw [prodOrderLt]

/-- Membership characterization for `prodOrderLt`. -/
@[simp, grind =] lemma mem_prodOrderLt (u v : ℤ × ℤ) :
    (u, v) ∈ prodOrderLt ↔ u.1 ≤ v.1 ∧ u.2 ≤ v.2 ∧ u ≠ v := by rw [prodOrderLt]; rfl

/-- Two-element family $\{<, \le\}$ on $\mathbb{Z} \times \mathbb{Z}$ closed under divisions and
intersection but not under composition. -/
def prodOrderFamily : Set (SetRel (ℤ × ℤ) (ℤ × ℤ)) := {prodOrderLt, prodOrderLe}

/-- Definitional unfolding lemma for `prodOrderFamily`. -/
lemma prodOrderFamily_def : prodOrderFamily = {prodOrderLt, prodOrderLe} := by
  rw [prodOrderFamily]

/-- Membership characterization for `prodOrderFamily`. -/
@[simp, grind =] lemma mem_prodOrderFamily (R : SetRel (ℤ × ℤ) (ℤ × ℤ)) :
    R ∈ prodOrderFamily ↔ R = prodOrderLt ∨ R = prodOrderLe := by rw [prodOrderFamily]; rfl

private lemma prodOrderLt_subset_prodOrderLe : prodOrderLt ⊆ prodOrderLe := fun ⟨u, v⟩ h =>
  (mem_prodOrderLe u v).mpr ⟨((mem_prodOrderLt u v).mp h).1, ((mem_prodOrderLt u v).mp h).2.1⟩

private lemma prodOrderLe_comp_prodOrderLe :
    SetRel.comp prodOrderLe prodOrderLe = prodOrderLe := by
  ext ⟨u, v⟩; simp only [SetRel.mem_comp, mem_prodOrderLe]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩,
    fun h => ⟨u, ⟨le_rfl, le_rfl⟩, h⟩⟩

private lemma prodOrderLe_comp_prodOrderLt :
    SetRel.comp prodOrderLe prodOrderLt = prodOrderLt := by
  ext ⟨u, v⟩; simp only [SetRel.mem_comp, mem_prodOrderLe, mem_prodOrderLt]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1.1.trans h2.1, h1.2.trans h2.2.1, ?_⟩,
    fun h => ⟨u, ⟨le_rfl, le_rfl⟩, h⟩⟩
  intro huv; subst huv
  exact h2.2.2 (Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h2.2.1 h1.2))

private lemma prodOrderLt_comp_prodOrderLe :
    SetRel.comp prodOrderLt prodOrderLe = prodOrderLt := by
  ext ⟨u, v⟩; simp only [SetRel.mem_comp, mem_prodOrderLe, mem_prodOrderLt]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2, ?_⟩,
    fun h => ⟨v, h, ⟨le_rfl, le_rfl⟩⟩⟩
  intro huv; subst huv
  exact h1.2.2 (Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2.1 h2.2))

private lemma sqLdiv_prodOrderLt_le_subset (y z : ℤ × ℤ)
    (h : ∀ x : ℤ × ℤ, (x, y) ∈ prodOrderLt → (x, z) ∈ prodOrderLe) :
    (y, z) ∈ prodOrderLe := by
  have h1 := (mem_prodOrderLe _ z).mp (h (y.1, y.2 - 1) ((mem_prodOrderLt _ _).mpr
    ⟨le_rfl, by omega, fun heq => by have := congrArg Prod.snd heq; omega⟩))
  have h2 := (mem_prodOrderLe _ z).mp (h (y.1 - 1, y.2) ((mem_prodOrderLt _ _).mpr
    ⟨by omega, le_rfl, fun heq => by have := congrArg Prod.fst heq; omega⟩))
  exact (mem_prodOrderLe y z).mpr ⟨h1.1, h2.2⟩

private lemma sqRdiv_prodOrderLe_lt_subset (x y : ℤ × ℤ)
    (h : ∀ z : ℤ × ℤ, (y, z) ∈ prodOrderLt → (x, z) ∈ prodOrderLe) :
    (x, y) ∈ prodOrderLe := by
  have h1 := (mem_prodOrderLe x _).mp (h (y.1, y.2 + 1) ((mem_prodOrderLt _ _).mpr
    ⟨le_rfl, by omega, fun heq => by have := congrArg Prod.snd heq; omega⟩))
  have h2 := (mem_prodOrderLe x _).mp (h (y.1 + 1, y.2) ((mem_prodOrderLt _ _).mpr
    ⟨by omega, le_rfl, fun heq => by have := congrArg Prod.fst heq; omega⟩))
  exact (mem_prodOrderLe x y).mpr ⟨h1.1, h2.2⟩

/-- Closure of `prodOrderFamily` under $\backslash$, $/$, and $\cap$. -/
theorem isProdFreeRelClosed_prodOrderFamily : IsProdFreeRelClosed prodOrderFamily := by
  refine ⟨?_, ?_, ?_⟩ <;> intro R S hR hS <;>
    rcases (mem_prodOrderFamily R).mp hR with rfl | rfl <;>
    rcases (mem_prodOrderFamily S).mp hS with rfl | rfl <;>
    rw [mem_prodOrderFamily]
  · refine Or.inr (Set.Subset.antisymm (fun ⟨y, z⟩ h => sqLdiv_prodOrderLt_le_subset y z
      fun x hx => prodOrderLt_subset_prodOrderLe (h.2 x hx)) ?_)
    rw [← comp_subset_iff_subset_sqLdiv, prodOrderLt_comp_prodOrderLe]
  · refine Or.inr (Set.Subset.antisymm (fun ⟨y, z⟩ h => sqLdiv_prodOrderLt_le_subset y z h.2) ?_)
    rw [← comp_subset_iff_subset_sqLdiv, prodOrderLt_comp_prodOrderLe]
    exact prodOrderLt_subset_prodOrderLe
  · refine Or.inl (Set.Subset.antisymm (fun ⟨y, _⟩ h => h.2 y ((mem_prodOrderLe y y).mpr
      ⟨le_rfl, le_rfl⟩)) ?_)
    rw [← comp_subset_iff_subset_sqLdiv, prodOrderLe_comp_prodOrderLt]
  · refine Or.inr (Set.Subset.antisymm (fun ⟨y, _⟩ h => h.2 y ((mem_prodOrderLe y y).mpr
      ⟨le_rfl, le_rfl⟩)) ?_)
    rw [← comp_subset_iff_subset_sqLdiv, prodOrderLe_comp_prodOrderLe]
  · refine Or.inr (Set.Subset.antisymm (fun ⟨x, y⟩ h => sqRdiv_prodOrderLe_lt_subset x y
      fun z hz => prodOrderLt_subset_prodOrderLe (h.2 z hz)) ?_)
    rw [← comp_subset_iff_subset_sqRdiv, prodOrderLe_comp_prodOrderLt]
  · refine Or.inl (Set.Subset.antisymm (fun ⟨_, y⟩ h => h.2 y ((mem_prodOrderLe y y).mpr
      ⟨le_rfl, le_rfl⟩)) ?_)
    rw [← comp_subset_iff_subset_sqRdiv, prodOrderLt_comp_prodOrderLe]
  · refine Or.inr (Set.Subset.antisymm (fun ⟨x, y⟩ h => sqRdiv_prodOrderLe_lt_subset x y h.2) ?_)
    rw [← comp_subset_iff_subset_sqRdiv, prodOrderLe_comp_prodOrderLt]
    exact prodOrderLt_subset_prodOrderLe
  · refine Or.inr (Set.Subset.antisymm (fun ⟨_, y⟩ h => h.2 y ((mem_prodOrderLe y y).mpr
      ⟨le_rfl, le_rfl⟩)) ?_)
    rw [← comp_subset_iff_subset_sqRdiv, prodOrderLe_comp_prodOrderLe]
  · exact Or.inl (Set.inter_self _)
  · exact Or.inl (Set.inter_eq_left.mpr prodOrderLt_subset_prodOrderLe)
  · exact Or.inl (Set.inter_eq_right.mpr prodOrderLt_subset_prodOrderLe)
  · exact Or.inr (Set.inter_self _)

/-- `prodOrderLe` is the $\mathcal{A}$-unit of `prodOrderFamily`. -/
theorem isFamilyUnit_prodOrderFamily : IsFamilyUnit prodOrderFamily prodOrderLe := by
  refine ⟨(mem_prodOrderFamily _).mpr (Or.inr rfl), ?_, ?_⟩
  · intro R hR; rcases (mem_prodOrderFamily R).mp hR with rfl | rfl
    · exact prodOrderLe_comp_prodOrderLt
    · exact prodOrderLe_comp_prodOrderLe
  · intro R hR; rcases (mem_prodOrderFamily R).mp hR with rfl | rfl
    · exact prodOrderLt_comp_prodOrderLe
    · exact prodOrderLe_comp_prodOrderLe

/-- `prodOrderLt` is the $\mathcal{A}$-zero of `prodOrderFamily`. -/
theorem isFamilyZero_prodOrderFamily : IsFamilyZero prodOrderFamily prodOrderLt := by
  refine ⟨(mem_prodOrderFamily _).mpr (Or.inl rfl), ?_⟩
  intro R hR; rcases (mem_prodOrderFamily R).mp hR with rfl | rfl
  · exact Set.Subset.rfl
  · exact prodOrderLt_subset_prodOrderLe

/-- Failure of the reverse zero-absorption inclusion $Z_{\mathcal{A}} \subseteq Z_{\mathcal{A}}
\circ Z_{\mathcal{A}}$ in `prodOrderFamily` on $\mathbb{Z} \times \mathbb{Z}$, witnessed by
$((0, 0), (1, 0))$. -/
theorem not_prodOrderLt_subset_comp_self :
    ¬ (prodOrderLt ⊆ SetRel.comp prodOrderLt prodOrderLt) := by
  intro hSub
  have hmem : ((0, 0), (1, 0)) ∈ prodOrderLt := (mem_prodOrderLt _ _).mpr
    ⟨by omega, le_rfl, fun h => by have := congrArg Prod.fst h; omega⟩
  have hcomp := hSub hmem
  rw [SetRel.mem_comp] at hcomp
  rcases hcomp with ⟨⟨m₁, m₂⟩, hm1, hm2⟩
  rw [mem_prodOrderLt] at hm1 hm2
  have hm2_eq : m₂ = 0 := by omega
  subst hm2_eq
  rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl
  · exact hm1.2.2 rfl
  · exact hm2.2.2 rfl

/-- The sequent $\mathbf{0} \to \mathbf{0} \cdot r$ is derivable in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem lewuzDeriv_zero_mul_var {α : Type u} (r : α) :
    LEwuzDeriv (∅ : Set (Sequent (Formula α))) [.zero] (.mul .zero (.var r)) :=
  .zeroL (Γ := []) (Δ := [])

/-- Any `FullFormulaSquareModel α (ℤ × ℤ)` with `val .zero = prodOrderLt` and
`val (.var r) = prodOrderLt` falsifies $\mathbf{0} \to \mathbf{0} \cdot r$. -/
theorem not_satisfies_zero_mul_var_prodOrder {α : Type u} (r : α)
    (M : FullFormulaSquareModel α (ℤ × ℤ))
    (hzero : M.val .zero = prodOrderLt) (hr : M.val (.var r) = prodOrderLt) :
    ¬ M.SatisfiesSequent ⟨[.zero], .mul .zero (.var r)⟩ := by
  rw [FullFormulaSquareModel.satisfiesSequent_iff, evalAntecedentSquare_singleton, M.val_mul,
    hzero, hr]
  exact not_prodOrderLt_subset_comp_self

/-- Failure of weak soundness of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ w.r.t.
valuations extending a product-free closed family with $\mathcal{A}$-unit and
$\mathcal{A}$-zero. -/
theorem not_lewuz_weaklySound_on_prodFreeNonstd {α : Type u} (r : α) :
    LEwuzDeriv (∅ : Set (Sequent (Formula α))) [.zero] (.mul .zero (.var r)) ∧
    ∃ (W : Type) (F : Set (SetRel W W)) (M : FullFormulaSquareModel α W),
      IsProdFreeRelClosed F ∧ IsFamilyUnit F (M.val .one) ∧
      IsFamilyZero F (M.val .zero) ∧ (∀ A : ProdFreeFormula α, M.val A.toFormula ∈ F) ∧
      ¬ M.SatisfiesSequent ⟨[.zero], .mul .zero (.var r)⟩ := by
  let val : Formula α → SetRel (ℤ × ℤ) (ℤ × ℤ) :=
    NonstdSquareRModel.evalNonstdAtom prodOrderLe prodOrderLt (fun _ => prodOrderLt)
  let M : FullFormulaSquareModel α (ℤ × ℤ) :=
    { nonempty := inferInstance, val := val
      val_mul := fun _ _ => by simp [val], val_ldiv := fun _ _ => by simp [val]
      val_rdiv := fun _ _ => by simp [val], val_inter := fun _ _ => by simp [val] }
  refine ⟨lewuzDeriv_zero_mul_var r, ℤ × ℤ, prodOrderFamily, M,
    isProdFreeRelClosed_prodOrderFamily,
    by simpa [M, val] using isFamilyUnit_prodOrderFamily,
    by simpa [M, val] using isFamilyZero_prodOrderFamily, ?_,
    not_satisfies_zero_mul_var_prodOrder r M (by simp [M, val]) (by simp [M, val])⟩
  intro A; induction A with
  | var _ | zero | one => simp [M, val]
  | ldiv _ _ iA iB => simpa [M.val_ldiv] using
      isProdFreeRelClosed_prodOrderFamily.sqLdiv_mem iA iB
  | rdiv _ _ iB iA => simpa [M.val_rdiv] using
      isProdFreeRelClosed_prodOrderFamily.sqRdiv_mem iB iA
  | inter _ _ iA iB => simpa [M.val_inter] using
      isProdFreeRelClosed_prodOrderFamily.inter_mem iA iB

/-! ### $\mathcal{H}$-Universal Model and Strong Completeness (Theorems 7.4 and 7.6) -/

/-- Canonical valuation on a `FiniteRelGraph (formulaGraphSystem α H_F)` assigning to each
product-free formula `A` the edges whose label derives `A` from `H_F` in
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
def hUnivVal {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (A : ProdFreeFormula α) :
    SetRel G.V G.V :=
  { p | p ∈ G.E ∧ LEwuzDeriv H_F [G.ℓ p.1 p.2] A.toFormula }

/-- Definitional unfolding lemma for `hUnivVal`. -/
lemma hUnivVal_def {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (A : ProdFreeFormula α) :
    hUnivVal G A = { p | p ∈ G.E ∧ LEwuzDeriv H_F [G.ℓ p.1 p.2] A.toFormula } := by
  rw [hUnivVal]

/-- Membership characterization for `hUnivVal`. -/
@[simp, grind =] lemma mem_hUnivVal {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (A : ProdFreeFormula α) (x y : G.V) :
    (x, y) ∈ hUnivVal G A ↔ (x, y) ∈ G.E ∧ LEwuzDeriv H_F [G.ℓ x y] A.toFormula := by
  rw [hUnivVal]; rfl

/-- Family of relations in the $\mathcal{H}$-universal model. -/
def hUnivFamily {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) : Set (SetRel G.V G.V) :=
  Set.range (hUnivVal G)

/-- Definitional unfolding lemma for `hUnivFamily`. -/
lemma hUnivFamily_def {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    hUnivFamily G = Set.range (hUnivVal G) := by rw [hUnivFamily]

/-- Membership characterization for `hUnivFamily`. -/
@[simp, grind =] lemma mem_hUnivFamily {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (R : SetRel G.V G.V) :
    R ∈ hUnivFamily G ↔ ∃ A : ProdFreeFormula α, hUnivVal G A = R := by
  rw [hUnivFamily]; rfl

private lemma graph_loop_one {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (x : G.V) : G.ℓ x x = .one := by
  simpa only [formulaGraphSystem_one] using G.loop_one x

private lemma graph_cdot1 {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) {x y z : G.V}
    (hxy : (x, y) ∈ G.E) (hyz : (y, z) ∈ G.E) :
    LEwuzDeriv H_F [G.ℓ x z] (.mul (G.ℓ x y) (G.ℓ y z)) := by
  have h := G.cdot1 x y z hxy hyz; rwa [formulaGraphSystem_prov, formulaGraphSystem_mul] at h

/-- Homomorphism law for left division in the $\mathcal{H}$-universal valuation. -/
theorem hUnivVal_ldiv {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (A B : ProdFreeFormula α) :
    hUnivVal G (.ldiv A B) = sqLdiv (hUnivVal G A) (hUnivVal G B) := by
  ext ⟨y, z⟩; change (y, z) ∈ hUnivVal G (.ldiv A B) ↔ (y, z) ∈ sqLdiv (hUnivVal G A) _
  simp only [sqLdiv_def, relLdiv_def, Set.mem_ofPred_eq, Set.mem_univ, true_and, mem_hUnivVal]
  constructor
  · rintro ⟨hyz, hd⟩ x ⟨hxy, hA⟩
    refine ⟨@SetRel.trans _ G.E _ _ _ G.trans hxy hyz, ?_⟩
    have hcutA : LEwuzDeriv H_F [G.ℓ x y, .ldiv A.toFormula B.toFormula] B.toFormula := by
      simpa using LEwuzDeriv.cut (Γ := []) (Δ := [.ldiv A.toFormula B.toFormula]) hA
        (LEwuzDeriv.ldiv_eval_seq A.toFormula B.toFormula)
    exact LEwuzDeriv.cutHead (graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := [])
      (by simpa using LEwuzDeriv.cut (Γ := [G.ℓ x y]) (Δ := []) hd hcutA))
  · intro hfor
    obtain ⟨x, hxy, hℓxy, hedg, hℓxz⟩ := G.aprev_singleton y z A.toFormula
    rw [formulaGraphSystem_mul] at hℓxy hℓxz; rw [formulaGraphSystem_one] at hℓxy
    have hxA : (x, y) ∈ hUnivVal G A :=
      (mem_hUnivVal G A x y).mpr ⟨hxy, by rw [hℓxy]; exact LEwuzDeriv.mul_one_to A.toFormula⟩
    obtain ⟨hxz, hB⟩ := hfor x hxA
    have hyz : (y, z) ∈ G.E := hedg.mp hxz
    refine ⟨hyz, .ldivR ?_⟩; rw [hℓxz hyz] at hB
    exact LEwuzDeriv.cutHead
      (.mulR (Φ := [A.toFormula]) (Δ := [G.ℓ y z]) (.axId _) (.axId _)) hB

/-- Homomorphism law for right division in the $\mathcal{H}$-universal valuation. -/
theorem hUnivVal_rdiv {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (B A : ProdFreeFormula α) :
    hUnivVal G (.rdiv B A) = sqRdiv (hUnivVal G B) (hUnivVal G A) := by
  ext ⟨x, y⟩; change (x, y) ∈ hUnivVal G (.rdiv B A) ↔ (x, y) ∈ sqRdiv (hUnivVal G B) _
  simp only [sqRdiv_def, relRdiv_def, Set.mem_ofPred_eq, Set.mem_univ, true_and, mem_hUnivVal]
  constructor
  · rintro ⟨hxy, hd⟩ z ⟨hyz, hA⟩
    refine ⟨@SetRel.trans _ G.E _ _ _ G.trans hxy hyz, ?_⟩
    have hcutA : LEwuzDeriv H_F [.rdiv B.toFormula A.toFormula, G.ℓ y z] B.toFormula := by
      simpa using LEwuzDeriv.cut (Γ := [.rdiv B.toFormula A.toFormula]) (Δ := []) hA
        (LEwuzDeriv.rdiv_eval_seq B.toFormula A.toFormula)
    exact LEwuzDeriv.cutHead (graph_cdot1 G hxy hyz) (.mulL (Γ := []) (Δ := [])
      (by simpa using LEwuzDeriv.cut (Γ := []) (Δ := [G.ℓ y z]) hd hcutA))
  · intro hfor
    obtain ⟨z, hyz, hℓyz, hedg, hℓxz⟩ := G.asucc_singleton x y A.toFormula
    rw [formulaGraphSystem_mul] at hℓyz hℓxz; rw [formulaGraphSystem_one] at hℓyz
    have hzA : (y, z) ∈ hUnivVal G A :=
      (mem_hUnivVal G A y z).mpr ⟨hyz, by rw [hℓyz]; exact LEwuzDeriv.one_mul_to A.toFormula⟩
    obtain ⟨hxz, hB⟩ := hfor z hzA
    have hxy : (x, y) ∈ G.E := hedg.mp hxz
    refine ⟨hxy, .rdivR ?_⟩; rw [hℓxz hxy] at hB
    exact LEwuzDeriv.cutHead (Δ := [])
      (.mulR (Φ := [G.ℓ x y]) (Δ := [A.toFormula]) (.axId _) (.axId _)) hB

/-- Homomorphism law for intersection in the $\mathcal{H}$-universal valuation. -/
theorem hUnivVal_inter {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) (A B : ProdFreeFormula α) :
    hUnivVal G (.inter A B) = hUnivVal G A ∩ hUnivVal G B := by
  ext ⟨x, y⟩; change (x, y) ∈ hUnivVal G (.inter A B) ↔ (x, y) ∈ hUnivVal G A ∩ hUnivVal G B
  simp only [Set.mem_inter_iff, mem_hUnivVal]
  refine ⟨fun ⟨he, hd⟩ => ⟨⟨he, LEwuzDeriv.cutHead hd (LEwuzDeriv.inter_elim_left _ _)⟩,
    ⟨he, LEwuzDeriv.cutHead hd (LEwuzDeriv.inter_elim_right _ _)⟩⟩,
    fun ⟨⟨he, hA⟩, ⟨_, hB⟩⟩ => ⟨he, .interR hA hB⟩⟩

private lemma isProdFreeRelClosed_hUnivFamily {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) : IsProdFreeRelClosed (hUnivFamily G) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro R S hR hS <;>
    obtain ⟨A, rfl⟩ := (mem_hUnivFamily G R).mp hR <;>
    obtain ⟨B, rfl⟩ := (mem_hUnivFamily G S).mp hS <;> rw [mem_hUnivFamily]
  · exact ⟨.ldiv A B, hUnivVal_ldiv G A B⟩
  · exact ⟨.rdiv A B, hUnivVal_rdiv G A B⟩
  · exact ⟨.inter A B, hUnivVal_inter G A B⟩

private lemma id_subset_hUnivVal_one {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) : SetRel.id ⊆ hUnivVal G .one := by
  rintro ⟨x, y⟩ hxy; rw [SetRel.mem_id] at hxy; subst hxy; rw [mem_hUnivVal]
  exact ⟨@SetRel.refl _ G.E G.refl x, by rw [graph_loop_one G x]; exact .axId .one⟩

/-- `hUnivVal G .one` is the $\mathcal{A}$-unit of `hUnivFamily G`, proved explicitly via
`G.cdot1` and derivations through $\mathbf{1} \cdot A$ and $A \cdot \mathbf{1}$. -/
theorem hUnivUnit_isUnit {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    IsFamilyUnit (hUnivFamily G) (hUnivVal G .one) := by
  refine ⟨(mem_hUnivFamily G _).mpr ⟨.one, rfl⟩, ?_, ?_⟩
  · intro R hR; obtain ⟨A, rfl⟩ := (mem_hUnivFamily G R).mp hR
    ext ⟨x, y⟩; change (x, y) ∈ SetRel.comp (hUnivVal G .one) _ ↔ (x, y) ∈ hUnivVal G A
    refine ⟨?_, fun hxy => ⟨x, id_subset_hUnivVal_one G (SetRel.mem_id.mpr rfl), hxy⟩⟩
    rintro ⟨w, hxw, hwy⟩
    obtain ⟨hExw, h1⟩ := (mem_hUnivVal G .one x w).mp hxw
    obtain ⟨hEwy, hA⟩ := (mem_hUnivVal G A w y).mp hwy
    refine (mem_hUnivVal G A x y).mpr ⟨@SetRel.trans _ G.E _ _ _ G.trans hExw hEwy, ?_⟩
    exact LEwuzDeriv.cutHead (graph_cdot1 G hExw hEwy) (LEwuzDeriv.cutHead
      (.mulL (Γ := []) (Δ := []) (.mulR (Φ := [G.ℓ x w]) (Δ := [G.ℓ w y]) h1 hA))
      (LEwuzDeriv.one_mul_to A.toFormula))
  · intro R hR; obtain ⟨A, rfl⟩ := (mem_hUnivFamily G R).mp hR
    ext ⟨x, y⟩; change (x, y) ∈ SetRel.comp _ (hUnivVal G .one) ↔ (x, y) ∈ hUnivVal G A
    refine ⟨?_, fun hxy => ⟨y, hxy, id_subset_hUnivVal_one G (SetRel.mem_id.mpr rfl)⟩⟩
    rintro ⟨w, hxw, hwy⟩
    obtain ⟨hExw, hA⟩ := (mem_hUnivVal G A x w).mp hxw
    obtain ⟨hEwy, h1⟩ := (mem_hUnivVal G .one w y).mp hwy
    refine (mem_hUnivVal G A x y).mpr ⟨@SetRel.trans _ G.E _ _ _ G.trans hExw hEwy, ?_⟩
    exact LEwuzDeriv.cutHead (graph_cdot1 G hExw hEwy) (LEwuzDeriv.cutHead
      (.mulL (Γ := []) (Δ := []) (.mulR (Φ := [G.ℓ x w]) (Δ := [G.ℓ w y]) hA h1))
      (LEwuzDeriv.mul_one_to A.toFormula))

/-- `hUnivVal G .zero` is the $\mathcal{A}$-zero of `hUnivFamily G`. -/
theorem hUnivZero_isZero {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    IsFamilyZero (hUnivFamily G) (hUnivVal G .zero) := by
  refine ⟨(mem_hUnivFamily G _).mpr ⟨.zero, rfl⟩, ?_⟩
  intro R hR; obtain ⟨A, rfl⟩ := (mem_hUnivFamily G R).mp hR
  rintro ⟨x, y⟩ hxy; rw [mem_hUnivVal] at hxy ⊢
  exact ⟨hxy.1, LEwuzDeriv.cutHead hxy.2 (LEwuzDeriv.zero_to A.toFormula)⟩

/-- The $\mathcal{H}$-universal product-free non-standard square R-model induced by a
`FiniteRelGraph (formulaGraphSystem α H_F)`. -/
def hUnivModel {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    ProdFreeNonstdSquareRModel α G.V where
  nonempty := G.nonempty; family := hUnivFamily G
  prodFreeClosed := isProdFreeRelClosed_hUnivFamily G
  unitRel := hUnivVal G .one; unitRel_isUnit := hUnivUnit_isUnit G
  zeroRel := hUnivVal G .zero; zeroRel_isZero := hUnivZero_isZero G
  val := hUnivVal G; val_mem A := (mem_hUnivFamily G _).mpr ⟨A, rfl⟩
  val_ldiv := hUnivVal_ldiv G; val_rdiv := hUnivVal_rdiv G; val_inter := hUnivVal_inter G
  val_one := rfl; val_zero := rfl

/-- Valuation specification of `hUnivModel`. -/
lemma hUnivModel_val {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    (hUnivModel G).val = hUnivVal G := by rw [hUnivModel]

/-- Unit relation specification of `hUnivModel`. -/
@[simp, grind =] lemma hUnivModel_unitRel {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    (hUnivModel G).unitRel = hUnivVal G .one := by rw [hUnivModel]

/-- Zero relation specification of `hUnivModel`. -/
@[simp, grind =] lemma hUnivModel_zeroRel {α : Type u} {H_F : Set (Sequent (Formula α))}
    (G : FiniteRelGraph (formulaGraphSystem α H_F)) :
    (hUnivModel G).zeroRel = hUnivVal G .zero := by rw [hUnivModel]

private lemma hUnivModel_satisfies_hyp {α : Type u} {H : Set (Sequent (ProdFreeFormula α))}
    (G : FiniteRelGraph (formulaGraphSystem α (Sequent.map ProdFreeFormula.toFormula '' H)))
    {s : Sequent (ProdFreeFormula α)} (hs : s ∈ H) : (hUnivModel G).SatisfiesSequent s := by
  have h1 : LEDwuzDeriv H [] (ProdFreeFormula.curryLeft s.antecedent s.succedent) :=
    (LEDwuzDeriv.curryLeft_iff s.antecedent s.succedent).mp (.hyp hs)
  have h3 : LEwuzDeriv (Sequent.map ProdFreeFormula.toFormula '' H) [.one]
      (ProdFreeFormula.curryLeft s.antecedent s.succedent).toFormula :=
    .oneL (Γ := []) (Δ := []) (by simpa using h1.toLEwuzDeriv)
  refine ((hUnivModel G).satisfiesSequent_curryLeft_iff s.antecedent s.succedent).mpr ?_
  rw [ProdFreeNonstdSquareRModel.satisfiesSequent_empty, hUnivModel_val]
  rintro ⟨x, y⟩ hxy; rw [SetRel.mem_id] at hxy; subst hxy; rw [mem_hUnivVal]
  exact ⟨@SetRel.refl _ G.E G.refl x, by rw [graph_loop_one G x]; exact h3⟩

/-- Strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
the class of product-free non-standard square R-models (`Th:strong`). -/
theorem ledwuz_isStronglyComplete (α : Type u) : ProdFreeNonstdLEDwuzIsStronglyComplete α := by
  rw [prodFreeNonstdLEDwuzIsStronglyComplete_iff]; intro H s hsem
  rw [prodFreeNonstdSemanticallyEntails_iff] at hsem
  let H_F : Set (Sequent (Formula α)) := Sequent.map ProdFreeFormula.toFormula '' H
  obtain ⟨G, _⟩ := exists_finiteRelGraph_noCdot2 (formulaGraphSystem α H_F)
  have hSatEmpty : (hUnivModel G).SatisfiesSequent
      ⟨[], ProdFreeFormula.curryLeft s.antecedent s.succedent⟩ :=
    ((hUnivModel G).satisfiesSequent_curryLeft_iff s.antecedent s.succedent).mp
      (by simpa using hsem G.V (hUnivModel G) fun h hh => hUnivModel_satisfies_hyp G hh)
  rw [ProdFreeNonstdSquareRModel.satisfiesSequent_empty, hUnivModel_val] at hSatEmpty
  let x₀ : G.V := Classical.choice G.nonempty
  have hx₀ := (mem_hUnivVal G _ x₀ x₀).mp (hSatEmpty (SetRel.mem_id.mpr rfl))
  rw [graph_loop_one G x₀] at hx₀
  have hNil : LEwuzDeriv H_F []
      (ProdFreeFormula.curryLeft s.antecedent s.succedent).toFormula := by
    simpa using LEwuzDeriv.cut (Γ := []) (Φ := []) (Δ := []) .oneR hx₀.2
  exact (LEDwuzDeriv.curryLeft_iff s.antecedent s.succedent).mpr
    (ledwuzDeriv_iff_lewuzDeriv.mpr (by simpa using hNil))

/-- Equivalence between semantic entailment in product-free non-standard square R-models and
derivability in $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$. -/
theorem ledwuz_entails_iff_deriv {α : Type u}
    (H : Set (Sequent (ProdFreeFormula α))) (s : Sequent (ProdFreeFormula α)) :
    ProdFreeNonstdSemanticallyEntails H s ↔ LEDwuzDeriv H s.antecedent s.succedent :=
  ⟨fun h => (prodFreeNonstdLEDwuzIsStronglyComplete_iff α).mp (ledwuz_isStronglyComplete α) H s h,
   fun hd => (prodFreeNonstdLEDwuzIsStronglySound_iff α).mp (ledwuz_isStronglySound α) H s hd⟩

/-- Weak completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ w.r.t.
product-free non-standard square R-models. -/
theorem ledwuz_isWeaklyComplete (α : Type u) : ProdFreeNonstdLEDwuzIsWeaklyComplete α :=
  (ledwuz_isStronglyComplete α).isWeaklyComplete

private lemma squareRModel_of_prodFreeNonstd {α : Type u} {W : Type w}
    (M : ProdFreeNonstdSquareRModel α W) :
    ∃ M' : SquareRModel α W, ∀ s : Sequent (ProdConstFreeFormula α),
      M'.SatisfiesProdConstFreeSequent s ↔
        M.SatisfiesSequent (s.map ProdConstFreeFormula.toProdFreeFormula) := by
  have _ : Nonempty W := M.nonempty
  let v : ProdConstFreeFormula α → SetRel W W := fun A => M.val A.toProdFreeFormula
  obtain ⟨M', hM'⟩ := SquareRModel.exists_of_prodConstFreeVal v
    (fun A B => M.val_ldiv A.toProdFreeFormula B.toProdFreeFormula)
    (fun B A => M.val_rdiv B.toProdFreeFormula A.toProdFreeFormula)
    (fun A B => M.val_inter A.toProdFreeFormula B.toProdFreeFormula)
  refine ⟨M', fun s => ?_⟩
  rw [SquareRModel.satisfiesProdConstFreeSequent_iff,
    ProdFreeNonstdSquareRModel.satisfiesSequent_iff, Sequent.map_antecedent,
    Sequent.map_succedent, evalAntecedentSquare_map]
  have hFun : M'.val ∘ ProdConstFreeFormula.toConstFreeFormula =
      M.val ∘ ProdConstFreeFormula.toProdFreeFormula := funext hM'
  rw [hFun, hM']

/-- Strong completeness of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ w.r.t. standard square
R-models (`SquareRModel`). -/
theorem ledw_isStronglyComplete (α : Type u) : LEDwIsStronglyComplete α := by
  intro H s hsem
  let H_PF := Sequent.map ProdConstFreeFormula.toProdFreeFormula '' H
  let s_PF := s.map ProdConstFreeFormula.toProdFreeFormula
  have hsem_PF : ProdFreeNonstdSemanticallyEntails H_PF s_PF := by
    rw [prodFreeNonstdSemanticallyEntails_iff]; intro W M_PF hSat_PF
    obtain ⟨M, hM⟩ := squareRModel_of_prodFreeNonstd M_PF
    exact (hM s).mp (hsem ⟨W, M⟩ (Set.mem_univ _) fun h hh =>
      (hM h).mpr (hSat_PF _ (Set.mem_image_of_mem _ hh)))
  have hd_F := ((prodFreeNonstdLEDwuzIsStronglyComplete_iff α).mp
    (ledwuz_isStronglyComplete α) H_PF s_PF hsem_PF).toLEwuzDeriv
  have hEqH : Sequent.map ProdFreeFormula.toFormula '' H_PF =
      Sequent.map ProdConstFreeFormula.toFormula '' H := by
    ext t; simp only [H_PF, Set.mem_image, exists_exists_and_eq_and, Sequent.map_comp]
    exact exists_congr fun u => and_congr_right fun _ => by cases u; simp [Function.comp_def]
  rw [hEqH] at hd_F
  exact ledwDeriv_iff_lewuzDeriv.mpr
    (by simpa [s_PF, List.map_map, Function.comp_def] using hd_F)

/-- Equivalence between semantic entailment in standard square R-models and derivability in
$\mathbf{L}^\Lambda_{\backslash,/}\wedge$. -/
theorem ledw_entails_iff_deriv {α : Type u}
    (H : Set (Sequent (ProdConstFreeFormula α))) (s : Sequent (ProdConstFreeFormula α)) :
    LEDwSemanticallyEntails H s ↔ LEDwDeriv H s.antecedent s.succedent :=
  ⟨fun h => ledw_isStronglyComplete α H s h, fun hd => ledw_isStronglySound α H s hd⟩

end Papers.arxiv_2210_00654
