module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_05509.Duality
public import Papers.arxiv_2206_05509.SyntaxSemantics

/-!
# Comparison with Existing Approaches to Correspondence for Subordination Algebras

Formalizes Section 18 (, lines 2435–2590) of Zhiguang Zhao,
*Correspondence and Canonicity Theory of Quasi-Inequalities and $\Pi_2$-Statements in Modal
Subordination Algebras* (`arXiv:2206.05509v1`):

1. **de Rudder et al.'s tense slanted BAE approach** (`[dRPa21, Def. 6.4 & Prop. 6.7]`,
   `[dRHaSt20, Def. 3.3]`): `TenseSlantedBAE`, `tenseSlantedBAEOfSubord`,
   `subordOfTenseSlantedBAE`, `equivSubordinationTenseSlantedBAE`, `BimodalFormula`, and the
   bimodal Sahlqvist hierarchy (`IsClosedBimodal`, `IsOpenBimodal`, `IsPositiveBimodal`,
   `IsNegativeBimodal`, `IsSPositiveBimodal`, `IsSNegativeBimodal`, `IsGClosedBimodal`,
   `IsGOpenBimodal`, `IsStronglyPositiveBimodal`, `IsSUntiedBimodal`, `IsSSahlqvistBimodal`).
2. **Santoli's binary-modality approach** (`[Sa16, Def. 6.1.1]`): `santoliDia`, `santoliBox`,
   `santoliDia_eq_bot_iff`, `SantoliFormula`, `IsPosDiaFree`, `IsSahlqvistAntecedent`,
   `IsSantoliPositive`, `IsNonSeparating`, `IsGeneralPositive`, `IsSantoliSahlqvist`, and
   `SantoliSahlqvistStatement`.
3. **Balbiani and Kikot's two-layered precontact approach** (`[BaKi12, Secs. 2–3]`):
   `BooleanTerm`, `IsPositiveTerm`, `ContactFormula`, `BooleanTerm.eval`,
   `ContactFormula.Satisfies`, `IsContactNegationFree`, `IsContactPositive`,
   `IsContactSahlqvist`, `IsPrecontact`, and `equivSubordinationPrecontact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.Comparison

open Papers.arxiv_2206_05509

/-! ## Section 18.1: de Rudder et al.'s Tense Slanted BAE Approach -/

section DeRudderComparison

/-- A tense slanted Boolean algebra with expansion (`[dRPa21, Def. 6.4]`): operators
$\Diamond : B \to \mathsf{K}(B^\delta)$ and $\blacksquare : B \to \mathsf{O}(B^\delta)$
forming an adjoint pair $\Diamond a \le e(b) \iff e(a) \le \blacksquare b$. -/
@[ext]
structure TenseSlantedBAE (B Bδ : Type*) [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]
    (emb : BoundedLatticeHom B Bδ) where
  /-- Slanted possibility operator $\Diamond : B \to \mathsf{K}(B^\delta)$. -/
  dia : B → Bδ
  /-- Slanted backward necessity operator $\blacksquare : B \to \mathsf{O}(B^\delta)$. -/
  blackBox : B → Bδ
  /-- Every `dia a` belongs to `CanExt.closedElements emb`. -/
  dia_mem_closed : ∀ a : B, dia a ∈ CanExt.closedElements emb
  /-- Every `blackBox a` belongs to `CanExt.openElements emb`. -/
  blackBox_mem_open : ∀ a : B, blackBox a ∈ CanExt.openElements emb
  /-- Normality of `dia`: $\Diamond \bot = \bot$. -/
  dia_bot : dia ⊥ = ⊥
  /-- Finite additivity of `dia`: $\Diamond(a \sqcup b) = \Diamond a \sqcup \Diamond b$. -/
  dia_sup : ∀ a b : B, dia (a ⊔ b) = dia a ⊔ dia b
  /-- Normality of `blackBox`: $\blacksquare \top = \top$. -/
  blackBox_top : blackBox ⊤ = ⊤
  /-- Multiplicativity of `blackBox`:
  $\blacksquare(a \sqcap b) = \blacksquare a \sqcap \blacksquare b$. -/
  blackBox_inf : ∀ a b : B, blackBox (a ⊓ b) = blackBox a ⊓ blackBox b
  /-- Adjunction: $\Diamond a \le e(b) \iff e(a) \le \blacksquare b$. -/
  adj : ∀ a b : B, dia a ≤ emb b ↔ emb a ≤ blackBox b

namespace TenseSlantedBAE

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]
  {emb : BoundedLatticeHom B Bδ}

/-- `T.dia` is monotone. -/
theorem dia_mono (T : TenseSlantedBAE B Bδ emb) : Monotone T.dia := fun a b hab ↦
  sup_eq_right.mp (by rw [← T.dia_sup, sup_eq_right.mpr hab])

/-- `T.blackBox` is monotone. -/
theorem blackBox_mono (T : TenseSlantedBAE B Bδ emb) : Monotone T.blackBox := fun a b hab ↦
  inf_eq_left.mp (by rw [← T.blackBox_inf, inf_eq_left.mpr hab])

/-- Dual slanted necessity $\Box a \coloneqq (\Diamond a^{\mathrm{c}})^{\mathrm{c}}$. -/
def box (T : TenseSlantedBAE B Bδ emb) (a : B) : Bδ := (T.dia aᶜ)ᶜ

/-- Dual slanted backward possibility
$\Diamondblack a \coloneqq (\blacksquare a^{\mathrm{c}})^{\mathrm{c}}$. -/
def blackDia (T : TenseSlantedBAE B Bδ emb) (a : B) : Bδ := (T.blackBox aᶜ)ᶜ

/-- `T.box a` is open in `CanExt.openElements emb`. -/
theorem box_mem_open (T : TenseSlantedBAE B Bδ emb) (a : B) :
    T.box a ∈ CanExt.openElements emb :=
  CanExt.compl_mem_openElements_iff.mpr (T.dia_mem_closed aᶜ)

/-- `T.blackDia a` is closed in `CanExt.closedElements emb`. -/
theorem blackDia_mem_closed (T : TenseSlantedBAE B Bδ emb) (a : B) :
    T.blackDia a ∈ CanExt.closedElements emb :=
  CanExt.compl_mem_closedElements_iff.mpr (T.blackBox_mem_open aᶜ)

/-- Dual adjunction $\Diamondblack a \le e(b) \iff e(a) \le \Box b$. -/
theorem blackDia_adj_box (T : TenseSlantedBAE B Bδ emb) (a b : B) :
    T.blackDia a ≤ emb b ↔ emb a ≤ T.box b := by
  rw [blackDia, box, compl_le_iff_compl_le, ← map_compl, ← T.adj bᶜ aᶜ, map_compl,
    le_compl_iff_le_compl]

end TenseSlantedBAE

section CorrespondenceSubordSlanted

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]
  (emb : BoundedLatticeHom B Bδ)

private lemma subord_finset_inf {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r)
    {a : B} (s : Finset B) (hs : ∀ b ∈ s, r a b) : r a (s.inf id) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hr.subord_of_le le_top hr.top_subord_top le_rfl
  | insert c t _ ih =>
    rw [Finset.inf_insert, id_eq]
    exact hr.subord_inf (hs c (Finset.mem_insert_self c t))
      (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))

private lemma finset_sup_subord {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r)
    {b : B} (s : Finset B) (hs : ∀ a ∈ s, r a b) : r (s.sup id) b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hr.subord_of_le le_rfl hr.bot_subord_bot bot_le
  | insert c t _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact hr.sup_subord (hs c (Finset.mem_insert_self c t))
      (ih fun a ha ↦ hs a (Finset.mem_insert_of_mem ha))

/-- In any canonical extension `(Bδ, emb)`, `⨅ b (_ : r a b), emb b ≤ emb c` iff `r a c`. -/
theorem biInf_subord_le_emb_iff [CanExt.IsCanonicalExtension emb]
    {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r) (a b : B) :
    (⨅ c ∈ {c : B | r a c}, emb c) ≤ emb b ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ iInf₂_le b hab⟩
  have h' : (⨅ c ∈ {c : B | r a c}, emb c) ≤ ⨆ y ∈ ({b} : Set B), emb y := by simpa using h
  obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := CanExt.exists_finset_inf_id_le_sup_id h'
  exact hr.subord_of_le le_rfl (subord_finset_inf hr X₀ fun c hc ↦ hX₀ hc)
    (hfin.trans (Finset.sup_le fun y hy ↦ (Set.mem_singleton_iff.mp (hY₀ hy)) ▸ le_rfl))

/-- In any canonical extension `(Bδ, emb)`, `emb a ≤ ⨆ c (_ : r c b), emb c` iff `r a b`. -/
theorem emb_le_biSup_subord_iff [CanExt.IsCanonicalExtension emb]
    {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r) (a b : B) :
    emb a ≤ (⨆ c ∈ {c : B | r c b}, emb c) ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ le_iSup₂ (f := fun (c : B) (_ : r c b) ↦ emb c) a hab⟩
  have h' : (⨅ x ∈ ({a} : Set B), emb x) ≤ ⨆ c ∈ {c : B | r c b}, emb c := by simpa using h
  obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := CanExt.exists_finset_inf_id_le_sup_id h'
  exact hr.subord_of_le
    ((Finset.le_inf fun x hx ↦ (Set.mem_singleton_iff.mp (hX₀ hx)) ▸ le_rfl).trans hfin)
    (finset_sup_subord hr Y₀ fun c hc ↦ hY₀ hc) le_rfl

/-- Tense slanted BAE `(B, ⋄_≺, ■_≺)` induced by a subordination `r : B → B → Prop` on a
canonical extension `(Bδ, emb)`: $\Diamond_\prec a = \bigwedge \{e(b) \mid r\,a\,b\}$ and
$\blacksquare_\prec a = \bigvee \{e(b) \mid r\,b\,a\}$. -/
def tenseSlantedBAEOfSubord [CanExt.IsCanonicalExtension emb]
    {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r) :
    TenseSlantedBAE B Bδ emb where
  dia a := ⨅ b ∈ {b : B | r a b}, emb b
  blackBox a := ⨆ b ∈ {b : B | r b a}, emb b
  dia_mem_closed a := ⟨{b : B | r a b}, rfl⟩
  blackBox_mem_open a := ⟨{b : B | r b a}, rfl⟩
  dia_bot := le_bot_iff.mp <| (iInf₂_le (⊥ : B) hr.bot_subord_bot).trans (by simp)
  dia_sup a₁ a₂ := by
    refine le_antisymm ?_ (sup_le
      (le_iInf₂ fun b hb ↦ iInf₂_le b (hr.subord_of_le le_sup_left hb le_rfl))
      (le_iInf₂ fun b hb ↦ iInf₂_le b (hr.subord_of_le le_sup_right hb le_rfl)))
    rw [iInf₂_sup_eq]; refine le_iInf₂ fun b₁ hb₁ ↦ ?_
    rw [sup_iInf₂_eq]; refine le_iInf₂ fun b₂ hb₂ ↦ ?_
    exact (iInf₂_le (b₁ ⊔ b₂) (hr.sup_subord (hr.subord_of_le le_rfl hb₁ le_sup_left)
      (hr.subord_of_le le_rfl hb₂ le_sup_right))).trans (by rw [map_sup])
  blackBox_top := top_le_iff.mp <| (by simp : (⊤ : Bδ) ≤ emb ⊤).trans
    (le_iSup₂ (f := fun (b : B) (_ : r b ⊤) ↦ emb b) ⊤ hr.top_subord_top)
  blackBox_inf a₁ a₂ := by
    refine le_antisymm (le_inf
      (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun (c : B) (_ : r c a₁) ↦ emb c)
        b (hr.subord_of_le le_rfl hb inf_le_left))
      (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun (c : B) (_ : r c a₂) ↦ emb c)
        b (hr.subord_of_le le_rfl hb inf_le_right))) ?_
    simp_rw [iSup_inf_eq]; refine iSup₂_le fun b₁ hb₁ ↦ ?_
    simp_rw [inf_iSup_eq]; refine iSup₂_le fun b₂ hb₂ ↦ ?_
    exact (map_inf emb b₁ b₂).ge.trans (le_iSup₂ (f := fun (c : B) (_ : r c (a₁ ⊓ a₂)) ↦ emb c)
      (b₁ ⊓ b₂) (hr.subord_inf (hr.subord_of_le inf_le_left hb₁ le_rfl)
        (hr.subord_of_le inf_le_right hb₂ le_rfl)))
  adj a b := (biInf_subord_le_emb_iff emb hr a b).trans (emb_le_biSup_subord_iff emb hr a b).symm

/-- Value of `(tenseSlantedBAEOfSubord emb hr).dia`. -/
theorem tenseSlantedBAEOfSubord_dia [CanExt.IsCanonicalExtension emb]
    {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r) (a : B) :
    (tenseSlantedBAEOfSubord emb hr).dia a = ⨅ b ∈ {b : B | r a b}, emb b := rfl

/-- Value of `(tenseSlantedBAEOfSubord emb hr).blackBox`. -/
theorem tenseSlantedBAEOfSubord_blackBox [CanExt.IsCanonicalExtension emb]
    {r : B → B → Prop} (hr : SubordinationAlgebra.IsSubordination r) (a : B) :
    (tenseSlantedBAEOfSubord emb hr).blackBox a = ⨆ b ∈ {b : B | r b a}, emb b := rfl

variable {emb}

/-- Subordination $\prec_\Diamond$ induced by a `TenseSlantedBAE`:
$a \prec_\Diamond b \iff \Diamond a \le e(b)$. -/
def subordOfTenseSlantedBAE (T : TenseSlantedBAE B Bδ emb) (a b : B) : Prop := T.dia a ≤ emb b

/-- Equivalence $a \prec_\Diamond b \iff e(a) \le \blacksquare b$. -/
theorem subordOfTenseSlantedBAE_iff_le_blackBox (T : TenseSlantedBAE B Bδ emb) (a b : B) :
    subordOfTenseSlantedBAE T a b ↔ emb a ≤ T.blackBox b := T.adj a b

/-- `subordOfTenseSlantedBAE T` satisfies `SubordinationAlgebra.IsSubordination`. -/
theorem isSubordination_subordOfTenseSlantedBAE (T : TenseSlantedBAE B Bδ emb) :
    SubordinationAlgebra.IsSubordination (subordOfTenseSlantedBAE T) where
  bot_subord_bot := by simp [subordOfTenseSlantedBAE, T.dia_bot]
  top_subord_top := by simp [subordOfTenseSlantedBAE]
  subord_inf hb hc := by simp only [subordOfTenseSlantedBAE, map_inf]; exact le_inf hb hc
  sup_subord ha hb := by simp only [subordOfTenseSlantedBAE, T.dia_sup]; exact sup_le ha hb
  subord_of_le hab hbc hcd := (T.dia_mono hab).trans (hbc.trans (OrderHomClass.mono emb hcd))

variable (emb)

/-- Exact 1-to-1 bijection (`[dRPa21, Prop. 6.7]`) between subordination relations on `B` and
tense slanted BAEs on any canonical extension `(Bδ, emb)`. -/
noncomputable def equivSubordinationTenseSlantedBAE [CanExt.IsCanonicalExtension emb] :
    {r : B → B → Prop // SubordinationAlgebra.IsSubordination r} ≃ TenseSlantedBAE B Bδ emb where
  toFun r := tenseSlantedBAEOfSubord emb r.2
  invFun T := ⟨subordOfTenseSlantedBAE T, isSubordination_subordOfTenseSlantedBAE T⟩
  left_inv r := by ext a b; exact biInf_subord_le_emb_iff emb r.2 a b
  right_inv T := by
    ext a
    · exact (CanExt.eq_biInf_of_mem_closedElements (T.dia_mem_closed a)).symm
    · have hset : (⨆ b ∈ {b : B | subordOfTenseSlantedBAE T b a}, emb b) =
          ⨆ (b : B) (_ : emb b ≤ T.blackBox a), emb b :=
        iSup_congr fun b ↦ iSup_congr_Prop (T.adj b a) fun _ ↦ rfl
      simpa only [tenseSlantedBAEOfSubord_blackBox, hset] using
        (CanExt.eq_biSup_of_mem_openElements (T.blackBox_mem_open a)).symm

/-- `dia` of the tense slanted BAE associated with a subordination `r`. -/
theorem equivSubordinationTenseSlantedBAE_apply_dia [CanExt.IsCanonicalExtension emb]
    (r : {r : B → B → Prop // SubordinationAlgebra.IsSubordination r}) (a : B) :
    (equivSubordinationTenseSlantedBAE emb r).dia a = ⨅ b ∈ {b : B | r.1 a b}, emb b := rfl

/-- `blackBox` of the tense slanted BAE associated with a subordination `r`. -/
theorem equivSubordinationTenseSlantedBAE_apply_blackBox [CanExt.IsCanonicalExtension emb]
    (r : {r : B → B → Prop // SubordinationAlgebra.IsSubordination r}) (a : B) :
    (equivSubordinationTenseSlantedBAE emb r).blackBox a = ⨆ b ∈ {b : B | r.1 b a}, emb b := rfl

/-- Inverse subordination induced by `T : TenseSlantedBAE B Bδ emb`. -/
theorem equivSubordinationTenseSlantedBAE_symm_apply [CanExt.IsCanonicalExtension emb]
    (T : TenseSlantedBAE B Bδ emb) (a b : B) :
    ((equivSubordinationTenseSlantedBAE emb).symm T).1 a b ↔ T.dia a ≤ emb b := Iff.rfl

end CorrespondenceSubordSlanted

section BimodalSyntax

universe u

/-- Bimodal formulas in the language of tense slanted BAEs (`[dRHaSt20, Def. 3.3]`). -/
inductive BimodalFormula (P : Type u) : Type u
  | var (p : P) : BimodalFormula P
  | bot : BimodalFormula P
  | top : BimodalFormula P
  | neg (φ : BimodalFormula P) : BimodalFormula P
  | and (φ ψ : BimodalFormula P) : BimodalFormula P
  | or (φ ψ : BimodalFormula P) : BimodalFormula P
  | imp (φ ψ : BimodalFormula P) : BimodalFormula P
  | dia (φ : BimodalFormula P) : BimodalFormula P
  | blackDia (φ : BimodalFormula P) : BimodalFormula P
  | box (φ : BimodalFormula P) : BimodalFormula P
  | blackBox (φ : BimodalFormula P) : BimodalFormula P

instance BimodalFormula.instInhabited (P : Type u) : Inhabited (BimodalFormula P) := ⟨.top⟩
instance BimodalFormula.instNontrivial (P : Type u) : Nontrivial (BimodalFormula P) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {P : Type u}

/-- Closed bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
def IsClosedBimodal : BimodalFormula P → Prop
  | .var _ | .bot | .top | .neg (.var _) => True
  | .and φ ψ | .or φ ψ => IsClosedBimodal φ ∧ IsClosedBimodal ψ
  | .dia φ | .blackDia φ => IsClosedBimodal φ
  | _ => False

/-- Open bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
def IsOpenBimodal : BimodalFormula P → Prop
  | .var _ | .bot | .top | .neg (.var _) => True
  | .and φ ψ | .or φ ψ => IsOpenBimodal φ ∧ IsOpenBimodal ψ
  | .box φ | .blackBox φ => IsOpenBimodal φ
  | _ => False

/-- Positive bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
def IsPositiveBimodal : BimodalFormula P → Prop
  | .var _ | .bot | .top => True
  | .and φ ψ | .or φ ψ => IsPositiveBimodal φ ∧ IsPositiveBimodal ψ
  | .dia φ | .blackDia φ | .box φ | .blackBox φ => IsPositiveBimodal φ
  | .neg _ | .imp _ _ => False

/-- Negative bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
def IsNegativeBimodal : BimodalFormula P → Prop
  | .bot | .top | .neg (.var _) => True
  | .and φ ψ | .or φ ψ => IsNegativeBimodal φ ∧ IsNegativeBimodal ψ
  | .dia φ | .blackDia φ | .box φ | .blackBox φ => IsNegativeBimodal φ
  | .var _ | .neg _ | .imp _ _ => False

/-- s-positive bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsSPositiveBimodal : BimodalFormula P → Prop
  | of_closed_pos {φ : BimodalFormula P} :
      IsClosedBimodal φ → IsPositiveBimodal φ → IsSPositiveBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsSPositiveBimodal φ → IsSPositiveBimodal ψ → IsSPositiveBimodal (.and φ ψ)
  | or {φ ψ : BimodalFormula P} :
      IsSPositiveBimodal φ → IsSPositiveBimodal ψ → IsSPositiveBimodal (.or φ ψ)
  | box {φ : BimodalFormula P} : IsSPositiveBimodal φ → IsSPositiveBimodal (.box φ)
  | blackBox {φ : BimodalFormula P} : IsSPositiveBimodal φ → IsSPositiveBimodal (.blackBox φ)

/-- s-negative bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsSNegativeBimodal : BimodalFormula P → Prop
  | of_open_neg {φ : BimodalFormula P} :
      IsOpenBimodal φ → IsNegativeBimodal φ → IsSNegativeBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsSNegativeBimodal φ → IsSNegativeBimodal ψ → IsSNegativeBimodal (.and φ ψ)
  | or {φ ψ : BimodalFormula P} :
      IsSNegativeBimodal φ → IsSNegativeBimodal ψ → IsSNegativeBimodal (.or φ ψ)
  | dia {φ : BimodalFormula P} : IsSNegativeBimodal φ → IsSNegativeBimodal (.dia φ)
  | blackDia {φ : BimodalFormula P} : IsSNegativeBimodal φ → IsSNegativeBimodal (.blackDia φ)

/-- g-closed bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsGClosedBimodal : BimodalFormula P → Prop
  | of_closed {φ : BimodalFormula P} : IsClosedBimodal φ → IsGClosedBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsGClosedBimodal φ → IsGClosedBimodal ψ → IsGClosedBimodal (.and φ ψ)
  | or {φ ψ : BimodalFormula P} :
      IsGClosedBimodal φ → IsGClosedBimodal ψ → IsGClosedBimodal (.or φ ψ)
  | box {φ : BimodalFormula P} : IsGClosedBimodal φ → IsGClosedBimodal (.box φ)
  | blackBox {φ : BimodalFormula P} : IsGClosedBimodal φ → IsGClosedBimodal (.blackBox φ)

/-- g-open bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsGOpenBimodal : BimodalFormula P → Prop
  | of_open {φ : BimodalFormula P} : IsOpenBimodal φ → IsGOpenBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsGOpenBimodal φ → IsGOpenBimodal ψ → IsGOpenBimodal (.and φ ψ)
  | or {φ ψ : BimodalFormula P} :
      IsGOpenBimodal φ → IsGOpenBimodal ψ → IsGOpenBimodal (.or φ ψ)
  | dia {φ : BimodalFormula P} : IsGOpenBimodal φ → IsGOpenBimodal (.dia φ)
  | blackDia {φ : BimodalFormula P} : IsGOpenBimodal φ → IsGOpenBimodal (.blackDia φ)

/-- Boxed variables $\Box^{\mu_1}\blacksquare^{\mu_2}\dots\Box^{\mu_k} p$. -/
def IsBoxedVarBimodal : BimodalFormula P → Prop
  | .var _ => True
  | .box φ | .blackBox φ => IsBoxedVarBimodal φ
  | _ => False

/-- Strongly positive bimodal formulas (`[dRHaSt20, Def. 3.3]`): conjunctions of boxed variables.
-/
inductive IsStronglyPositiveBimodal : BimodalFormula P → Prop
  | of_boxedVar {φ : BimodalFormula P} : IsBoxedVarBimodal φ → IsStronglyPositiveBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsStronglyPositiveBimodal φ → IsStronglyPositiveBimodal ψ →
      IsStronglyPositiveBimodal (.and φ ψ)

/-- s-untied bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsSUntiedBimodal : BimodalFormula P → Prop
  | of_stronglyPositive {φ : BimodalFormula P} :
      IsStronglyPositiveBimodal φ → IsSUntiedBimodal φ
  | of_sNegative {φ : BimodalFormula P} : IsSNegativeBimodal φ → IsSUntiedBimodal φ
  | and {φ ψ : BimodalFormula P} :
      IsSUntiedBimodal φ → IsSUntiedBimodal ψ → IsSUntiedBimodal (.and φ ψ)
  | dia {φ : BimodalFormula P} : IsSUntiedBimodal φ → IsSUntiedBimodal (.dia φ)
  | blackDia {φ : BimodalFormula P} : IsSUntiedBimodal φ → IsSUntiedBimodal (.blackDia φ)

/-- s-Sahlqvist bimodal formulas (`[dRHaSt20, Def. 3.3]`). -/
inductive IsSSahlqvistBimodal : BimodalFormula P → Prop
  | imp {φ₁ φ₂ : BimodalFormula P} :
      IsSUntiedBimodal φ₁ → IsSPositiveBimodal φ₂ → IsSSahlqvistBimodal (.imp φ₁ φ₂)
  | box {φ : BimodalFormula P} : IsSSahlqvistBimodal φ → IsSSahlqvistBimodal (.box φ)
  | blackBox {φ : BimodalFormula P} : IsSSahlqvistBimodal φ → IsSSahlqvistBimodal (.blackBox φ)

/-- Every s-positive formula is positive and g-closed. -/
theorem IsSPositiveBimodal.isPositive_and_isGClosed {φ : BimodalFormula P}
    (h : IsSPositiveBimodal φ) : IsPositiveBimodal φ ∧ IsGClosedBimodal φ := by
  induction h with
  | of_closed_pos hc hp => exact ⟨hp, .of_closed hc⟩
  | and _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, .and ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, .or ih₁.2 ih₂.2⟩
  | box _ ih => exact ⟨ih.1, .box ih.2⟩
  | blackBox _ ih => exact ⟨ih.1, .blackBox ih.2⟩

/-- Every s-negative formula is negative and g-open. -/
theorem IsSNegativeBimodal.isNegative_and_isGOpen {φ : BimodalFormula P}
    (h : IsSNegativeBimodal φ) : IsNegativeBimodal φ ∧ IsGOpenBimodal φ := by
  induction h with
  | of_open_neg ho hn => exact ⟨hn, .of_open ho⟩
  | and _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, .and ih₁.2 ih₂.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, .or ih₁.2 ih₂.2⟩
  | dia _ ih => exact ⟨ih.1, .dia ih.2⟩
  | blackDia _ ih => exact ⟨ih.1, .blackDia ih.2⟩

/-- Every strongly positive formula is s-positive. -/
theorem IsStronglyPositiveBimodal.isSPositive {φ : BimodalFormula P}
    (h : IsStronglyPositiveBimodal φ) : IsSPositiveBimodal φ := by
  induction h with
  | of_boxedVar hbv =>
    rename_i ψ
    induction ψ with
    | var _ => exact .of_closed_pos trivial trivial
    | box _ ih => exact .box (ih hbv)
    | blackBox _ ih => exact .blackBox (ih hbv)
    | bot | top | neg _ | and _ _ | or _ _ | imp _ _ | dia _ | blackDia _ => cases hbv
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

/-- Non-vacuity and separation examples for `[dRHaSt20, Def. 3.3]`. -/
theorem exists_bimodal_sahlqvist_examples :
    ∃ (φc φo φsp φsn φu φs : BimodalFormula (Fin 2)),
      IsClosedBimodal φc ∧ IsOpenBimodal φo ∧
      IsSPositiveBimodal φsp ∧ ¬ IsClosedBimodal φsp ∧
      IsSNegativeBimodal φsn ∧ ¬ IsOpenBimodal φsn ∧
      IsSUntiedBimodal φu ∧ IsSSahlqvistBimodal φs := by
  let φsp : BimodalFormula (Fin 2) := .box (.dia (.var 0))
  let φsn : BimodalFormula (Fin 2) := .dia (.blackBox (.neg (.var 1)))
  let φu : BimodalFormula (Fin 2) := .dia (.and (.blackBox (.var 0)) φsn)
  have hsp : IsSPositiveBimodal φsp := .box (.of_closed_pos trivial trivial)
  have hsn : IsSNegativeBimodal φsn := .dia (.of_open_neg trivial trivial)
  have hu : IsSUntiedBimodal φu :=
    .dia (.and (.of_stronglyPositive (.of_boxedVar trivial)) (.of_sNegative hsn))
  exact ⟨.dia (.and (.var 0) (.neg (.var 1))), .box (.or (.var 0) (.neg (.var 1))),
    φsp, φsn, φu, .box (.imp φu φsp), ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
    hsp, by simp [φsp, IsClosedBimodal], hsn, by simp [φsn, IsOpenBimodal], hu, .box (.imp hu hsp)⟩

end BimodalSyntax

end DeRudderComparison

/-! ## Section 18.2: Santoli's Binary-Modality Approach -/

section SantoliComparison

section SantoliAlgebraicOps

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [IsSubordinationAlgebra B]

/-- Santoli's binary possibility (`[Sa16]`, line 2492):
$a \diamond b \coloneqq (a \rightsquigarrow b)^{\mathrm{c}}$. -/
noncomputable def santoliDia (a b : B) : B :=
  ((SubordinationAlgebra.toSquigArrow B).squig a b)ᶜ

/-- Santoli's dual binary necessity (`[Sa16]`, line 2492):
$a \square b \coloneqq (a^{\mathrm{c}} \diamond b^{\mathrm{c}})^{\mathrm{c}}$. -/
noncomputable def santoliBox (a b : B) : B := (santoliDia aᶜ bᶜ)ᶜ

/-- Explicit formula `santoliBox a b = aᶜ ⇝ bᶜ`. -/
theorem santoliBox_eq_squig (a b : B) :
    santoliBox a b = (SubordinationAlgebra.toSquigArrow B).squig aᶜ bᶜ := by
  rw [santoliBox, santoliDia, compl_compl]

/-- `santoliDia a b` takes values only in `{⊥, ⊤}`. -/
theorem santoliDia_mem_bot_top (a b : B) : santoliDia a b = ⊥ ∨ santoliDia a b = ⊤ := by
  rcases (SubordinationAlgebra.toSquigArrow B).mem_bot_top a b with h | h
  · exact Or.inr (by simp [santoliDia, h])
  · exact Or.inl (by simp [santoliDia, h])

/-- `santoliDia a b = ⊥` if and only if `Subordination.subord a b` ($a \prec b$). -/
@[simp]
theorem santoliDia_eq_bot_iff {a b : B} : santoliDia a b = ⊥ ↔ Subordination.subord a b := by
  rw [santoliDia, compl_eq_bot, SubordinationAlgebra.toSquigArrow_squig_eq_top_iff]

/-- `santoliBox a b = ⊤` iff `aᶜ ≺ bᶜ`. -/
@[simp]
theorem santoliBox_eq_top_iff {a b : B} : santoliBox a b = ⊤ ↔ Subordination.subord aᶜ bᶜ := by
  rw [santoliBox_eq_squig, SubordinationAlgebra.toSquigArrow_squig_eq_top_iff]

/-- Additivity of `santoliDia` in the left argument. -/
theorem santoliDia_sup_left (a₁ a₂ b : B) :
    santoliDia (a₁ ⊔ a₂) b = santoliDia a₁ b ⊔ santoliDia a₂ b := by
  rw [santoliDia, SquigArrow.sup_squig_eq, compl_inf]; rfl

/-- Co-additivity of `santoliDia` in the right argument (`a ⋄ (b₁ ⊓ b₂) = a ⋄ b₁ ⊔ a ⋄ b₂`). -/
theorem santoliDia_inf_right (a b₁ b₂ : B) :
    santoliDia a (b₁ ⊓ b₂) = santoliDia a b₁ ⊔ santoliDia a b₂ := by
  rw [santoliDia, SquigArrow.squig_inf_eq, compl_inf]; rfl

/-- In a contact algebra, `santoliBox a b = ⊤ ↔ b ≺ a`. -/
theorem santoliBox_eq_top_iff_of_contact {B' : Type*} [BooleanAlgebra B'] [Subordination B']
    [IsContactAlgebra B'] {a b : B'} :
    santoliBox a b = ⊤ ↔ Subordination.subord b a := by
  rw [santoliBox_eq_top_iff, SubordinationAlgebra.compl_subord_compl_iff]

end SantoliAlgebraicOps

section SantoliSyntax

universe u

/-- Formulas in Santoli's binary-modality language (`[Sa16, Def. 6.1.1]`). -/
inductive SantoliFormula (P : Type u) : Type u
  | var (p : P) : SantoliFormula P
  | top : SantoliFormula P
  | neg (φ : SantoliFormula P) : SantoliFormula P
  | and (φ ψ : SantoliFormula P) : SantoliFormula P
  | or (φ ψ : SantoliFormula P) : SantoliFormula P
  | imp (φ ψ : SantoliFormula P) : SantoliFormula P
  | binDia (φ ψ : SantoliFormula P) : SantoliFormula P
  | binBox (φ ψ : SantoliFormula P) : SantoliFormula P

instance SantoliFormula.instInhabited (P : Type u) : Inhabited (SantoliFormula P) := ⟨.top⟩
instance SantoliFormula.instNontrivial (P : Type u) : Nontrivial (SantoliFormula P) :=
  ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

variable {P : Type u}

/-- Propositional variables occurring in a `SantoliFormula`. -/
noncomputable def SantoliFormula.propVars : SantoliFormula P → Finset P
  | .var p => {p}
  | .top => ∅
  | .neg φ => φ.propVars
  | .and φ ψ | .or φ ψ | .imp φ ψ | .binDia φ ψ | .binBox φ ψ =>
    by classical exact φ.propVars ∪ ψ.propVars

/-- Algebraic interpretation of a `SantoliFormula` in a subordination algebra `B`. -/
noncomputable def SantoliFormula.eval (B : Type*) [BooleanAlgebra B] [Subordination B]
    [IsSubordinationAlgebra B] (v : P → B) : SantoliFormula P → B
  | .var p => v p
  | .top => ⊤
  | .neg φ => (φ.eval B v)ᶜ
  | .and φ ψ => φ.eval B v ⊓ ψ.eval B v
  | .or φ ψ => φ.eval B v ⊔ ψ.eval B v
  | .imp φ ψ => (φ.eval B v)ᶜ ⊔ ψ.eval B v
  | .binDia φ ψ => santoliDia (φ.eval B v) (ψ.eval B v)
  | .binBox φ ψ => santoliBox (φ.eval B v) (ψ.eval B v)

/-- Finite conjunction of a list of `SantoliFormula`s (with `[] ↦ ⊤`). -/
def SantoliFormula.conjList : List (SantoliFormula P) → SantoliFormula P
  | [] => .top
  | [φ] => φ
  | φ :: tl => .and φ (conjList tl)

/-- Positive $\diamond$-free formulas (`[Sa16, Def. 6.1.1]`). -/
def IsPosDiaFree : SantoliFormula P → Prop
  | .var _ | .top => True
  | .and φ ψ | .or φ ψ => IsPosDiaFree φ ∧ IsPosDiaFree ψ
  | _ => False

/-- Santoli Sahlqvist antecedents (`[Sa16, Def. 6.1.1]`). -/
def IsSahlqvistAntecedent : SantoliFormula P → Prop
  | .top => True
  | .binDia φ ψ => IsPosDiaFree φ ∧ IsPosDiaFree ψ
  | .and φ ψ | .or φ ψ => IsSahlqvistAntecedent φ ∧ IsSahlqvistAntecedent ψ
  | _ => False

/-- Santoli positive formulas (`[Sa16, Def. 6.1.1]`). -/
def IsSantoliPositive : SantoliFormula P → Prop
  | .top => True
  | .binDia φ ψ | .binBox φ ψ => IsPosDiaFree φ ∧ IsPosDiaFree ψ
  | .and φ ψ | .or φ ψ => IsSantoliPositive φ ∧ IsSantoliPositive ψ
  | _ => False

/-- Santoli non-separating formula $S(p) = F(p) \lor G(\neg p)$ (`[Sa16, Def. 6.1.1]`). -/
def IsNonSeparating (p : P) : SantoliFormula P → Prop
  | .or F G =>
    (∃ φ : SantoliFormula P, IsPosDiaFree φ ∧
      (F = .binDia φ (.var p) ∨ F = .binDia (.var p) φ)) ∧
    (∃ ψ : SantoliFormula P, IsPosDiaFree ψ ∧
      (G = .binDia ψ (.neg (.var p)) ∨ G = .binDia (.neg (.var p)) ψ))
  | _ => False

/-- Santoli general positive formula $\chi(\overline{p})$ (`[Sa16, Def. 6.1.1]`). -/
def IsGeneralPositive (ps : List P) : SantoliFormula P → Prop
  | .and φ ψ => IsGeneralPositive ps φ ∧ IsGeneralPositive ps ψ
  | φ => IsSantoliPositive φ ∨ ∃ p ∈ ps, IsNonSeparating p φ

/-- Santoli Sahlqvist formula $\theta \to \chi(\overline{p})$ (`[Sa16, Def. 6.1.1]`). -/
def IsSantoliSahlqvist : SantoliFormula P → Prop
  | .imp θ χ =>
    IsSahlqvistAntecedent θ ∧
      ∃ ps : List P, IsGeneralPositive ps χ ∧ ∀ p ∈ ps, p ∉ θ.propVars
  | _ => False

/-- Every `IsSantoliPositive` formula is `IsGeneralPositive ps`. -/
theorem IsSantoliPositive.isGeneralPositive (ps : List P) {φ : SantoliFormula P}
    (h : IsSantoliPositive φ) : IsGeneralPositive ps φ := by
  induction φ with
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | top | var _ | neg _ | or _ _ | imp _ _ | binDia _ _ | binBox _ _ => exact Or.inl h

/-- Every `IsSahlqvistAntecedent` formula is `IsSantoliPositive`. -/
theorem IsSahlqvistAntecedent.isSantoliPositive {φ : SantoliFormula P}
    (h : IsSahlqvistAntecedent φ) : IsSantoliPositive φ := by
  induction φ with
  | binBox _ _ => cases h
  | top | var _ | neg _ | imp _ _ | binDia _ _ => exact h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Any non-separating formula `S(p)` with `p ∈ ps` is `IsGeneralPositive ps`. -/
theorem IsNonSeparating.isGeneralPositive {ps : List P} {p : P} {φ : SantoliFormula P}
    (hp : p ∈ ps) (h : IsNonSeparating p φ) : IsGeneralPositive ps φ := by
  cases φ with
  | or _ _ => exact Or.inr ⟨p, hp, h⟩
  | var _ | top | neg _ | and _ _ | imp _ _ | binDia _ _ | binBox _ _ => cases h

/-- Santoli Sahlqvist $\forall\exists$-statement (`[Sa16, Def. 6.1.1]`, lines 2506–2516):
$\forall \overline{q}\bigl(\forall \overline{p}(\theta \land \bigwedge_{l=1}^k S_l(p_l) = \top)
\Rightarrow \forall \overline{r}(\chi(\overline{r}) = \top)\bigr)$. -/
structure SantoliSahlqvistStatement (P : Type u) : Type u where
  /-- Sahlqvist antecedent $\theta$. -/
  theta : SantoliFormula P
  /-- Antecedent pairs `(p_l, S_l(p_l))` of variables and non-separating formulas. -/
  antNonSeps : List (P × SantoliFormula P)
  /-- Positive conjuncts of $\chi(\overline{r})$. -/
  consPos : List (SantoliFormula P)
  /-- Consequent pairs `(r_j, S'_j(r_j))` of variables and non-separating formulas. -/
  consNonSeps : List (P × SantoliFormula P)
  /-- Proof that `theta` is a Sahlqvist antecedent. -/
  theta_ant : IsSahlqvistAntecedent theta
  /-- Proof that every `antNonSeps` entry is non-separating for its variable. -/
  antNonSeps_valid : ∀ ps ∈ antNonSeps, IsNonSeparating ps.1 ps.2
  /-- Proof that every `consPos` entry is Santoli positive. -/
  consPos_valid : ∀ φ ∈ consPos, IsSantoliPositive φ
  /-- Proof that every `consNonSeps` entry is non-separating for its variable. -/
  consNonSeps_valid : ∀ rs ∈ consNonSeps, IsNonSeparating rs.1 rs.2
  /-- Antecedent bound variables `p_l` are pairwise distinct. -/
  pVars_nodup : (antNonSeps.map Prod.fst).Nodup
  /-- Consequent bound variables `r_j` are pairwise distinct. -/
  rVars_nodup : (consNonSeps.map Prod.fst).Nodup
  /-- Antecedent bound variables `p` and consequent bound variables `r` are disjoint. -/
  pVars_disjoint_rVars : ∀ p ∈ antNonSeps.map Prod.fst, p ∉ consNonSeps.map Prod.fst
  /-- No `p_l` occurs in `theta`. -/
  pVars_notMem_theta : ∀ p ∈ antNonSeps.map Prod.fst, p ∉ theta.propVars
  /-- No `r_j` occurs in `theta`. -/
  rVars_notMem_theta : ∀ r ∈ consNonSeps.map Prod.fst, r ∉ theta.propVars
  /-- No `p_l` occurs in `consPos`. -/
  pVars_notMem_consPos : ∀ p ∈ antNonSeps.map Prod.fst, ∀ φ ∈ consPos, p ∉ φ.propVars
  /-- No `r_j` occurs in `consPos`. -/
  rVars_notMem_consPos : ∀ r ∈ consNonSeps.map Prod.fst, ∀ φ ∈ consPos, r ∉ φ.propVars
  /-- Each `p_i` occurs only in its own antecedent non-separating formula. -/
  pVars_exclusive_ant : ∀ (i j : Fin antNonSeps.length), i ≠ j →
    (antNonSeps[i]).1 ∉ (antNonSeps[j]).2.propVars
  /-- No `p_l` occurs in `consNonSeps`. -/
  pVars_notMem_consNonSeps : ∀ p ∈ antNonSeps.map Prod.fst, ∀ rs ∈ consNonSeps, p ∉ rs.2.propVars
  /-- No `r_j` occurs in `antNonSeps`. -/
  rVars_notMem_antNonSeps : ∀ r ∈ consNonSeps.map Prod.fst, ∀ ps ∈ antNonSeps, r ∉ ps.2.propVars
  /-- Each `r_i` occurs only in its own consequent non-separating formula. -/
  rVars_exclusive_cons : ∀ (i j : Fin consNonSeps.length), i ≠ j →
    (consNonSeps[i]).1 ∉ (consNonSeps[j]).2.propVars

namespace SantoliSahlqvistStatement

/-- Full antecedent formula $\theta \land \bigwedge_{l=1}^k S_l(p_l)$. -/
def ant (stmt : SantoliSahlqvistStatement P) : SantoliFormula P :=
  .and stmt.theta (SantoliFormula.conjList (stmt.antNonSeps.map Prod.snd))

/-- Full consequent formula $\chi(\overline{r})$. -/
def chi (stmt : SantoliSahlqvistStatement P) : SantoliFormula P :=
  SantoliFormula.conjList (stmt.consPos ++ stmt.consNonSeps.map Prod.snd)

private theorem isGeneralPositive_conjList (ps : List P) {l : List (SantoliFormula P)}
    (hl : ∀ φ ∈ l, IsGeneralPositive ps φ) :
    IsGeneralPositive ps (SantoliFormula.conjList l) := by
  match l with
  | [] => exact Or.inl trivial
  | [φ] => exact hl φ (List.mem_singleton.mpr rfl)
  | φ₁ :: φ₂ :: tl =>
    exact ⟨hl φ₁ List.mem_cons_self,
      isGeneralPositive_conjList ps fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ₁ hψ)⟩

/-- `stmt.chi` is general positive over `stmt.consNonSeps.map Prod.fst`. -/
theorem isGeneralPositive_chi (stmt : SantoliSahlqvistStatement P) :
    IsGeneralPositive (stmt.consNonSeps.map Prod.fst) stmt.chi := by
  refine isGeneralPositive_conjList _ fun φ hφ ↦ ?_
  rw [List.mem_append, List.mem_map] at hφ
  rcases hφ with hpos | ⟨rs, hrs, rfl⟩
  · exact (stmt.consPos_valid φ hpos).isGeneralPositive _
  · exact IsNonSeparating.isGeneralPositive (List.mem_map.mpr ⟨rs, hrs, rfl⟩)
      (stmt.consNonSeps_valid rs hrs)

/-- Outer universally quantified variables $\overline{q}$ of `stmt`. -/
noncomputable def qVars (stmt : SantoliSahlqvistStatement P) : Finset P := by
  classical
  exact (stmt.ant.propVars ∪ stmt.chi.propVars) \
    ((stmt.antNonSeps.map Prod.fst).toFinset ∪ (stmt.consNonSeps.map Prod.fst).toFinset)

/-- Validity of `stmt` in a subordination algebra `B`. -/
def HoldsIn (B : Type*) [BooleanAlgebra B] [Subordination B] [IsSubordinationAlgebra B]
    (stmt : SantoliSahlqvistStatement P) : Prop :=
  ∀ v₀ : P → B,
    (∀ vp : P → B, (∀ x, x ∉ stmt.antNonSeps.map Prod.fst → vp x = v₀ x) →
      stmt.ant.eval B vp = ⊤) →
    ∀ vr : P → B, (∀ x, x ∉ stmt.consNonSeps.map Prod.fst → vr x = v₀ x) →
      stmt.chi.eval B vr = ⊤

end SantoliSahlqvistStatement

/-- Non-vacuity check for `[Sa16, Def. 6.1.1]`. -/
theorem exists_santoli_sahlqvist_examples :
    ∃ (φ : SantoliFormula (Fin 3)) (stmt : SantoliSahlqvistStatement (Fin 3)),
      IsSantoliSahlqvist φ ∧ stmt.antNonSeps.length = 1 ∧
      stmt.consPos.length = 1 ∧ stmt.consNonSeps.length = 1 ∧ (0 : Fin 3) ∈ stmt.qVars := by
  classical
  let s1 : SantoliFormula (Fin 3) :=
    .or (.binDia (.var 0) (.var 1)) (.binDia (.neg (.var 1)) .top)
  let s2 : SantoliFormula (Fin 3) :=
    .or (.binDia (.var 2) .top) (.binDia (.var 0) (.neg (.var 2)))
  let θ : SantoliFormula (Fin 3) := .binDia (.var 0) (.var 0)
  have hs1 : IsNonSeparating (1 : Fin 3) s1 :=
    ⟨⟨.var 0, trivial, Or.inl rfl⟩, ⟨.top, trivial, Or.inr rfl⟩⟩
  have hs2 : IsNonSeparating (2 : Fin 3) s2 :=
    ⟨⟨.top, trivial, Or.inr rfl⟩, ⟨.var 0, trivial, Or.inl rfl⟩⟩
  let stmt : SantoliSahlqvistStatement (Fin 3) :=
    { theta := θ, antNonSeps := [(1, s1)], consPos := [.binBox (.var 0) (.var 0)],
      consNonSeps := [(2, s2)], theta_ant := ⟨trivial, trivial⟩
      antNonSeps_valid := by simp only [List.mem_singleton, forall_eq]; exact hs1
      consPos_valid := by simp only [List.mem_singleton, forall_eq]; exact ⟨trivial, trivial⟩
      consNonSeps_valid := by simp only [List.mem_singleton, forall_eq]; exact hs2
      pVars_nodup := by simp, rVars_nodup := by simp, pVars_disjoint_rVars := by decide
      pVars_notMem_theta := by simp [θ, SantoliFormula.propVars]
      rVars_notMem_theta := by simp [θ, SantoliFormula.propVars]
      pVars_notMem_consPos := by simp [SantoliFormula.propVars]
      rVars_notMem_consPos := by simp [SantoliFormula.propVars]
      pVars_exclusive_ant := fun i j hij ↦
        absurd (Fin.ext (by have hi : i.1 < 1 := i.isLt; have hj : j.1 < 1 := j.isLt; omega)) hij
      pVars_notMem_consNonSeps := by simp [s2, SantoliFormula.propVars]
      rVars_notMem_antNonSeps := by simp [s1, SantoliFormula.propVars]
      rVars_exclusive_cons := fun i j hij ↦
        absurd (Fin.ext (by have hi : i.1 < 1 := i.isLt; have hj : j.1 < 1 := j.isLt; omega)) hij }
  refine ⟨.imp θ (.and (.binBox (.var 0) (.var 0)) s1), stmt,
    ⟨⟨trivial, trivial⟩, [(1 : Fin 3)], ⟨Or.inl ⟨trivial, trivial⟩,
      Or.inr ⟨1, List.mem_singleton.mpr rfl, hs1⟩⟩, by simp [θ, SantoliFormula.propVars]⟩,
    rfl, rfl, rfl, ?_⟩
  simp [stmt, SantoliSahlqvistStatement.qVars, SantoliSahlqvistStatement.ant, θ,
    SantoliFormula.propVars]

end SantoliSyntax

end SantoliComparison

/-! ## Section 18.3: Balbiani and Kikot's Two-Layered Precontact Approach -/

section BalbianiKikotComparison

section TwoLayeredSyntaxSemantics

universe u w

/-- Inner-layer Boolean terms (`[BaKi12]`, line 2534): $a ::= p \mid 0 \mid -a \mid (a \cup b)$. -/
inductive BooleanTerm (P : Type u) : Type u
  | var (p : P) : BooleanTerm P
  | zero : BooleanTerm P
  | compl (a : BooleanTerm P) : BooleanTerm P
  | cup (a b : BooleanTerm P) : BooleanTerm P

namespace BooleanTerm

instance instInhabited (P : Type u) : Inhabited (BooleanTerm P) := ⟨.zero⟩

/-- Derived unit term $1 \coloneqq -0$. -/
def one {P : Type u} : BooleanTerm P := .compl .zero

/-- Derived intersection term $a \cap b \coloneqq -(-a \cup -b)$. -/
def cap {P : Type u} (a b : BooleanTerm P) : BooleanTerm P := .compl (.cup (.compl a) (.compl b))

instance instNontrivial (P : Type u) : Nontrivial (BooleanTerm P) := ⟨⟨.zero, one, by rintro ⟨⟩⟩⟩

/-- Positive Boolean terms (`[BaKi12]`, line 2536): obtained from variables and $1$ via
$\cup, \cap$. -/
inductive IsPositiveTerm {P : Type u} : BooleanTerm P → Prop
  | var (p : P) : IsPositiveTerm (.var p)
  | one : IsPositiveTerm one
  | cup {a b : BooleanTerm P} : IsPositiveTerm a → IsPositiveTerm b → IsPositiveTerm (.cup a b)
  | cap {a b : BooleanTerm P} : IsPositiveTerm a → IsPositiveTerm b → IsPositiveTerm (cap a b)

/-- Interpretation $V(a) \subseteq W$ of a Boolean term (`[BaKi12, Sec. 3]`, lines 2545–2549). -/
def eval {P : Type u} {W : Type w} (V : P → Set W) : BooleanTerm P → Set W
  | .var p => V p | .zero => ∅ | .compl a => (a.eval V)ᶜ | .cup a b => a.eval V ∪ b.eval V

@[simp] theorem eval_var {P : Type u} {W : Type w} (V : P → Set W) (p : P) :
    (var p).eval V = V p := rfl
@[simp] theorem eval_zero {P : Type u} {W : Type w} (V : P → Set W) :
    (zero : BooleanTerm P).eval V = ∅ := rfl
@[simp] theorem eval_compl {P : Type u} {W : Type w} (V : P → Set W) (a : BooleanTerm P) :
    a.compl.eval V = (a.eval V)ᶜ := rfl
@[simp] theorem eval_cup {P : Type u} {W : Type w} (V : P → Set W) (a b : BooleanTerm P) :
    (a.cup b).eval V = a.eval V ∪ b.eval V := rfl
@[simp] theorem eval_one {P : Type u} {W : Type w} (V : P → Set W) :
    (one : BooleanTerm P).eval V = Set.univ := by simp [one]
@[simp] theorem eval_cap {P : Type u} {W : Type w} (V : P → Set W) (a b : BooleanTerm P) :
    (a.cap b).eval V = a.eval V ∩ b.eval V := by simp [cap]

/-- Positive Boolean terms evaluate monotonically with respect to valuations. -/
theorem eval_mono_of_isPositiveTerm {P : Type u} {W : Type w} {V₁ V₂ : P → Set W}
    (hV : ∀ p : P, V₁ p ⊆ V₂ p) {a : BooleanTerm P} (ha : IsPositiveTerm a) :
    a.eval V₁ ⊆ a.eval V₂ := by
  induction ha with
  | var p => exact hV p
  | one => simp
  | cup _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | cap _ _ ih₁ ih₂ => rw [eval_cap, eval_cap]; exact Set.inter_subset_inter ih₁ ih₂

end BooleanTerm

/-- Positive Boolean terms (`BooleanTerm.IsPositiveTerm`). -/
abbrev IsPositiveTerm {P : Type u} : BooleanTerm P → Prop := BooleanTerm.IsPositiveTerm

/-- Outer-layer contact formulas (`[BaKi12]`, line 2537):
$\varphi ::= a \equiv b \mid C(a, b) \mid \bot \mid \neg \varphi \mid (\varphi \lor \psi)$. -/
inductive ContactFormula (P : Type u) : Type u
  | eq (a b : BooleanTerm P) : ContactFormula P
  | contact (a b : BooleanTerm P) : ContactFormula P
  | bot : ContactFormula P
  | neg (φ : ContactFormula P) : ContactFormula P
  | or (φ ψ : ContactFormula P) : ContactFormula P

namespace ContactFormula

variable {P : Type u}

/-- Derived verum $\top \coloneqq \neg \bot$. -/
def top : ContactFormula P := .neg .bot

instance instInhabited (P : Type u) : Inhabited (ContactFormula P) := ⟨top⟩
instance instNontrivial (P : Type u) : Nontrivial (ContactFormula P) :=
  ⟨⟨top, .bot, by rintro ⟨⟩⟩⟩

/-- Derived conjunction $\varphi \land \psi \coloneqq \neg(\neg\varphi \lor \neg\psi)$. -/
def and (φ ψ : ContactFormula P) : ContactFormula P := .neg (.or (.neg φ) (.neg ψ))
/-- Derived implication $\varphi \to \psi \coloneqq \neg\varphi \lor \psi$. -/
def imp (φ ψ : ContactFormula P) : ContactFormula P := .or (.neg φ) ψ
/-- Derived biconditional $\varphi \leftrightarrow \psi$. -/
def iff (φ ψ : ContactFormula P) : ContactFormula P :=
  .or (.neg (.or φ ψ)) (.neg (.or (.neg φ) (.neg ψ)))
/-- Derived non-equality $a \not\equiv b \coloneqq \neg(a \equiv b)$. -/
def neq (a b : BooleanTerm P) : ContactFormula P := .neg (.eq a b)
/-- Derived non-contact $\bar{C}(a, b) \coloneqq \neg C(a, b)$. -/
def nonContact (a b : BooleanTerm P) : ContactFormula P := .neg (.contact a b)

/-- Kripke model satisfaction $\mathcal{M} \Vdash \varphi$ (`[BaKi12, Sec. 3]`, lines 2550–2558).
-/
def Satisfies {W : Type w} (R : SetRel W W) (V : P → Set W) : ContactFormula P → Prop
  | .eq a b => a.eval V = b.eval V
  | .contact a b => ∃ x y : W, (x, y) ∈ R ∧ x ∈ a.eval V ∧ y ∈ b.eval V
  | .bot => False
  | .neg φ => ¬ φ.Satisfies R V
  | .or φ ψ => φ.Satisfies R V ∨ ψ.Satisfies R V

@[simp] theorem satisfies_eq {W : Type w} (R : SetRel W W) (V : P → Set W) (a b : BooleanTerm P) :
    (eq a b).Satisfies R V ↔ a.eval V = b.eval V := Iff.rfl
@[simp] theorem satisfies_contact {W : Type w} (R : SetRel W W) (V : P → Set W)
    (a b : BooleanTerm P) :
    (contact a b).Satisfies R V ↔ ∃ x y : W, (x, y) ∈ R ∧ x ∈ a.eval V ∧ y ∈ b.eval V := Iff.rfl
theorem satisfies_bot {W : Type w} (R : SetRel W W) (V : P → Set W) :
    ¬ (bot : ContactFormula P).Satisfies R V := id
@[simp] theorem satisfies_neg {W : Type w} (R : SetRel W W) (V : P → Set W)
    (φ : ContactFormula P) : φ.neg.Satisfies R V ↔ ¬ φ.Satisfies R V := Iff.rfl
@[simp] theorem satisfies_or {W : Type w} (R : SetRel W W) (V : P → Set W)
    (φ ψ : ContactFormula P) : (φ.or ψ).Satisfies R V ↔ φ.Satisfies R V ∨ ψ.Satisfies R V :=
  Iff.rfl
theorem satisfies_top {W : Type w} (R : SetRel W W) (V : P → Set W) :
    (top : ContactFormula P).Satisfies R V := by simp [top, satisfies_bot]
@[simp] theorem satisfies_and {W : Type w} (R : SetRel W W) (V : P → Set W)
    (φ ψ : ContactFormula P) : (φ.and ψ).Satisfies R V ↔ φ.Satisfies R V ∧ ψ.Satisfies R V := by
  simp only [and, satisfies_neg, satisfies_or, not_or, not_not]
@[simp] theorem satisfies_imp {W : Type w} (R : SetRel W W) (V : P → Set W)
    (φ ψ : ContactFormula P) : (φ.imp ψ).Satisfies R V ↔ (φ.Satisfies R V → ψ.Satisfies R V) := by
  simp only [imp, satisfies_or, satisfies_neg]; exact imp_iff_not_or.symm
@[simp] theorem satisfies_iff {W : Type w} (R : SetRel W W) (V : P → Set W)
    (φ ψ : ContactFormula P) : (φ.iff ψ).Satisfies R V ↔ (φ.Satisfies R V ↔ ψ.Satisfies R V) := by
  simp only [iff, satisfies_or, satisfies_neg, not_or, not_not]; tauto
@[simp] theorem satisfies_neq {W : Type w} (R : SetRel W W) (V : P → Set W)
    (a b : BooleanTerm P) : (neq a b).Satisfies R V ↔ a.eval V ≠ b.eval V := Iff.rfl
@[simp] theorem satisfies_nonContact {W : Type w} (R : SetRel W W) (V : P → Set W)
    (a b : BooleanTerm P) :
    (nonContact a b).Satisfies R V ↔ ¬ ∃ x y : W, (x, y) ∈ R ∧ x ∈ a.eval V ∧ y ∈ b.eval V :=
  Iff.rfl

/-- Validity of a `ContactFormula` on a Kripke frame `(W, R)`. -/
def FrameValid {W : Type w} (R : SetRel W W) (φ : ContactFormula P) : Prop :=
  ∀ V : P → Set W, φ.Satisfies R V

/-- `1 ≢ 0` is valid on every nonempty Kripke frame. -/
theorem frameValid_neq_one_zero {W : Type w} [Nonempty W] (R : SetRel W W) :
    (neq (.one : BooleanTerm P) .zero).FrameValid R := fun _ ↦ by
  simp [Set.univ_nonempty.ne_empty]

/-- `C(a, b) → a ≢ 0 ∧ b ≢ 0` is valid on every Kripke frame. -/
theorem frameValid_contact_ne_zero {W : Type w} (R : SetRel W W)
    (a b : BooleanTerm P) :
    (imp (.contact a b) (and (neq a .zero) (neq b .zero))).FrameValid R := fun V ↦ by
  rw [satisfies_imp]; rintro ⟨x, y, _, hx, hy⟩
  simp only [satisfies_and, satisfies_neq, BooleanTerm.eval_zero, ne_eq]
  exact ⟨fun ha ↦ by simp [ha] at hx, fun hb ↦ by simp [hb] at hy⟩

end ContactFormula

/-- Negation-free contact formulas (`[BaKi12, Sec. 2]`, line 2565). -/
inductive IsContactNegationFree {P : Type u} : ContactFormula P → Prop
  | top : IsContactNegationFree ContactFormula.top
  | neq_zero {a : BooleanTerm P} :
      IsPositiveTerm a → IsContactNegationFree (ContactFormula.neq a .zero)
  | contact {a b : BooleanTerm P} :
      IsPositiveTerm a → IsPositiveTerm b → IsContactNegationFree (.contact a b)
  | and {φ ψ : ContactFormula P} :
      IsContactNegationFree φ → IsContactNegationFree ψ →
      IsContactNegationFree (ContactFormula.and φ ψ)
  | or {φ ψ : ContactFormula P} :
      IsContactNegationFree φ → IsContactNegationFree ψ → IsContactNegationFree (.or φ ψ)

/-- Positive contact formulas (`[BaKi12, Sec. 2]`, line 2566). -/
inductive IsContactPositive {P : Type u} : ContactFormula P → Prop
  | top : IsContactPositive ContactFormula.top
  | neq_zero {a : BooleanTerm P} :
      IsPositiveTerm a → IsContactPositive (ContactFormula.neq a .zero)
  | compl_eq_zero {a : BooleanTerm P} :
      IsPositiveTerm a → IsContactPositive (.eq (.compl a) .zero)
  | contact {a b : BooleanTerm P} :
      IsPositiveTerm a → IsPositiveTerm b → IsContactPositive (.contact a b)
  | nonContact_compl {a b : BooleanTerm P} :
      IsPositiveTerm a → IsPositiveTerm b →
      IsContactPositive (ContactFormula.nonContact (.compl a) (.compl b))
  | and {φ ψ : ContactFormula P} :
      IsContactPositive φ → IsContactPositive ψ → IsContactPositive (ContactFormula.and φ ψ)
  | or {φ ψ : ContactFormula P} :
      IsContactPositive φ → IsContactPositive ψ → IsContactPositive (.or φ ψ)

/-- Sahlqvist contact formulas (`[BaKi12, Sec. 2]`, line 2567). -/
inductive IsContactSahlqvist {P : Type u} : ContactFormula P → Prop
  | imp {ψ χ : ContactFormula P} :
      IsContactNegationFree ψ → IsContactPositive χ → IsContactSahlqvist (ContactFormula.imp ψ χ)

/-- Every negation-free contact formula is positive. -/
theorem IsContactNegationFree.isContactPositive {P : Type u} {φ : ContactFormula P}
    (h : IsContactNegationFree φ) : IsContactPositive φ := by
  induction h with
  | top => exact .top
  | neq_zero ha => exact .neq_zero ha
  | contact ha hb => exact .contact ha hb
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

/-- Positive contact formulas are preserved under upward shifts of valuations. -/
theorem ContactFormula.satisfies_mono_of_isContactPositive {P : Type u} {W : Type w}
    {R : SetRel W W} {V₁ V₂ : P → Set W} (hV : ∀ p : P, V₁ p ⊆ V₂ p)
    {φ : ContactFormula P} (hφ : IsContactPositive φ) :
    φ.Satisfies R V₁ → φ.Satisfies R V₂ := by
  induction hφ with
  | top => intro _; exact satisfies_top R V₂
  | neq_zero ha =>
    intro hne heq
    rw [satisfies_neq, BooleanTerm.eval_zero] at hne
    rw [satisfies_eq, BooleanTerm.eval_zero, Set.eq_empty_iff_forall_notMem] at heq
    exact hne (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      heq x (BooleanTerm.eval_mono_of_isPositiveTerm hV ha hx))
  | compl_eq_zero ha =>
    intro heq
    rw [satisfies_eq, BooleanTerm.eval_compl, BooleanTerm.eval_zero, Set.compl_empty_iff] at heq ⊢
    exact Set.eq_univ_iff_forall.mpr fun x ↦
      BooleanTerm.eval_mono_of_isPositiveTerm hV ha (heq.symm ▸ Set.mem_univ x)
  | contact ha hb =>
    rintro ⟨x, y, hxy, hx, hy⟩
    exact ⟨x, y, hxy, BooleanTerm.eval_mono_of_isPositiveTerm hV ha hx,
      BooleanTerm.eval_mono_of_isPositiveTerm hV hb hy⟩
  | nonContact_compl ha hb =>
    intro hnc ⟨x, y, hxy, hx, hy⟩
    exact hnc ⟨x, y, hxy, fun hxa ↦ hx (BooleanTerm.eval_mono_of_isPositiveTerm hV ha hxa),
      fun hyb ↦ hy (BooleanTerm.eval_mono_of_isPositiveTerm hV hb hyb)⟩
  | and _ _ ih₁ ih₂ =>
    intro h12; rw [satisfies_and] at h12 ⊢; exact ⟨ih₁ h12.1, ih₂ h12.2⟩
  | or _ _ ih₁ ih₂ => exact fun h ↦ h.imp ih₁ ih₂

end TwoLayeredSyntaxSemantics

section PrecontactSubordinationEquiv

/-- A precontact (or proximity) relation `C` on a Boolean algebra `B` (`[BaKi12]`, `[Sa16]`,
lines 2573–2579): $C(a, b) \implies a \ne \bot \land b \ne \bot$, and $C$ distributes over binary
joins in both coordinates. -/
structure IsPrecontact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  /-- Contact implies both arguments are non-bottom. -/
  ne_bot_of_rel {a b : B} : C a b → a ≠ ⊥ ∧ b ≠ ⊥
  /-- Distributivity over joins on the left. -/
  sup_left_iff {a b c : B} : C (a ⊔ b) c ↔ C a c ∨ C b c
  /-- Distributivity over joins on the right. -/
  sup_right_iff {a b c : B} : C a (b ⊔ c) ↔ C a b ∨ C a c

namespace IsPrecontact

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} (hC : IsPrecontact C)
include hC

/-- Bottom is never in precontact on the left. -/
theorem not_rel_bot_left (b : B) : ¬ C ⊥ b := fun h ↦ (hC.ne_bot_of_rel h).1 rfl
/-- Bottom is never in precontact on the right. -/
theorem not_rel_bot_right (a : B) : ¬ C a ⊥ := fun h ↦ (hC.ne_bot_of_rel h).2 rfl
/-- Upward monotonicity in the left argument. -/
theorem mono_left {a a' b : B} (ha : a ≤ a') (h : C a b) : C a' b := by
  rw [← sup_eq_right.mpr ha, hC.sup_left_iff]; exact Or.inl h
/-- Upward monotonicity in the right argument. -/
theorem mono_right {a b b' : B} (hb : b ≤ b') (h : C a b) : C a b' := by
  rw [← sup_eq_right.mpr hb, hC.sup_right_iff]; exact Or.inl h
/-- Joint upward monotonicity in both arguments. -/
theorem of_le {a a' b b' : B} (ha : a ≤ a') (hb : b ≤ b') (h : C a b) : C a' b' :=
  hC.mono_right hb (hC.mono_left ha h)

end IsPrecontact

/-- The relational contact relation induced on `Set W` by any Kripke frame `(W, R)`. -/
theorem isPrecontact_kripkeRel {W : Type*} (R : SetRel W W) :
    IsPrecontact (fun A B : Set W ↦ ∃ x y : W, (x, y) ∈ R ∧ x ∈ A ∧ y ∈ B) where
  ne_bot_of_rel := fun ⟨_, _, _, hx, hy⟩ ↦
    ⟨Set.Nonempty.ne_empty ⟨_, hx⟩, Set.Nonempty.ne_empty ⟨_, hy⟩⟩
  sup_left_iff := fun {_ _ _} ↦ ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
      hx.elim (fun ha ↦ Or.inl ⟨x, y, hxy, ha, hy⟩) (fun hb ↦ Or.inr ⟨x, y, hxy, hb, hy⟩),
    fun h ↦ h.elim (fun ⟨x, y, hxy, ha, hy⟩ ↦ ⟨x, y, hxy, Or.inl ha, hy⟩)
      (fun ⟨x, y, hxy, hb, hy⟩ ↦ ⟨x, y, hxy, Or.inr hb, hy⟩)⟩
  sup_right_iff := fun {_ _ _} ↦ ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
      hy.elim (fun hb ↦ Or.inl ⟨x, y, hxy, hx, hb⟩) (fun hc ↦ Or.inr ⟨x, y, hxy, hx, hc⟩),
    fun h ↦ h.elim (fun ⟨x, y, hxy, hx, hb⟩ ↦ ⟨x, y, hxy, hx, Or.inl hb⟩)
      (fun ⟨x, y, hxy, hx, hc⟩ ↦ ⟨x, y, hxy, hx, Or.inr hc⟩)⟩

/-- Unconditional 1-to-1 bijection (`arXiv:2206.05509v1`, line 2579) between subordination
relations and precontact relations on any Boolean algebra `B`, via
$a\, C_\prec\, b \coloneqq a \not\prec b^{\mathrm{c}}$ and
$a \prec_C b \coloneqq a\, \bar{C}\, b^{\mathrm{c}}$. -/
def equivSubordinationPrecontact {B : Type*} [BooleanAlgebra B] :
    {r : B → B → Prop // SubordinationAlgebra.IsSubordination r} ≃
      {C : B → B → Prop // IsPrecontact C} where
  toFun r := ⟨fun a b ↦ ¬ r.1 a bᶜ,
    { ne_bot_of_rel := fun {a b} h ↦
        ⟨fun ha ↦ h (ha ▸ r.2.subord_of_le le_rfl r.2.bot_subord_bot bot_le),
         fun hb ↦ h (hb ▸ compl_bot (α := B) ▸ r.2.subord_of_le le_top r.2.top_subord_top le_rfl)⟩
      sup_left_iff := fun {a b c} ↦ by
        have h : r.1 (a ⊔ b) cᶜ ↔ r.1 a cᶜ ∧ r.1 b cᶜ :=
          ⟨fun h ↦ ⟨r.2.subord_of_le le_sup_left h le_rfl, r.2.subord_of_le le_sup_right h le_rfl⟩,
            fun ⟨ha, hb⟩ ↦ r.2.sup_subord ha hb⟩
        rw [h, not_and_or]
      sup_right_iff := fun {a b c} ↦ by
        have h : r.1 a (b ⊔ c)ᶜ ↔ r.1 a bᶜ ∧ r.1 a cᶜ := by
          rw [compl_sup]
          exact ⟨fun h ↦ ⟨r.2.subord_of_le le_rfl h inf_le_left,
              r.2.subord_of_le le_rfl h inf_le_right⟩, fun ⟨hb, hc⟩ ↦ r.2.subord_inf hb hc⟩
        rw [h, not_and_or] }⟩
  invFun C := ⟨fun a b ↦ ¬ C.1 a bᶜ,
    { bot_subord_bot := C.2.not_rel_bot_left _
      top_subord_top := by rw [compl_top]; exact C.2.not_rel_bot_right _
      subord_inf := fun hb hc ↦ by rw [compl_inf, C.2.sup_right_iff]; exact not_or.mpr ⟨hb, hc⟩
      sup_subord := fun ha hb ↦ by rw [C.2.sup_left_iff]; exact not_or.mpr ⟨ha, hb⟩
      subord_of_le := fun hab hbc hcd hC ↦ hbc (C.2.of_le hab (compl_le_compl hcd) hC) }⟩
  left_inv r := by ext a b; simp [compl_compl]
  right_inv C := by ext a b; simp [compl_compl]

/-- Forward direction of `equivSubordinationPrecontact`. -/
theorem equivSubordinationPrecontact_apply {B : Type*} [BooleanAlgebra B]
    (r : {r : B → B → Prop // SubordinationAlgebra.IsSubordination r}) (a b : B) :
    (equivSubordinationPrecontact r).1 a b ↔ ¬ r.1 a bᶜ := Iff.rfl

/-- Inverse direction of `equivSubordinationPrecontact`. -/
theorem equivSubordinationPrecontact_symm_apply {B : Type*} [BooleanAlgebra B]
    (C : {C : B → B → Prop // IsPrecontact C}) (a b : B) :
    (equivSubordinationPrecontact.symm C).1 a b ↔ ¬ C.1 a bᶜ := Iff.rfl

end PrecontactSubordinationEquiv

end BalbianiKikotComparison

/-! ## Non-Vacuity Witnesses on `Bool × Bool` and `Bool` -/

section Witnesses

open scoped SubordinationAlgebra.Examples.ShiftSubord

/-- Nontrivial witness on `Bool × Bool` with shift subordination `a.1 = true → b.2 = true`:
exhibits a non-identity `TenseSlantedBAE`, a non-symmetric `IsPrecontact`, and nontrivial
`santoliDia` / `santoliBox` evaluations. -/
theorem boolProd_shiftSubord_comparison_witness :
    ∃ (T : TenseSlantedBAE (Bool × Bool) (Bool × Bool) (BoundedLatticeHom.id (Bool × Bool)))
      (C : Bool × Bool → Bool × Bool → Prop),
      IsPrecontact C ∧ subordOfTenseSlantedBAE T = Subordination.subord ∧
      T.dia (true, false) = (false, true) ∧ T.dia ≠ id ∧ T.blackBox ≠ id ∧
      C (true, false) (false, true) ∧ ¬ C (false, true) (false, true) ∧
      C (true, true) (false, true) ∧ ¬ C (false, true) (true, true) ∧
      santoliDia ((true, false) : Bool × Bool) (true, false) = ⊤ ∧
      santoliDia ((true, false) : Bool × Bool) (false, true) = ⊥ ∧
      santoliBox ((false, true) : Bool × Bool) (true, false) = ⊤ := by
  let r : {r : Bool × Bool → Bool × Bool → Prop // SubordinationAlgebra.IsSubordination r} :=
    ⟨Subordination.subord,
      (SubordinationAlgebra.isSubordination_subord_iff (Bool × Bool)).mpr inferInstance⟩
  let emb := BoundedLatticeHom.id (Bool × Bool)
  let T := equivSubordinationTenseSlantedBAE emb r
  let C := (equivSubordinationPrecontact r).1
  have hsub : subordOfTenseSlantedBAE T = Subordination.subord :=
    congrArg Subtype.val ((equivSubordinationTenseSlantedBAE emb).left_inv r)
  have hdia_tf : T.dia (true, false) = (false, true) := by
    rw [equivSubordinationTenseSlantedBAE_apply_dia]
    exact le_antisymm
      (iInf₂_le (false, true)
        (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mpr fun _ ↦ rfl))
      (le_iInf₂ fun b hb ↦ ⟨bot_le,
        le_of_eq ((SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mp hb) rfl).symm⟩)
  have hbox_tf : T.blackBox (true, false) = (false, true) := by
    rw [equivSubordinationTenseSlantedBAE_apply_blackBox]
    refine le_antisymm (iSup₂_le fun b hb ↦ ?_)
      (le_iSup₂ (f := fun (b : Bool × Bool) (_ : b ∈ {b | r.1 b (true, false)}) ↦ emb b)
        (false, true)
        (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mpr
          fun hf ↦ Bool.noConfusion hf))
    simp only [emb, BoundedLatticeHom.id_apply]
    cases hb1 : b.1 with
    | false => exact ⟨le_of_eq hb1, le_top⟩
    | true =>
      exact absurd ((SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mp hb) hb1)
        (by decide)
  refine ⟨T, C, (equivSubordinationPrecontact r).2, hsub, hdia_tf,
    fun h ↦ absurd (hdia_tf ▸ congrFun h (true, false)) (by decide),
    fun h ↦ absurd (hbox_tf ▸ congrFun h (true, false)) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mp h rfl) (by decide)
  · intro h
    exact h (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mpr
      fun hf ↦ Bool.noConfusion hf)
  · intro h
    exact absurd (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mp h rfl) (by decide)
  · intro h
    exact h (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mpr
      fun hf ↦ Bool.noConfusion hf)
  · by_contra hne
    have hbot := (santoliDia_mem_bot_top ((true, false) : Bool × Bool) (true, false)).resolve_right
      hne
    rw [santoliDia_eq_bot_iff, SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff] at hbot
    exact absurd (hbot rfl) (by decide)
  · exact santoliDia_eq_bot_iff.mpr
      (SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff.mpr fun _ ↦ rfl)
  · rw [santoliBox_eq_top_iff, SubordinationAlgebra.Examples.ShiftSubord.subord_shift_iff]
    intro _; decide

/-- Nontrivial witness on `Bool × Bool` comparing coarse contact and discrete precontacts. -/
theorem boolProd_coarse_and_discrete_precontact_witness :
    ∃ (Ccoarse Cdisc : Bool × Bool → Bool × Bool → Prop),
      IsPrecontact Ccoarse ∧ IsPrecontact Cdisc ∧
      (∀ a b : Bool × Bool, Ccoarse a b ↔ a ≠ ⊥ ∧ b ≠ ⊥) ∧
      (∀ a b : Bool × Bool, Cdisc a b ↔ ¬ a ≤ bᶜ) ∧
      Ccoarse (true, false) (false, true) ∧ ¬ Cdisc (true, false) (false, true) := by
  let rCoarse :
      {r : Bool × Bool → Bool × Bool → Prop // SubordinationAlgebra.IsSubordination r} :=
    ⟨fun a b ↦ a = ⊥ ∨ b = ⊤,
      { bot_subord_bot := Or.inl rfl, top_subord_top := Or.inr rfl
        subord_inf := by rintro a b c (rfl | rfl) (ha | hc) <;> simp_all
        sup_subord := by rintro a b c (rfl | rfl) (hb | hc) <;> simp_all
        subord_of_le := by
          rintro a b c d hab (rfl | rfl) hcd
          · exact Or.inl (le_bot_iff.mp hab)
          · exact Or.inr (top_le_iff.mp hcd) }⟩
  let rDisc :
      {r : Bool × Bool → Bool × Bool → Prop // SubordinationAlgebra.IsSubordination r} :=
    ⟨(· ≤ ·), ⟨le_rfl, le_rfl, le_inf, sup_le, fun h₁ h₂ h₃ ↦ h₁.trans (h₂.trans h₃)⟩⟩
  let Ccoarse := (equivSubordinationPrecontact rCoarse).1
  let Cdisc := (equivSubordinationPrecontact rDisc).1
  refine ⟨Ccoarse, Cdisc, (equivSubordinationPrecontact rCoarse).2,
    (equivSubordinationPrecontact rDisc).2, ?_, fun _ _ ↦ Iff.rfl, ?_, ?_⟩
  · intro a b; simp [Ccoarse, equivSubordinationPrecontact_apply, rCoarse, not_or]
  · simp only [Ccoarse, equivSubordinationPrecontact_apply, rCoarse]; decide
  · simp only [Cdisc, equivSubordinationPrecontact_apply, rDisc]; decide

/-- Nontrivial Kripke model witness for Balbiani and Kikot's contact syntax and Sahlqvist class. -/
theorem bool_kripke_contactSahlqvist_witness :
    ∃ (R : SetRel Bool Bool) (V : Fin 2 → Set Bool) (φ : ContactFormula (Fin 2)),
      IsContactSahlqvist φ ∧ φ.Satisfies R V ∧
      ¬ (ContactFormula.nonContact (.var 0) (.var 1)).Satisfies R V := by
  let R : SetRel Bool Bool := {((false : Bool), (true : Bool))}
  let V : Fin 2 → Set Bool := fun i ↦ if i = 0 then {false} else {true}
  refine ⟨R, V, ContactFormula.imp (.contact (.var 0) (.var 1)) (.neq (.var 0) .zero),
    .imp (.contact (.var 0) (.var 1)) (.neq_zero (.var 0)), ?_, ?_⟩
  · rw [ContactFormula.satisfies_imp]; intro _
    simp only [ContactFormula.satisfies_neq, BooleanTerm.eval_var, BooleanTerm.eval_zero, V]
    exact Set.singleton_ne_empty false
  · simp only [ContactFormula.satisfies_nonContact, not_not, BooleanTerm.eval_var]
    exact ⟨false, true, Set.mem_singleton _, rfl, rfl⟩

end Witnesses

end Papers.arxiv_2206_05509.Comparison
