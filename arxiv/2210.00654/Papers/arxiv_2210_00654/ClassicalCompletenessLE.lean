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

public import Papers.arxiv_2210_00654.Semantics
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Strong Completeness of $\mathbf{L}^\Lambda$ w.r.t. Square R-Models

Formalizes under standard Lean axioms Theorem 1.9 (`Th:AndrekaMikulasLE`) of Stepan L. Kuznetsov,
*Relational Models for the Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1`
(LMCS 19(4:32), 2023), establishing strong completeness of the Lambek calculus allowing empty
antecedents $\mathbf{L}^\Lambda$ (`LEDeriv`) with respect to the class of square relational
models (`SquareRModel`).

## Main declarations

- `exists_squareRModel_of_not_leDeriv`: for any hypothesis set $\mathcal{H}$ and underivable
  sequent $\Phi_0 \to B_0$, constructs a square R-model satisfying $\mathcal{H}$ and falsifying
  $\Phi_0 \to B_0$ via a transfinite conservative labelled multigraph construction.
- `LEDeriv.complete`: semantic entailment $\mathcal{H} \vDash_{\mathrm{Sq}} \Phi \to B$ implies
  $\mathcal{H} \vdash_{\mathbf{L}^\Lambda} \Phi \to B$.
- `le_isStronglyComplete`: strong completeness of $\mathbf{L}^\Lambda$ w.r.t. square R-models.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 297–299): Theorem 1.9
  (Andréka–Mikulás 1994).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

open scoped Cardinal

/-! ### Labelled Multigraphs and Paths -/

private abbrev LGraph (α : Type u) (V : Type u) : Type u :=
  V → V → LambekFormula α → Prop

private inductive Path {α : Type u} {V : Type u} (E : LGraph α V) :
    V → V → List (LambekFormula α) → Prop where
  | nil (u : V) : Path E u u []
  | cons {u v w : V} {A : LambekFormula α} {Φ : List (LambekFormula α)} :
      E u v A → Path E v w Φ → Path E u w (A :: Φ)

private lemma Path.singleton {α : Type u} {V : Type u} {E : LGraph α V}
    {u v : V} {A : LambekFormula α} (h : E u v A) : Path E u v [A] :=
  .cons h (.nil v)

private lemma Path.trans {α : Type u} {V : Type u} {E : LGraph α V}
    {u v w : V} {Φ Ψ : List (LambekFormula α)}
    (h₁ : Path E u v Φ) (h₂ : Path E v w Ψ) : Path E u w (Φ ++ Ψ) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons e _ ih => exact .cons e (ih h₂)

private lemma Path.mono {α : Type u} {V : Type u} {E₁ E₂ : LGraph α V}
    (hsub : ∀ u v A, E₁ u v A → E₂ u v A) {u v : V} {Φ : List (LambekFormula α)}
    (h : Path E₁ u v Φ) : Path E₂ u v Φ := by
  induction h with
  | nil u => exact .nil u
  | cons e _ ih => exact .cons (hsub _ _ _ e) ih

/-! ### Reservoir Cardinality, Tasks, and Transfinite Schedule -/

private noncomputable def kappa (α : Type u) : Cardinal.{u} :=
  max Cardinal.aleph0 #(LambekFormula α)

private lemma aleph0_le_kappa (α : Type u) : Cardinal.aleph0 ≤ kappa α := le_max_left _ _
private lemma mk_lambekFormula_le_kappa (α : Type u) : #(LambekFormula α) ≤ kappa α :=
  le_max_right _ _
private lemma kappa_ne_zero (α : Type u) : kappa α ≠ 0 :=
  (Cardinal.aleph0_pos.trans_le (aleph0_le_kappa α)).ne'
private lemma nonempty_ord_kappa (α : Type u) : Nonempty (kappa α).ord.ToType :=
  Cardinal.nonempty_ord_toType (kappa_ne_zero α)

private abbrev Vertex (α : Type u) (n : ℕ) : Type u := Fin (n + 1) ⊕ (kappa α).ord.ToType

private lemma mk_vertex_eq (α : Type u) (n : ℕ) : #(Vertex α n) = kappa α := by
  rw [Cardinal.mk_sum, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
    Cardinal.lift_uzero, Cardinal.mk_ord_toType]
  exact Cardinal.add_eq_right (aleph0_le_kappa α)
    (Cardinal.natCast_le_aleph0.trans (aleph0_le_kappa α))

private inductive Task (α : Type u) (n : ℕ) : Type u where
  | type0 (y : Vertex α n) (A : LambekFormula α) : Task α n
  | type1 (y : Vertex α n) (A : LambekFormula α) : Task α n
  | type2 (x z : Vertex α n) (B C : LambekFormula α) (Φ : List (LambekFormula α)) : Task α n

private lemma mk_task_le_kappa (α : Type u) (n : ℕ) : #(Task α n) ≤ kappa α := by
  let enc : Task α n →
      ((Vertex α n × LambekFormula α) ⊕ (Vertex α n × LambekFormula α)) ⊕
        (Vertex α n × Vertex α n × LambekFormula α × LambekFormula α ×
          List (LambekFormula α)) := fun t =>
    match t with
    | .type0 y A => .inl (.inl (y, A))
    | .type1 y A => .inl (.inr (y, A))
    | .type2 x z B C Φ => .inr (x, z, B, C, Φ)
  have hinj : Function.Injective enc := by
    rintro ⟨⟩ ⟨⟩ h <;> simp [enc] at h <;> simp_all
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  have h0 := aleph0_le_kappa α
  have hV : Cardinal.lift.{u, 0} #(Fin (n + 1)) +
      Cardinal.lift.{0, u} #((kappa α).ord.ToType) ≤ kappa α := by
    rw [← Cardinal.mk_sum]; exact (mk_vertex_eq α n).le
  have hF : #(LambekFormula α) ≤ kappa α := mk_lambekFormula_le_kappa α
  have hL : #(List (LambekFormula α)) ≤ kappa α :=
    (Cardinal.mk_list_le_max (LambekFormula α)).trans (max_le h0 hF)
  simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id]
  refine Cardinal.add_le_of_le h0
    (Cardinal.add_le_of_le h0 (Cardinal.mul_le_of_le h0 hV hF) (Cardinal.mul_le_of_le h0 hV hF))
    (Cardinal.mul_le_of_le h0 hV (Cardinal.mul_le_of_le h0 hV
      (Cardinal.mul_le_of_le h0 hF (Cardinal.mul_le_of_le h0 hF hL))))

private lemma exists_sched (α : Type u) (n : ℕ) (b₀ : LambekFormula α) :
    Nonempty ((kappa α).ord.ToType ≃ Task α n × (kappa α).ord.ToType) := by
  have : Nonempty (Task α n) := ⟨.type0 (.inl 0) b₀⟩
  rw [← Cardinal.eq]
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType]
  exact (Cardinal.mul_eq_right (aleph0_le_kappa α) (mk_task_le_kappa α n)
    (Cardinal.mk_ne_zero _)).symm

private noncomputable def sched (α : Type u) (n : ℕ) (b₀ : LambekFormula α) :
    (kappa α).ord.ToType ≃ Task α n × (kappa α).ord.ToType :=
  Classical.choice (exists_sched α n b₀)

private lemma exists_stage_gt {α : Type u} {n : ℕ} (b₀ : LambekFormula α)
    (θ₁ : (kappa α).ord.ToType) (t : Task α n) :
    ∃ θ : (kappa α).ord.ToType, θ₁ < θ ∧ (sched α n b₀ θ).1 = t := by
  classical
  by_contra hno
  push Not at hno
  have hle : ∀ ξ : (kappa α).ord.ToType, (sched α n b₀).symm (t, ξ) ≤ θ₁ := by
    intro ξ; refine le_of_not_gt fun hgt => hno _ hgt ?_; rw [Equiv.apply_symm_apply]
  let f : (kappa α).ord.ToType → Set.Iic θ₁ := fun ξ => ⟨(sched α n b₀).symm (t, ξ), hle ξ⟩
  have hfinj : Function.Injective f := by
    intro ξ₁ ξ₂ heq
    have heq' : (sched α n b₀).symm (t, ξ₁) = (sched α n b₀).symm (t, ξ₂) :=
      congrArg Subtype.val heq
    exact congrArg Prod.snd ((sched α n b₀).symm.injective heq')
  have hmk := Cardinal.mk_le_of_injective hfinj
  have hlt : #(Set.Iic θ₁) < #((kappa α).ord.ToType) :=
    Cardinal.mk_Iic_lt θ₁ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      (by rw [Cardinal.mk_ord_toType]; exact aleph0_le_kappa α)
  exact (hlt.trans_le hmk).false

/-! ### Active Sets and Transfinite Construction -/

private def activeBase {α : Type u} {n : ℕ} : Set (Vertex α n) :=
  {v | match v with | .inl _ => True | .inr _ => False}
private def active {α : Type u} {n : ℕ} (θ : (kappa α).ord.ToType) : Set (Vertex α n) :=
  {v | match v with | .inl _ => True | .inr ξ => ξ < θ}
private def activeLe {α : Type u} {n : ℕ} (θ : (kappa α).ord.ToType) : Set (Vertex α n) :=
  {v | match v with | .inl _ => True | .inr ξ => ξ ≤ θ}

private noncomputable def vertexStage {α : Type u} {n : ℕ} :
    Vertex α n → (kappa α).ord.ToType
  | .inl _ => Classical.choice (nonempty_ord_kappa α)
  | .inr ξ => ξ

private lemma vertexStage_lt_imp_mem_active {α : Type u} {n : ℕ} {v : Vertex α n}
    {θ : (kappa α).ord.ToType} (h : vertexStage v < θ) : v ∈ active θ := by
  cases v with | inl _ => trivial | inr _ => exact h

private lemma mem_activeBase_imp_mem_active {α : Type u} {n : ℕ} {v : Vertex α n}
    {θ : (kappa α).ord.ToType} (h : v ∈ activeBase) : v ∈ active θ := by
  cases v with | inl _ => trivial | inr _ => exact False.elim h

private lemma mem_active_imp_mem_activeLe {α : Type u} {n : ℕ} {v : Vertex α n}
    {θ : (kappa α).ord.ToType} (h : v ∈ active θ) : v ∈ activeLe θ := by
  dsimp [active, activeLe] at *; cases v with | inl _ => trivial | inr _ => exact le_of_lt h

private lemma mem_activeLe_imp_mem_active_of_lt {α : Type u} {n : ℕ} {v : Vertex α n}
    {θ₁ θ₂ : (kappa α).ord.ToType} (hlt : θ₁ < θ₂) (h : v ∈ activeLe θ₁) : v ∈ active θ₂ := by
  dsimp [active, activeLe] at *
  cases v with | inl _ => trivial | inr _ => exact lt_of_le_of_lt h hlt

private lemma inr_notMem_active {α : Type u} {n : ℕ} (θ : (kappa α).ord.ToType) :
    (Sum.inr θ : Vertex α n) ∉ active θ := lt_irrefl θ
private lemma inr_mem_activeLe {α : Type u} {n : ℕ} (θ : (kappa α).ord.ToType) :
    (Sum.inr θ : Vertex α n) ∈ activeLe θ := by dsimp [activeLe]; exact le_rfl

private def E₀ {α : Type u} (Φ₀ : List (LambekFormula α)) : LGraph α (Vertex α Φ₀.length) :=
  fun u v A => ∃ i : Fin Φ₀.length, u = .inl i.castSucc ∧ v = .inl i.succ ∧ A = Φ₀[i]

private lemma E₀_mem_activeBase {α : Type u} {Φ₀ : List (LambekFormula α)}
    {u v : Vertex α Φ₀.length} {A : LambekFormula α} (h : E₀ Φ₀ u v A) :
    u ∈ activeBase ∧ v ∈ activeBase := by
  rcases h with ⟨i, rfl, rfl, _⟩; exact ⟨trivial, trivial⟩

private noncomputable def stepFunc {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) (θ : (kappa α).ord.ToType)
    (prev : ∀ ξ : (kappa α).ord.ToType, ξ < θ → LGraph α (Vertex α Φ₀.length)) :
    LGraph α (Vertex α Φ₀.length) :=
  let Eb : LGraph α (Vertex α Φ₀.length) :=
    fun u v A => E₀ Φ₀ u v A ∨ ∃ ξ, ∃ h : ξ < θ, prev ξ h u v A
  match (sched α Φ₀.length b₀ θ).1 with
  | .type0 y A =>
    fun u v C => y ∈ active θ ∧ u = .inr θ ∧ v = y ∧ C = A
  | .type1 y A =>
    fun u v C => y ∈ active θ ∧ u = y ∧ v = .inr θ ∧ C = A
  | .type2 x z B C Φ =>
    fun u v D =>
      x ∈ active θ ∧ z ∈ active θ ∧ Path Eb x z Φ ∧ LEDeriv H Φ (.mul B C) ∧
        ((u = x ∧ v = .inr θ ∧ D = B) ∨ (u = .inr θ ∧ v = z ∧ D = C))

private noncomputable def stepEdges {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) (θ : (kappa α).ord.ToType) :
    LGraph α (Vertex α Φ₀.length) :=
  WellFoundedLT.fix (motive := fun _ => LGraph α (Vertex α Φ₀.length)) (stepFunc H Φ₀ b₀) θ

private def E_before {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) (θ : (kappa α).ord.ToType) :
    LGraph α (Vertex α Φ₀.length) :=
  fun u v A => E₀ Φ₀ u v A ∨ ∃ ξ < θ, stepEdges H Φ₀ b₀ ξ u v A

private def E_upto {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) (θ : (kappa α).ord.ToType) :
    LGraph α (Vertex α Φ₀.length) :=
  fun u v A => E₀ Φ₀ u v A ∨ ∃ ξ ≤ θ, stepEdges H Φ₀ b₀ ξ u v A

private def E_inf {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) : LGraph α (Vertex α Φ₀.length) :=
  fun u v A => E₀ Φ₀ u v A ∨ ∃ ξ, stepEdges H Φ₀ b₀ ξ u v A

private lemma stepEdges_eq {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) (θ : (kappa α).ord.ToType) :
    stepEdges H Φ₀ b₀ θ = stepFunc H Φ₀ b₀ θ (fun ξ _ => stepEdges H Φ₀ b₀ ξ) :=
  WellFoundedLT.fix_eq (motive := fun _ => LGraph α (Vertex α Φ₀.length)) (stepFunc H Φ₀ b₀) θ

private lemma stepEdges_type0 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {y : Vertex α Φ₀.length} {A : LambekFormula α}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type0 y A)
    {u v : Vertex α Φ₀.length} {C : LambekFormula α} :
    stepEdges H Φ₀ b₀ θ u v C ↔ y ∈ active θ ∧ u = .inr θ ∧ v = y ∧ C = A := by
  rw [stepEdges_eq, stepFunc, hs]

private lemma stepEdges_type1 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {y : Vertex α Φ₀.length} {A : LambekFormula α}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type1 y A)
    {u v : Vertex α Φ₀.length} {C : LambekFormula α} :
    stepEdges H Φ₀ b₀ θ u v C ↔ y ∈ active θ ∧ u = y ∧ v = .inr θ ∧ C = A := by
  rw [stepEdges_eq, stepFunc, hs]

private lemma stepEdges_type2 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {x z : Vertex α Φ₀.length} {B C : LambekFormula α} {Φ : List (LambekFormula α)}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type2 x z B C Φ)
    {u v : Vertex α Φ₀.length} {D : LambekFormula α} :
    stepEdges H Φ₀ b₀ θ u v D ↔
      x ∈ active θ ∧ z ∈ active θ ∧ Path (E_before H Φ₀ b₀ θ) x z Φ ∧
        LEDeriv H Φ (.mul B C) ∧
        ((u = x ∧ v = .inr θ ∧ D = B) ∨ (u = .inr θ ∧ v = z ∧ D = C)) := by
  have hEb : (fun u v A => E₀ Φ₀ u v A ∨
      ∃ ξ, ∃ (_ : ξ < θ), stepEdges H Φ₀ b₀ ξ u v A) = E_before H Φ₀ b₀ θ := by
    funext u v A; exact propext (by simp [E_before])
  rw [stepEdges_eq, stepFunc, hs]; simp only [hEb]

private lemma stepEdges_mem_activeLe {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {u v : Vertex α Φ₀.length} {A : LambekFormula α}
    (h : stepEdges H Φ₀ b₀ θ u v A) : u ∈ activeLe θ ∧ v ∈ activeLe θ := by
  cases hs : (sched α Φ₀.length b₀ θ).1 with
  | type0 y C =>
    rcases (stepEdges_type0 hs).mp h with ⟨hy, rfl, rfl, _⟩
    exact ⟨inr_mem_activeLe θ, mem_active_imp_mem_activeLe hy⟩
  | type1 y C =>
    rcases (stepEdges_type1 hs).mp h with ⟨hy, rfl, rfl, _⟩
    exact ⟨mem_active_imp_mem_activeLe hy, inr_mem_activeLe θ⟩
  | type2 x z B C Φ =>
    rcases (stepEdges_type2 hs).mp h with ⟨hx, hz, _, _, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩
    · exact ⟨mem_active_imp_mem_activeLe hx, inr_mem_activeLe θ⟩
    · exact ⟨inr_mem_activeLe θ, mem_active_imp_mem_activeLe hz⟩

private lemma E_before_mem_active {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {u v : Vertex α Φ₀.length} {A : LambekFormula α}
    (h : E_before H Φ₀ b₀ θ u v A) : u ∈ active θ ∧ v ∈ active θ := by
  rcases h with h₀ | ⟨ξ, hξ, hstep⟩
  · have ⟨hu, hv⟩ := E₀_mem_activeBase h₀
    exact ⟨mem_activeBase_imp_mem_active hu, mem_activeBase_imp_mem_active hv⟩
  · have ⟨hu, hv⟩ := stepEdges_mem_activeLe hstep
    exact ⟨mem_activeLe_imp_mem_active_of_lt hξ hu, mem_activeLe_imp_mem_active_of_lt hξ hv⟩

private lemma E_upto_iff {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {u v : Vertex α Φ₀.length} {A : LambekFormula α} :
    E_upto H Φ₀ b₀ θ u v A ↔ E_before H Φ₀ b₀ θ u v A ∨ stepEdges H Φ₀ b₀ θ u v A := by
  constructor
  · rintro (h₀ | ⟨ξ, hξ, hstep⟩)
    · exact Or.inl (Or.inl h₀)
    · rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact Or.inr hstep
      · exact Or.inl (Or.inr ⟨ξ, hlt, hstep⟩)
  · rintro ((h₀ | ⟨ξ, hξ, hstep⟩) | hstep)
    · exact Or.inl h₀
    · exact Or.inr ⟨ξ, le_of_lt hξ, hstep⟩
    · exact Or.inr ⟨θ, le_rfl, hstep⟩

private lemma E₀_le_E_upto {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} (θ : (kappa α).ord.ToType)
    (u v : Vertex α Φ₀.length) (A : LambekFormula α) :
    E₀ Φ₀ u v A → E_upto H Φ₀ b₀ θ u v A := Or.inl

private lemma E_upto_mono {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ₁ θ₂ : (kappa α).ord.ToType} (hle : θ₁ ≤ θ₂)
    (u v : Vertex α Φ₀.length) (A : LambekFormula α) :
    E_upto H Φ₀ b₀ θ₁ u v A → E_upto H Φ₀ b₀ θ₂ u v A := by
  rintro (h₀ | ⟨ξ, hξ, hstep⟩)
  · exact Or.inl h₀
  · exact Or.inr ⟨ξ, le_trans hξ hle, hstep⟩

private lemma E_upto_le_E_before_of_lt {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ₁ θ₂ : (kappa α).ord.ToType} (hlt : θ₁ < θ₂)
    (u v : Vertex α Φ₀.length) (A : LambekFormula α) :
    E_upto H Φ₀ b₀ θ₁ u v A → E_before H Φ₀ b₀ θ₂ u v A := by
  rintro (h₀ | ⟨ξ, hξ, hstep⟩)
  · exact Or.inl h₀
  · exact Or.inr ⟨ξ, lt_of_le_of_lt hξ hlt, hstep⟩

private lemma E_upto_le_E_inf {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} (θ : (kappa α).ord.ToType)
    (u v : Vertex α Φ₀.length) (A : LambekFormula α) :
    E_upto H Φ₀ b₀ θ u v A → E_inf H Φ₀ b₀ u v A := by
  rintro (h₀ | ⟨ξ, _, hstep⟩)
  · exact Or.inl h₀
  · exact Or.inr ⟨ξ, hstep⟩

private lemma stepEdges_le_E_inf {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} (θ : (kappa α).ord.ToType)
    {u v : Vertex α Φ₀.length} {A : LambekFormula α}
    (h : stepEdges H Φ₀ b₀ θ u v A) : E_inf H Φ₀ b₀ u v A := Or.inr ⟨θ, h⟩

/-! ### One-Step and Transfinite Conservativity -/

private lemma step_conservative_type0 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {y : Vertex α Φ₀.length} {A : LambekFormula α}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type0 y A)
    {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)}
    (hu : u ≠ .inr θ) (hp : Path (E_upto H Φ₀ b₀ θ) u w Ψ) :
    Path (E_before H Φ₀ b₀ θ) u w Ψ := by
  induction hp with
  | nil u => exact .nil u
  | @cons u v w D Φ e _ ih =>
    rcases E_upto_iff.mp e with hb | hstep
    · exact .cons hb (ih (fun h => inr_notMem_active θ (h ▸ (E_before_mem_active hb).2)))
    · rcases (stepEdges_type0 hs).mp hstep with ⟨_, heq, _, _⟩
      exact absurd heq hu

private lemma step_conservative_type1 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {y : Vertex α Φ₀.length} {A : LambekFormula α}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type1 y A)
    {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)}
    (hw : w ≠ .inr θ) (hp : Path (E_upto H Φ₀ b₀ θ) u w Ψ) :
    Path (E_before H Φ₀ b₀ θ) u w Ψ := by
  induction hp with
  | nil u => exact .nil u
  | @cons u v w D Φ e p ih =>
    have hv : v ≠ .inr θ := by
      intro hv
      subst hv
      cases p with
      | nil => exact hw rfl
      | cons e₂ _ =>
        rcases E_upto_iff.mp e₂ with hb | hstep
        · exact inr_notMem_active θ (E_before_mem_active hb).1
        · rcases (stepEdges_type1 hs).mp hstep with ⟨hy, heq, _, _⟩
          exact inr_notMem_active θ (heq ▸ hy)
    rcases E_upto_iff.mp e with hb | hstep
    · exact .cons hb (ih hw)
    · rcases (stepEdges_type1 hs).mp hstep with ⟨_, _, heq, _⟩
      exact absurd heq hv

private lemma step_conservative_type2 {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {x z : Vertex α Φ₀.length} {B C : LambekFormula α} {Φ : List (LambekFormula α)}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type2 x z B C Φ) :
    ∀ (n : ℕ) (u w : Vertex α Φ₀.length) (Ψ : List (LambekFormula α)),
      Ψ.length ≤ n → u ≠ .inr θ → w ≠ .inr θ → Path (E_upto H Φ₀ b₀ θ) u w Ψ →
        ∃ Ψ', Path (E_before H Φ₀ b₀ θ) u w Ψ' ∧
          ∀ Γ Δ F, LEDeriv H (Γ ++ Ψ ++ Δ) F → LEDeriv H (Γ ++ Ψ' ++ Δ) F := by
  intro n
  induction n with
  | zero =>
    intro u w Ψ hlen _ _ hp
    cases hp with
    | nil => exact ⟨[], .nil _, fun _ _ _ hd => hd⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u w Ψ hlen hu hw hp
    cases hp with
    | nil => exact ⟨[], .nil _, fun _ _ _ hd => hd⟩
    | @cons _ v₁ _ D₁ Ψ₁ e₁ p₁ =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      by_cases hv₁ : v₁ = .inr θ
      · subst hv₁
        have he₁ : u = x ∧ D₁ = B := by
          rcases E_upto_iff.mp e₁ with hb | hstep
          · exact False.elim (inr_notMem_active θ (E_before_mem_active hb).2)
          · rcases (stepEdges_type2 hs).mp hstep with
              ⟨_, _, _, _, ⟨rfl, _, rfl⟩ | ⟨heq, _, _⟩⟩
            · exact ⟨rfl, rfl⟩
            · exact False.elim (hu heq)
        rcases he₁ with ⟨hux, hDB⟩
        subst u; subst D₁
        cases p₁ with
        | nil => exact False.elim (hw rfl)
        | @cons _ v₂ _ D₂ Ψ₂ e₂ p₂ =>
          have hstep_full :
              x ∈ active θ ∧ z ∈ active θ ∧ Path (E_before H Φ₀ b₀ θ) x z Φ ∧
                LEDeriv H Φ (.mul B C) ∧ v₂ = z ∧ D₂ = C := by
            rcases E_upto_iff.mp e₂ with hb | hstep
            · exact False.elim (inr_notMem_active θ (E_before_mem_active hb).1)
            · rcases (stepEdges_type2 hs).mp hstep with
                ⟨hx, hz, hpxz, hdΦ, ⟨heq, _, _⟩ | ⟨_, rfl, rfl⟩⟩
              · exact False.elim (inr_notMem_active θ (heq ▸ hx))
              · exact ⟨hx, hz, hpxz, hdΦ, rfl, rfl⟩
          rcases hstep_full with ⟨_, hz, hpxz, hdΦ, hv₂, hD₂⟩
          subst v₂; subst D₂
          have hz_ne : z ≠ .inr θ := fun h => inr_notMem_active θ (h ▸ hz)
          have hlen₂ : Ψ₂.length ≤ n := le_trans (Nat.le_succ _) hlen
          rcases ih z w Ψ₂ hlen₂ hz_ne hw p₂ with ⟨Ψ₂', hp₂', hder₂⟩
          refine ⟨Φ ++ Ψ₂', hpxz.trans hp₂', fun Γ Δ F hd => ?_⟩
          have hmul : LEDeriv H (Γ ++ (.mul B C) :: (Ψ₂ ++ Δ)) F :=
            .mulL (by simpa [List.append_assoc] using hd)
          have hcut : LEDeriv H ((Γ ++ Φ) ++ Ψ₂ ++ Δ) F := by
            simpa [List.append_assoc] using LEDeriv.cut hdΦ hmul
          simpa [List.append_assoc] using hder₂ (Γ ++ Φ) Δ F hcut
      · have hb₁ : E_before H Φ₀ b₀ θ u v₁ D₁ := by
          rcases E_upto_iff.mp e₁ with hb | hstep
          · exact hb
          · rcases (stepEdges_type2 hs).mp hstep with
              ⟨_, _, _, _, ⟨_, heq, _⟩ | ⟨heq, _, _⟩⟩
            · exact False.elim (hv₁ heq)
            · exact False.elim (hu heq)
        rcases ih v₁ w Ψ₁ hlen hv₁ hw p₁ with ⟨Ψ₁', hp₁', hder₁⟩
        refine ⟨D₁ :: Ψ₁', .cons hb₁ hp₁', fun Γ Δ F hd => ?_⟩
        simpa [List.append_assoc] using hder₁ (Γ ++ [D₁]) Δ F
          (by simpa [List.append_assoc] using hd)

private lemma step_conservative {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)}
    (hu : u ∈ active θ) (hw : w ∈ active θ) (hp : Path (E_upto H Φ₀ b₀ θ) u w Ψ) :
    ∃ Ψ', Path (E_before H Φ₀ b₀ θ) u w Ψ' ∧
      ∀ F, LEDeriv H Ψ F → LEDeriv H Ψ' F := by
  have hu_ne : u ≠ .inr θ := fun h => inr_notMem_active θ (h ▸ hu)
  have hw_ne : w ≠ .inr θ := fun h => inr_notMem_active θ (h ▸ hw)
  cases hs : (sched α Φ₀.length b₀ θ).1 with
  | type0 y A => exact ⟨Ψ, step_conservative_type0 hs hu_ne hp, fun _ hd => hd⟩
  | type1 y A => exact ⟨Ψ, step_conservative_type1 hs hw_ne hp, fun _ hd => hd⟩
  | type2 x z B C Φ =>
    rcases step_conservative_type2 hs Ψ.length u w Ψ le_rfl hu_ne hw_ne hp with ⟨Ψ', hp', hder⟩
    exact ⟨Ψ', hp', fun F hd => by simpa using hder [] [] F (by simpa using hd)⟩

private lemma path_before_cases {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)}
    (hp : Path (E_before H Φ₀ b₀ θ) u w Ψ) :
    Path (E₀ Φ₀) u w Ψ ∨ ∃ ξ < θ, Path (E_upto H Φ₀ b₀ ξ) u w Ψ := by
  induction hp with
  | nil u => exact Or.inl (.nil u)
  | @cons u v w A Φ e _ ih =>
    rcases ih with hp₀ | ⟨ξ, hξ, hpξ⟩
    · rcases e with h₀ | ⟨η, hη, hstep⟩
      · exact Or.inl (.cons h₀ hp₀)
      · exact Or.inr ⟨η, hη, .cons (Or.inr ⟨η, le_rfl, hstep⟩) (hp₀.mono (E₀_le_E_upto η))⟩
    · rcases e with h₀ | ⟨η, hη, hstep⟩
      · exact Or.inr ⟨ξ, hξ, .cons (Or.inl h₀) hpξ⟩
      · refine Or.inr ⟨max ξ η, max_lt hξ hη, .cons (Or.inr ⟨η, le_max_right ξ η, hstep⟩) ?_⟩
        exact hpξ.mono (E_upto_mono (le_max_left ξ η))

private lemma pullback_to_upto {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} (θ₂ : (kappa α).ord.ToType) :
    ∀ (θ₁ : (kappa α).ord.ToType), θ₁ ≤ θ₂ →
      ∀ {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)},
        u ∈ activeLe θ₁ → w ∈ activeLe θ₁ → Path (E_upto H Φ₀ b₀ θ₂) u w Ψ →
          ∃ Ψ', Path (E_upto H Φ₀ b₀ θ₁) u w Ψ' ∧
            ∀ F, LEDeriv H Ψ F → LEDeriv H Ψ' F := by
  induction θ₂ using WellFoundedLT.induction with | ind θ₂ ih =>
  intro θ₁ hle u w Ψ hu hw hp
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨Ψ, hp, fun _ hd => hd⟩
  · have hu' : u ∈ active θ₂ := mem_activeLe_imp_mem_active_of_lt hlt hu
    have hw' : w ∈ active θ₂ := mem_activeLe_imp_mem_active_of_lt hlt hw
    rcases step_conservative hu' hw' hp with ⟨Ψ₁, hp₁, hder₁⟩
    rcases path_before_cases hp₁ with hp₀ | ⟨ξ, hξ, hpξ⟩
    · exact ⟨Ψ₁, hp₀.mono (E₀_le_E_upto θ₁), hder₁⟩
    · rcases le_or_gt ξ θ₁ with hle' | hlt'
      · exact ⟨Ψ₁, hpξ.mono (E_upto_mono hle'), hder₁⟩
      · rcases ih ξ hξ θ₁ (le_of_lt hlt') hu hw hpξ with ⟨Ψ', hp', hder'⟩
        exact ⟨Ψ', hp', fun F hd => hder' F (hder₁ F hd)⟩

private lemma pullback_to_base {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} (θ₂ : (kappa α).ord.ToType) :
    ∀ {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)},
      u ∈ activeBase → w ∈ activeBase → Path (E_upto H Φ₀ b₀ θ₂) u w Ψ →
        ∃ Ψ', Path (E₀ Φ₀) u w Ψ' ∧ ∀ F, LEDeriv H Ψ F → LEDeriv H Ψ' F := by
  induction θ₂ using WellFoundedLT.induction with | ind θ₂ ih =>
  intro u w Ψ hu hw hp
  have hu' : u ∈ active θ₂ := mem_activeBase_imp_mem_active hu
  have hw' : w ∈ active θ₂ := mem_activeBase_imp_mem_active hw
  rcases step_conservative hu' hw' hp with ⟨Ψ₁, hp₁, hder₁⟩
  rcases path_before_cases hp₁ with hp₀ | ⟨ξ, hξ, hpξ⟩
  · exact ⟨Ψ₁, hp₀, hder₁⟩
  · rcases ih ξ hξ hu hw hpξ with ⟨Ψ', hp', hder'⟩
    exact ⟨Ψ', hp', fun F hd => hder' F (hder₁ F hd)⟩

private lemma path_inf_exists_upto {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ₀ : List (LambekFormula α)} {b₀ : LambekFormula α} {u w : Vertex α Φ₀.length}
    {Ψ : List (LambekFormula α)} (hp : Path (E_inf H Φ₀ b₀) u w Ψ) :
    ∃ θ : (kappa α).ord.ToType, Path (E_upto H Φ₀ b₀ θ) u w Ψ := by
  induction hp with
  | nil u => exact ⟨Classical.choice (nonempty_ord_kappa α), .nil u⟩
  | @cons u v w A Φ e _ ih =>
    rcases ih with ⟨θ, hpθ⟩
    rcases e with h₀ | ⟨ξ, hstep⟩
    · exact ⟨θ, .cons (Or.inl h₀) hpθ⟩
    · refine ⟨max ξ θ, .cons (Or.inr ⟨ξ, le_max_left ξ θ, hstep⟩) ?_⟩
      exact hpθ.mono (E_upto_mono (le_max_right ξ θ))

private lemma pullback_inf_to_upto {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ₀ : List (LambekFormula α)} {b₀ : LambekFormula α} (θ₁ : (kappa α).ord.ToType)
    {u w : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)} (hu : u ∈ activeLe θ₁)
    (hw : w ∈ activeLe θ₁) (hp : Path (E_inf H Φ₀ b₀) u w Ψ) :
    ∃ Ψ', Path (E_upto H Φ₀ b₀ θ₁) u w Ψ' ∧ ∀ F, LEDeriv H Ψ F → LEDeriv H Ψ' F := by
  rcases path_inf_exists_upto hp with ⟨θ₂, hp₂⟩
  exact pullback_to_upto (max θ₁ θ₂) θ₁ (le_max_left θ₁ θ₂) hu hw
    (hp₂.mono (E_upto_mono (le_max_right θ₁ θ₂)))

private lemma pullback_inf_to_base {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ₀ : List (LambekFormula α)} {b₀ : LambekFormula α} {u w : Vertex α Φ₀.length}
    {Ψ : List (LambekFormula α)} (hu : u ∈ activeBase) (hw : w ∈ activeBase)
    (hp : Path (E_inf H Φ₀ b₀) u w Ψ) :
    ∃ Ψ', Path (E₀ Φ₀) u w Ψ' ∧ ∀ F, LEDeriv H Ψ F → LEDeriv H Ψ' F := by
  rcases path_inf_exists_upto hp with ⟨θ₂, hp₂⟩; exact pullback_to_base θ₂ hu hw hp₂

/-! ### Canonical Square R-Model and Valuation Laws -/

private def valInf {α : Type u} (H : Set (Sequent (LambekFormula α)))
    (Φ₀ : List (LambekFormula α)) (b₀ : LambekFormula α) (A : LambekFormula α) :
    SetRel (Vertex α Φ₀.length) (Vertex α Φ₀.length) :=
  {p | ∃ Φ, Path (E_inf H Φ₀ b₀) p.1 p.2 Φ ∧ LEDeriv H Φ A}

private lemma valInf_mul {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) (B C : LambekFormula α) :
    valInf H Φ₀ b₀ (.mul B C) = SetRel.comp (valInf H Φ₀ b₀ B) (valInf H Φ₀ b₀ C) := by
  ext ⟨x, z⟩
  constructor
  · rintro ⟨Φ, hp, hd⟩
    rcases path_inf_exists_upto hp with ⟨θ₀, hp₀⟩
    let θ₁ := max (max (vertexStage x) (vertexStage z)) θ₀
    rcases exists_stage_gt b₀ θ₁ (.type2 x z B C Φ) with ⟨θ, hθ, hs⟩
    have hx : x ∈ active θ :=
      vertexStage_lt_imp_mem_active
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hθ)
    have hz : z ∈ active θ :=
      vertexStage_lt_imp_mem_active
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hθ)
    have hθ₀ : θ₀ < θ := lt_of_le_of_lt (le_max_right _ _) hθ
    have hpb : Path (E_before H Φ₀ b₀ θ) x z Φ := hp₀.mono (E_upto_le_E_before_of_lt hθ₀)
    have he₁ : stepEdges H Φ₀ b₀ θ x (.inr θ) B :=
      (stepEdges_type2 hs).mpr ⟨hx, hz, hpb, hd, Or.inl ⟨rfl, rfl, rfl⟩⟩
    have he₂ : stepEdges H Φ₀ b₀ θ (.inr θ) z C :=
      (stepEdges_type2 hs).mpr ⟨hx, hz, hpb, hd, Or.inr ⟨rfl, rfl, rfl⟩⟩
    exact ⟨.inr θ, ⟨[B], .singleton (stepEdges_le_E_inf θ he₁), .axId B⟩,
      ⟨[C], .singleton (stepEdges_le_E_inf θ he₂), .axId C⟩⟩
  · rintro ⟨y, ⟨Φ₁, hp₁, hd₁⟩, ⟨Φ₂, hp₂, hd₂⟩⟩
    exact ⟨Φ₁ ++ Φ₂, hp₁.trans hp₂, .mulR hd₁ hd₂⟩

private lemma valInf_ldiv {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) (A B : LambekFormula α) :
    valInf H Φ₀ b₀ (.ldiv A B) = sqLdiv (valInf H Φ₀ b₀ A) (valInf H Φ₀ b₀ B) := by
  ext ⟨y, z⟩
  constructor
  · rintro ⟨Ψ, hpΨ, hdΨ⟩
    refine ⟨Set.mem_univ _, fun x ⟨Φ, hpΦ, hdΦ⟩ => ?_⟩
    have hev : LEDeriv H (Φ ++ [.ldiv A B]) B := by
      simpa using LEDeriv.ldivL (Γ := []) (Φ := Φ) (Δ := []) hdΦ (.axId B)
    have hcut : LEDeriv H (Φ ++ Ψ) B := by
      simpa using LEDeriv.cut (Γ := Φ) (Φ := Ψ) (Δ := []) hdΨ hev
    exact ⟨Φ ++ Ψ, hpΦ.trans hpΨ, hcut⟩
  · rintro ⟨_, hmem⟩
    let θ₁ := max (vertexStage y) (vertexStage z)
    rcases exists_stage_gt b₀ θ₁ (.type0 y A) with ⟨θ, hθ, hs⟩
    have hy : y ∈ active θ :=
      vertexStage_lt_imp_mem_active (lt_of_le_of_lt (le_max_left _ _) hθ)
    have hz : z ∈ active θ :=
      vertexStage_lt_imp_mem_active (lt_of_le_of_lt (le_max_right _ _) hθ)
    have hxy : stepEdges H Φ₀ b₀ θ (.inr θ) y A :=
      (stepEdges_type0 hs).mpr ⟨hy, rfl, rfl, rfl⟩
    have hxz := hmem (.inr θ) ⟨[A], .singleton (stepEdges_le_E_inf θ hxy), .axId A⟩
    rcases hxz with ⟨Ψ, hpΨ, hdΨ⟩
    rcases pullback_inf_to_upto θ (inr_mem_activeLe θ) (mem_active_imp_mem_activeLe hz) hpΨ with
      ⟨Ψ', hpΨ', hder⟩
    have hdΨ' : LEDeriv H Ψ' B := hder B hdΨ
    have hz_ne : z ≠ .inr θ := fun h => inr_notMem_active θ (h ▸ hz)
    cases hpΨ' with
    | nil => exact False.elim (hz_ne rfl)
    | @cons _ v _ D Φ' e p' =>
      have hvD : v = y ∧ D = A := by
        rcases E_upto_iff.mp e with hb | hstep
        · exact False.elim (inr_notMem_active θ (E_before_mem_active hb).1)
        · rcases (stepEdges_type0 hs).mp hstep with ⟨_, _, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      rcases hvD with ⟨hvy, hDA⟩
      subst v; subst D
      exact ⟨Φ', p'.mono (E_upto_le_E_inf θ), .ldivR hdΨ'⟩

private lemma path_type1_last_edge {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)}
    {b₀ : LambekFormula α} {θ : (kappa α).ord.ToType}
    {y : Vertex α Φ₀.length} {A : LambekFormula α}
    (hs : (sched α Φ₀.length b₀ θ).1 = .type1 y A)
    {u v : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)}
    (hp : Path (E_upto H Φ₀ b₀ θ) u v Ψ) :
    v = .inr θ → u ≠ .inr θ →
      ∃ Φ', Ψ = Φ' ++ [A] ∧ Path (E_upto H Φ₀ b₀ θ) u y Φ' := by
  induction hp with
  | nil => intro hv hu; exact False.elim (hu hv)
  | @cons u w v D Φ e p ih =>
    intro hv hu
    subst hv
    by_cases hw : w = .inr θ
    · subst hw
      have hΦ : Φ = [] := by
        cases p with
        | nil => rfl
        | cons e₂ _ =>
          rcases E_upto_iff.mp e₂ with hb | hstep
          · exact False.elim (inr_notMem_active θ (E_before_mem_active hb).1)
          · rcases (stepEdges_type1 hs).mp hstep with ⟨hy, heq, _, _⟩
            exact False.elim (inr_notMem_active θ (heq ▸ hy))
      subst hΦ
      have huD : u = y ∧ D = A := by
        rcases E_upto_iff.mp e with hb | hstep
        · exact False.elim (inr_notMem_active θ (E_before_mem_active hb).2)
        · rcases (stepEdges_type1 hs).mp hstep with ⟨_, rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
      rcases huD with ⟨huy, hDA⟩
      rw [huy, hDA]
      exact ⟨[], rfl, .nil y⟩
    · rcases ih rfl hw with ⟨Φ', rfl, hp'⟩
      exact ⟨D :: Φ', rfl, .cons e hp'⟩

private lemma valInf_rdiv {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) (B A : LambekFormula α) :
    valInf H Φ₀ b₀ (.rdiv B A) = sqRdiv (valInf H Φ₀ b₀ B) (valInf H Φ₀ b₀ A) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨Ψ, hpΨ, hdΨ⟩
    refine ⟨Set.mem_univ _, fun z ⟨Φ, hpΦ, hdΦ⟩ => ?_⟩
    have hev : LEDeriv H (.rdiv B A :: Φ) B := by
      simpa using LEDeriv.rdivL (Γ := []) (Φ := Φ) (Δ := []) hdΦ (.axId B)
    have hcut : LEDeriv H (Ψ ++ Φ) B := by
      simpa using LEDeriv.cut (Γ := []) (Φ := Ψ) (Δ := Φ) hdΨ hev
    exact ⟨Ψ ++ Φ, hpΨ.trans hpΦ, hcut⟩
  · rintro ⟨_, hmem⟩
    let θ₁ := max (vertexStage x) (vertexStage y)
    rcases exists_stage_gt b₀ θ₁ (.type1 y A) with ⟨θ, hθ, hs⟩
    have hx : x ∈ active θ :=
      vertexStage_lt_imp_mem_active (lt_of_le_of_lt (le_max_left _ _) hθ)
    have hy : y ∈ active θ :=
      vertexStage_lt_imp_mem_active (lt_of_le_of_lt (le_max_right _ _) hθ)
    have hyz : stepEdges H Φ₀ b₀ θ y (.inr θ) A :=
      (stepEdges_type1 hs).mpr ⟨hy, rfl, rfl, rfl⟩
    have hxz := hmem (.inr θ) ⟨[A], .singleton (stepEdges_le_E_inf θ hyz), .axId A⟩
    rcases hxz with ⟨Ψ, hpΨ, hdΨ⟩
    rcases pullback_inf_to_upto θ (mem_active_imp_mem_activeLe hx) (inr_mem_activeLe θ) hpΨ with
      ⟨Ψ', hpΨ', hder⟩
    have hdΨ' : LEDeriv H Ψ' B := hder B hdΨ
    have hx_ne : x ≠ .inr θ := fun h => inr_notMem_active θ (h ▸ hx)
    rcases path_type1_last_edge hs hpΨ' rfl hx_ne with ⟨Φ', rfl, hp'⟩
    exact ⟨Φ', hp'.mono (E_upto_le_E_inf θ), .rdivR hdΨ'⟩

/-! ### Antecedent Evaluation and Base-Graph Uniqueness -/

private lemma evalAntecedentSquare_nil {F : Type u} {W : Type u} (hW : Nonempty W)
    (f : F → SetRel W W) : evalAntecedentSquare f [] = SetRel.id := by
  have hsub : ∀ R : SetRel W W, evalAntecedentSquare f [] ⊆ R ↔ SetRel.id ⊆ R := by
    intro R
    let M : SquareRModel (Option F) W := SquareRModel.ofAtomVal (Option.elim · R f)
    have hmap : evalAntecedentSquare f [] = evalAntecedentSquare M.val [] := by
      have h := evalAntecedentSquare_map M.val (ConstFreeFormula.var ∘ some) ([] : List F)
      simpa [Function.comp_def, M] using h.symm
    have hR : M.val (.var none) = R := by simp [M]
    have h1 : evalAntecedentSquare M.val [] ⊆ R ↔ M.SatisfiesSequent ⟨[], .var none⟩ := by
      simp [hR]
    have h2 : M.SatisfiesSequent ⟨[], .var none⟩ ↔ SetRel.id ⊆ R := by
      simpa [hR] using M.satisfiesSequent_empty (.var none)
    rw [hmap, h1, h2]
  exact Set.Subset.antisymm ((hsub SetRel.id).mpr Set.Subset.rfl)
    ((hsub (evalAntecedentSquare f [])).mp Set.Subset.rfl)

private lemma evalAntecedentSquare_singleton {F : Type u} {W : Type u} (hW : Nonempty W)
    (f : F → SetRel W W) (a : F) : evalAntecedentSquare f [a] = f a := by
  have hsub : ∀ R : SetRel W W, evalAntecedentSquare f [a] ⊆ R ↔ f a ⊆ R := by
    intro R
    let M : SquareRModel (Option F) W := SquareRModel.ofAtomVal (Option.elim · R f)
    have hmap : evalAntecedentSquare f [a] = evalAntecedentSquare M.val [.var (some a)] := by
      have h := evalAntecedentSquare_map M.val (ConstFreeFormula.var ∘ some) [a]
      simpa [Function.comp_def, M] using h.symm
    have hR : M.val (.var none) = R := by simp [M]
    have h1 : evalAntecedentSquare M.val [.var (some a)] ⊆ R ↔
        M.SatisfiesSequent ⟨[.var (some a)], .var none⟩ := by
      simp [hR]
    rw [hmap, h1, M.satisfiesSequent_curryLeft_iff, M.satisfiesSequent_empty,
      ConstFreeFormula.curryLeft_cons, ConstFreeFormula.curryLeft_nil, M.val_ldiv,
      ← comp_subset_iff_subset_sqLdiv]
    simp [M]
  exact Set.Subset.antisymm ((hsub (f a)).mpr Set.Subset.rfl)
    ((hsub (evalAntecedentSquare f [a])).mp Set.Subset.rfl)

private lemma evalAntecedentSquare_cons {F : Type u} {W : Type u} (hW : Nonempty W)
    (f : F → SetRel W W) (a : F) (Φ : List F) :
    evalAntecedentSquare f (a :: Φ) = SetRel.comp (f a) (evalAntecedentSquare f Φ) := by
  rw [show a :: Φ = [a] ++ Φ from rfl, evalAntecedentSquare_append,
    evalAntecedentSquare_singleton hW]

private lemma evalAntecedentSquare_valInf_spec {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) (Φ : List (LambekFormula α)) :
    ∀ (x y : Vertex α Φ₀.length),
      (x, y) ∈ evalAntecedentSquare (valInf H Φ₀ b₀) Φ →
        ∃ Ψ, Path (E_inf H Φ₀ b₀) x y Ψ ∧
          ∀ Γ Δ B, LEDeriv H (Γ ++ Φ ++ Δ) B → LEDeriv H (Γ ++ Ψ ++ Δ) B := by
  have hV : Nonempty (Vertex α Φ₀.length) := ⟨.inl 0⟩
  induction Φ with
  | nil =>
    intro x y hxy
    rw [evalAntecedentSquare_nil hV, SetRel.mem_id] at hxy
    subst hxy
    exact ⟨[], .nil _, fun _ _ _ hd => hd⟩
  | cons A Φ ih =>
    intro x y hxy
    rw [evalAntecedentSquare_cons hV] at hxy
    rcases hxy with ⟨w, ⟨Ψ₁, hp₁, hd₁⟩, hwy⟩
    rcases ih w y hwy with ⟨Ψ₂, hp₂, hder₂⟩
    refine ⟨Ψ₁ ++ Ψ₂, hp₁.trans hp₂, fun Γ Δ B hd => ?_⟩
    have hcut : LEDeriv H ((Γ ++ Ψ₁) ++ Φ ++ Δ) B := by
      simpa [List.append_assoc] using
        LEDeriv.cut (Γ := Γ) (Φ := Ψ₁) (Δ := Φ ++ Δ) hd₁ (by simpa [List.append_assoc] using hd)
    simpa [List.append_assoc] using hder₂ (Γ ++ Ψ₁) Δ B hcut

private lemma mem_evalAntecedentSquare_take {α : Type u}
    (H : Set (Sequent (LambekFormula α))) (Φ₀ : List (LambekFormula α))
    (b₀ : LambekFormula α) :
    ∀ (k : ℕ) (hk : k ≤ Φ₀.length),
      ((Sum.inl ⟨0, Nat.zero_lt_succ _⟩ : Vertex α Φ₀.length),
        Sum.inl ⟨k, Nat.lt_succ_of_le hk⟩) ∈
        evalAntecedentSquare (valInf H Φ₀ b₀) (Φ₀.take k)
  | 0, _ => by
    have hV : Nonempty (Vertex α Φ₀.length) := ⟨.inl 0⟩
    rw [List.take_zero, evalAntecedentSquare_nil hV, SetRel.mem_id]
  | k + 1, hk => by
    have hV : Nonempty (Vertex α Φ₀.length) := ⟨.inl 0⟩
    have hk' : k < Φ₀.length := hk
    have htake : Φ₀.take (k + 1) = Φ₀.take k ++ [Φ₀[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
    rw [htake, evalAntecedentSquare_append, evalAntecedentSquare_singleton hV]
    refine ⟨.inl ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩,
      mem_evalAntecedentSquare_take H Φ₀ b₀ k (Nat.le_of_lt hk'), ?_⟩
    exact ⟨[Φ₀[k]], .singleton (Or.inl ⟨⟨k, hk'⟩, rfl, rfl, rfl⟩), .axId Φ₀[k]⟩

private lemma path_E₀_eq {α : Type u} {Φ₀ : List (LambekFormula α)}
    {u v : Vertex α Φ₀.length} {Ψ : List (LambekFormula α)} (hp : Path (E₀ Φ₀) u v Ψ) :
    ∀ (i k : ℕ) (hi : i ≤ Φ₀.length) (hk : k ≤ Φ₀.length),
      u = .inl ⟨i, Nat.lt_succ_of_le hi⟩ →
      v = .inl ⟨k, Nat.lt_succ_of_le hk⟩ →
      i ≤ k ∧ Ψ = (Φ₀.drop i).take (k - i) := by
  induction hp with
  | nil =>
    intro i k hi hk hu hv
    have hik : i = k := by
      have := Sum.inl.inj (hu.symm.trans hv)
      simpa using congrArg Fin.val this
    subst hik
    simp
  | @cons u w v A Φ e _ ih =>
    intro i k hi hk hu hv
    rcases e with ⟨j, hu_j, hw_j, rfl⟩
    have hj : j.val = i := by
      have := Sum.inl.inj (hu.symm.trans hu_j)
      simpa using (congrArg Fin.val this).symm
    have hi_lt : i < Φ₀.length := hj ▸ j.isLt
    have hw_eq : w = .inl ⟨i + 1, Nat.lt_succ_of_le hi_lt⟩ := by
      rw [hw_j]; congr 2; exact Fin.ext (by simp [hj])
    have hA : Φ₀[j] = Φ₀[i] := by simp [hj]
    rcases ih (i + 1) k hi_lt hk hw_eq hv with ⟨hik, rfl⟩
    refine ⟨Nat.le_of_lt hik, ?_⟩
    rw [hA, List.drop_eq_getElem_cons hi_lt]
    have hsub : k - i = (k - (i + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]

/-! ### Strong Completeness of $\mathbf{L}^\Lambda$ (`Th:AndrekaMikulasLE`) -/

/-- Countermodel existence for underivable sequents in $\mathbf{L}^\Lambda$: if
$\mathcal{H} \nvdash_{\mathbf{L}^\Lambda} \Phi_0 \to B_0$, there is a square relational model
`M` on a type `W : Type u` satisfying every sequent in `H` while falsifying `⟨Φ₀, B₀⟩`. -/
theorem exists_squareRModel_of_not_leDeriv {α : Type u}
    {H : Set (Sequent (LambekFormula α))} {Φ₀ : List (LambekFormula α)} {B₀ : LambekFormula α}
    (hnd : ¬ LEDeriv H Φ₀ B₀) :
    ∃ (W : Type u) (M : SquareRModel α W),
      (∀ s ∈ H, M.SatisfiesLambekSequent s) ∧ ¬ M.SatisfiesLambekSequent ⟨Φ₀, B₀⟩ := by
  let _ : Nonempty (Vertex α Φ₀.length) := ⟨.inl 0⟩
  obtain ⟨M, hM⟩ := SquareRModel.exists_of_lambekVal (valInf H Φ₀ B₀)
    (valInf_mul H Φ₀ B₀) (valInf_ldiv H Φ₀ B₀) (valInf_rdiv H Φ₀ B₀)
  have hval : (M.val ∘ LambekFormula.toConstFreeFormula) = valInf H Φ₀ B₀ := funext hM
  refine ⟨Vertex α Φ₀.length, M, ?_, ?_⟩
  · intro s hs
    rw [SquareRModel.satisfiesLambekSequent_iff, hval, hM]
    rintro ⟨x, y⟩ hxy
    rcases evalAntecedentSquare_valInf_spec H Φ₀ B₀ s.antecedent x y hxy with ⟨Ψ, hp, hder⟩
    exact ⟨Ψ, hp, by simpa using hder [] [] s.succedent (by simpa using LEDeriv.hyp hs)⟩
  · intro hsat
    rw [SquareRModel.satisfiesLambekSequent_iff, hval, hM] at hsat
    have hmem : ((Sum.inl ⟨0, Nat.zero_lt_succ _⟩ : Vertex α Φ₀.length),
        Sum.inl ⟨Φ₀.length, Nat.lt_succ_self _⟩) ∈
        evalAntecedentSquare (valInf H Φ₀ B₀) Φ₀ := by
      simpa using mem_evalAntecedentSquare_take H Φ₀ B₀ Φ₀.length le_rfl
    rcases hsat hmem with ⟨Ψ, hp, hd⟩
    rcases pullback_inf_to_base (u := .inl ⟨0, Nat.zero_lt_succ _⟩)
        (w := .inl ⟨Φ₀.length, Nat.lt_succ_self _⟩) trivial trivial hp with
      ⟨Ψ', hp', hder⟩
    have hd' : LEDeriv H Ψ' B₀ := hder B₀ hd
    have hpath := path_E₀_eq hp' 0 Φ₀.length (Nat.zero_le _) le_rfl rfl rfl
    have hΨ' : Ψ' = Φ₀ := by simpa using hpath.2
    exact hnd (hΨ' ▸ hd')

/-- Strong completeness of `LEDeriv` for a single sequent: semantic entailment over square
R-models implies derivability in $\mathbf{L}^\Lambda$. -/
theorem LEDeriv.complete {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α}
    (hsem : LESemanticallyEntails H ⟨Φ, B⟩) : LEDeriv H Φ B := by
  by_contra hnd
  obtain ⟨W, M, hH, hnot⟩ := exists_squareRModel_of_not_leDeriv hnd
  rw [leSemanticallyEntails_iff] at hsem
  exact hnot (hsem W M hH)

/-- Strong completeness of $\mathbf{L}^\Lambda$ with respect to the class of square R-models. -/
theorem le_isStronglyComplete (α : Type u) : LEIsStronglyComplete α := by
  intro H s hsem
  refine LEDeriv.complete ?_
  rw [leSemanticallyEntails_iff]
  intro W M hM
  exact hsem ⟨W, M⟩ (Set.mem_univ _) hM

/-- Weak completeness of $\mathbf{L}^\Lambda$ with respect to the class of square R-models. -/
theorem le_isWeaklyComplete (α : Type u) :
    IsWeaklyComplete (Mod := Σ W : Type u, SquareRModel α W) Set.univ
      (fun M t => M.2.SatisfiesLambekSequent t)
      (fun H s => LEDeriv H s.antecedent s.succedent) :=
  (le_isStronglyComplete α).isWeaklyComplete

end Papers.arxiv_2210_00654
