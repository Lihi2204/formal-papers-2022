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

public import Mathlib.Basic.Rel
public import Papers.arxiv_2210_00654.Calculi
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Transfinite Canonical Graph Construction for $\mathbf{L}\wedge$

Formalizes under standard Lean axioms the transfinite step-by-step labelled graph construction
underlying Theorem 1.8 (`Th:AndrekaMikulas`) in Stepan L. Kuznetsov, *Relational Models for the
Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023),
adapted from Andréka and Mikulás (1994) for the non-empty Lambek calculus with intersection
$\mathbf{L}\wedge$ (`LLwDeriv`).

## Main declarations

- `LLwCanonGraph`: bundled transitive labelled graph interface containing the multiplicative
  triangle invariant (`cdot1`), product splitting (`cdot2`), division witnesses (`witness_ldiv`,
  `witness_rdiv`), and embedded initial sequent chain.
- `exists_llwCanonGraph`: existence of a canonical `LLwCanonGraph` for any `H` and nonempty
  antecedent `Φ₀`.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 293–295, Theorem 1.8 `Th:AndrekaMikulas`): canonical
  labelled graph construction for Andréka and Mikulás (1994) strong completeness of
  $\mathbf{L}\wedge$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Canonical Graph Interface -/

/-- Canonical transfinite labelled graph for the Andréka–Mikulás (1994) completeness
construction for $\mathbf{L}\wedge$ (`LLwDeriv H`) seeded with nonempty antecedent `Φ₀`. -/
structure LLwCanonGraph (α : Type u) (H : Set (Sequent (ConstFreeFormula α)))
    (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ []) : Type (u + 1) where
  /-- Vertex carrier `V`. -/
  V : Type u
  /-- Non-emptiness of `V`. -/
  nonempty : Nonempty V
  /-- Transitive edge relation on `V`. -/
  E : SetRel V V
  /-- Transitivity of `E`. -/
  isTrans_E : E.IsTrans
  /-- Edge labelling function into `ConstFreeFormula α`. -/
  ℓ : V → V → ConstFreeFormula α
  /-- Multiplicative triangle condition (`cdot1`). -/
  cdot1 : ∀ {x y z : V}, (x, y) ∈ E → (y, z) ∈ E →
    LLwDeriv H [ℓ x z] (.mul (ℓ x y) (ℓ y z))
  /-- Product-splitting existential witness (`type2`). -/
  cdot2 : ∀ {x z : V} {B C : ConstFreeFormula α},
    (x, z) ∈ E → LLwDeriv H [ℓ x z] (.mul B C) →
    ∃ y : V, (x, y) ∈ E ∧ (y, z) ∈ E ∧ ℓ x y = B ∧ ℓ y z = C
  /-- Left-division existential witness (`type0`). -/
  witness_ldiv : ∀ (y z : V) (B : ConstFreeFormula α),
    (y, z) ∈ E →
    ∃ x : V, (x, y) ∈ E ∧ (x, z) ∈ E ∧ ℓ x y = B ∧ ℓ x z = .mul B (ℓ y z)
  /-- Right-division existential witness (`type1`). -/
  witness_rdiv : ∀ (x y : V) (B : ConstFreeFormula α),
    (x, y) ∈ E →
    ∃ z : V, (y, z) ∈ E ∧ (x, z) ∈ E ∧ ℓ y z = B ∧ ℓ x z = .mul (ℓ x y) B
  /-- Embedding of the initial chain `0, ..., Φ₀.length`. -/
  embed : Fin (Φ₀.length + 1) → V
  /-- Strictly increasing pairs along `embed` are edges in `E`. -/
  embed_edge : ∀ {i j : Fin (Φ₀.length + 1)}, i < j → (embed i, embed j) ∈ E
  /-- Consecutive chain edges carry the formulas of `Φ₀`. -/
  embed_step_label : ∀ (i : Fin Φ₀.length),
    ℓ (embed ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      (embed ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩) = Φ₀[i.1]
  /-- Lifting a derivation from the full chain label to `Φ₀`. -/
  embed_full_deriv : ∀ {B : ConstFreeFormula α},
    LLwDeriv H [ℓ (embed ⟨0, Nat.zero_lt_succ Φ₀.length⟩)
      (embed ⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩)] B →
    LLwDeriv H Φ₀ B

/-! ### Syntactic Helpers for `LLwDeriv` and Initial Chain Folding -/

section Helpers

private lemma llw_cut_single {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {A B C : ConstFreeFormula α} (h₁ : LLwDeriv H [A] B) (h₂ : LLwDeriv H [B] C) :
    LLwDeriv H [A] C :=
  LLwDeriv.cut (Γ := []) (Δ := []) h₁ h₂

private lemma llw_mul_mono {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {A A' B B' : ConstFreeFormula α}
    (hA : LLwDeriv H [A] A') (hB : LLwDeriv H [B] B') :
    LLwDeriv H [.mul A B] (.mul A' B') :=
  .mulL (Γ := []) (Δ := []) (.mulR (Φ := [A]) (Δ := [B]) hA hB)

private lemma llw_mul_assoc_to {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (A B C : ConstFreeFormula α) :
    LLwDeriv H [.mul (.mul A B) C] (.mul A (.mul B C)) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := []) (Δ := [C])
    (.mulR (Φ := [A]) (Δ := [B, C]) (.axId A)
      (.mulR (Φ := [B]) (Δ := [C]) (.axId B) (.axId C))))

private lemma llw_mul_assoc_from {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (A B C : ConstFreeFormula α) :
    LLwDeriv H [.mul A (.mul B C)] (.mul (.mul A B) C) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := [A]) (Δ := [])
    (.mulR (Φ := [A, B]) (Δ := [C])
      (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B)) (.axId C)))

private lemma llw_mul_reassoc4 {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (A B C D : ConstFreeFormula α) :
    LLwDeriv H [.mul (.mul A (.mul B C)) D] (.mul (.mul A B) (.mul C D)) :=
  .mulL (Γ := []) (Δ := []) (.mulL (Γ := []) (Δ := [D])
    (.mulL (Γ := [A]) (Δ := [D])
      (.mulR (Φ := [A, B]) (Δ := [C, D])
        (.mulR (Φ := [A]) (Δ := [B]) (.axId A) (.axId B))
        (.mulR (Φ := [C]) (Δ := [D]) (.axId C) (.axId D)))))

private lemma llw_type0_assoc {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {A Y U V : ConstFreeFormula α} (h : LLwDeriv H [Y] (.mul U V)) :
    LLwDeriv H [.mul A Y] (.mul (.mul A U) V) :=
  llw_cut_single (llw_mul_mono (.axId A) h) (llw_mul_assoc_from A U V)

private lemma llw_type1_assoc {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {A X U V : ConstFreeFormula α} (h : LLwDeriv H [X] (.mul U V)) :
    LLwDeriv H [.mul X A] (.mul U (.mul V A)) :=
  llw_cut_single (llw_mul_mono h (.axId A)) (llw_mul_assoc_to U V A)

private lemma llw_type2_left {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {L_xz L_xw L_zw B C : ConstFreeFormula α}
    (hxz : LLwDeriv H [L_xz] (.mul B C)) (h : LLwDeriv H [L_xw] (.mul L_xz L_zw)) :
    LLwDeriv H [L_xw] (.mul B (.mul C L_zw)) :=
  llw_cut_single h
    (llw_cut_single (llw_mul_mono hxz (.axId L_zw)) (llw_mul_assoc_to B C L_zw))

private lemma llw_type2_right {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {L_xz L_uz L_ux B C : ConstFreeFormula α}
    (hxz : LLwDeriv H [L_xz] (.mul B C)) (h : LLwDeriv H [L_uz] (.mul L_ux L_xz)) :
    LLwDeriv H [L_uz] (.mul (.mul L_ux B) C) :=
  llw_cut_single h
    (llw_cut_single (llw_mul_mono (.axId L_ux) hxz) (llw_mul_assoc_from L_ux B C))

private lemma llw_type2_mid {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {L_uw L_uz L_zw L_ux L_xz B C : ConstFreeFormula α}
    (h1 : LLwDeriv H [L_uw] (.mul L_uz L_zw))
    (h2 : LLwDeriv H [L_uz] (.mul L_ux L_xz))
    (hxz : LLwDeriv H [L_xz] (.mul B C)) :
    LLwDeriv H [L_uw] (.mul (.mul L_ux B) (.mul C L_zw)) :=
  llw_cut_single h1
    (llw_cut_single (llw_mul_mono h2 (.axId L_zw))
      (llw_cut_single (llw_mul_mono (llw_mul_mono (.axId L_ux) hxz) (.axId L_zw))
        (llw_mul_reassoc4 L_ux B C L_zw)))

private def foldMul {α : Type u} :
    (L : List (ConstFreeFormula α)) → L ≠ [] → ConstFreeFormula α
  | [A], _ => A
  | A :: B :: L, _ => .mul A (foldMul (B :: L) (List.cons_ne_nil B L))

private lemma foldMul_congr {α : Type u} {L₁ L₂ : List (ConstFreeFormula α)}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) (heq : L₁ = L₂) :
    foldMul L₁ h₁ = foldMul L₂ h₂ := by
  subst heq; rfl

private lemma llwDeriv_to_foldMul {α : Type u} {H : Set (Sequent (ConstFreeFormula α))} :
    ∀ (L : List (ConstFreeFormula α)) (hne : L ≠ []), LLwDeriv H L (foldMul L hne)
  | [], hne => absurd rfl hne
  | [A], _ => .axId A
  | A :: B :: L, _ =>
    .mulR (Φ := [A]) (Δ := B :: L) (.axId A)
      (llwDeriv_to_foldMul (B :: L) (List.cons_ne_nil B L))

private lemma llwDeriv_of_foldMul_ctx {α : Type u} {H : Set (Sequent (ConstFreeFormula α))} :
    ∀ (L : List (ConstFreeFormula α)) (hne : L ≠ []) (Γ Δ : List (ConstFreeFormula α))
      {C : ConstFreeFormula α},
      LLwDeriv H (Γ ++ L ++ Δ) C → LLwDeriv H (Γ ++ [foldMul L hne] ++ Δ) C
  | [], hne, _, _, _, _ => absurd rfl hne
  | [A], _, _, _, _, hd => hd
  | A :: B :: L, _, Γ, Δ, C, hd => by
    have hd' : LLwDeriv H ((Γ ++ [A]) ++ (B :: L) ++ Δ) C := by
      simpa [List.append_assoc] using hd
    have ih := llwDeriv_of_foldMul_ctx (B :: L) (List.cons_ne_nil B L) (Γ ++ [A]) Δ hd'
    have ih' : LLwDeriv H (Γ ++ A :: foldMul (B :: L) (List.cons_ne_nil B L) :: Δ) C := by
      simpa [List.append_assoc] using ih
    simpa [foldMul, List.append_assoc] using LLwDeriv.mulL (Γ := Γ) (Δ := Δ) ih'

private lemma llwDeriv_foldMul_append {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {L₁ L₂ : List (ConstFreeFormula α)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    LLwDeriv H [foldMul (L₁ ++ L₂) (List.append_ne_nil_of_left_ne_nil h₁ L₂)]
      (.mul (foldMul L₁ h₁) (foldMul L₂ h₂)) := by
  have hd : LLwDeriv H ([] ++ (L₁ ++ L₂) ++ []) (.mul (foldMul L₁ h₁) (foldMul L₂ h₂)) := by
    simpa using LLwDeriv.mulR (llwDeriv_to_foldMul L₁ h₁) (llwDeriv_to_foldMul L₂ h₂)
  simpa using llwDeriv_of_foldMul_ctx (L₁ ++ L₂)
    (List.append_ne_nil_of_left_ne_nil h₁ L₂) [] [] hd

private def sliceList {α : Type u} (Φ : List α) (i j : ℕ) : List α :=
  (Φ.drop i).take (j - i)

private lemma take_add_drop {α : Type u} (L : List α) (a b : ℕ) :
    L.take a ++ (L.drop a).take b = L.take (a + b) := by
  induction a generalizing L with
  | zero => simp
  | succ a ih =>
    cases L with
    | nil => simp
    | cons x xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
      exact congrArg (x :: ·) (ih xs)

private lemma sliceList_length {α : Type u} (Φ : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ Φ.length) : (sliceList Φ i j).length = j - i := by
  simp only [sliceList, List.length_take, List.length_drop]; omega

private lemma sliceList_ne_nil {α : Type u} (Φ : List α) {i j : ℕ}
    (hij : i < j) (hj : j ≤ Φ.length) : sliceList Φ i j ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, sliceList_length Φ hij.le hj]; omega

private lemma sliceList_step {α : Type u} (Φ : List α) {i : ℕ} (hi : i < Φ.length) :
    sliceList Φ i (i + 1) = [Φ[i]] := by
  have h1 : i + 1 - i = 1 := by omega
  simp only [sliceList, h1]
  rw [List.drop_eq_getElem_cons hi]
  rfl

private lemma sliceList_append {α : Type u} (Φ : List α) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    sliceList Φ i k ++ sliceList Φ k j = sliceList Φ i j := by
  simp only [sliceList]
  have hk : i + (k - i) = k := by omega
  have hj : (k - i) + (j - k) = j - i := by omega
  rw [← hk, ← List.drop_drop, hk, take_add_drop, hj]

private lemma sliceList_full {α : Type u} (Φ : List α) : sliceList Φ 0 Φ.length = Φ := by
  simp [sliceList]

private def prodSlice {α : Type u} (Φ : List (ConstFreeFormula α)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ Φ.length) : ConstFreeFormula α :=
  foldMul (sliceList Φ i j) (sliceList_ne_nil Φ hij hj)

private lemma prodSlice_split {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (Φ : List (ConstFreeFormula α)) {i k j : ℕ}
    (hik : i < k) (hkj : k < j) (hj : j ≤ Φ.length) :
    LLwDeriv H [prodSlice Φ (hik.trans hkj) hj]
      (.mul (prodSlice Φ hik (hkj.le.trans hj)) (prodSlice Φ hkj hj)) := by
  have hk : k ≤ Φ.length := hkj.le.trans hj
  have hd := llwDeriv_foldMul_append (H := H)
    (sliceList_ne_nil Φ hik hk) (sliceList_ne_nil Φ hkj hj)
  have heq : sliceList Φ i k ++ sliceList Φ k j = sliceList Φ i j :=
    sliceList_append Φ hik.le hkj.le
  rwa [foldMul_congr _ (sliceList_ne_nil Φ (hik.trans hkj) hj) heq] at hd

end Helpers

/-! ### Cardinality, Tasks, and Fair Scheduling -/

section Scheduling

open scoped Cardinal

private inductive Task (α : Type u) (V : Type u) : Type u
  | type0 (y : V) (A : ConstFreeFormula α) : Task α V
  | type1 (y : V) (A : ConstFreeFormula α) : Task α V
  | type2 (x z : V) (B C : ConstFreeFormula α) : Task α V

private noncomputable def buildSched {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) :
    let κ : Cardinal.{u} := max Cardinal.aleph0 #(ConstFreeFormula α)
    κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType := by
  classical
  intro κ
  let V : Type u := Fin (Φ₀.length + 1) ⊕ κ.ord.ToType
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have hF_le : #(ConstFreeFormula α) ≤ κ := le_max_right _ _
  have hκ_mul : κ * κ = κ := Cardinal.mul_eq_self hκ_inf
  have hκ_add : κ + κ = κ := Cardinal.add_eq_self hκ_inf
  have hV_le : #V ≤ κ := by
    change #(Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) ≤ κ
    rw [Cardinal.mk_sum, Cardinal.lift_mk_fin, Cardinal.lift_id'.{0, u}, Cardinal.mk_ord_toType]
    have hfin : ((Φ₀.length + 1 : ℕ) : Cardinal.{u}) ≤ κ :=
      (Cardinal.natCast_lt_aleph0.trans_le hκ_inf).le
    exact (add_le_add hfin le_rfl).trans hκ_add.le
  have hT_le : #(Task α V) ≤ κ := by
    let toSum : Task α V → (V × ConstFreeFormula α) ⊕ (V × ConstFreeFormula α) ⊕
        (V × V × ConstFreeFormula α × ConstFreeFormula α)
      | .type0 y A => .inl (y, A)
      | .type1 y A => .inr (.inl (y, A))
      | .type2 x z B C => .inr (.inr (x, z, B, C))
    have hinj : Function.Injective toSum := by
      intro a b h; cases a <;> cases b <;> simp_all [toSum]
    have hle := Cardinal.mk_le_of_injective hinj
    simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id] at hle
    have h1 : #V * #(ConstFreeFormula α) ≤ κ := (mul_le_mul' hV_le hF_le).trans hκ_mul.le
    have h2 : #V * (#V * (#(ConstFreeFormula α) * #(ConstFreeFormula α))) ≤ κ :=
      (mul_le_mul' hV_le (mul_le_mul' hV_le (mul_le_mul' hF_le hF_le))).trans
        (by simp [hκ_mul])
    exact hle.trans ((add_le_add h1 (add_le_add h1 h2)).trans (by simp [hκ_add]))
  have hA_ne : Nonempty (ConstFreeFormula α) := ⟨Φ₀.head hne₀⟩
  have hT_ne : Nonempty (Task α V) :=
    ⟨.type0 (.inl ⟨0, Nat.zero_lt_succ _⟩) (Classical.arbitrary _)⟩
  have hT_pos : (1 : Cardinal.{u}) ≤ #(Task α V) :=
    Cardinal.one_le_iff_ne_zero.mpr (@Cardinal.mk_ne_zero _ hT_ne)
  have hEq : #(Task α V × κ.ord.ToType) = #κ.ord.ToType := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    refine le_antisymm ?_ ?_
    · exact (mul_le_mul' hT_le le_rfl).trans hκ_mul.le
    · simpa using mul_le_mul' hT_pos (le_refl κ)
  exact Classical.choice (Cardinal.eq.mp hEq.symm)

private lemma exists_gt_sched {α : Type u} {V : Type u} (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 ≤ κ) (sched : κ.ord.ToType ≃ Task α V × κ.ord.ToType)
    (θ₀ : κ.ord.ToType) (t : Task α V) :
    ∃ θ : κ.ord.ToType, θ₀ < θ ∧ (sched θ).1 = t := by
  classical
  let f : κ.ord.ToType → κ.ord.ToType := fun ξ => sched.symm (t, ξ)
  have hf_inj : Function.Injective f := fun a b h => by
    have h1 := congrArg sched h
    simp only [f, Equiv.apply_symm_apply] at h1
    exact (Prod.mk.inj h1).2
  by_contra hnot
  push Not at hnot
  have hle_θ : ∀ ξ : κ.ord.ToType, f ξ ≤ θ₀ := by
    intro ξ; by_contra hlt
    exact hnot (f ξ) (lt_of_not_ge hlt) (congrArg Prod.fst (sched.apply_symm_apply (t, ξ)))
  let g : κ.ord.ToType → { η : κ.ord.ToType // η ≤ θ₀ } := fun ξ => ⟨f ξ, hle_θ ξ⟩
  have hg_inj : Function.Injective g := fun a b h => hf_inj (congrArg Subtype.val h)
  have hle : #κ.ord.ToType ≤ #{ η : κ.ord.ToType // η ≤ θ₀ } :=
    Cardinal.mk_le_of_injective hg_inj
  have hlt_lt : #(Set.Iio θ₀) < κ := by
    simpa [Cardinal.mk_ord_toType] using
      Cardinal.mk_Iio_lt θ₀ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  let embed : { η : κ.ord.ToType // η ≤ θ₀ } → Unit ⊕ Set.Iio θ₀ :=
    fun ⟨η, _⟩ => if h : η < θ₀ then .inr ⟨η, h⟩ else .inl ()
  have hembed_inj : Function.Injective embed := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    dsimp [embed] at h
    by_cases ha' : a < θ₀ <;> by_cases hb' : b < θ₀
    · rw [dite_eq_left ha', dite_eq_left hb'] at h
      exact Subtype.ext (congrArg (fun x : Set.Iio θ₀ => x.1) (Sum.inr.inj h))
    · rw [dite_eq_left ha', dite_eq_right hb'] at h; cases h
    · rw [dite_eq_right ha', dite_eq_left hb'] at h; cases h
    · exact Subtype.ext ((le_antisymm ha (not_lt.mp ha')).trans
        (le_antisymm hb (not_lt.mp hb')).symm)
  have hle2 : #{ η : κ.ord.ToType // η ≤ θ₀ } ≤ 1 + #(Set.Iio θ₀) := by
    simpa [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.mk_le_of_injective hembed_inj
  have hlt_le : #{ η : κ.ord.ToType // η ≤ θ₀ } < κ :=
    hle2.trans_lt (Cardinal.one_add_lt_of_lt hκ hlt_lt)
  rw [Cardinal.mk_ord_toType] at hle
  exact (hlt_le.trans_le' hle).false

private lemma nonempty_ord_toType (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    Nonempty κ.ord.ToType := by
  have hne : #κ.ord.ToType ≠ 0 := by
    rw [Cardinal.mk_ord_toType]; exact (Cardinal.aleph0_pos.trans_le hκ).ne'
  exact Cardinal.mk_ne_zero_iff.mp hne

end Scheduling

/-! ### Transfinite Graph Construction -/

section GraphConstruction

private structure Graph (α V : Type u) : Type u where
  edge : V → V → Prop
  label : V → V → ConstFreeFormula α

private def activeBefore {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (κ : Cardinal.{u})
    (θ : κ.ord.ToType) : Set (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :=
  { v | match v with | .inl _ => True | .inr ξ => ξ < θ }

private def activeAfter {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (κ : Cardinal.{u})
    (θ : κ.ord.ToType) : Set (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :=
  { v | match v with | .inl _ => True | .inr ξ => ξ ≤ θ }

private lemma inr_not_mem_activeBefore {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) (θ : κ.ord.ToType) : Sum.inr θ ∉ activeBefore Φ₀ κ θ :=
  lt_irrefl θ

private lemma activeAfter_subset_activeBefore {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) {ξ θ : κ.ord.ToType} (hξ : ξ < θ) :
    activeAfter Φ₀ κ ξ ⊆ activeBefore Φ₀ κ θ := by
  intro v hv; cases v with | inl _ => trivial | inr η => exact lt_of_le_of_lt hv hξ

private lemma activeBefore_subset_activeAfter {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) (θ : κ.ord.ToType) :
    activeBefore Φ₀ κ θ ⊆ activeAfter Φ₀ κ θ := by
  intro v hv; cases v with
  | inl _ => trivial
  | inr ξ => change ξ < θ at hv; exact le_of_lt hv

private def initGraph {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (κ : Cardinal.{u}) : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) where
  edge u v := match u, v with | .inl i, .inl j => i < j | _, _ => False
  label u v := match u, v with
    | .inl i, .inl j =>
      if hij : i < j then prodSlice Φ₀ hij (Nat.le_of_lt_succ j.isLt) else Φ₀.head hne₀
    | _, _ => Φ₀.head hne₀

private lemma initGraph_active {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (κ : Cardinal.{u}) (θ : κ.ord.ToType) {u v} (h : (initGraph Φ₀ hne₀ κ).edge u v) :
    u ∈ activeBefore Φ₀ κ θ ∧ v ∈ activeBefore Φ₀ κ θ := by
  cases u <;> cases v <;> simp_all [initGraph, activeBefore]

private lemma initGraph_irrefl {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (κ : Cardinal.{u}) (u) : ¬ (initGraph Φ₀ hne₀ κ).edge u u := by
  cases u <;> simp [initGraph]

private lemma initGraph_trans {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (κ : Cardinal.{u}) {u v w}
    (h1 : (initGraph Φ₀ hne₀ κ).edge u v) (h2 : (initGraph Φ₀ hne₀ κ).edge v w) :
    (initGraph Φ₀ hne₀ κ).edge u w := by
  cases u <;> cases v <;> cases w <;> simp_all only [initGraph]
  exact lt_trans h1 h2

private lemma initGraph_cdot1 {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ []) (κ : Cardinal.{u}) {u v w}
    (h1 : (initGraph Φ₀ hne₀ κ).edge u v) (h2 : (initGraph Φ₀ hne₀ κ).edge v w) :
    LLwDeriv H [(initGraph Φ₀ hne₀ κ).label u w]
      (.mul ((initGraph Φ₀ hne₀ κ).label u v) ((initGraph Φ₀ hne₀ κ).label v w)) := by
  cases u with
  | inr _ => simp [initGraph] at h1
  | inl i =>
    cases v with
    | inr _ => simp [initGraph] at h1
    | inl k =>
      cases w with
      | inr _ => simp [initGraph] at h2
      | inl j =>
        have hik : i < k := h1
        have hkj : k < j := h2
        have hij : i < j := lt_trans hik hkj
        simp only [initGraph, dite_eq_left hik, dite_eq_left hkj, dite_eq_left hij]
        exact prodSlice_split Φ₀ hik hkj (Nat.le_of_lt_succ j.isLt)

private noncomputable def beforeGraph {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (prev : ∀ ξ : κ.ord.ToType, ξ < θ → Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) :
    Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) where
  edge u v :=
    (initGraph Φ₀ hne₀ κ).edge u v ∨ ∃ (ξ : κ.ord.ToType) (h : ξ < θ), (prev ξ h).edge u v
  label u v := by
    classical
    exact if h : ∃ (ξ : κ.ord.ToType) (hlt : ξ < θ), (prev ξ hlt).edge u v then
      (prev h.choose h.choose_spec.choose).label u v
    else (initGraph Φ₀ hne₀ κ).label u v

private lemma beforeGraph_label_of_lt {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (prev : ∀ ξ : κ.ord.ToType, ξ < θ → Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    {u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType}
    (huniq : ∀ (ξ₁ : κ.ord.ToType) (h₁ : ξ₁ < θ) (ξ₂ : κ.ord.ToType) (h₂ : ξ₂ < θ),
      (prev ξ₁ h₁).edge u v → (prev ξ₂ h₂).edge u v →
        (prev ξ₁ h₁).label u v = (prev ξ₂ h₂).label u v)
    {ξ : κ.ord.ToType} (hξ : ξ < θ) (h : (prev ξ hξ).edge u v) :
    (beforeGraph Φ₀ hne₀ κ θ prev).label u v = (prev ξ hξ).label u v := by
  classical
  have hex : ∃ (ξ' : κ.ord.ToType) (hlt : ξ' < θ), (prev ξ' hlt).edge u v := ⟨ξ, hξ, h⟩
  dsimp [beforeGraph]; rw [dite_eq_left hex]
  exact huniq hex.choose hex.choose_spec.choose ξ hξ hex.choose_spec.choose_spec h

private lemma beforeGraph_label_of_not_exists {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (prev : ∀ ξ : κ.ord.ToType, ξ < θ → Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    {u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType}
    (hnot : ¬ ∃ (ξ : κ.ord.ToType) (hlt : ξ < θ), (prev ξ hlt).edge u v) :
    (beforeGraph Φ₀ hne₀ κ θ prev).label u v = (initGraph Φ₀ hne₀ κ).label u v := by
  classical
  dsimp [beforeGraph]
  exact dite_eq_right hnot

private noncomputable def newEdge {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) : Prop :=
  let newV := Sum.inr θ
  match t with
  | .type0 y _ =>
    y ∈ activeBefore Φ₀ κ θ ∧ ((u = newV ∧ v = y) ∨ (u = newV ∧ G.edge y v))
  | .type1 y _ =>
    y ∈ activeBefore Φ₀ κ θ ∧ ((u = y ∧ v = newV) ∨ (v = newV ∧ G.edge u y))
  | .type2 x z B C =>
    G.edge x z ∧ LLwDeriv H [G.label x z] (.mul B C) ∧
      ((u = x ∧ v = newV) ∨ (u = newV ∧ v = z) ∨
        (v = newV ∧ G.edge u x) ∨ (u = newV ∧ G.edge z v))

private noncomputable def newLabel {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) : ConstFreeFormula α := by
  classical
  exact
    let newV := Sum.inr θ
    match t with
    | .type0 y A => if v = y then A else .mul A (G.label y v)
    | .type1 y A => if u = y then A else .mul (G.label u y) A
    | .type2 x z B C =>
      if u = x ∧ v = newV then B
      else if u = newV ∧ v = z then C
      else if v = newV then .mul (G.label u x) B
      else .mul C (G.label z v)

private noncomputable def stepGraph {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) :
    Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) where
  edge u v := G.edge u v ∨ newEdge Φ₀ H κ t θ G u v
  label u v := by
    classical
    exact if G.edge u v then G.label u v else newLabel Φ₀ κ t θ G u v

private structure BeforeInv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) : Prop where
  active : ∀ u v, G.edge u v → u ∈ activeBefore Φ₀ κ θ ∧ v ∈ activeBefore Φ₀ κ θ
  irrefl : ∀ u, ¬ G.edge u u
  trans : ∀ u v w, G.edge u v → G.edge v w → G.edge u w
  cdot1 : ∀ u v w, G.edge u v → G.edge v w →
    LLwDeriv H [G.label u w] (.mul (G.label u v) (G.label v w))

private structure AfterInv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) : Prop where
  active : ∀ u v, G.edge u v → u ∈ activeAfter Φ₀ κ θ ∧ v ∈ activeAfter Φ₀ κ θ
  irrefl : ∀ u, ¬ G.edge u u
  trans : ∀ u v w, G.edge u v → G.edge v w → G.edge u w
  cdot1 : ∀ u v w, G.edge u v → G.edge v w →
    LLwDeriv H [G.label u w] (.mul (G.label u v) (G.label v w))

private lemma stepGraph_label_of_edge {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) {u v} (h : G.edge u v) :
    (stepGraph Φ₀ H κ t θ G).label u v = G.label u v := by
  classical
  dsimp [stepGraph]
  exact ite_eq_left_iff.mpr fun hne => absurd h hne

private lemma stepGraph_label_of_not_edge {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) {u v} (h : ¬ G.edge u v) :
    (stepGraph Φ₀ H κ t θ G).label u v = newLabel Φ₀ κ t θ G u v := by
  classical
  dsimp [stepGraph]
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

private lemma not_edge_inr_left {α : Type u} {Φ₀ : List (ConstFreeFormula α)}
    {H : Set (Sequent (ConstFreeFormula α))} {κ : Cardinal.{u}} {θ : κ.ord.ToType}
    {G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)}
    (hG : BeforeInv Φ₀ H κ θ G) (v) : ¬ G.edge (.inr θ) v := fun h =>
  inr_not_mem_activeBefore Φ₀ κ θ (hG.active _ _ h).1

private lemma not_edge_inr_right {α : Type u} {Φ₀ : List (ConstFreeFormula α)}
    {H : Set (Sequent (ConstFreeFormula α))} {κ : Cardinal.{u}} {θ : κ.ord.ToType}
    {G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)}
    (hG : BeforeInv Φ₀ H κ θ G) (u) : ¬ G.edge u (.inr θ) := fun h =>
  inr_not_mem_activeBefore Φ₀ κ θ (hG.active _ _ h).2

private lemma step_type0_inv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (hG : BeforeInv Φ₀ H κ θ G) (y : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)
    (A : ConstFreeFormula α) :
    AfterInv Φ₀ H κ θ (stepGraph Φ₀ H κ (.type0 y A) θ G) := by
  classical
  let S := stepGraph Φ₀ H κ (.type0 y A) θ G
  have hsub := activeBefore_subset_activeAfter Φ₀ κ θ
  have hnew_mem : Sum.inr θ ∈ activeAfter Φ₀ κ θ := le_refl θ
  have hl_y : S.label (.inr θ) y = A := by
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (not_edge_inr_left hG y)]; simp [newLabel]
  have hl_z : ∀ {z}, G.edge y z → S.label (.inr θ) z = .mul A (G.label y z) := by
    intro z hyz; have hne : z ≠ y := fun h => hG.irrefl y (h ▸ hyz)
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (not_edge_inr_left hG z)]; simp [newLabel, hne]
  have hnew_act : ∀ {u v}, newEdge Φ₀ H κ (.type0 y A) θ G u v →
      u = .inr θ ∧ v ∈ activeBefore Φ₀ κ θ := by
    rintro u v ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, hyv⟩)⟩
    · exact ⟨rfl, hy⟩
    · exact ⟨rfl, (hG.active _ _ hyv).2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · exact ⟨hsub (hG.active _ _ h).1, hsub (hG.active _ _ h).2⟩
    · obtain ⟨rfl, hv⟩ := hnew_act h; exact ⟨hnew_mem, hsub hv⟩
  · rintro u (h | h)
    · exact hG.irrefl u h
    · obtain ⟨rfl, hv⟩ := hnew_act h; exact inr_not_mem_activeBefore Φ₀ κ θ hv
  · rintro u v w huv hvw
    rcases hvw with hvw | hvw
    · rcases huv with huv | ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, hyv⟩)⟩
      · exact .inl (hG.trans _ _ _ huv hvw)
      · exact .inr ⟨hy, .inr ⟨rfl, hvw⟩⟩
      · exact .inr ⟨hy, .inr ⟨rfl, hG.trans _ _ _ hyv hvw⟩⟩
    · obtain ⟨rfl, _⟩ := hnew_act hvw
      rcases huv with huv | huv
      · exact False.elim (not_edge_inr_right hG u huv)
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hnew_act huv).2)
  · rintro u v w huv hvw
    rcases hvw with hvw | hvw
    · rcases huv with huv | ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, hyv⟩)⟩
      · rw [stepGraph_label_of_edge _ _ _ _ _ _ (hG.trans _ _ _ huv hvw),
          stepGraph_label_of_edge _ _ _ _ _ _ huv, stepGraph_label_of_edge _ _ _ _ _ _ hvw]
        exact hG.cdot1 _ _ _ huv hvw
      · rw [hl_z hvw, hl_y, stepGraph_label_of_edge _ _ _ _ _ _ hvw]; exact .axId _
      · have hyw := hG.trans _ _ _ hyv hvw
        rw [hl_z hyw, hl_z hyv, stepGraph_label_of_edge _ _ _ _ _ _ hvw]
        exact llw_type0_assoc (hG.cdot1 _ _ _ hyv hvw)
    · obtain ⟨rfl, _⟩ := hnew_act hvw
      rcases huv with huv | huv
      · exact False.elim (not_edge_inr_right hG u huv)
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hnew_act huv).2)

private lemma step_type1_inv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (hG : BeforeInv Φ₀ H κ θ G) (y : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)
    (A : ConstFreeFormula α) :
    AfterInv Φ₀ H κ θ (stepGraph Φ₀ H κ (.type1 y A) θ G) := by
  classical
  let S := stepGraph Φ₀ H κ (.type1 y A) θ G
  have hsub := activeBefore_subset_activeAfter Φ₀ κ θ
  have hnew_mem : Sum.inr θ ∈ activeAfter Φ₀ κ θ := le_refl θ
  have hl_y : S.label y (.inr θ) = A := by
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (not_edge_inr_right hG y)]; simp [newLabel]
  have hl_x : ∀ {x}, G.edge x y → S.label x (.inr θ) = .mul (G.label x y) A := by
    intro x hxy; have hne : x ≠ y := fun h => hG.irrefl y (h ▸ hxy)
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (not_edge_inr_right hG x)]; simp [newLabel, hne]
  have hnew_act : ∀ {u v}, newEdge Φ₀ H κ (.type1 y A) θ G u v →
      v = .inr θ ∧ u ∈ activeBefore Φ₀ κ θ := by
    rintro u v ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, huy⟩)⟩
    · exact ⟨rfl, hy⟩
    · exact ⟨rfl, (hG.active _ _ huy).1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · exact ⟨hsub (hG.active _ _ h).1, hsub (hG.active _ _ h).2⟩
    · obtain ⟨rfl, hu⟩ := hnew_act h; exact ⟨hsub hu, hnew_mem⟩
  · rintro u (h | h)
    · exact hG.irrefl u h
    · obtain ⟨rfl, hu⟩ := hnew_act h; exact inr_not_mem_activeBefore Φ₀ κ θ hu
  · rintro u v w huv hvw
    rcases huv with huv | huv
    · rcases hvw with hvw | ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, hvy⟩)⟩
      · exact .inl (hG.trans _ _ _ huv hvw)
      · exact .inr ⟨hy, .inr ⟨rfl, huv⟩⟩
      · exact .inr ⟨hy, .inr ⟨rfl, hG.trans _ _ _ huv hvy⟩⟩
    · obtain ⟨rfl, _⟩ := hnew_act huv
      rcases hvw with hvw | hvw
      · exact False.elim (not_edge_inr_left hG w hvw)
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hnew_act hvw).2)
  · rintro u v w huv hvw
    rcases huv with huv | huv
    · rcases hvw with hvw | ⟨hy, (⟨rfl, rfl⟩ | ⟨rfl, hvy⟩)⟩
      · rw [stepGraph_label_of_edge _ _ _ _ _ _ (hG.trans _ _ _ huv hvw),
          stepGraph_label_of_edge _ _ _ _ _ _ huv, stepGraph_label_of_edge _ _ _ _ _ _ hvw]
        exact hG.cdot1 _ _ _ huv hvw
      · rw [hl_x huv, stepGraph_label_of_edge _ _ _ _ _ _ huv, hl_y]; exact .axId _
      · have huy := hG.trans _ _ _ huv hvy
        rw [hl_x huy, stepGraph_label_of_edge _ _ _ _ _ _ huv, hl_x hvy]
        exact llw_type1_assoc (hG.cdot1 _ _ _ huv hvy)
    · obtain ⟨rfl, _⟩ := hnew_act huv
      rcases hvw with hvw | hvw
      · exact False.elim (not_edge_inr_left hG w hvw)
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hnew_act hvw).2)

private lemma step_type2_inv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (hG : BeforeInv Φ₀ H κ θ G) (x z : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)
    (B C : ConstFreeFormula α) :
    AfterInv Φ₀ H κ θ (stepGraph Φ₀ H κ (.type2 x z B C) θ G) := by
  classical
  let S := stepGraph Φ₀ H κ (.type2 x z B C) θ G
  have hsub := activeBefore_subset_activeAfter Φ₀ κ θ
  have hnew_mem : Sum.inr θ ∈ activeAfter Φ₀ κ θ := le_refl θ
  have hno_left := not_edge_inr_left hG
  have hno_right := not_edge_inr_right hG
  have hl_x : S.label x (.inr θ) = B := by
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (hno_right x)]; simp [newLabel]
  have hl_z : ∀ (_ : G.edge x z), S.label (.inr θ) z = C := fun hxz => by
    have hx_ne : Sum.inr θ ≠ x := fun h =>
      inr_not_mem_activeBefore Φ₀ κ θ (h ▸ (hG.active _ _ hxz).1)
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (hno_left z)]; simp [newLabel, hx_ne]
  have hl_r : ∀ {r}, G.edge x z → G.edge r x →
      S.label r (.inr θ) = .mul (G.label r x) B := by
    intro r hxz hrx
    have hrx_ne : r ≠ x := fun h => hG.irrefl x (h ▸ hrx)
    have hrz_ne : Sum.inr θ ≠ z := fun h =>
      inr_not_mem_activeBefore Φ₀ κ θ (h ▸ (hG.active _ _ hxz).2)
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (hno_right r)]; simp [newLabel, hrx_ne, hrz_ne]
  have hl_s : ∀ {s}, G.edge x z → G.edge z s →
      S.label (.inr θ) s = .mul C (G.label z s) := by
    intro s hxz hzs
    have hx_ne : Sum.inr θ ≠ x := fun h =>
      inr_not_mem_activeBefore Φ₀ κ θ (h ▸ (hG.active _ _ hxz).1)
    have hsz_ne : s ≠ z := fun h => hG.irrefl z (h ▸ hzs)
    have hsn_ne : s ≠ Sum.inr θ := fun h =>
      inr_not_mem_activeBefore Φ₀ κ θ (h ▸ (hG.active _ _ hzs).2)
    rw [stepGraph_label_of_not_edge _ _ _ _ _ _ (hno_left s)]
    simp [newLabel, hx_ne, hsz_ne, hsn_ne]
  have hnew_split : ∀ {u v}, newEdge Φ₀ H κ (.type2 x z B C) θ G u v →
      G.edge x z ∧ LLwDeriv H [G.label x z] (.mul B C) ∧
      ((v = .inr θ ∧ u ∈ activeBefore Φ₀ κ θ ∧ (u = x ∨ G.edge u x)) ∨
       (u = .inr θ ∧ v ∈ activeBefore Φ₀ κ θ ∧ (v = z ∨ G.edge z v))) := by
    rintro u v ⟨hxz, hd, hcases⟩; refine ⟨hxz, hd, ?_⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hux⟩ | ⟨rfl, hzv⟩
    · exact .inl ⟨rfl, (hG.active _ _ hxz).1, .inl rfl⟩
    · exact .inr ⟨rfl, (hG.active _ _ hxz).2, .inl rfl⟩
    · exact .inl ⟨rfl, (hG.active _ _ hux).1, .inr hux⟩
    · exact .inr ⟨rfl, (hG.active _ _ hzv).2, .inr hzv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · exact ⟨hsub (hG.active _ _ h).1, hsub (hG.active _ _ h).2⟩
    · obtain ⟨_, _, ⟨rfl, hu, _⟩ | ⟨rfl, hv, _⟩⟩ := hnew_split h
      · exact ⟨hsub hu, hnew_mem⟩
      · exact ⟨hnew_mem, hsub hv⟩
  · rintro u (h | h)
    · exact hG.irrefl u h
    · obtain ⟨_, _, ⟨rfl, hu, _⟩ | ⟨rfl, hv, _⟩⟩ := hnew_split h
      · exact inr_not_mem_activeBefore Φ₀ κ θ hu
      · exact inr_not_mem_activeBefore Φ₀ κ θ hv
  · rintro u v w huv hvw
    rcases huv with huv | huv <;> rcases hvw with hvw | hvw
    · exact .inl (hG.trans _ _ _ huv hvw)
    · obtain ⟨hxz, hd, ⟨rfl, _, rfl | hvx⟩ | ⟨rfl, _, _⟩⟩ := hnew_split hvw
      · exact .inr ⟨hxz, hd, .inr (.inr (.inl ⟨rfl, huv⟩))⟩
      · exact .inr ⟨hxz, hd, .inr (.inr (.inl ⟨rfl, hG.trans _ _ _ huv hvx⟩))⟩
      · exact False.elim (hno_right u huv)
    · obtain ⟨hxz, hd, ⟨rfl, _, _⟩ | ⟨rfl, _, rfl | hzw⟩⟩ := hnew_split huv
      · exact False.elim (hno_left w hvw)
      · exact .inr ⟨hxz, hd, .inr (.inr (.inr ⟨rfl, hvw⟩))⟩
      · exact .inr ⟨hxz, hd, .inr (.inr (.inr ⟨rfl, hG.trans _ _ _ hzw hvw⟩))⟩
    · obtain ⟨hxz, _, ⟨hvn, _, h1⟩ | ⟨_, hv, h1⟩⟩ := hnew_split huv <;>
        obtain ⟨_, _, ⟨_, hv2, h2⟩ | ⟨hvn2, _, h2⟩⟩ := hnew_split hvw
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hvn ▸ hv2))
      · rcases h1 with rfl | hux <;> rcases h2 with rfl | hzw
        · exact .inl hxz
        · exact .inl (hG.trans _ _ _ hxz hzw)
        · exact .inl (hG.trans _ _ _ hux hxz)
        · exact .inl (hG.trans _ _ _ hux (hG.trans _ _ _ hxz hzw))
      · rcases h1 with h1 | hzv <;> rcases h2 with h2 | hvx
        · exact False.elim (hG.irrefl _ (h1 ▸ h2 ▸ hxz))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (h1 ▸ hvx)))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (h2 ▸ hzv)))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (hG.trans _ _ _ hzv hvx)))
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hvn2 ▸ hv))
  · rintro u v w huv hvw
    rcases huv with huv | huv <;> rcases hvw with hvw | hvw
    · rw [stepGraph_label_of_edge _ _ _ _ _ _ (hG.trans _ _ _ huv hvw),
        stepGraph_label_of_edge _ _ _ _ _ _ huv, stepGraph_label_of_edge _ _ _ _ _ _ hvw]
      exact hG.cdot1 _ _ _ huv hvw
    · obtain ⟨hxz, _, ⟨rfl, _, rfl | hvx⟩ | ⟨rfl, _, _⟩⟩ := hnew_split hvw
      · rw [hl_r hxz huv, stepGraph_label_of_edge _ _ _ _ _ _ huv, hl_x]; exact .axId _
      · have hux := hG.trans _ _ _ huv hvx
        rw [hl_r hxz hux, stepGraph_label_of_edge _ _ _ _ _ _ huv, hl_r hxz hvx]
        exact llw_type1_assoc (hG.cdot1 _ _ _ huv hvx)
      · exact False.elim (hno_right u huv)
    · obtain ⟨hxz, _, ⟨rfl, _, _⟩ | ⟨rfl, _, rfl | hzw⟩⟩ := hnew_split huv
      · exact False.elim (hno_left w hvw)
      · rw [hl_s hxz hvw, hl_z hxz, stepGraph_label_of_edge _ _ _ _ _ _ hvw]; exact .axId _
      · have hzw' := hG.trans _ _ _ hzw hvw
        rw [hl_s hxz hzw', hl_s hxz hzw, stepGraph_label_of_edge _ _ _ _ _ _ hvw]
        exact llw_type0_assoc (hG.cdot1 _ _ _ hzw hvw)
    · obtain ⟨hxz, hd, ⟨hvn, _, h1⟩ | ⟨_, hv, h1⟩⟩ := hnew_split huv <;>
        obtain ⟨_, _, ⟨_, hv2, h2⟩ | ⟨hvn2, _, h2⟩⟩ := hnew_split hvw
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hvn ▸ hv2))
      · rw [hvn]
        rcases h1 with rfl | hux <;> rcases h2 with rfl | hzw
        · rw [stepGraph_label_of_edge _ _ _ _ _ _ hxz, hl_x, hl_z hxz]; exact hd
        · have hxw := hG.trans _ _ _ hxz hzw
          rw [stepGraph_label_of_edge _ _ _ _ _ _ hxw, hl_x, hl_s hxz hzw]
          exact llw_type2_left hd (hG.cdot1 _ _ _ hxz hzw)
        · have huz := hG.trans _ _ _ hux hxz
          rw [stepGraph_label_of_edge _ _ _ _ _ _ huz, hl_r hxz hux, hl_z hxz]
          exact llw_type2_right hd (hG.cdot1 _ _ _ hux hxz)
        · have huz := hG.trans _ _ _ hux hxz
          have huw := hG.trans _ _ _ huz hzw
          rw [stepGraph_label_of_edge _ _ _ _ _ _ huw, hl_r hxz hux, hl_s hxz hzw]
          exact llw_type2_mid (hG.cdot1 _ _ _ huz hzw) (hG.cdot1 _ _ _ hux hxz) hd
      · rcases h1 with h1 | hzv <;> rcases h2 with h2 | hvx
        · exact False.elim (hG.irrefl _ (h1 ▸ h2 ▸ hxz))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (h1 ▸ hvx)))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (h2 ▸ hzv)))
        · exact False.elim (hG.irrefl _ (hG.trans _ _ _ hxz (hG.trans _ _ _ hzv hvx)))
      · exact False.elim (inr_not_mem_activeBefore Φ₀ κ θ (hvn2 ▸ hv))

private lemma step_inv {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u}) (θ : κ.ord.ToType)
    (G : Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType))
    (hG : BeforeInv Φ₀ H κ θ G) (t : Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType)) :
    AfterInv Φ₀ H κ θ (stepGraph Φ₀ H κ t θ G) := by
  cases t with
  | type0 y A => exact step_type0_inv Φ₀ H κ θ G hG y A
  | type1 y A => exact step_type1_inv Φ₀ H κ θ G hG y A
  | type2 x z B C => exact step_type2_inv Φ₀ H κ θ G hG x z B C

private noncomputable def graphAt {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType) :
    κ.ord.ToType → Graph α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :=
  WellFounded.fix (r := (· < ·)) (wellFounded_lt (α := κ.ord.ToType)) fun θ prev =>
    stepGraph Φ₀ H κ (sched θ).1 θ (beforeGraph Φ₀ hne₀ κ θ prev)

private lemma graphAt_eq {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (θ : κ.ord.ToType) :
    graphAt Φ₀ hne₀ H κ sched θ =
      stepGraph Φ₀ H κ (sched θ).1 θ
        (beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)) :=
  WellFounded.fix_eq (r := (· < ·)) (wellFounded_lt (α := κ.ord.ToType)) _ _

private structure StageInv {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (θ : κ.ord.ToType) : Prop where
  after : AfterInv Φ₀ H κ θ (graphAt Φ₀ hne₀ H κ sched θ)
  init_edge : ∀ u v, (initGraph Φ₀ hne₀ κ).edge u v → (graphAt Φ₀ hne₀ H κ sched θ).edge u v
  init_label : ∀ u v, (initGraph Φ₀ hne₀ κ).edge u v →
    (graphAt Φ₀ hne₀ H κ sched θ).label u v = (initGraph Φ₀ hne₀ κ).label u v
  mono : ∀ {ξ : κ.ord.ToType}, ξ ≤ θ → ∀ u v,
    (graphAt Φ₀ hne₀ H κ sched ξ).edge u v →
    (graphAt Φ₀ hne₀ H κ sched θ).edge u v ∧
      (graphAt Φ₀ hne₀ H κ sched θ).label u v = (graphAt Φ₀ hne₀ H κ sched ξ).label u v

private lemma graphAt_inv {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (θ : κ.ord.ToType) :
    StageInv Φ₀ hne₀ H κ sched θ := by
  classical
  refine (wellFounded_lt (α := κ.ord.ToType)).induction θ fun θ ih => ?_
  let G := beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)
  have huniq : ∀ u v (ξ₁ : κ.ord.ToType) (h₁ : ξ₁ < θ) (ξ₂ : κ.ord.ToType) (h₂ : ξ₂ < θ),
      (graphAt Φ₀ hne₀ H κ sched ξ₁).edge u v → (graphAt Φ₀ hne₀ H κ sched ξ₂).edge u v →
      (graphAt Φ₀ hne₀ H κ sched ξ₁).label u v = (graphAt Φ₀ hne₀ H κ sched ξ₂).label u v := by
    intro u v ξ₁ h₁ ξ₂ h₂ he₁ he₂
    rcases le_total ξ₁ ξ₂ with hle | hle
    · exact ((ih ξ₂ h₂).mono hle u v he₁).2.symm
    · exact ((ih ξ₁ h₁).mono hle u v he₂).2
  have hG_lt : ∀ {ξ : κ.ord.ToType} (hξ : ξ < θ) {u v},
      (graphAt Φ₀ hne₀ H κ sched ξ).edge u v →
      G.edge u v ∧ G.label u v = (graphAt Φ₀ hne₀ H κ sched ξ).label u v := by
    intro ξ hξ u v huv
    exact ⟨.inr ⟨ξ, hξ, huv⟩, beforeGraph_label_of_lt Φ₀ hne₀ κ θ _ (huniq u v) hξ huv⟩
  have hG_init_label : ∀ u v, (initGraph Φ₀ hne₀ κ).edge u v →
      G.label u v = (initGraph Φ₀ hne₀ κ).label u v := by
    intro u v huv
    by_cases hex : ∃ (ξ : κ.ord.ToType) (hlt : ξ < θ),
        (graphAt Φ₀ hne₀ H κ sched ξ).edge u v
    · obtain ⟨ξ, hξ, _⟩ := hex
      rw [(hG_lt hξ ((ih ξ hξ).init_edge u v huv)).2]; exact (ih ξ hξ).init_label u v huv
    · exact beforeGraph_label_of_not_exists Φ₀ hne₀ κ θ _ hex
  have hG_active : ∀ u v, G.edge u v →
      u ∈ activeBefore Φ₀ κ θ ∧ v ∈ activeBefore Φ₀ κ θ := by
    rintro u v (h | ⟨ξ, hξ, h⟩)
    · exact initGraph_active Φ₀ hne₀ κ θ h
    · have hact := (ih ξ hξ).after.active u v h
      have hsub := activeAfter_subset_activeBefore Φ₀ κ hξ
      exact ⟨hsub hact.1, hsub hact.2⟩
  have hG_irrefl : ∀ u, ¬ G.edge u u := by
    rintro u (h | ⟨ξ, hξ, h⟩)
    · exact initGraph_irrefl Φ₀ hne₀ κ u h
    · exact (ih ξ hξ).after.irrefl u h
  have hG_pair : ∀ u v w, G.edge u v → G.edge v w →
      ((initGraph Φ₀ hne₀ κ).edge u v ∧ (initGraph Φ₀ hne₀ κ).edge v w) ∨
      ∃ (ξ : κ.ord.ToType) (hξ : ξ < θ),
        (graphAt Φ₀ hne₀ H κ sched ξ).edge u v ∧
        (graphAt Φ₀ hne₀ H κ sched ξ).edge v w := by
    rintro u v w (h1 | ⟨ξ₁, hξ₁, h1⟩) (h2 | ⟨ξ₂, hξ₂, h2⟩)
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨ξ₂, hξ₂, (ih ξ₂ hξ₂).init_edge u v h1, h2⟩
    · exact .inr ⟨ξ₁, hξ₁, h1, (ih ξ₁ hξ₁).init_edge v w h2⟩
    · rcases le_total ξ₁ ξ₂ with hle | hle
      · exact .inr ⟨ξ₂, hξ₂, ((ih ξ₂ hξ₂).mono hle u v h1).1, h2⟩
      · exact .inr ⟨ξ₁, hξ₁, h1, ((ih ξ₁ hξ₁).mono hle v w h2).1⟩
  have hG_trans : ∀ u v w, G.edge u v → G.edge v w → G.edge u w := by
    intro u v w huv hvw
    rcases hG_pair u v w huv hvw with ⟨h1, h2⟩ | ⟨ξ, hξ, h1, h2⟩
    · exact .inl (initGraph_trans Φ₀ hne₀ κ h1 h2)
    · exact .inr ⟨ξ, hξ, (ih ξ hξ).after.trans u v w h1 h2⟩
  have hG_cdot1 : ∀ u v w, G.edge u v → G.edge v w →
      LLwDeriv H [G.label u w] (.mul (G.label u v) (G.label v w)) := by
    intro u v w huv hvw
    rcases hG_pair u v w huv hvw with ⟨h1, h2⟩ | ⟨ξ, hξ, h1, h2⟩
    · have h3 := initGraph_trans Φ₀ hne₀ κ h1 h2
      rw [hG_init_label u w h3, hG_init_label u v h1, hG_init_label v w h2]
      exact initGraph_cdot1 Φ₀ hne₀ κ h1 h2
    · have h3 := (ih ξ hξ).after.trans u v w h1 h2
      rw [(hG_lt hξ h3).2, (hG_lt hξ h1).2, (hG_lt hξ h2).2]
      exact (ih ξ hξ).after.cdot1 u v w h1 h2
  have hBef : BeforeInv Φ₀ H κ θ G := ⟨hG_active, hG_irrefl, hG_trans, hG_cdot1⟩
  have hAft : AfterInv Φ₀ H κ θ (graphAt Φ₀ hne₀ H κ sched θ) := by
    rw [graphAt_eq]; exact step_inv Φ₀ H κ θ G hBef (sched θ).1
  refine ⟨hAft, ?_, ?_, ?_⟩
  · intro u v huv; rw [graphAt_eq]; change G.edge u v ∨ _; exact .inl (.inl huv)
  · intro u v huv
    have hGe : G.edge u v := .inl huv
    rw [graphAt_eq, stepGraph_label_of_edge _ _ _ _ _ _ hGe]
    exact hG_init_label u v huv
  · intro ξ hle u v huv
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨huv, rfl⟩
    · obtain ⟨hGe, hGl⟩ := hG_lt hlt huv
      refine ⟨?_, ?_⟩
      · rw [graphAt_eq]; change G.edge u v ∨ _; exact .inl hGe
      · rw [graphAt_eq, stepGraph_label_of_edge _ _ _ _ _ _ hGe, hGl]

end GraphConstruction

/-! ### Limit Graph Properties and `LLwCanonGraph` Assembly -/

section LimitGraph

open scoped Cardinal

private noncomputable def limitRel {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType) :
    SetRel (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :=
  { p | ∃ θ : κ.ord.ToType, (graphAt Φ₀ hne₀ H κ sched θ).edge p.1 p.2 }

private noncomputable def limitLabel {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) : ConstFreeFormula α := by
  classical
  exact if h : ∃ θ : κ.ord.ToType, (graphAt Φ₀ hne₀ H κ sched θ).edge u v then
    (graphAt Φ₀ hne₀ H κ sched h.choose).label u v
  else (initGraph Φ₀ hne₀ κ).label u v

private lemma limitLabel_eq_stage {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    {θ : κ.ord.ToType} {u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType}
    (h : (graphAt Φ₀ hne₀ H κ sched θ).edge u v) :
    limitLabel Φ₀ hne₀ H κ sched u v = (graphAt Φ₀ hne₀ H κ sched θ).label u v := by
  classical
  have hex : ∃ θ' : κ.ord.ToType, (graphAt Φ₀ hne₀ H κ sched θ').edge u v := ⟨θ, h⟩
  dsimp [limitLabel]; rw [dite_eq_left hex]
  set θ' := hex.choose
  have h' : (graphAt Φ₀ hne₀ H κ sched θ').edge u v := hex.choose_spec
  rcases le_total θ θ' with hle | hle
  · exact ((graphAt_inv Φ₀ hne₀ H κ sched θ').mono hle u v h).2
  · exact ((graphAt_inv Φ₀ hne₀ H κ sched θ).mono hle u v h').2.symm

private lemma limitRel_isTrans {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType) :
    (limitRel Φ₀ hne₀ H κ sched).IsTrans where
  trans u v w := by
    rintro ⟨θ₁, h1⟩ ⟨θ₂, h2⟩
    let θ := max θ₁ θ₂
    have h1' := ((graphAt_inv Φ₀ hne₀ H κ sched θ).mono (le_max_left θ₁ θ₂) u v h1).1
    have h2' := ((graphAt_inv Φ₀ hne₀ H κ sched θ).mono (le_max_right θ₁ θ₂) v w h2).1
    exact ⟨θ, (graphAt_inv Φ₀ hne₀ H κ sched θ).after.trans u v w h1' h2'⟩

private lemma limitRel_cdot1 {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    {u v w : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType}
    (h1 : (u, v) ∈ limitRel Φ₀ hne₀ H κ sched)
    (h2 : (v, w) ∈ limitRel Φ₀ hne₀ H κ sched) :
    LLwDeriv H [limitLabel Φ₀ hne₀ H κ sched u w]
      (.mul (limitLabel Φ₀ hne₀ H κ sched u v) (limitLabel Φ₀ hne₀ H κ sched v w)) := by
  obtain ⟨θ₁, h1e⟩ := h1; obtain ⟨θ₂, h2e⟩ := h2
  let θ := max θ₁ θ₂
  have h1' := ((graphAt_inv Φ₀ hne₀ H κ sched θ).mono (le_max_left θ₁ θ₂) u v h1e).1
  have h2' := ((graphAt_inv Φ₀ hne₀ H κ sched θ).mono (le_max_right θ₁ θ₂) v w h2e).1
  have h3' := (graphAt_inv Φ₀ hne₀ H κ sched θ).after.trans u v w h1' h2'
  rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched h3', limitLabel_eq_stage Φ₀ hne₀ H κ sched h1',
    limitLabel_eq_stage Φ₀ hne₀ H κ sched h2']
  exact (graphAt_inv Φ₀ hne₀ H κ sched θ).after.cdot1 u v w h1' h2'

private noncomputable def stageBound {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    Fin (Φ₀.length + 1) ⊕ κ.ord.ToType → κ.ord.ToType
  | .inl _ => Classical.choice (nonempty_ord_toType κ hκ)
  | .inr ξ => ξ

private lemma mem_activeBefore_of_stageBound_lt {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ)
    {v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType} {θ : κ.ord.ToType}
    (hlt : stageBound Φ₀ κ hκ v < θ) :
    v ∈ activeBefore Φ₀ κ θ := by
  cases v with | inl _ => trivial | inr ξ => exact hlt

private lemma beforeGraph_not_inr_left {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (θ : κ.ord.ToType) (v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :
    ¬ (beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)).edge (.inr θ) v := by
  rintro (h | ⟨ξ, hξ, h⟩)
  · exact inr_not_mem_activeBefore Φ₀ κ θ (initGraph_active Φ₀ hne₀ κ θ h).1
  · exact inr_not_mem_activeBefore Φ₀ κ θ
      (activeAfter_subset_activeBefore Φ₀ κ hξ
        ((graphAt_inv Φ₀ hne₀ H κ sched ξ).after.active _ _ h).1)

private lemma beforeGraph_not_inr_right {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    (θ : κ.ord.ToType) (u : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) :
    ¬ (beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)).edge u (.inr θ) := by
  rintro (h | ⟨ξ, hξ, h⟩)
  · exact inr_not_mem_activeBefore Φ₀ κ θ (initGraph_active Φ₀ hne₀ κ θ h).2
  · exact inr_not_mem_activeBefore Φ₀ κ θ
      (activeAfter_subset_activeBefore Φ₀ κ hξ
        ((graphAt_inv Φ₀ hne₀ H κ sched ξ).after.active _ _ h).2)

private lemma beforeGraph_label_eq_limit {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (H : Set (Sequent (ConstFreeFormula α))) (κ : Cardinal.{u})
    (sched : κ.ord.ToType ≃ Task α (Fin (Φ₀.length + 1) ⊕ κ.ord.ToType) × κ.ord.ToType)
    {θ₁ θ : κ.ord.ToType} (hlt : θ₁ < θ) {u v : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType}
    (h : (graphAt Φ₀ hne₀ H κ sched θ₁).edge u v) :
    (beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)).label u v =
      limitLabel Φ₀ hne₀ H κ sched u v := by
  have huniq : ∀ (ξ₁ : κ.ord.ToType) (h₁ : ξ₁ < θ) (ξ₂ : κ.ord.ToType) (h₂ : ξ₂ < θ),
      (graphAt Φ₀ hne₀ H κ sched ξ₁).edge u v → (graphAt Φ₀ hne₀ H κ sched ξ₂).edge u v →
      (graphAt Φ₀ hne₀ H κ sched ξ₁).label u v =
        (graphAt Φ₀ hne₀ H κ sched ξ₂).label u v := by
    intro ξ₁ _ ξ₂ _ he₁ he₂
    rcases le_total ξ₁ ξ₂ with hle | hle
    · exact ((graphAt_inv Φ₀ hne₀ H κ sched ξ₂).mono hle u v he₁).2.symm
    · exact ((graphAt_inv Φ₀ hne₀ H κ sched ξ₁).mono hle u v he₂).2
  rw [beforeGraph_label_of_lt Φ₀ hne₀ κ θ _ huniq hlt h, limitLabel_eq_stage Φ₀ hne₀ H κ sched h]

private noncomputable def mkLLwCanonGraph {α : Type u} (Φ₀ : List (ConstFreeFormula α))
    (hne₀ : Φ₀ ≠ []) (H : Set (Sequent (ConstFreeFormula α))) :
    LLwCanonGraph α H Φ₀ hne₀ := by
  classical
  let κ : Cardinal.{u} := max Cardinal.aleph0 #(ConstFreeFormula α)
  have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
  let sched := buildSched Φ₀ hne₀
  refine
    { V := Fin (Φ₀.length + 1) ⊕ κ.ord.ToType
      nonempty := ⟨.inl ⟨0, Nat.zero_lt_succ _⟩⟩
      E := limitRel Φ₀ hne₀ H κ sched
      isTrans_E := limitRel_isTrans Φ₀ hne₀ H κ sched
      ℓ := limitLabel Φ₀ hne₀ H κ sched
      cdot1 := fun h1 h2 => limitRel_cdot1 Φ₀ hne₀ H κ sched h1 h2
      cdot2 := ?_
      witness_ldiv := ?_
      witness_rdiv := ?_
      embed := Sum.inl
      embed_edge := ?_
      embed_step_label := ?_
      embed_full_deriv := ?_ }
  · intro x z B C ⟨θ₁, hθ₁⟩ hBC
    obtain ⟨θ, hθ_gt, hsched⟩ := exists_gt_sched κ hκ sched θ₁ (.type2 x z B C)
    let G := beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)
    have hG_xz : G.edge x z := .inr ⟨θ₁, hθ_gt, hθ₁⟩
    have hderiv_G : LLwDeriv H [G.label x z] (.mul B C) := by
      rw [beforeGraph_label_eq_limit Φ₀ hne₀ H κ sched hθ_gt hθ₁]; exact hBC
    let y : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType := Sum.inr θ
    have hExy_st : (graphAt Φ₀ hne₀ H κ sched θ).edge x y := by
      rw [graphAt_eq]; change G.edge x y ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]; exact ⟨hG_xz, hderiv_G, .inl ⟨rfl, rfl⟩⟩
    have hEyz_st : (graphAt Φ₀ hne₀ H κ sched θ).edge y z := by
      rw [graphAt_eq]; change G.edge y z ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]
      exact ⟨hG_xz, hderiv_G, .inr (.inl ⟨rfl, rfl⟩)⟩
    have hLxy_st : limitLabel Φ₀ hne₀ H κ sched x y = B := by
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hExy_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_right Φ₀ hne₀ H κ sched θ x)]
      simp [newLabel, hsched]
    have hLyz_st : limitLabel Φ₀ hne₀ H κ sched y z = C := by
      have hx_ne : Sum.inr θ ≠ x := fun h =>
        beforeGraph_not_inr_left Φ₀ hne₀ H κ sched θ z (h ▸ hG_xz)
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hEyz_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_left Φ₀ hne₀ H κ sched θ z)]
      simp [newLabel, hsched, hx_ne]
    exact ⟨y, ⟨θ, hExy_st⟩, ⟨θ, hEyz_st⟩, hLxy_st, hLyz_st⟩
  · intro y z B ⟨θ₁, hθ₁⟩
    obtain ⟨θ, hθ_gt, hsched⟩ := exists_gt_sched κ hκ sched
      (max θ₁ (stageBound Φ₀ κ hκ y)) (.type0 y B)
    have hθ₁_lt : θ₁ < θ := lt_of_le_of_lt (le_max_left _ _) hθ_gt
    have hy_act : y ∈ activeBefore Φ₀ κ θ :=
      mem_activeBefore_of_stageBound_lt Φ₀ κ hκ (lt_of_le_of_lt (le_max_right _ _) hθ_gt)
    let G := beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)
    have hG_yz : G.edge y z := .inr ⟨θ₁, hθ₁_lt, hθ₁⟩
    have hG_lab : G.label y z = limitLabel Φ₀ hne₀ H κ sched y z :=
      beforeGraph_label_eq_limit Φ₀ hne₀ H κ sched hθ₁_lt hθ₁
    let x : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType := Sum.inr θ
    have hExy_st : (graphAt Φ₀ hne₀ H κ sched θ).edge x y := by
      rw [graphAt_eq]; change G.edge x y ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]; exact ⟨hy_act, .inl ⟨rfl, rfl⟩⟩
    have hExz_st : (graphAt Φ₀ hne₀ H κ sched θ).edge x z := by
      rw [graphAt_eq]; change G.edge x z ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]; exact ⟨hy_act, .inr ⟨rfl, hG_yz⟩⟩
    have hLxy : limitLabel Φ₀ hne₀ H κ sched x y = B := by
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hExy_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_left Φ₀ hne₀ H κ sched θ y)]
      simp [newLabel, hsched]
    have hLxz : limitLabel Φ₀ hne₀ H κ sched x z =
        .mul B (limitLabel Φ₀ hne₀ H κ sched y z) := by
      have hz_ne_y : z ≠ y := fun h =>
        (graphAt_inv Φ₀ hne₀ H κ sched θ₁).after.irrefl y (h ▸ hθ₁)
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hExz_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_left Φ₀ hne₀ H κ sched θ z)]
      simp only [newLabel, hsched]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hz_ne_y)]
      exact congrArg (ConstFreeFormula.mul B) hG_lab
    exact ⟨x, ⟨θ, hExy_st⟩, ⟨θ, hExz_st⟩, hLxy, hLxz⟩
  · intro x y B ⟨θ₁, hθ₁⟩
    obtain ⟨θ, hθ_gt, hsched⟩ := exists_gt_sched κ hκ sched
      (max θ₁ (stageBound Φ₀ κ hκ y)) (.type1 y B)
    have hθ₁_lt : θ₁ < θ := lt_of_le_of_lt (le_max_left _ _) hθ_gt
    have hy_act : y ∈ activeBefore Φ₀ κ θ :=
      mem_activeBefore_of_stageBound_lt Φ₀ κ hκ (lt_of_le_of_lt (le_max_right _ _) hθ_gt)
    let G := beforeGraph Φ₀ hne₀ κ θ (fun ξ _ => graphAt Φ₀ hne₀ H κ sched ξ)
    have hG_xy : G.edge x y := .inr ⟨θ₁, hθ₁_lt, hθ₁⟩
    have hG_lab : G.label x y = limitLabel Φ₀ hne₀ H κ sched x y :=
      beforeGraph_label_eq_limit Φ₀ hne₀ H κ sched hθ₁_lt hθ₁
    let z : Fin (Φ₀.length + 1) ⊕ κ.ord.ToType := Sum.inr θ
    have hEyz_st : (graphAt Φ₀ hne₀ H κ sched θ).edge y z := by
      rw [graphAt_eq]; change G.edge y z ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]; exact ⟨hy_act, .inl ⟨rfl, rfl⟩⟩
    have hExz_st : (graphAt Φ₀ hne₀ H κ sched θ).edge x z := by
      rw [graphAt_eq]; change G.edge x z ∨ _
      refine .inr ?_; dsimp [newEdge]; rw [hsched]; exact ⟨hy_act, .inr ⟨rfl, hG_xy⟩⟩
    have hLyz : limitLabel Φ₀ hne₀ H κ sched y z = B := by
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hEyz_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_right Φ₀ hne₀ H κ sched θ y)]
      simp [newLabel, hsched]
    have hLxz : limitLabel Φ₀ hne₀ H κ sched x z =
        .mul (limitLabel Φ₀ hne₀ H κ sched x y) B := by
      have hx_ne_y : x ≠ y := fun h =>
        (graphAt_inv Φ₀ hne₀ H κ sched θ₁).after.irrefl y (h ▸ hθ₁)
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched hExz_st, graphAt_eq,
        stepGraph_label_of_not_edge _ _ _ _ _ _
          (beforeGraph_not_inr_right Φ₀ hne₀ H κ sched θ x)]
      simp only [newLabel, hsched]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx_ne_y)]
      exact congrArg (fun u => ConstFreeFormula.mul u B) hG_lab
    exact ⟨z, ⟨θ, hEyz_st⟩, ⟨θ, hExz_st⟩, hLyz, hLxz⟩
  · intro i j hij
    obtain ⟨θ₀⟩ := nonempty_ord_toType κ hκ
    exact ⟨θ₀, (graphAt_inv Φ₀ hne₀ H κ sched θ₀).init_edge (.inl i) (.inl j) hij⟩
  · intro i
    let i₀ : Fin (Φ₀.length + 1) := ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    let j₀ : Fin (Φ₀.length + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩
    have hij : i₀ < j₀ := Nat.lt_succ_self i.1
    obtain ⟨θ₀⟩ := nonempty_ord_toType κ hκ
    have he_st := (graphAt_inv Φ₀ hne₀ H κ sched θ₀).init_edge (.inl i₀) (.inl j₀) hij
    have hl_st := (graphAt_inv Φ₀ hne₀ H κ sched θ₀).init_label (.inl i₀) (.inl j₀) hij
    rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched he_st, hl_st]
    simp only [initGraph, dite_eq_left hij, prodSlice]
    exact foldMul_congr _ (List.cons_ne_nil _ _) (sliceList_step Φ₀ i.isLt)
  · intro B hd
    have hlen : 0 < Φ₀.length := List.length_pos_iff_ne_nil.mpr hne₀
    let i₀ : Fin (Φ₀.length + 1) := ⟨0, Nat.zero_lt_succ Φ₀.length⟩
    let j₀ : Fin (Φ₀.length + 1) := ⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩
    have hij : i₀ < j₀ := hlen
    obtain ⟨θ₀⟩ := nonempty_ord_toType κ hκ
    have he_st := (graphAt_inv Φ₀ hne₀ H κ sched θ₀).init_edge (.inl i₀) (.inl j₀) hij
    have hl_st := (graphAt_inv Φ₀ hne₀ H κ sched θ₀).init_label (.inl i₀) (.inl j₀) hij
    have hL : limitLabel Φ₀ hne₀ H κ sched (.inl i₀) (.inl j₀) = foldMul Φ₀ hne₀ := by
      rw [limitLabel_eq_stage Φ₀ hne₀ H κ sched he_st, hl_st]
      simp only [initGraph, dite_eq_left hij, prodSlice]
      exact foldMul_congr _ _ (sliceList_full Φ₀)
    have hd_fold : LLwDeriv H [foldMul Φ₀ hne₀] B := by rw [← hL]; exact hd
    simpa using LLwDeriv.cut (Γ := []) (Δ := []) (llwDeriv_to_foldMul Φ₀ hne₀) hd_fold

/-- Existence of a canonical transfinite labelled graph for `LLwDeriv H` and nonempty `Φ₀`. -/
theorem exists_llwCanonGraph {α : Type u} (Φ₀ : List (ConstFreeFormula α)) (hne₀ : Φ₀ ≠ [])
    (H : Set (Sequent (ConstFreeFormula α))) :
    Nonempty (LLwCanonGraph α H Φ₀ hne₀) :=
  ⟨mkLLwCanonGraph Φ₀ hne₀ H⟩

end LimitGraph

end Papers.arxiv_2210_00654
