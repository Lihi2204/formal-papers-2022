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
import Papers.arxiv_2210_00654.ClassicalCompletenessLLwGraph

/-!
# Strong Completeness of $\mathbf{L}\wedge$ for Relativized R-Models

Formalizes under standard Lean axioms Theorem 1.8 (`Th:AndrekaMikulas`) of Stepan L. Kuznetsov,
*Relational Models for the Lambek Calculus with Intersection and Constants*, `arXiv:2210.00654v1`
(LMCS 19(4:32), 2023): strong completeness of the non-empty Lambek calculus with intersection
$\mathbf{L}\wedge$ (`LLwDeriv`) with respect to the class of all relativized R-models (`RModel`).

## Main declarations

- `llw_isStronglyComplete`: strong completeness `LLwIsStronglyComplete α`.
- `llw_isStronglyComplete_univ`: strong completeness stated directly for arbitrary `RModel α W`.
- `llw_isStronglyComplete_ulift`: universe-lifted strong completeness over `Type (max u w)`.
- `llw_entails_iff_deriv`: equivalence of semantic entailment and syntactic derivability.

## Source correspondence

- Section 1 (`Rmod_unit_jour.tex` lines 293–295, Theorem 1.8 `Th:AndrekaMikulas`): Andréka and
  Mikulás (1994) strong completeness theorem for $\mathbf{L}\wedge$ over all relativized
  R-models.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00654

universe u w

/-! ### Relational Composition & Syntactic Helpers for `LLwDeriv` -/

section Helpers

private lemma evalAntecedentSquare_nil {F : Type u} {W : Type w} (f : F → SetRel W W) :
    evalAntecedentSquare f [] = SetRel.id := by
  by_cases hne : Nonempty W
  · have hsub : ∀ S : SetRel W W, evalAntecedentSquare f [] ⊆ S ↔ SetRel.id ⊆ S := by
      intro S
      let v₀ : Option F → SetRel W W := fun | none => S | some x => f x
      let M : SquareRModel (Option F) W := SquareRModel.ofAtomVal v₀
      have h1 := M.satisfiesSequent_iff ⟨[], .var none⟩
      have h2 := M.satisfiesSequent_empty (.var none)
      have hmap : evalAntecedentSquare M.val ([].map (ConstFreeFormula.var ∘ some)) =
          evalAntecedentSquare (M.val ∘ (ConstFreeFormula.var ∘ some)) [] :=
        evalAntecedentSquare_map M.val _ []
      have hfun : M.val ∘ (ConstFreeFormula.var ∘ some) = f := by
        funext x; simp [M, v₀]
      have hev : evalAntecedentSquare M.val [] = evalAntecedentSquare f [] := by
        simpa [hfun] using hmap
      simpa [M, v₀, hev] using h1.symm.trans h2
    exact Set.Subset.antisymm ((hsub SetRel.id).mpr Set.Subset.rfl)
      ((hsub (evalAntecedentSquare f [])).mp Set.Subset.rfl)
  · have : IsEmpty W := not_nonempty_iff.mp hne
    ext ⟨x, _⟩; exact (IsEmpty.false x).elim

open SquareRModel in
private lemma evalAntecedentSquare_singleton {F : Type u} {W : Type w}
    (f : F → SetRel W W) (A : F) :
    evalAntecedentSquare f [A] = f A := by
  by_cases hne : Nonempty W
  · have hsub : ∀ S : SetRel W W, evalAntecedentSquare f [A] ⊆ S ↔ f A ⊆ S := by
      intro S
      let v₀ : Option F → SetRel W W := fun | none => S | some x => f x
      let M : SquareRModel (Option F) W := SquareRModel.ofAtomVal v₀
      have h1 := M.satisfiesSequent_iff ⟨[.var (some A)], .var none⟩
      have h2 := M.satisfiesSequent_curryLeft_iff [.var (some A)] (.var none)
      have h3 := M.satisfiesSequent_empty (.ldiv (.var (some A)) (.var none))
      have hmap : evalAntecedentSquare M.val ([A].map (ConstFreeFormula.var ∘ some)) =
          evalAntecedentSquare (M.val ∘ (ConstFreeFormula.var ∘ some)) [A] :=
        evalAntecedentSquare_map M.val _ [A]
      have hfun : M.val ∘ (ConstFreeFormula.var ∘ some) = f := by
        funext x; simp [M, v₀]
      have hev : evalAntecedentSquare M.val [.var (some A)] = evalAntecedentSquare f [A] := by
        simpa [hfun] using hmap
      have h4 : (SetRel.id ⊆ sqLdiv (f A) S) ↔ f A ⊆ S := by
        rw [← comp_subset_iff_subset_sqLdiv, SetRel.comp_id]
      have hcur : ConstFreeFormula.curryLeft [.var (some A)] (.var none) =
          .ldiv (.var (some A)) (.var none) := rfl
      have h5 : M.val (.ldiv (.var (some A)) (.var none)) = sqLdiv (f A) S := by
        simp [M, v₀]
      have h6 : M.val (.var none) = S := by simp [M, v₀]
      rw [hev, h6] at h1
      rw [hcur] at h2
      rw [h5] at h3
      exact h1.symm.trans (h2.trans (h3.trans h4))
    exact Set.Subset.antisymm ((hsub (f A)).mpr Set.Subset.rfl)
      ((hsub (evalAntecedentSquare f [A])).mp Set.Subset.rfl)
  · have : IsEmpty W := not_nonempty_iff.mp hne
    ext ⟨x, _⟩; exact (IsEmpty.false x).elim

private lemma evalAntecedentSquare_cons {F : Type u} {W : Type w}
    (f : F → SetRel W W) (A : F) (Φ : List F) :
    evalAntecedentSquare f (A :: Φ) = SetRel.comp (f A) (evalAntecedentSquare f Φ) := by
  rw [← List.singleton_append, evalAntecedentSquare_append, evalAntecedentSquare_singleton]

private lemma llw_cut_single {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {A B C : ConstFreeFormula α} (h₁ : LLwDeriv H [A] B) (h₂ : LLwDeriv H [B] C) :
    LLwDeriv H [A] C :=
  LLwDeriv.cut (Γ := []) (Δ := []) h₁ h₂

private lemma llw_ldiv_mp {α : Type u} {H : Set (Sequent (ConstFreeFormula α))}
    {L₁ L₂ B C : ConstFreeFormula α}
    (h1 : LLwDeriv H [L₁] B) (h2 : LLwDeriv H [L₂] (.ldiv B C)) :
    LLwDeriv H [.mul L₁ L₂] C :=
  let hev : LLwDeriv H ([B] ++ [.ldiv B C] ++ []) C :=
    .ldivL (Γ := []) (Φ := [B]) (Δ := []) (.axId B) (.axId C)
  .mulL (Γ := []) (Δ := []) (LLwDeriv.cut (Γ := [L₁]) (Δ := []) h2
    (LLwDeriv.cut (Γ := []) (Δ := [.ldiv B C]) h1 hev))

end Helpers

/-! ### Canonical Model, Truth Lemma, and Countermodel -/

section Completeness

private noncomputable def canonModel {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) : RModel α G.V :=
  let _ : Nonempty G.V := G.nonempty
  RModel.ofAtomVal G.E G.isTrans_E
    (fun a => { p | p ∈ G.E ∧ LLwDeriv H [G.ℓ p.1 p.2] (.var a) })
    (fun _ _ h => h.1)

private lemma canonModel_univRel {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) :
    (canonModel G).univRel = G.E := by
  let _ : Nonempty G.V := G.nonempty
  exact RModel.ofAtomVal_univRel ..

private lemma canonModel_val_var {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) (a : α) :
    (canonModel G).val (.var a) = { p | p ∈ G.E ∧ LLwDeriv H [G.ℓ p.1 p.2] (.var a) } := by
  let _ : Nonempty G.V := G.nonempty
  exact RModel.ofAtomVal_val_var ..

private lemma truth_lemma {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) :
    ∀ (A : ConstFreeFormula α) (x y : G.V),
      (x, y) ∈ (canonModel G).val A ↔ (x, y) ∈ G.E ∧ LLwDeriv H [G.ℓ x y] A := by
  let M := canonModel G
  intro A
  induction A with
  | var a =>
    intro x y
    rw [canonModel_val_var]; rfl
  | inter B C ihB ihC =>
    intro x y
    rw [M.val_inter, Set.mem_inter_iff, ihB x y, ihC x y]
    refine ⟨fun ⟨⟨he, hdB⟩, ⟨_, hdC⟩⟩ => ⟨he, .interR hdB hdC⟩, fun ⟨he, hd⟩ => ?_⟩
    exact ⟨⟨he, llw_cut_single hd (.interL1 (Γ := []) (Δ := []) (.axId B))⟩,
      ⟨he, llw_cut_single hd (.interL2 (Γ := []) (Δ := []) (.axId C))⟩⟩
  | mul B C ihB ihC =>
    intro x z
    rw [M.val_mul, SetRel.mem_comp]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨hExy, hB⟩ := (ihB x y).mp hxy
      obtain ⟨hEyz, hC⟩ := (ihC y z).mp hyz
      refine ⟨G.isTrans_E.trans _ _ _ hExy hEyz, ?_⟩
      exact llw_cut_single (G.cdot1 hExy hEyz)
        (.mulL (Γ := []) (Δ := []) (.mulR (Φ := [G.ℓ x y]) (Δ := [G.ℓ y z]) hB hC))
    · rintro ⟨hExz, hBC⟩
      obtain ⟨y, hExy, hEyz, hLxy, hLyz⟩ := G.cdot2 hExz hBC
      refine ⟨y, (ihB x y).mpr ⟨hExy, ?_⟩, (ihC y z).mpr ⟨hEyz, ?_⟩⟩
      · rw [hLxy]; exact .axId B
      · rw [hLyz]; exact .axId C
  | ldiv B C ihB ihC =>
    intro y z
    rw [M.val_ldiv, relLdiv_def, canonModel_univRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hEyz, hfor⟩
      obtain ⟨x, hExy, hExz, hLxy, hLxz⟩ := G.witness_ldiv y z B hEyz
      have hx_in_B : (x, y) ∈ M.val B :=
        (ihB x y).mpr ⟨hExy, by rw [hLxy]; exact .axId B⟩
      obtain ⟨_, hC_xz⟩ := (ihC x z).mp (hfor x hx_in_B)
      rw [hLxz] at hC_xz
      refine ⟨hEyz, .ldivR (Φ := [G.ℓ y z]) (List.cons_ne_nil _ []) ?_⟩
      exact LLwDeriv.cut (Γ := []) (Δ := [])
        (.mulR (Φ := [B]) (Δ := [G.ℓ y z]) (.axId B) (.axId _)) hC_xz
    · rintro ⟨hEyz, hderiv⟩
      refine ⟨hEyz, fun x hxB => ?_⟩
      obtain ⟨hExy, hB⟩ := (ihB x y).mp hxB
      refine (ihC x z).mpr ⟨G.isTrans_E.trans _ _ _ hExy hEyz, ?_⟩
      have hmul := G.cdot1 hExy hEyz
      have hev : LLwDeriv H ([B] ++ [.ldiv B C] ++ []) C :=
        .ldivL (Γ := []) (Φ := [B]) (Δ := []) (.axId B) (.axId C)
      have h1 : LLwDeriv H [G.ℓ x y, .ldiv B C] C :=
        LLwDeriv.cut (Γ := []) (Δ := [.ldiv B C]) hB hev
      have h_pair : LLwDeriv H [G.ℓ x y, G.ℓ y z] C :=
        LLwDeriv.cut (Γ := [G.ℓ x y]) (Δ := []) hderiv h1
      exact llw_cut_single hmul (.mulL (Γ := []) (Δ := []) h_pair)
  | rdiv C B ihC ihB =>
    intro x y
    rw [M.val_rdiv, relRdiv_def, canonModel_univRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hExy, hfor⟩
      obtain ⟨z, hEyz, hExz, hLyz, hLxz⟩ := G.witness_rdiv x y B hExy
      have hz_in_B : (y, z) ∈ M.val B :=
        (ihB y z).mpr ⟨hEyz, by rw [hLyz]; exact .axId B⟩
      obtain ⟨_, hC_xz⟩ := (ihC x z).mp (hfor z hz_in_B)
      rw [hLxz] at hC_xz
      refine ⟨hExy, .rdivR (Φ := [G.ℓ x y]) (List.cons_ne_nil _ []) ?_⟩
      exact LLwDeriv.cut (Γ := []) (Δ := [])
        (.mulR (Φ := [G.ℓ x y]) (Δ := [B]) (.axId _) (.axId B)) hC_xz
    · rintro ⟨hExy, hderiv⟩
      refine ⟨hExy, fun z hzB => ?_⟩
      obtain ⟨hEyz, hB⟩ := (ihB y z).mp hzB
      refine (ihC x z).mpr ⟨G.isTrans_E.trans _ _ _ hExy hEyz, ?_⟩
      have hmul := G.cdot1 hExy hEyz
      have hev : LLwDeriv H ([] ++ [.rdiv C B, B] ++ []) C := by
        simpa using LLwDeriv.rdivL (H := H) (Γ := []) (Φ := [B]) (Δ := []) (.axId B) (.axId C)
      have h1 : LLwDeriv H [.rdiv C B, G.ℓ y z] C :=
        LLwDeriv.cut (Γ := [.rdiv C B]) (Δ := []) hB hev
      have h_pair : LLwDeriv H [G.ℓ x y, G.ℓ y z] C :=
        LLwDeriv.cut (Γ := []) (Δ := [G.ℓ y z]) hderiv h1
      exact llw_cut_single hmul (.mulL (Γ := []) (Δ := []) h_pair)

private lemma evalAntecedentSquare_mem_imp {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) :
    ∀ (Φ : List (ConstFreeFormula α)), Φ ≠ [] →
      ∀ {x y : G.V}, (x, y) ∈ evalAntecedentSquare (canonModel G).val Φ →
        (x, y) ∈ G.E ∧ ∀ {B : ConstFreeFormula α}, LLwDeriv H Φ B → LLwDeriv H [G.ℓ x y] B
  | [], hne, _, _, _ => absurd rfl hne
  | [A], _, x, y, hmem => by
    rw [evalAntecedentSquare_singleton] at hmem
    obtain ⟨hE, hA⟩ := (truth_lemma G A x y).mp hmem
    exact ⟨hE, fun hd => llw_cut_single hA hd⟩
  | A :: B :: Φ, _, x, y, hmem => by
    rw [evalAntecedentSquare_cons, SetRel.mem_comp] at hmem
    rcases hmem with ⟨z, hxz, hzy⟩
    obtain ⟨hExz, hA⟩ := (truth_lemma G A x z).mp hxz
    obtain ⟨hEzy, hRest⟩ := evalAntecedentSquare_mem_imp G (B :: Φ) (List.cons_ne_nil B Φ) hzy
    refine ⟨G.isTrans_E.trans _ _ _ hExz hEzy, fun {D} hd => ?_⟩
    have hd_imp : LLwDeriv H (B :: Φ) (.ldiv A D) :=
      .ldivR (Φ := B :: Φ) (List.cons_ne_nil B Φ) hd
    exact llw_cut_single (G.cdot1 hExz hEzy) (llw_ldiv_mp hA (hRest hd_imp))

private lemma drop_mem_evalAntecedent {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} {Φ₀ : List (ConstFreeFormula α)} {hne₀ : Φ₀ ≠ []}
    (G : LLwCanonGraph α H Φ₀ hne₀) :
    ∀ (k i : ℕ) (hi : i + k + 1 = Φ₀.length),
      (G.embed ⟨i, by omega⟩, G.embed ⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩) ∈
        evalAntecedentSquare (canonModel G).val (Φ₀.drop i)
  | 0, i, hi => by
    have hdrop : Φ₀.drop i = [Φ₀[i]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_iff.mpr (by omega)]
    have hstep : (G.embed ⟨i, by omega⟩, G.embed ⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩) ∈
        (canonModel G).val (Φ₀[i]) := by
      refine (truth_lemma G (Φ₀[i]) _ _).mpr ⟨G.embed_edge (by change i < Φ₀.length; omega), ?_⟩
      have hidx : (⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩ : Fin (Φ₀.length + 1)) =
          ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, G.embed_step_label ⟨i, by omega⟩]
      exact .axId _
    rw [hdrop, evalAntecedentSquare_singleton]
    exact hstep
  | k + 1, i, hi => by
    have hdrop : Φ₀.drop i = Φ₀[i] :: Φ₀.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have hrest := drop_mem_evalAntecedent G k (i + 1) (by omega)
    have hstep : (G.embed ⟨i, by omega⟩, G.embed ⟨i + 1, by omega⟩) ∈
        (canonModel G).val (Φ₀[i]) := by
      refine (truth_lemma G (Φ₀[i]) _ _).mpr
        ⟨G.embed_edge (Nat.lt_succ_self i), ?_⟩
      rw [G.embed_step_label ⟨i, by omega⟩]
      exact .axId _
    rw [hdrop, evalAntecedentSquare_cons, SetRel.mem_comp]
    exact ⟨G.embed ⟨i + 1, by omega⟩, hstep, hrest⟩

private lemma llw_countermodel {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} (hH : ∀ h ∈ H, h.antecedent ≠ [])
    {Φ₀ : List (ConstFreeFormula α)} (hne₀ : Φ₀ ≠ []) {B₀ : ConstFreeFormula α}
    (hnd : ¬ LLwDeriv H Φ₀ B₀) :
    ∃ (V : Type u) (M : RModel α V),
      (∀ h : H, M.SatisfiesSequent h.1 (hH h.1 h.2)) ∧ ¬ M.SatisfiesSequent ⟨Φ₀, B₀⟩ hne₀ := by
  obtain ⟨G⟩ := exists_llwCanonGraph Φ₀ hne₀ H
  let M : RModel α G.V := canonModel G
  refine ⟨G.V, M, ?_, ?_⟩
  · intro ⟨h, hh⟩
    rw [RModel.satisfiesSequent_iff_evalAntecedentSquare]
    intro ⟨x, y⟩ hmem
    obtain ⟨hE, hImp⟩ := evalAntecedentSquare_mem_imp G h.antecedent (hH h hh) hmem
    exact (truth_lemma G h.succedent x y).mpr ⟨hE, hImp (LLwDeriv.hyp hh)⟩
  · intro hsat
    rw [RModel.satisfiesSequent_iff_evalAntecedentSquare] at hsat
    have hlen : 0 < Φ₀.length := List.length_pos_iff_ne_nil.mpr hne₀
    have hmem : (G.embed ⟨0, Nat.zero_lt_succ Φ₀.length⟩,
        G.embed ⟨Φ₀.length, Nat.lt_succ_self Φ₀.length⟩) ∈
        evalAntecedentSquare M.val Φ₀ := by
      simpa using drop_mem_evalAntecedent G (Φ₀.length - 1) 0 (by omega)
    have hB₀ := (truth_lemma G B₀ _ _).mp (hsat hmem)
    exact hnd (G.embed_full_deriv hB₀.2)

private def comapEquivRModel {α : Type u} {W : Type u} {W' : Type w} (e : W' ≃ W)
    (M : RModel α W) : RModel α W' where
  nonempty := ⟨e.symm (Classical.choice M.nonempty)⟩
  univRel := { p | (e p.1, e p.2) ∈ M.univRel }
  isTrans_univRel := ⟨fun _ _ _ h1 h2 => M.isTrans_univRel.trans _ _ _ h1 h2⟩
  val A := { p | (e p.1, e p.2) ∈ M.val A }
  val_subset A _ h := M.val_subset A h
  val_mul A B := by
    ext ⟨x, z⟩
    simp only [SetRel.mem_comp, Set.mem_ofPred_eq, M.val_mul]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨e.symm y, by simpa using h1, by simpa using h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨e y, h1, h2⟩⟩
  val_ldiv A B := by
    ext ⟨y, z⟩
    simp only [relLdiv_def, Set.mem_ofPred_eq, M.val_ldiv]
    refine and_congr_right fun _ => ⟨fun h x hx => h (e x) hx, fun h x hx => ?_⟩
    simpa using h (e.symm x) (by simpa using hx)
  val_rdiv B A := by
    ext ⟨x, y⟩
    simp only [relRdiv_def, Set.mem_ofPred_eq, M.val_rdiv]
    refine and_congr_right fun _ => ⟨fun h z hz => h (e z) hz, fun h z hz => ?_⟩
    simpa using h (e.symm z) (by simpa using hz)
  val_inter A B := by
    ext ⟨x, y⟩; simp [M.val_inter]

private lemma comapEquiv_evalAntecedent {α : Type u} {W : Type u} {W' : Type w} (e : W' ≃ W)
    (M : RModel α W) :
    ∀ (Φ : List (ConstFreeFormula α)) (x y : W'),
      (x, y) ∈ evalAntecedentSquare (comapEquivRModel e M).val Φ ↔
        (e x, e y) ∈ evalAntecedentSquare M.val Φ
  | [], x, y => by simp [evalAntecedentSquare_nil, SetRel.id]
  | A :: Φ, x, y => by
    simp only [evalAntecedentSquare_cons, SetRel.mem_comp]
    constructor
    · rintro ⟨z, hxz, hzy⟩
      exact ⟨e z, hxz, (comapEquiv_evalAntecedent e M Φ z y).mp hzy⟩
    · rintro ⟨z, hxz, hzy⟩
      refine ⟨e.symm z, ?_, ?_⟩
      · simpa [comapEquivRModel] using hxz
      · exact (comapEquiv_evalAntecedent e M Φ (e.symm z) y).mpr (by simpa using hzy)

private lemma comapEquiv_satisfiesSequent_iff {α : Type u} {W : Type u} {W' : Type w}
    (e : W' ≃ W) (M : RModel α W) (s : Sequent (ConstFreeFormula α)) (hne : s.antecedent ≠ []) :
    (comapEquivRModel e M).SatisfiesSequent s hne ↔ M.SatisfiesSequent s hne := by
  simp only [RModel.satisfiesSequent_iff_evalAntecedentSquare, Set.subset_def, Prod.forall]
  constructor
  · intro h x y hmem
    have h' := h (e.symm x) (e.symm y)
      ((comapEquiv_evalAntecedent e M s.antecedent (e.symm x) (e.symm y)).mpr
        (by simpa using hmem))
    simpa [comapEquivRModel] using h'
  · intro h x y hmem
    exact h (e x) (e y) ((comapEquiv_evalAntecedent e M s.antecedent x y).mp hmem)

end Completeness

/-! ### Strong Completeness Theorems for $\mathbf{L}\wedge$ (Theorem 1.8) -/

/-- Strong completeness of $\mathbf{L}\wedge$ w.r.t. the class of all relativized R-models
(Andréka--Mikulás 1994, Theorem 1.8 `Th:AndrekaMikulas`). -/
theorem llw_isStronglyComplete (α : Type u) : LLwIsStronglyComplete α := by
  rw [llwIsStronglyComplete_iff]
  intro H hH s hs hsem
  by_contra hnd
  obtain ⟨V, M, hsatH, hnsat⟩ := llw_countermodel hH hs hnd
  exact hnsat (hsem V M hsatH)

/-- Strong completeness of $\mathbf{L}\wedge$ stated directly for arbitrary `RModel α W`
over `W : Type u`. -/
theorem llw_isStronglyComplete_univ {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} (hH : ∀ h ∈ H, h.antecedent ≠ [])
    {Φ : List (ConstFreeFormula α)} (hne : Φ ≠ []) {B : ConstFreeFormula α}
    (hsem : ∀ (W : Type u) (M : RModel α W),
      (∀ h : H, M.SatisfiesSequent h.1 (hH h.1 h.2)) → M.SatisfiesSequent ⟨Φ, B⟩ hne) :
    LLwDeriv H Φ B :=
  (llwIsStronglyComplete_iff α).mp (llw_isStronglyComplete α) H hH ⟨Φ, B⟩ hne hsem

/-- Universe-lifted strong completeness of $\mathbf{L}\wedge$ across `Type (max u w)`. -/
theorem llw_isStronglyComplete_ulift {α : Type u}
    {H : Set (Sequent (ConstFreeFormula α))} (hH : ∀ h ∈ H, h.antecedent ≠ [])
    {Φ : List (ConstFreeFormula α)} (hne : Φ ≠ []) {B : ConstFreeFormula α}
    (hsem : ∀ (W : Type (max u w)) (M : RModel α W),
      (∀ h : H, M.SatisfiesSequent h.1 (hH h.1 h.2)) → M.SatisfiesSequent ⟨Φ, B⟩ hne) :
    LLwDeriv H Φ B := by
  by_contra hnd
  obtain ⟨V, M, hsatH, hnsat⟩ := llw_countermodel hH hne hnd
  let M' := comapEquivRModel (Equiv.ulift.{w, u} : ULift.{w, u} V ≃ V) M
  have hsatH' : ∀ h : H, M'.SatisfiesSequent h.1 (hH h.1 h.2) := fun h =>
    (comapEquiv_satisfiesSequent_iff Equiv.ulift M h.1 (hH h.1 h.2)).mpr (hsatH h)
  have hnsat' : ¬ M'.SatisfiesSequent ⟨Φ, B⟩ hne := fun hs =>
    hnsat ((comapEquiv_satisfiesSequent_iff Equiv.ulift M ⟨Φ, B⟩ hne).mp hs)
  exact hnsat' (hsem (ULift.{w, u} V) M' hsatH')

/-- Equivalence between semantic entailment in all relativized R-models and derivability in
$\mathbf{L}\wedge$. -/
theorem llw_entails_iff_deriv {α : Type u}
    (H : Set (NonemptySequent (ConstFreeFormula α)))
    (s : NonemptySequent (ConstFreeFormula α)) :
    LLwSemanticallyEntails H s ↔ LLwDeriv (Subtype.val '' H) s.1.antecedent s.1.succedent :=
  ⟨fun h => llw_isStronglyComplete α H s h, fun hd => llw_isStronglySound α H s hd⟩

end Papers.arxiv_2210_00654
