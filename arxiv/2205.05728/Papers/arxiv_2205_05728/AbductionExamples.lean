module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05728.Abduction

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Worked Examples of Intuitionistic Abductive Synthesis (Section 3.3–3.4)

This module formalizes all five worked examples from Sections 3.3 and 3.4 (`main.tex:805-906`) of
Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis"*
(`arXiv:2205.05728`), together with the underlying semantic characterization for the implication
aggregator example and concrete unconditional instantiations on finite atom types:

- **Example 3 (`peirce`, `main.tex:805-820`)**: `weakestProtasis iprover .or true (some [p])` on
  Peirce's law `((p → q) → p) → p` returns `[p ∨ ¬p]`, while `cprover` returns `[true]`; we also
  record the Cslib equivalence between `Peirce`, `LEM`, and `CPL`.
- **Example 4 (`impl_aggr`, `main.tex:822-836`)**: general semantic substitution characterization
  showing that for `T = (a ← ((a ← (b ← d)) ∧ (b ← c)))` and any formula `H` not mentioning `a, b`,
  `IPL ⊢ H → T ↔ IPL ⊢ H → (d → c)`, yielding the exact unique weakest protasis `[d → c]`.
- **Example 5 (`contra_test`, `main.tex:837-850`)**: `weakestProtasis` on `p ∧ ¬p` returns `[]`
  for both `iprover` and `cprover`.
- **Example 6 (`here_and_there`, `main.tex:852-865`)**: on the Here-and-There axiom
  `f ∨ (f → g) ∨ ¬g`, `cprover` returns `[true]` and `iprover` returns `[f ∨ ¬f ∨ g ∨ ¬g]`.
- **Example 7 (`why_wet`, `main.tex:888-906`)**: `explainWith` yields the unique abductive
  explanation `[sprinkler ∧ ¬rained]` for both `iprover` and `cprover`.
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Private Kripke and Boolean Refutation Helpers -/

private theorem iprover_eq_true_of_kripke {Atom : Type u} [DecidableEq Atom]
    {F : ExtFormula Atom}
    (h : ∀ (M : KripkeModel.{u, u} Atom) (w : M.World), M.Forces w F.toProposition) :
    iprover F = true :=
  (iprover_eq_true_iff F).mpr ((derivableIn_ipl_iff_kripkeValid F.toProposition).mpr h)

private theorem iprover_eq_false_of_kripke {Atom : Type u} [DecidableEq Atom]
    {F : ExtFormula Atom} (M : KripkeModel.{u, 0} Atom) (w : M.World)
    (h : ¬M.Forces w F.toProposition) : iprover F = false := by
  rw [Bool.eq_false_iff]
  intro hp
  exact h (kripke_sound ((iprover_eq_true_iff F).mp hp) M w)

private theorem iprover_eq_false_of_bool {Atom : Type u} [DecidableEq Atom]
    {F : ExtFormula Atom} (val : Atom → Bool)
    (h : evalBool val F.toProposition = false) : iprover F = false := by
  rw [Bool.eq_false_iff]
  intro hp
  have hcpl : DerivableIn (ND₁ (CPL Atom)) F.toProposition :=
    derivableIn_weaken_ax ((iprover_eq_true_iff F).mp hp) (Set.empty_subset _)
  have ht := (isClassicalTautology_iff _).mp (bool_sound hcpl) val
  rw [h] at ht
  exact Bool.noConfusion ht

private theorem not_derivableIn_cpl_falsum {Atom : Type u} [DecidableEq Atom] :
    ¬DerivableIn (ND₁ (CPL Atom)) (Proposition.falsum : Proposition Atom) := by
  intro h
  have ht := (isClassicalTautology_iff _).mp
    ((derivableIn_cpl_iff_isClassicalTautology _).mp h) (fun _ ↦ false)
  simp at ht

/-- Two-world linear Kripke model `false ≤ true` with monotone valuations `v0 ⊆ v1`. -/
private abbrev chain2Model {Atom : Type u} (v0 v1 : Atom → Prop)
    (hmono : ∀ a, v0 a → v1 a) : KripkeModel.{u, 0} Atom where
  World := Bool
  le w₁ w₂ := w₁ = false ∨ w₂ = true
  le_refl w := by cases w <;> simp
  le_trans {w₁ w₂ w₃} h₁ h₂ := by
    cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all
  val w a := match w with | false => v0 a | true => v1 a
  val_mono {w₁ w₂ a} hle ha := by
    cases w₁ <;> cases w₂ <;> simp_all

private inductive World3 : Type where
  | w0
  | w1
  | w2

/-- Three-world linear Kripke model `w0 ≤ w1 ≤ w2` with monotone valuations `v0 ⊆ v1 ⊆ v2`. -/
private abbrev chain3Model {Atom : Type u} (v0 v1 v2 : Atom → Prop)
    (h01 : ∀ a, v0 a → v1 a) (h12 : ∀ a, v1 a → v2 a) : KripkeModel.{u, 0} Atom where
  World := World3
  le w₁ w₂ := match w₁, w₂ with
    | .w0, _ => True
    | .w1, .w1 | .w1, .w2 => True
    | .w2, .w2 => True
    | _, _ => False
  le_refl w := by cases w <;> trivial
  le_trans {w₁ w₂ w₃} h₁ h₂ := by cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all
  val w a := match w with | .w0 => v0 a | .w1 => v1 a | .w2 => v2 a
  val_mono {w₁ w₂ a} hle ha := by
    cases w₁ <;> cases w₂ <;> simp_all

/-! ### Example 3: Peirce's Law (`main.tex:805-820`) -/

/-- Peirce's law `((p → q) → p) → p` as an `ExtFormula` (`main.tex:809`). -/
@[expose] def peirceFormula {Atom : Type u} (p q : Atom) : ExtFormula Atom :=
  .imp (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)

/-- Example 3 (`peirce(cprover, Protasis)`, `main.tex:817-818`): Peirce's law is a classical
theorem, so `weakestProtasis cprover` returns `[true]`. -/
theorem example_peirce_cprover {Atom : Type u} [DecidableEq Atom] (p q : Atom) :
    weakestProtasis cprover .or true (some [p]) (peirceFormula p q) = [.verum] := by
  refine weakestProtasis_tautology_eq_verum isDeductiveProver_cprover (Or.inr (Or.inl rfl)) true
    (some [p]) not_derivableIn_cpl_falsum ?_
  rw [derivableIn_cpl_iff_isClassicalTautology, isClassicalTautology_iff]
  intro val
  simp only [peirceFormula, ExtFormula.toProposition_imp, ExtFormula.toProposition_atom,
    evalBool_imp, evalBool_atom]
  cases val p <;> cases val q <;> rfl

/-- Example 3 (`peirce(iprover, Protasis)`, `main.tex:815-816`): for distinct atoms `p ≠ q`,
the unique weakest disjunctive protasis over `[p]` making Peirce's law hold in `IPL` is
`p ∨ ¬p`. -/
theorem example_peirce_iprover {Atom : Type u} [DecidableEq Atom] {p q : Atom} (hpq : p ≠ q) :
    weakestProtasis iprover .or true (some [p]) (peirceFormula p q) =
      [.or (.atom p) (.neg (.atom p))] := by
  let lem : ExtFormula Atom := .or (.atom p) (.neg (.atom p))
  have hverF : iprover (.imp .verum (peirceFormula p q)) = false := by
    let M := chain2Model (fun _ ↦ False) (fun a ↦ a = p) (fun _ h ↦ False.elim h)
    refine iprover_eq_false_of_kripke M false ?_
    intro h
    have h2 : M.Forces false (peirceFormula p q).toProposition :=
      h false (Or.inl rfl) (M.forces_verum false)
    have h3 : M.Forces false (.imp (.imp (.atom p) (.atom q)) (.atom p)) := by
      intro v _ hv
      cases v with
      | false =>
        exfalso
        have hq : M.Forces true (.atom q) := hv true (Or.inr rfl) rfl
        exact hpq.symm hq
      | true => exact rfl
    exact h2 false (Or.inl rfl) h3
  have hnoVerum : .verum ∉ anyProtasis iprover .or true (some [p]) (peirceFormula p q) := by
    intro hmem
    have h := ((mem_anyProtasis_iff _ _ _ _ _ _).mp hmem).2.2
    rw [hverF] at h
    exact Bool.noConfusion h
  have hlemMem : lem ∈ anyProtasis iprover .or true (some [p]) (peirceFormula p q) := by
    rw [mem_anyProtasis_iff]
    refine ⟨?_, iprover_eq_false_of_bool (fun _ ↦ true) (by simp [lem]), ?_⟩
    · rw [mem_protasisCandidates_iff]
      exact ⟨[.atom p, .neg (.atom p)], by simp, by simp [lem]⟩
    · refine iprover_eq_true_of_kripke fun M _ v _ hlem u hvu hpeirce ↦ ?_
      rcases hlem with hpv | hnp
      · exact M.val_mono hvu hpv
      · refine hpeirce u (M.le_refl u) fun t hut hpt ↦ ?_
        exact False.elim (hnp t (M.le_trans hvu hut) hpt)
  have hmemCases : ∀ X ∈ anyProtasis iprover .or true (some [p]) (peirceFormula p q),
      X = .atom p ∨ X = .neg (.atom p) ∨ X = lem := by
    intro X hX
    have hcand := ((mem_anyProtasis_iff _ _ _ _ _ _).mp hX).1
    have hXnotVerum : X ≠ .verum := fun h ↦ hnoVerum (h ▸ hX)
    rw [mem_protasisCandidates_iff] at hcand
    simp only [abduciblesOf_some, markHypos_cons_true, markHypos_nil, joinWith_or,
      List.mem_singleton] at hcand
    obtain ⟨ys, hsub, rfl⟩ := hcand
    cases hsub with
    | cons _ h1 =>
      cases h1 with
      | cons _ h2 => cases h2; exact absurd rfl hXnotVerum
      | cons_cons _ h2 => cases h2; exact Or.inr (Or.inl rfl)
    | cons_cons _ h1 =>
      cases h1 with
      | cons _ h2 => cases h2; exact Or.inl rfl
      | cons_cons _ h2 => cases h2; exact Or.inr (Or.inr rfl)
  refine weakestProtasis_eq_singleton hnoVerum hlemMem ?_ ?_
  · intro X hX
    rcases hmemCases X hX with rfl | rfl | rfl
    · exact iprover_eq_true_of_kripke fun _ _ _ _ hpv ↦ Or.inl hpv
    · exact iprover_eq_true_of_kripke fun _ _ _ _ hnp ↦ Or.inr hnp
    · exact iprover_eq_true_of_kripke fun _ _ _ _ h ↦ h
  · intro X hX hne
    rcases hmemCases X hX with rfl | rfl | rfl
    · exact iprover_eq_false_of_bool (fun _ ↦ false) (by simp)
    · exact iprover_eq_false_of_bool (fun _ ↦ true) (by simp)
    · exact absurd rfl hne

/-- Unconditional ground witness for Example 3 on `Fin 2`. -/
theorem example_peirce_iprover_fin2 :
    weakestProtasis iprover .or true (some [(0 : Fin 2)]) (peirceFormula 0 1) =
      [.or (.atom 0) (.neg (.atom 0))] :=
  example_peirce_iprover (by decide)

/-- Connection to Cslib (`main.tex:806, 820`): adding either Peirce's law (`Peirce`) or the law of
excluded middle (`LEM`) to `IPL` yields a classical propositional theory deriving the exact same
theorems as `CPL`. -/
theorem ipl_peirce_iff_ipl_lem_iff_cpl {Atom : Type u} [DecidableEq Atom] (φ : Proposition Atom) :
    (DerivableIn (ND₁ (Peirce Atom)) φ ↔ DerivableIn (ND₁ (CPL Atom)) φ) ∧
    (DerivableIn (ND₁ (LEM Atom)) φ ↔ DerivableIn (ND₁ (CPL Atom)) φ) := by
  have hmono : ∀ {T₁ T₂ : Set (Proposition Atom)},
      (∀ ψ ∈ T₁, DerivableIn (ND₁ T₂) ψ) →
      DerivableIn (ND₁ T₁) φ → DerivableIn (ND₁ T₂) φ := by
    intro T₁ T₂ hax hφ
    obtain ⟨Γ, hΓ, hsub⟩ := derivableIn_nd₁_iff_exists.mp hφ
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    have hΓ' : DerivableIn (ND T₂) ((∅ ∪ Γ) ⊢ φ) := by
      simpa using derivableIn_weaken_ax hΓ (Set.empty_subset T₂)
    exact derivableIn_cut_away (fun A hA ↦ (derivableIn_nd₁_iff_derivableIn_nd_empty).mp
      (hax A (hsub hA))) hΓ'
  constructor
  · constructor
    · refine hmono fun ψ hψ ↦ ?_
      rcases hψ with ⟨A, B, rfl⟩
      exact ⟨peirce (T := CPL Atom) A B⟩
    · refine hmono fun ψ hψ ↦ ?_
      rcases hψ with ⟨A, rfl⟩
      exact ⟨IsClassical.derivationDNE (S := ND₁ (Peirce Atom)) A⟩
  · constructor
    · refine hmono fun ψ hψ ↦ ?_
      rcases hψ with ⟨A, rfl⟩
      exact ⟨lem (T := CPL Atom) A⟩
    · refine hmono fun ψ hψ ↦ ?_
      rcases hψ with ⟨A, rfl⟩
      exact ⟨IsClassical.derivationDNE (S := ND₁ (LEM Atom)) A⟩

/-! ### Example 4: Implication Aggregator / Horn Clause Synthesis (`main.tex:822-836`) -/

/-- Formula `T = (a ← ((a ← (b ← d)) ∧ (b ← c)))` of Example 4 (`main.tex:826`). -/
@[expose] def implAggrFormula {Atom : Type u} (a b c d : Atom) : ExtFormula Atom :=
  .revImp (.atom a)
    (.and (.revImp (.atom a) (.revImp (.atom b) (.atom d))) (.revImp (.atom b) (.atom c)))

/-- General semantic characterization of Example 4 (`main.tex:822-836`): for pairwise distinct
atoms `a, b, c, d` and any formula `H` not mentioning `a` or `b`, `H → T` is an intuitionistic
theorem if and only if `H → (d → c)` is an intuitionistic theorem. -/
theorem implAggr_imp_iff {Atom : Type u} [DecidableEq Atom] {a b c d : Atom}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {H : Proposition Atom} (haH : a ∉ propAtoms H) (hbH : b ∉ propAtoms H) :
    DerivableIn (ND₁ (IPL Atom)) (Proposition.imp H (implAggrFormula a b c d).toProposition) ↔
      DerivableIn (ND₁ (IPL Atom)) (Proposition.imp H (Proposition.imp (.atom d) (.atom c))) := by
  rw [derivableIn_ipl_iff_kripkeValid, derivableIn_ipl_iff_kripkeValid]
  constructor
  · intro hT M _ v _ hHv
    let M' : KripkeModel.{u, u} Atom :=
      { World := M.World
        le := M.le
        le_refl := M.le_refl
        le_trans := M.le_trans
        val := fun u x ↦
          if x = b then M.val u c
          else if x = a then M.Forces u (Proposition.imp (.atom d) (.atom c))
          else M.val u x
        val_mono := fun {u₁ u₂ x} hu hx ↦ by
          by_cases hxb : x = b
          · simp only [hxb, ↓reduceIte] at hx ⊢
            exact M.val_mono hu hx
          · by_cases hxa : x = a
            · simp only [hxa, hab, ↓reduceIte] at hx ⊢
              exact M.forces_mono hu hx
            · simp only [hxb, hxa, ↓reduceIte] at hx ⊢
              exact M.val_mono hu hx }
    have hcongr : ∀ (φ : Proposition Atom) (u : M.World),
        a ∉ propAtoms φ → b ∉ propAtoms φ → (M.Forces u φ ↔ M'.Forces u φ) := by
      intro φ
      induction φ with
      | atom x =>
        intro u hxa hxb
        have hxa' : x ≠ a := fun h ↦ hxa (by simp [h])
        have hxb' : x ≠ b := fun h ↦ hxb (by simp [h])
        simp [M', hxb', hxa']
      | falsum => intro _ _ _; rfl
      | and A B ihA ihB =>
        intro u ha' hb'
        simp only [propAtoms_and, Finset.mem_union, not_or] at ha' hb'
        exact and_congr (ihA u ha'.1 hb'.1) (ihB u ha'.2 hb'.2)
      | or A B ihA ihB =>
        intro u ha' hb'
        simp only [propAtoms_or, Finset.mem_union, not_or] at ha' hb'
        exact or_congr (ihA u ha'.1 hb'.1) (ihB u ha'.2 hb'.2)
      | imp A B ihA ihB =>
        intro u ha' hb'
        simp only [propAtoms_imp, Finset.mem_union, not_or] at ha' hb'
        constructor
        · intro h t hut hAt
          exact (ihB t ha'.2 hb'.2).mp (h t hut ((ihA t ha'.1 hb'.1).mpr hAt))
        · intro h t hut hAt
          exact (ihB t ha'.2 hb'.2).mpr (h t hut ((ihA t ha'.1 hb'.1).mp hAt))
    have hH' : M'.Forces v H := (hcongr H v haH hbH).mp hHv
    have hTv : M'.Forces v (implAggrFormula a b c d).toProposition :=
      hT M' v v (M.le_refl v) hH'
    have hprem1 : M'.Forces v (.imp (.imp (.atom d) (.atom b)) (.atom a)) := by
      intro u _ hdb
      change M'.val u a
      simp only [M', hab, ↓reduceIte]
      intro t hut hdt
      have hdt' : M'.Forces t (.atom d) := by
        change M'.val t d
        simp only [M', hbd.symm, had.symm, ↓reduceIte]
        exact hdt
      have hbt' : M'.Forces t (.atom b) := hdb t hut hdt'
      simpa [M'] using hbt'
    have hprem2 : M'.Forces v (.imp (.atom c) (.atom b)) := by
      intro u _ hcu
      change M'.val u b
      simp only [M', ↓reduceIte]
      simpa [M', hbc.symm, hac.symm] using hcu
    have ha' : M'.Forces v (.atom a) := hTv v (M.le_refl v) ⟨hprem1, hprem2⟩
    simpa [M', hab] using ha'
  · intro hdc M w v hle hHv u hvu ⟨h1, h2⟩
    have hdc_u : M.Forces u (Proposition.imp (.atom d) (.atom c)) :=
      M.forces_mono hvu (hdc M w v hle hHv)
    refine h1 u (M.le_refl u) fun t hut hdt ↦ ?_
    exact h2 t hut (hdc_u t hut hdt)

/-- Example 4 (`impl_aggr(H)`, `main.tex:825-834`): for pairwise distinct atoms `a, b, c, d`,
the unique weakest implication-aggregated protasis over `[c, d]` making `T` provable in `IPL` is
`d → c`. -/
theorem example_impl_aggr {Atom : Type u} [DecidableEq Atom] {a b c d : Atom}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    weakestProtasis iprover .imp true (some [c, d]) (implAggrFormula a b c d) =
      [.imp (.atom d) (.atom c)] := by
  let T := implAggrFormula a b c d
  let dc : ExtFormula Atom := .imp (.atom d) (.atom c)
  change weakestProtasis iprover .imp true (some [c, d]) T = [dc]
  have hiff : ∀ H : ExtFormula Atom, a ∉ propAtoms H.toProposition →
      b ∉ propAtoms H.toProposition → (iprover (.imp H T) = true ↔ iprover (.imp H dc) = true) := by
    intro H haH hbH
    simp only [iprover_eq_true_iff, ExtFormula.toProposition_imp]
    exact implAggr_imp_iff hab hac had hbc hbd haH hbH
  let valFT : Atom → Bool := fun x ↦ decide (x = d)
  have hdc_valFT : evalBool valFT dc.toProposition = false := by
    simp [dc, valFT, hcd]
  have hrefuteBool : ∀ {H : ExtFormula Atom}, iprover (.imp H dc) = true →
      evalBool valFT H.toProposition = true → False := by
    intro H hp hH
    have hcpl : DerivableIn (ND₁ (CPL Atom)) (ExtFormula.imp H dc).toProposition :=
      derivableIn_weaken_ax ((iprover_eq_true_iff _).mp hp) (Set.empty_subset _)
    have h := (isClassicalTautology_iff _).mp (bool_sound hcpl) valFT
    simp only [ExtFormula.toProposition_imp, evalBool_imp, hH, hdc_valFT] at h
    exact Bool.noConfusion h
  let M2 := chain2Model (fun x ↦ x = d) (fun x ↦ x = c ∨ x = d) (fun _ h ↦ Or.inr h)
  have hrefuteM2 : ∀ {H : ExtFormula Atom}, iprover (.imp H dc) = true →
      M2.Forces false H.toProposition → False := by
    intro H hp hH
    have hd := kripke_sound ((iprover_eq_true_iff _).mp hp) M2 false false (Or.inl rfl) hH
    exact hcd (hd false (Or.inl rfl) rfl)
  have hlitsEq : markHypos true (abduciblesOf T (some [c, d])) =
      [.atom c, .neg (.atom c), .atom d, .neg (.atom d)] := rfl
  have hdcMem : dc ∈ anyProtasis iprover .imp true (some [c, d]) T := by
    rw [mem_anyProtasis_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_protasisCandidates_iff, hlitsEq]
      refine ⟨[.atom c, .atom d], ?_, by simp [dc]⟩
      exact List.Sublist.cons_cons _ (List.Sublist.cons _
        (List.Sublist.cons_cons _ (List.nil_sublist _)))
    · exact iprover_eq_false_of_bool (fun _ ↦ true) (by simp [dc])
    · rw [hiff dc (by simp [dc, hac, had]) (by simp [dc, hbc, hbd])]
      exact iprover_eq_true_of_kripke fun _ _ _ _ h ↦ h
  have hallImplDC : ∀ H ∈ anyProtasis iprover .imp true (some [c, d]) T,
      iprover (.imp H dc) = true := by
    intro H hH
    rw [mem_anyProtasis_iff] at hH
    obtain ⟨hcand, _, himp⟩ := hH
    have hsub : ∀ x ∈ propAtoms H.toProposition, x = c ∨ x = d := by
      rw [mem_protasisCandidates_iff, hlitsEq] at hcand
      obtain ⟨ys, hys, hjoin⟩ := hcand
      have hylits : ∀ φ ∈ ys, ∀ x ∈ propAtoms φ.toProposition, x = c ∨ x = d := by
        intro φ hφ x hx
        have hmem := hys.subset hφ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact Or.inl (by simpa using hx)
        · exact Or.inl (by simpa using hx)
        · exact Or.inr (by simpa using hx)
        · exact Or.inr (by simpa using hx)
      simp only [joinWith_imp, List.mem_map] at hjoin
      obtain ⟨⟨hd, tl⟩, hsel, rfl⟩ := hjoin
      have hall : ∀ φ ∈ tl ++ [hd], ∀ x ∈ propAtoms φ.toProposition, x = c ∨ x = d := by
        intro φ hφ
        have hφ' : φ ∈ ys := by
          simp only [List.mem_append, List.mem_singleton] at hφ
          rcases hφ with h1 | rfl
          · exact (mem_listSelect_mem hsel).2 φ h1
          · exact (mem_listSelect_mem hsel).1
        exact hylits φ hφ'
      clear hsel hylits hys
      generalize tl ++ [hd] = zs at hall ⊢
      induction zs with
      | nil => simp
      | cons φ rest ih =>
        cases rest with
        | nil => exact hall φ List.mem_cons_self
        | cons ψ rs =>
          intro x hx
          simp only [joinWithOp_cons_cons, AggregatorOp.apply_imp, ExtFormula.toProposition_imp,
            propAtoms_imp, Finset.mem_union] at hx
          rcases hx with h1 | h2
          · exact hall φ List.mem_cons_self x h1
          · exact ih (fun f hf ↦ hall f (List.mem_cons_of_mem _ hf)) x h2
    have haH : a ∉ propAtoms H.toProposition := fun h ↦ by
      rcases hsub a h with rfl | rfl
      · exact hac rfl
      · exact had rfl
    have hbH : b ∉ propAtoms H.toProposition := fun h ↦ by
      rcases hsub b h with rfl | rfl
      · exact hbc rfl
      · exact hbd rfl
    exact (hiff H haH hbH).mp himp
  let lc : ExtFormula Atom := .atom c
  let lnc : ExtFormula Atom := .neg (.atom c)
  let ld : ExtFormula Atom := .atom d
  let lnd : ExtFormula Atom := .neg (.atom d)
  have hcandList : (subsetsByLength (markHypos true (abduciblesOf T (some [c, d])))).flatMap
      (joinWith .imp) =
      [ lc, lnc, ld, lnd,
        .imp lnc lc, .imp lc lnc,
        .imp ld lc, .imp lc ld,
        .imp lnd lc, .imp lc lnd,
        .imp ld lnc, .imp lnc ld,
        .imp lnd lnc, .imp lnc lnd,
        .imp lnd ld, .imp ld lnd,
        .imp lnc (.imp ld lc), .imp lc (.imp ld lnc), .imp lc (.imp lnc ld),
        .imp lnc (.imp lnd lc), .imp lc (.imp lnd lnc), .imp lc (.imp lnc lnd),
        .imp ld (.imp lnd lc), .imp lc (.imp lnd ld), .imp lc (.imp ld lnd),
        .imp ld (.imp lnd lnc), .imp lnc (.imp lnd ld), .imp lnc (.imp ld lnd),
        .imp lnc (.imp ld (.imp lnd lc)), .imp lc (.imp ld (.imp lnd lnc)),
        .imp lc (.imp lnc (.imp lnd ld)), .imp lc (.imp lnc (.imp ld lnd)) ] := rfl
  have hstrict : ∀ H ∈ anyProtasis iprover .imp true (some [c, d]) T,
      H ≠ dc → iprover (.imp dc H) = false := by
    intro H hH hne
    have hdcH : iprover (.imp H dc) = true := hallImplDC H hH
    rw [mem_anyProtasis_iff] at hH
    obtain ⟨hcand, _, _⟩ := hH
    have hmem : H ∈ (subsetsByLength (markHypos true (abduciblesOf T (some [c, d])))).flatMap
        (joinWith .imp) := List.mem_eraseDups.mp hcand
    rw [hcandList] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact iprover_eq_false_of_bool (fun _ ↦ false) (by simp [dc, lc])
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [ld, valFT]))
    · exact iprover_eq_false_of_bool (fun _ ↦ true) (by simp [dc, lnd])
    · exact False.elim (hrefuteM2 hdcH
        (fun _ _ hnc ↦ False.elim (hnc true (Or.inr rfl) (Or.inl rfl))))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, valFT, hcd]))
    · exact absurd rfl hne
    · exact False.elim (hrefuteBool hdcH (by simp [lc, ld, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, ld, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, ld, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteM2 hdcH
        (fun _ _ hnc ↦ False.elim (hnc true (Or.inr rfl) (Or.inl rfl))))
    · exact False.elim (hrefuteBool hdcH (by simp [ld, lnd, valFT]))
    · exact iprover_eq_false_of_bool (fun _ ↦ true) (by simp [dc, ld, lnd])
    · exact False.elim (hrefuteM2 hdcH
        (fun _ _ hnc ↦ False.elim (hnc true (Or.inr rfl) (Or.inl rfl))))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lnc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteM2 hdcH
        (fun _ _ hnc ↦ False.elim (hnc true (Or.inr rfl) (Or.inl rfl))))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, lnd, valFT, hcd]))
    · exact False.elim (hrefuteBool hdcH (by simp [lc, lnc, ld, lnd, valFT, hcd]))
  have hnoVerum : .verum ∉ anyProtasis iprover .imp true (some [c, d]) T := fun hmem ↦
    hrefuteBool (hallImplDC .verum hmem) (evalBool_verum valFT)
  exact weakestProtasis_eq_singleton hnoVerum hdcMem hallImplDC hstrict

/-- Unconditional ground witness for Example 4 on `Fin 4`. -/
theorem example_impl_aggr_fin4 :
    weakestProtasis iprover .imp true (some [(2 : Fin 4), 3]) (implAggrFormula 0 1 2 3) =
      [.imp (.atom 3) (.atom 2)] :=
  example_impl_aggr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Example 5: Contradiction (`main.tex:837-850`) -/

/-- Example 5 (`contra_test`, `main.tex:837-850`): no consistent protasis can imply `p ∧ ¬p`,
under either `iprover` or `cprover`. -/
theorem example_contra_test {Atom : Type u} [DecidableEq Atom] (p : Atom)
    (abducibles : Option (List Atom)) :
    weakestProtasis iprover .and true abducibles (.and (.atom p) (.neg (.atom p))) = [] ∧
    weakestProtasis cprover .and true abducibles (.and (.atom p) (.neg (.atom p))) = [] := by
  have hcontraIPL : DerivableIn (ND₁ (IPL Atom))
      (Proposition.imp (ExtFormula.and (.atom p) (.neg (.atom p))).toProposition .falsum) := by
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    apply deriv_imp_intro
    exact deriv_imp_elim (deriv_and_elim₂ (deriv_ass (Finset.mem_insert_self _ _)))
      (deriv_and_elim₁ (deriv_ass (Finset.mem_insert_self _ _)))
  have hcontraCPL : DerivableIn (ND₁ (CPL Atom))
      (Proposition.imp (ExtFormula.and (.atom p) (.neg (.atom p))).toProposition .falsum) := by
    rw [derivableIn_cpl_iff_isClassicalTautology, isClassicalTautology_iff]
    intro val
    simp
  exact ⟨(anyProtasis_eq_nil_of_contradiction isDeductiveProver_iprover .and true abducibles
      hcontraIPL).2,
    (anyProtasis_eq_nil_of_contradiction isDeductiveProver_cprover .and true abducibles
      hcontraCPL).2⟩

/-! ### Example 6: Logic of Here-and-There (`main.tex:852-865`) -/

/-- The Here-and-There axiom `f ∨ (f → g) ∨ ¬g` as an `ExtFormula` (`main.tex:854`). -/
@[expose] def htFormula {Atom : Type u} (f g : Atom) : ExtFormula Atom :=
  .or (.atom f) (.or (.imp (.atom f) (.atom g)) (.neg (.atom g)))

/-- Example 6 (`cprover`, `main.tex:857-858`): the Here-and-There axiom is a classical tautology,
so `weakestProtasis cprover` returns `[true]`. -/
theorem example_here_and_there_cprover {Atom : Type u} [DecidableEq Atom] (f g : Atom) :
    weakestProtasis cprover .or true none (htFormula f g) = [.verum] := by
  refine weakestProtasis_tautology_eq_verum isDeductiveProver_cprover (Or.inr (Or.inl rfl)) true
    none not_derivableIn_cpl_falsum ?_
  rw [derivableIn_cpl_iff_isClassicalTautology, isClassicalTautology_iff]
  intro val
  simp only [htFormula, ExtFormula.toProposition_or, ExtFormula.toProposition_imp,
    ExtFormula.toProposition_neg, ExtFormula.toProposition_atom, evalBool_or, evalBool_imp,
    evalBool_atom]
  cases val f <;> cases val g <;> rfl

/-- Example 6 (`iprover`, `main.tex:862-863`): for distinct atoms `f ≠ g`, the unique weakest
disjunctive protasis making the Here-and-There axiom provable in `IPL` is `f ∨ ¬f ∨ g ∨ ¬g`. -/
theorem example_here_and_there_iprover {Atom : Type u} [DecidableEq Atom]
    {f g : Atom} (hfg : f ≠ g) :
    weakestProtasis iprover .or true none (htFormula f g) =
      [.or (.atom f) (.or (.neg (.atom f)) (.or (.atom g) (.neg (.atom g))))] := by
  let W : ExtFormula Atom :=
    .or (.atom f) (.or (.neg (.atom f)) (.or (.atom g) (.neg (.atom g))))
  let lits : List (ExtFormula Atom) := [.atom f, .neg (.atom f), .atom g, .neg (.atom g)]
  have hatoms : (htFormula f g).atoms = [f, g] := by
    have hraw : (htFormula f g).atomsRaw = [f, f, g, g] := rfl
    rw [ExtFormula.atoms_eq_eraseDups, hraw, List.eraseDups_cons]
    simp [hfg.symm, List.eraseDups_cons]
  have habd : abduciblesOf (htFormula f g) none = [f, g] := hatoms
  have hjoinOr_forces_iff : ∀ (M : KripkeModel.{u, u} Atom) (w : M.World)
      (ys : List (ExtFormula Atom)), ys ≠ [] →
      (M.Forces w (joinWithOp .or ys).toProposition ↔
        ∃ φ ∈ ys, M.Forces w φ.toProposition) := by
    intro M w ys hne
    induction ys with
    | nil => exact absurd rfl hne
    | cons φ rs ih =>
      cases rs with
      | nil => simp
      | cons ψ ts =>
        simp only [joinWithOp_cons_cons, AggregatorOp.apply_or, ExtFormula.toProposition_or,
          KripkeModel.forces_or_iff, ih (List.cons_ne_nil _ _), List.mem_cons, exists_eq_or_imp]
  have hjoinOr_forces_iff0 : ∀ (M : KripkeModel.{u, 0} Atom) (w : M.World)
      (ys : List (ExtFormula Atom)), ys ≠ [] →
      (M.Forces w (joinWithOp .or ys).toProposition ↔
        ∃ φ ∈ ys, M.Forces w φ.toProposition) := by
    intro M w ys hne
    induction ys with
    | nil => exact absurd rfl hne
    | cons φ rs ih =>
      cases rs with
      | nil => simp
      | cons ψ ts =>
        simp only [joinWithOp_cons_cons, AggregatorOp.apply_or, ExtFormula.toProposition_or,
          KripkeModel.forces_or_iff, ih (List.cons_ne_nil _ _), List.mem_cons, exists_eq_or_imp]
  have hlit_imp_ht : ∀ (M : KripkeModel.{u, u} Atom) (w : M.World) (φ : ExtFormula Atom),
      φ ∈ lits → M.Forces w φ.toProposition → M.Forces w (htFormula f g).toProposition := by
    intro M w φ hφ hfw
    simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact Or.inl hfw
    · exact Or.inr (Or.inl fun v hle hfv ↦ False.elim (hfw v hle hfv))
    · exact Or.inr (Or.inl fun v hle _ ↦ M.val_mono hle hfw)
    · exact Or.inr (Or.inr hfw)
  have hW_mem_any : W ∈ anyProtasis iprover .or true none (htFormula f g) := by
    rw [mem_anyProtasis_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_protasisCandidates_iff, habd]
      exact ⟨lits, by simp [lits], by simp [lits, W]⟩
    · exact iprover_eq_false_of_bool (fun _ ↦ true) (by simp [W])
    · refine iprover_eq_true_of_kripke fun M _ v _ hWv ↦ ?_
      have hW_eq : W = joinWithOp .or lits := rfl
      rw [hW_eq, hjoinOr_forces_iff M v lits (List.cons_ne_nil _ _)] at hWv
      obtain ⟨φ, hφ, hφv⟩ := hWv
      exact hlit_imp_ht M v φ hφ hφv
  have hverum_not_any : .verum ∉ anyProtasis iprover .or true none (htFormula f g) := by
    intro hmem
    rw [mem_anyProtasis_iff] at hmem
    let M3 := chain3Model (fun _ ↦ False) (fun x ↦ x = f) (fun x ↦ x = f ∨ x = g)
      (fun _ h ↦ False.elim h) (fun _ h ↦ Or.inl h)
    have hF : iprover (.imp .verum (htFormula f g)) = false := by
      refine iprover_eq_false_of_kripke M3 .w0 ?_
      intro h
      have hht := h .w0 trivial (M3.forces_verum .w0)
      rcases hht with hf0 | hfg0 | hng0
      · exact hf0
      · have hg1 : M3.Forces .w1 (.atom g) := hfg0 .w1 trivial rfl
        exact hfg.symm hg1
      · exact hng0 .w2 trivial (Or.inr rfl)
    rw [hmem.2.2] at hF
    exact Bool.noConfusion hF
  have hall_imp_W : ∀ X ∈ anyProtasis iprover .or true none (htFormula f g),
      iprover (.imp X W) = true ∧ (X ≠ W → iprover (.imp W X) = false) := by
    intro X hX
    have hXnotVerum : X ≠ .verum := fun h ↦ hverum_not_any (h ▸ hX)
    rw [mem_anyProtasis_iff] at hX
    obtain ⟨hcand, _, _⟩ := hX
    rw [mem_protasisCandidates_iff, habd] at hcand
    simp only [markHypos_cons_true, markHypos_nil, joinWith_or, List.mem_singleton] at hcand
    obtain ⟨ys, hys, rfl⟩ := hcand
    have hys_sub : ys.Sublist lits := by simpa [lits] using hys
    have hys_ne : ys ≠ [] := by
      intro h; subst h; exact hXnotVerum rfl
    refine ⟨?_, ?_⟩
    · refine iprover_eq_true_of_kripke fun M _ v _ hXv ↦ ?_
      rw [hjoinOr_forces_iff M v ys hys_ne] at hXv
      obtain ⟨φ, hφ, hφv⟩ := hXv
      have hW_eq : W = joinWithOp .or lits := rfl
      rw [hW_eq, hjoinOr_forces_iff M v lits (List.cons_ne_nil _ _)]
      exact ⟨φ, hys_sub.subset hφ, hφv⟩
    · intro hne
      have hmissing : ∃ lit ∈ lits, lit ∉ ys := by
        by_contra hall
        push Not at hall
        have hnd : lits.Nodup := by simp [lits, hfg]
        have hnd' : ys.Nodup := List.Nodup.sublist hys_sub hnd
        have hsubf : lits.toFinset ⊆ ys.toFinset := fun z hz ↦
          List.mem_toFinset.mpr (hall z (List.mem_toFinset.mp hz))
        have hcard := Finset.card_le_card hsubf
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd'] at hcard
        have heq : ys = lits := hys_sub.eq_of_length (Nat.le_antisymm hys_sub.length_le hcard)
        exact hne (by rw [heq]; rfl)
      obtain ⟨lit, hlit_in, hlit_out⟩ := hmissing
      simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hlit_in
      rcases hlit_in with rfl | rfl | rfl | rfl
      · let M := chain2Model (fun x ↦ x = f) (fun x ↦ x = f ∨ x = g) (fun _ h ↦ Or.inl h)
        refine iprover_eq_false_of_kripke M false fun h ↦ ?_
        have hX0 := h false (Or.inl rfl) (Or.inl rfl)
        rw [hjoinOr_forces_iff0 M false ys hys_ne] at hX0
        obtain ⟨φ, hφ, hφ0⟩ := hX0
        have hmem := hys_sub.subset hφ
        simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hlit_out hφ
        · exact hφ0 false (Or.inl rfl) rfl
        · exact hfg.symm hφ0
        · exact hφ0 true (Or.inr rfl) (Or.inr rfl)
      · let M := chain2Model (fun _ ↦ False) (fun x ↦ x = g) (fun _ h ↦ False.elim h)
        refine iprover_eq_false_of_kripke M false fun h ↦ ?_
        have hnf : M.Forces false (.neg (.atom f)) := fun v _ hfv ↦ by
          cases v with
          | false => exact hfv
          | true => exact hfg hfv
        have hX0 := h false (Or.inl rfl) (Or.inr (Or.inl hnf))
        rw [hjoinOr_forces_iff0 M false ys hys_ne] at hX0
        obtain ⟨φ, hφ, hφ0⟩ := hX0
        have hmem := hys_sub.subset hφ
        simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hφ0
        · exact hlit_out hφ
        · exact hφ0
        · exact hφ0 true (Or.inr rfl) rfl
      · let M := chain2Model (fun x ↦ x = g) (fun x ↦ x = f ∨ x = g) (fun _ h ↦ Or.inr h)
        refine iprover_eq_false_of_kripke M false fun h ↦ ?_
        have hX0 := h false (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
        rw [hjoinOr_forces_iff0 M false ys hys_ne] at hX0
        obtain ⟨φ, hφ, hφ0⟩ := hX0
        have hmem := hys_sub.subset hφ
        simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hfg hφ0
        · exact hφ0 true (Or.inr rfl) (Or.inl rfl)
        · exact hlit_out hφ
        · exact hφ0 false (Or.inl rfl) rfl
      · let M := chain2Model (fun _ ↦ False) (fun x ↦ x = f) (fun _ h ↦ False.elim h)
        refine iprover_eq_false_of_kripke M false fun h ↦ ?_
        have hng : M.Forces false (.neg (.atom g)) := fun v _ hgv ↦ by
          cases v with
          | false => exact hgv
          | true => exact hfg.symm hgv
        have hX0 := h false (Or.inl rfl) (Or.inr (Or.inr (Or.inr hng)))
        rw [hjoinOr_forces_iff0 M false ys hys_ne] at hX0
        obtain ⟨φ, hφ, hφ0⟩ := hX0
        have hmem := hys_sub.subset hφ
        simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hφ0
        · exact hφ0 true (Or.inr rfl) rfl
        · exact hφ0
        · exact hlit_out hφ
  exact weakestProtasis_eq_singleton hverum_not_any hW_mem_any
    (fun X hX ↦ (hall_imp_W X hX).1) (fun X hX hne ↦ (hall_imp_W X hX).2 hne)

/-- Unconditional ground witness for Example 6 on `Fin 2`. -/
theorem example_here_and_there_iprover_fin2 :
    weakestProtasis iprover .or true none (htFormula (0 : Fin 2) 1) =
      [.or (.atom 0) (.or (.neg (.atom 0)) (.or (.atom 1) (.neg (.atom 1))))] :=
  example_here_and_there_iprover (by decide)

/-! ### Example 7: `why_wet` Abductive Explanation (`main.tex:888-906`) -/

/-- Knowledge base `P = sunny ∧ ((rained ∨ sprinkler) → wet)` (`main.tex:895`). -/
@[expose] def whyWetProg {Atom : Type u} (sunny rained sprinkler wet : Atom) : ExtFormula Atom :=
  .and (.atom sunny) (.imp (.or (.atom rained) (.atom sprinkler)) (.atom wet))

/-- Integrity constraint `IC = ¬(rained ∧ sunny)` (`main.tex:894`). -/
@[expose] def whyWetIC {Atom : Type u} (rained sunny : Atom) : ExtFormula Atom :=
  .neg (.and (.atom rained) (.atom sunny))

/-- Example 7 (`why_wet`, `main.tex:888-906`): for pairwise distinct atoms `sunny, rained,
sprinkler, wet`, both `iprover` and `cprover` produce the unique abductive explanation
`sprinkler ∧ ¬rained`. -/
theorem example_why_wet {Atom : Type u} [DecidableEq Atom]
    {sunny rained sprinkler wet : Atom}
    (hsr : sunny ≠ rained) (hss : sunny ≠ sprinkler) (hsw : sunny ≠ wet)
    (hrs : rained ≠ sprinkler) (hrw : rained ≠ wet) (hspw : sprinkler ≠ wet) :
    explainWith iprover (some [sprinkler, rained])
      (whyWetProg sunny rained sprinkler wet) (whyWetIC rained sunny) (.atom wet) =
      [.and (.atom sprinkler) (.neg (.atom rained))] ∧
    explainWith cprover (some [sprinkler, rained])
      (whyWetProg sunny rained sprinkler wet) (whyWetIC rained sunny) (.atom wet) =
      [.and (.atom sprinkler) (.neg (.atom rained))] := by
  let P := whyWetProg sunny rained sprinkler wet
  let IC := whyWetIC rained sunny
  let G : ExtFormula Atom := .atom wet
  let E : ExtFormula Atom := .and (.atom sprinkler) (.neg (.atom rained))
  let lsp : ExtFormula Atom := .atom sprinkler
  let lnsp : ExtFormula Atom := .neg (.atom sprinkler)
  let lr : ExtFormula Atom := .atom rained
  let lnr : ExtFormula Atom := .neg (.atom rained)
  have hcandList : (subsetsByLength (markHypos true
      (abduciblesOf (.imp P G) (some [sprinkler, rained])))).flatMap (joinWith .and) =
      [ .verum, lsp, lnsp, lr, lnr,
        .and lsp lnsp, .and lsp lr, .and lsp lnr, .and lnsp lr, .and lnsp lnr, .and lr lnr,
        .and lsp (.and lnsp lr), .and lsp (.and lnsp lnr),
        .and lsp (.and lr lnr), .and lnsp (.and lr lnr),
        .and lsp (.and lnsp (.and lr lnr)) ] := rfl
  have hmain : ∀ (T : Set (Proposition Atom)) (prover : ExtFormula Atom → Bool),
      IsDeductiveProver T prover →
      (∀ φ : Proposition Atom, DerivableIn (ND₁ (IPL Atom)) φ → DerivableIn (ND₁ T) φ) →
      (∀ φ : Proposition Atom, DerivableIn (ND₁ T) φ → ∀ v : Atom → Bool, evalBool v φ = true) →
      explainWith prover (some [sprinkler, rained]) P IC G = [E] := by
    intro T prover hp hIPL hCl
    have hE_goal : DerivableIn (ND₁ T)
        (Proposition.imp (.and E.toProposition P.toProposition) G.toProposition) := by
      apply hIPL
      rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
      intro M _ v _ ⟨⟨hsp, _⟩, ⟨_, himp⟩⟩
      exact himp v (M.le_refl v) (Or.inr hsp)
    have hE_ic : DerivableIn (ND₁ T)
        (Proposition.imp (.and E.toProposition P.toProposition) IC.toProposition) := by
      apply hIPL
      rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
      intro M _ v _ ⟨⟨_, hnr⟩, _⟩ u hvu ⟨hru, _⟩
      exact hnr u hvu hru
    have hE_cons : ¬DerivableIn (ND₁ T)
        (Proposition.imp (.and E.toProposition P.toProposition) .falsum) := by
      intro hd
      let val : Atom → Bool := fun x ↦ decide (x = sunny ∨ x = sprinkler ∨ x = wet)
      have ht := hCl _ hd val
      simp [E, P, whyWetProg, val, hsr.symm, hrs, hrw] at ht
    have hE_mem : E ∈ explainWith prover (some [sprinkler, rained]) P IC G := by
      rw [mem_explainWith_iff hp]
      refine ⟨?_, hE_goal, hE_ic, hE_cons⟩
      rw [mem_protasisCandidates_iff]
      simp only [abduciblesOf_some, markHypos_cons_true, markHypos_nil, joinWith_and,
        List.mem_singleton]
      exact ⟨[.atom sprinkler, .neg (.atom rained)],
        List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _
          (List.Sublist.cons_cons _ (List.nil_sublist _)))), rfl⟩
    let valNoWet : Atom → Bool := fun x ↦ decide (x = sunny)
    let valBoth : Atom → Bool := fun x ↦ decide (x = sunny ∨ x = rained ∨ x = sprinkler ∨ x = wet)
    let valNoSp : Atom → Bool := fun x ↦ decide (x = sunny ∨ x = rained ∨ x = wet)
    have honly : ∀ expl ∈ explainWith prover (some [sprinkler, rained]) P IC G, expl = E := by
      intro expl hexpl
      rw [mem_explainWith_iff hp] at hexpl
      obtain ⟨hcand, hgoal, hic, hcons⟩ := hexpl
      have hmem := List.mem_eraseDups.mp hcand
      rw [hcandList] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exfalso; have := hCl _ hgoal valNoWet
        simp [P, G, whyWetProg, valNoWet, hsr.symm, hss.symm, hsw.symm] at this
      · exfalso; have := hCl _ hic valBoth
        simp [lsp, P, IC, whyWetProg, whyWetIC, valBoth] at this
      · exfalso; have := hCl _ hgoal valNoWet
        simp [lnsp, P, G, whyWetProg, valNoWet, hsr.symm, hss.symm, hsw.symm] at this
      · exfalso; have := hCl _ hic valNoSp
        simp [lr, P, IC, whyWetProg, whyWetIC, valNoSp] at this
      · exfalso; have := hCl _ hgoal valNoWet
        simp [lnr, P, G, whyWetProg, valNoWet, hsr.symm, hss.symm, hsw.symm] at this
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨h1, h2⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; have := hCl _ hic valBoth
        simp [lsp, lr, P, IC, whyWetProg, whyWetIC, valBoth] at this
      · rfl
      · exfalso; have := hCl _ hic valNoSp
        simp [lnsp, lr, P, IC, whyWetProg, whyWetIC, valNoSp, hss.symm, hrs.symm, hspw] at this
      · exfalso; have := hCl _ hgoal valNoWet
        simp [lnsp, lnr, P, G, whyWetProg, valNoWet, hsr.symm, hss.symm, hsw.symm] at this
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨h1, h2⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨h1, h2, _⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨h1, h2, _⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨_, h1, h2⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨_, h1, h2⟩, _⟩; exact h2 v (M.le_refl v) h1
      · exfalso; apply hcons; apply hIPL; rw [derivableIn_ipl_iff_kripkeValid.{u, 0}]
        intro M _ v _ ⟨⟨h1, h2, _⟩, _⟩; exact h2 v (M.le_refl v) h1
    have hnd : (explainWith prover (some [sprinkler, rained]) P IC G).Nodup :=
      List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_eraseDups _))
    cases hL : explainWith prover (some [sprinkler, rained]) P IC G with
    | nil => rw [hL] at hE_mem; simp at hE_mem
    | cons x xs =>
      rw [hL] at honly hnd
      have hx : x = E := honly x List.mem_cons_self
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = E := honly y (List.mem_cons_of_mem _ List.mem_cons_self)
        subst hy
        rw [List.nodup_cons] at hnd
        exact absurd List.mem_cons_self hnd.1
  refine ⟨hmain (IPL Atom) iprover isDeductiveProver_iprover (fun _ h ↦ h)
      (fun _ h val ↦ (isClassicalTautology_iff _).mp
        (bool_sound (derivableIn_weaken_ax h (Set.empty_subset _))) val),
    hmain (CPL Atom) cprover isDeductiveProver_cprover
      (fun _ h ↦ derivableIn_weaken_ax h (Set.empty_subset _))
      (fun _ h val ↦ (isClassicalTautology_iff _).mp
        ((derivableIn_cpl_iff_isClassicalTautology _).mp h) val)⟩

/-- Unconditional ground witness for Example 7 on `Fin 4`. -/
theorem example_why_wet_fin4 :
    explainWith iprover (some [(2 : Fin 4), 1])
      (whyWetProg 0 1 2 3) (whyWetIC 1 0) (.atom 3) =
      [.and (.atom 2) (.neg (.atom 1))] ∧
    explainWith cprover (some [(2 : Fin 4), 1])
      (whyWetProg 0 1 2 3) (whyWetIC 1 0) (.atom 3) =
      [.and (.atom 2) (.neg (.atom 1))] :=
  example_why_wet (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2205_05728
