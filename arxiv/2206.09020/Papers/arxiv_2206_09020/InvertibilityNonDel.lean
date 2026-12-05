module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.StructuralBasic

/-!
# Height-Preserving Invertibility of Non-Deleting `G3ALC*` Rules

Height-preserving invertibility (`DerivableLe cfg h concl → DerivableLe cfg h prem`) for the 24
non-deleting rules of `G3ALC*` (`thm:admissible-rules` (ii)), proved uniformly from `wkl` and `wkr`.

## Main declarations

- `invertLe_botr`, `invertLe_topl`, `invertLe_gcil`, `invertLe_exr`, `invertLe_alll`,
  `invertLe_ddrl`, `invertLe_compr`, `invertLe_crial`, `invertLe_noml`, `invertLe_nomr`,
  `invertLe_nomlii`, `invertLe_invi`, `invertLe_invii`, `invertLe_inviii`, `invertLe_inviv`,
  `invertLe_qAtMostL`, `invertLe_qAtLeastR`, `invertLe_uAtMostL`, `invertLe_uAtLeastR`,
  `invertLe_eql`, `invertLe_eqeucl`, `invertLe_eqrepli`, `invertLe_eqreplii`, `invertLe_univl`.

## Source correspondence

- `body-2.tex` (`thm:admissible-rules` (ii)) and
  `appendix.tex` (lines 278–280).

## Formalization Notes

None in this module; `invertLe_qAtLeastR` and `invertLe_uAtLeastR` match the repaired rules in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section NonDeleting

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

private lemma wkl1_ef (F : ExtFormula CName RName Ind RelSym)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨F ::ₘ R, S, P, Q⟩ := by
  simpa using derivableLe_wkl (R' := {F}) (S' := 0) hd

private lemma wkl1_if (X : IntFormula CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, X ::ₘ S, P, Q⟩ := by
  simpa using derivableLe_wkl (R' := 0) (S' := {X}) hd

private lemma wkr1_if (X : IntFormula CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, X ::ₘ P, Q⟩ := by
  simpa using derivableLe_wkr (P' := {X}) (Q' := 0) hd

private lemma wkr1_ef (F : ExtFormula CName RName Ind RelSym)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, F ::ₘ Q⟩ := by
  simpa using derivableLe_wkr (P' := 0) (Q' := {F}) hd

/-- Height-preserving invertibility of right bottom introduction (`⊥_r`). -/
theorem invertLe_botr (a : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩ :=
  wkr1_if ⟨a, .bot⟩ hd

/-- Height-preserving invertibility of left top introduction (`⊤_l`). -/
theorem invertLe_topl (a : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩ :=
  wkl1_if ⟨a, .top⟩ hd

/-- Height-preserving invertibility of left GCI introduction (`⊑_l`). -/
theorem invertLe_gcil (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ ∧
      DerivableLe cfg h ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩ :=
  ⟨wkr1_if ⟨a, A⟩ hd, wkl1_if ⟨a, B⟩ hd⟩

/-- Height-preserving invertibility of right existential restriction (`∃_r`). -/
theorem invertLe_exr (b : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨b, A⟩ ::ₘ P, Q⟩ :=
  wkr1_if ⟨b, A⟩ hd

/-- Height-preserving invertibility of left universal restriction (`∀_l`). -/
theorem invertLe_alll (b : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩ :=
  wkl1_if ⟨b, A⟩ hd

/-- Height-preserving invertibility of left descriptive definitional rules (`DDR_l`). -/
theorem invertLe_ddrl (roles : List (Role RName)) (sch : DDRSchema)
    (f : Fin sch.varCount → Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    ∀ i : Fin sch.con.length,
      DerivableLe cfg h ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩ :=
  fun i => wkl1_ef (sch.con[i].evalSyntax roles f) hd

/-- Height-preserving invertibility of right role composition (`∘_r`). -/
theorem invertLe_compr (r s : RoleExpr RName) (a b c : Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, mkRoleAtom r a b ::ₘ Q⟩ ∧
      DerivableLe cfg h ⟨R, S, P, mkRoleAtom s b c ::ₘ Q⟩ :=
  ⟨wkr1_ef (mkRoleAtom r a b) hd, wkr1_ef (mkRoleAtom s b c) hd⟩

/-- Height-preserving invertibility of left complex role inclusion (`cria_l`). -/
theorem invertLe_crial (lhs : RoleExpr RName) (rhs : Role RName) (a b : Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, mkRoleAtom lhs a b ::ₘ Q⟩ ∧
      DerivableLe cfg h ⟨.role rhs a b ::ₘ R, S, P, Q⟩ :=
  ⟨wkr1_ef (mkRoleAtom lhs a b) hd, wkl1_ef (.role rhs a b) hd⟩

/-- Height-preserving invertibility of the first left nominal rule (`{b}_l^1`). -/
theorem invertLe_noml (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.eq a b ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.eq a b) hd

/-- Height-preserving invertibility of the first right nominal rule (`{b}_r^1`). -/
theorem invertLe_nomr (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .eq a b ::ₘ Q⟩ :=
  wkr1_ef (.eq a b) hd

/-- Height-preserving invertibility of the second left nominal rule (`{b}_l^2`). -/
theorem invertLe_nomlii (b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨b, .nominal b⟩ ::ₘ S, P, Q⟩ :=
  wkl1_if ⟨b, .nominal b⟩ hd

/-- Height-preserving invertibility of the first left inverse-role rule (`inv_l^1`). -/
theorem invertLe_invi (r : Role RName) (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.role (.inv r) b a ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.role (.inv r) b a) hd

/-- Height-preserving invertibility of the second left inverse-role rule (`inv_l^2`). -/
theorem invertLe_invii (r : Role RName) (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.role r b a ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.role r b a) hd

/-- Height-preserving invertibility of the first right inverse-role rule (`inv_r^1`). -/
theorem invertLe_inviii (r : Role RName) (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .role (.inv r) b a ::ₘ Q⟩ :=
  wkr1_ef (.role (.inv r) b a) hd

/-- Height-preserving invertibility of the second right inverse-role rule (`inv_r^2`). -/
theorem invertLe_inviv (r : Role RName) (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .role r b a ::ₘ Q⟩ :=
  wkr1_ef (.role r b a) hd

/-- Height-preserving invertibility of left qualified at-most restriction (`≤ n r. A_l`). -/
theorem invertLe_qAtMostL {n : ℕ} (A : Concept CName RName Ind) (b : Fin (n + 1) → Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    (∀ i : Fin (n + 1), DerivableLe cfg h ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩) ∧
      (∀ i j : Fin (n + 1), i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :=
  ⟨fun i => wkr1_if ⟨b i, A⟩ hd, fun i j _ => wkl1_ef (.eq (b i) (b j)) hd⟩

/-- Height-preserving invertibility of right qualified at-least restriction (`≥ n r. A_r`). -/
theorem invertLe_qAtLeastR {n : ℕ} (A : Concept CName RName Ind) (b : Fin n → Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    (∀ i : Fin n, DerivableLe cfg h ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩) ∧
      (∀ i j : Fin n, i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :=
  ⟨fun i => wkr1_if ⟨b i, A⟩ hd, fun i j _ => wkl1_ef (.eq (b i) (b j)) hd⟩

/-- Height-preserving invertibility of left unqualified at-most restriction (`≤ n r_l`). -/
theorem invertLe_uAtMostL {n : ℕ} (b : Fin (n + 1) → Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    ∀ i j : Fin (n + 1), i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩ :=
  fun i j _ => wkl1_ef (.eq (b i) (b j)) hd

/-- Height-preserving invertibility of right unqualified at-least restriction (`≥ n r_r`). -/
theorem invertLe_uAtLeastR {n : ℕ} (b : Fin n → Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    ∀ i j : Fin n, i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩ :=
  fun i j _ => wkl1_ef (.eq (b i) (b j)) hd

/-- Height-preserving invertibility of left equality reflexivity (`≈_l`). -/
theorem invertLe_eql (a : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.eq a a ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.eq a a) hd

/-- Height-preserving invertibility of Euclidean equality (`Euc(≈)`). -/
theorem invertLe_eqeucl (b c : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.eq b c ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.eq b c) hd

/-- Height-preserving invertibility of atomic equality replacement on IFs (`Rep_1(≈)`). -/
theorem invertLe_eqrepli (b : Ind) (C : CName) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨b, .atom C⟩ ::ₘ S, P, Q⟩ :=
  wkl1_if ⟨b, .atom C⟩ hd

/-- Height-preserving invertibility of atomic equality replacement on EFs (`Rep_2(≈)`). -/
theorem invertLe_eqreplii (F' : ExtFormula CName RName Ind RelSym)
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨F' ::ₘ R, S, P, Q⟩ :=
  wkl1_ef F' hd

/-- Height-preserving invertibility of the left universal role rule (`U_l`). -/
theorem invertLe_univl (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨.role .univ a b ::ₘ R, S, P, Q⟩ :=
  wkl1_ef (.role .univ a b) hd

end NonDeleting

end

end Papers.arxiv_2206_09020
