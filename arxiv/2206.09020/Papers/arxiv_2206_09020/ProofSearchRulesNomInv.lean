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

public import Papers.arxiv_2206_09020.Syntax
public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.ProofSearchCore
public import Papers.arxiv_2206_09020.ProofSearchRulesBase

/-!
# Proof-Search Rule Steps (Phases 18–23: Nominals and Inverse Roles) for `G3ALC*`

Deterministic fair proof-search phase steps `stepPhase18` through `stepPhase23` implementing the
nominal equality rules (`noml`, `nomr`) and inverse-role rules (`invi`–`inviv`), together with
`ValidStep` soundness/invariant proofs and one-step saturation postconditions.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling in the
  deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section NomAndInvPhases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]

private def extr18 : IntFormula CName RName Ind → Option (ListSequent CName RName Ind RelSym)
  | ⟨a, .nominal b⟩ => some (seqEF (.eq a b)) | _ => none
private def extr19 : IntFormula CName RName Ind → Option (ListSequent CName RName Ind RelSym)
  | ⟨a, .nominal b⟩ => some (seqCE (.eq a b)) | _ => none
private def extr20 : ExtFormula CName RName Ind RelSym → Option (ListSequent CName RName Ind RelSym)
  | .role r a b => some (seqEF (.role (.inv r) b a)) | _ => none
private def extr21 : ExtFormula CName RName Ind RelSym → Option (ListSequent CName RName Ind RelSym)
  | .role (.inv r) a b => some (seqEF (.role r b a)) | _ => none
private def extr22 : ExtFormula CName RName Ind RelSym → Option (ListSequent CName RName Ind RelSym)
  | .role r a b => some (seqCE (.role (.inv r) b a)) | _ => none
private def extr23 : ExtFormula CName RName Ind RelSym → Option (ListSequent CName RName Ind RelSym)
  | .role (.inv r) a b => some (seqCE (.role r b a)) | _ => none

private lemma validStep_step18Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 18 (nonDelSingleStep cfg (·.hasNom) (·.antIF) extr18 X) := by
  refine validStep_nonDelSingleStep cfg 18 (·.hasNom) (·.antIF) extr18
    (fun b {Y d} hfl hx hext hd => ?_) (fun b {Y d} hwf _ hfl _ hext => ?_) X
  · rcases Y with ⟨a, C⟩; cases C with
    | nominal y =>
      cases hext; rcases getDeriv hd with ⟨d'⟩
      simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d'
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.noml hfl (by simpa using hx) d'⟩
    | _ => cases hext
  · rcases Y with ⟨a, C⟩; cases C <;> cases hext
    exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_eq] using hwf.nom_eq hfl)

/-- Phase 18 (`noml`): introduce `a ≈ b` in `antEF` from `a : {b}` in `antIF`. -/
def stepPhase18 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasNom) (·.antIF) extr18 n

lemma validStep_stepPhase18 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 18 (stepPhase18 cfg) := by
  unfold stepPhase18; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.antIF) fun _ X _ => validStep_step18Item cfg X

lemma stepPhase18_noml {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hnom : cfg.hasNom = true) (hc : c ∈ stepPhase18 cfg n) {a b : Ind}
    (hx : ⟨a, .nominal b⟩ ∈ n.seq.antIF) : .eq a b ∈ c.seq.antEF :=
  (nonDelSingleFold_ensures (validStep_step18Item cfg) (by decide) (by decide)
    (fun hsp => pres_antIF hsp (by decide)) hnom hc hx
    (rfl : extr18 ⟨a, .nominal b⟩ = some (seqEF (.eq a b)))).1 _ (by simp)

private lemma validStep_step19Item (cfg : CalcSpec RelSym) (X : IntFormula CName RName Ind) :
    ValidStep cfg 19 (nonDelSingleStep cfg (·.hasNom) (·.conIF) extr19 X) := by
  refine validStep_nonDelSingleStep cfg 19 (·.hasNom) (·.conIF) extr19
    (fun b {Y d} hfl hx hext hd => ?_) (fun b {Y d} hwf _ hfl _ hext => ?_) X
  · rcases Y with ⟨a, C⟩; cases C with
    | nominal y =>
      cases hext; rcases getDeriv hd with ⟨d'⟩
      simp only [appendSeq_eq, seqCE_eq, List.singleton_append, ← Multiset.cons_coe] at d'
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.nomr hfl (by simpa using hx) d'⟩
    | _ => cases hext
  · rcases Y with ⟨a, C⟩; cases C <;> cases hext
    exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_eq] using hwf.nom_eq hfl)

/-- Phase 19 (`nomr`): introduce `a ≈ b` in `conEF` from `a : {b}` in `conIF`. -/
def stepPhase19 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasNom) (·.conIF) extr19 n

lemma validStep_stepPhase19 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 19 (stepPhase19 cfg) := by
  unfold stepPhase19; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.conIF) fun _ X _ => validStep_step19Item cfg X

lemma stepPhase19_nomr {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hnom : cfg.hasNom = true) (hc : c ∈ stepPhase19 cfg n) {a b : Ind}
    (hx : ⟨a, .nominal b⟩ ∈ n.seq.conIF) : .eq a b ∈ c.seq.conEF :=
  (nonDelSingleFold_ensures (validStep_step19Item cfg) (by decide) (by decide)
    (fun hsp => pres_conIF hsp (by decide)) hnom hc hx
    (rfl : extr19 ⟨a, .nominal b⟩ = some (seqCE (.eq a b)))).2 _ (by simp)

variable [DecidableEq RelSym]

private lemma validStep_step20Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 20 (nonDelSingleStep cfg (·.hasInv) (·.antEF) extr20 F) := by
  refine validStep_nonDelSingleStep cfg 20 (·.hasInv) (·.antEF) extr20
    (fun b {G d} hfl hf hext hd => ?_) (fun b {G d} _ hb hfl hf hext => ?_) F
  · cases G <;> cases hext; rcases getDeriv hd with ⟨d'⟩
    simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d'
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.invi hfl (by simpa using hf) d'⟩
  · cases G <;> cases hext
    have hr := ((allowedIn_iff b.seq).mp hb).1 (.role _ _ _) hf
    exact allowedIn_seqEF (by simpa [ExtFormula.allowedIn_role, Role.allowedIn_inv, hfl] using hr)

/-- Phase 20 (`invi`): introduce `r⁻(b, a)` in `antEF` from `r(a, b)` in `antEF`. -/
def stepPhase20 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasInv) (·.antEF) extr20 n

lemma validStep_stepPhase20 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 20 (stepPhase20 cfg) := by
  unfold stepPhase20; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step20Item cfg F

lemma stepPhase20_invi {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hinv : cfg.hasInv = true) (hc : c ∈ stepPhase20 cfg n) {r : Role RName} {a b : Ind}
    (hf : .role r a b ∈ n.seq.antEF) : .role (.inv r) b a ∈ c.seq.antEF :=
  (nonDelSingleFold_ensures (validStep_step20Item cfg) (by decide) (by decide)
    (fun hsp => pres_antEF hsp (by decide)) hinv hc hf
    (rfl : extr20 (.role r a b) = some (seqEF (.role (.inv r) b a)))).1 _ (by simp)

private lemma validStep_step21Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 21 (nonDelSingleStep cfg (·.hasInv) (·.antEF) extr21 F) := by
  refine validStep_nonDelSingleStep cfg 21 (·.hasInv) (·.antEF) extr21
    (fun b {G d} hfl hf hext hd => ?_) (fun b {G d} _ hb _ hf hext => ?_) F
  · cases G with
    | role r _ _ =>
      cases r <;> cases hext; rcases getDeriv hd with ⟨d'⟩
      simp only [appendSeq_eq, seqEF_eq, List.singleton_append, ← Multiset.cons_coe] at d'
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.invii hfl (by simpa using hf) d'⟩
    | _ => cases hext
  · cases G with
    | role r _ _ =>
      cases r <;> cases hext
      have hr := ((allowedIn_iff b.seq).mp hb).1 (.role (.inv _) _ _) hf
      simp only [ExtFormula.allowedIn_role, Role.allowedIn_inv] at hr
      exact allowedIn_seqEF (by simpa using hr.2)
    | _ => cases hext

/-- Phase 21 (`invii`): introduce `r(b, a)` in `antEF` from `r⁻(a, b)` in `antEF`. -/
def stepPhase21 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasInv) (·.antEF) extr21 n

lemma validStep_stepPhase21 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 21 (stepPhase21 cfg) := by
  unfold stepPhase21; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.antEF) fun _ F _ => validStep_step21Item cfg F

lemma stepPhase21_invii {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hinv : cfg.hasInv = true) (hc : c ∈ stepPhase21 cfg n) {r : Role RName} {a b : Ind}
    (hf : .role (.inv r) a b ∈ n.seq.antEF) : .role r b a ∈ c.seq.antEF :=
  (nonDelSingleFold_ensures (validStep_step21Item cfg) (by decide) (by decide)
    (fun hsp => pres_antEF hsp (by decide)) hinv hc hf
    (rfl : extr21 (.role (.inv r) a b) = some (seqEF (.role r b a)))).1 _ (by simp)

private lemma validStep_step22Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 22 (nonDelSingleStep cfg (·.hasInv) (·.conEF) extr22 F) := by
  refine validStep_nonDelSingleStep cfg 22 (·.hasInv) (·.conEF) extr22
    (fun b {G d} hfl hf hext hd => ?_) (fun b {G d} _ hb hfl hf hext => ?_) F
  · cases G <;> cases hext; rcases getDeriv hd with ⟨d'⟩
    simp only [appendSeq_eq, seqCE_eq, List.singleton_append, ← Multiset.cons_coe] at d'
    rw [derivable_def, toSequent_eq]; exact ⟨Deriv.inviii hfl (by simpa using hf) d'⟩
  · cases G <;> cases hext
    have hr := ((allowedIn_iff b.seq).mp hb).2.2.2 (.role _ _ _) hf
    exact allowedIn_seqCE (by simpa [ExtFormula.allowedIn_role, Role.allowedIn_inv, hfl] using hr)

/-- Phase 22 (`inviii`): introduce `r⁻(b, a)` in `conEF` from `r(a, b)` in `conEF`. -/
def stepPhase22 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasInv) (·.conEF) extr22 n

lemma validStep_stepPhase22 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 22 (stepPhase22 cfg) := by
  unfold stepPhase22; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step22Item cfg F

lemma stepPhase22_inviii {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hinv : cfg.hasInv = true) (hc : c ∈ stepPhase22 cfg n) {r : Role RName} {a b : Ind}
    (hf : .role r a b ∈ n.seq.conEF) : .role (.inv r) b a ∈ c.seq.conEF :=
  (nonDelSingleFold_ensures (validStep_step22Item cfg) (by decide) (by decide)
    (fun hsp => pres_conEF hsp (by decide)) hinv hc hf
    (rfl : extr22 (.role r a b) = some (seqCE (.role (.inv r) b a)))).2 _ (by simp)

private lemma validStep_step23Item (cfg : CalcSpec RelSym)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg 23 (nonDelSingleStep cfg (·.hasInv) (·.conEF) extr23 F) := by
  refine validStep_nonDelSingleStep cfg 23 (·.hasInv) (·.conEF) extr23
    (fun b {G d} hfl hf hext hd => ?_) (fun b {G d} _ hb _ hf hext => ?_) F
  · cases G with
    | role r _ _ =>
      cases r <;> cases hext; rcases getDeriv hd with ⟨d'⟩
      simp only [appendSeq_eq, seqCE_eq, List.singleton_append, ← Multiset.cons_coe] at d'
      rw [derivable_def, toSequent_eq]; exact ⟨Deriv.inviv hfl (by simpa using hf) d'⟩
    | _ => cases hext
  · cases G with
    | role r _ _ =>
      cases r <;> cases hext
      have hr := ((allowedIn_iff b.seq).mp hb).2.2.2 (.role (.inv _) _ _) hf
      simp only [ExtFormula.allowedIn_role, Role.allowedIn_inv] at hr
      exact allowedIn_seqCE (by simpa using hr.2)
    | _ => cases hext

/-- Phase 23 (`inviv`): introduce `r(b, a)` in `conEF` from `r⁻(a, b)` in `conEF`. -/
def stepPhase23 (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  nonDelSingleFold cfg (·.hasInv) (·.conEF) extr23 n

lemma validStep_stepPhase23 (cfg : CalcSpec RelSym) :
    ValidStep (CName := CName) (RName := RName) (Ind := Ind) cfg 23 (stepPhase23 cfg) := by
  unfold stepPhase23; simp only [nonDelSingleFold_eq]
  exact foldProj_validStep (·.seq.conEF) fun _ F _ => validStep_step23Item cfg F

lemma stepPhase23_inviv {cfg : CalcSpec RelSym} {n c : SearchNode CName RName Ind RelSym}
    (hinv : cfg.hasInv = true) (hc : c ∈ stepPhase23 cfg n) {r : Role RName} {a b : Ind}
    (hf : .role (.inv r) a b ∈ n.seq.conEF) : .role r b a ∈ c.seq.conEF :=
  (nonDelSingleFold_ensures (validStep_step23Item cfg) (by decide) (by decide)
    (fun hsp => pres_conEF hsp (by decide)) hinv hc hf
    (rfl : extr23 (.role (.inv r) a b) = some (seqCE (.role r b a)))).2 _ (by simp)

end NomAndInvPhases

end

end Papers.arxiv_2206_09020
