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

/-!
# Shared Proof-Search Phase Combinators and Preservation Helpers for `G3ALC*`

Reusable preservation lemmas, deletion-count invariants, and generic single-step/deleting-step
combinators (`delStep`, `nonDelSingleStep`, `nonDelSingleFold`) used across proof-search phases
`0` through `45`.

## Source correspondence

- `appendix.tex` (lines 73–90): fair rule scheduling and
  branch-preservation invariants in the deterministic proof-search procedure for `G3ALC*`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section PhaseHelpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

lemma pres_antEF {cfg : CalcSpec RelSym} {p : ℕ}
    {u v : SearchNode CName RName Ind RelSym} (hsp : StepPres cfg p u v)
    (hp : p ∉ [14, 37, 39]) {F} (hF : F ∈ u.seq.antEF) : F ∈ v.seq.antEF :=
  hsp.antEF_pres F (fun h => by
    rw [delPhaseAntEF_def] at h
    cases F <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp at hp) hF

lemma pres_conEF {cfg : CalcSpec RelSym} {p : ℕ}
    {u v : SearchNode CName RName Ind RelSym} (hsp : StepPres cfg p u v)
    (hp : p ∉ [7, 13, 17, 38, 40]) {F} (hF : F ∈ u.seq.conEF) : F ∈ v.seq.conEF :=
  hsp.conEF_pres F (fun h => by
    rw [delPhaseConEF_def] at h
    cases F <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp at hp) hF

lemma pres_antIF {cfg : CalcSpec RelSym} {p : ℕ}
    {u v : SearchNode CName RName Ind RelSym} (hsp : StepPres cfg p u v)
    (hp : p ∉ [0, 2, 4, 8, 27, 31, 42]) {X} (hX : X ∈ u.seq.antIF) : X ∈ v.seq.antIF :=
  hsp.antIF_pres X (fun h => by
    rw [delPhaseAntIF_def] at h; rcases X with ⟨_, C⟩
    cases C <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      (try split_ifs at h) <;> subst h <;> simp at hp) hX

lemma pres_conIF {cfg : CalcSpec RelSym} {p : ℕ}
    {u v : SearchNode CName RName Ind RelSym} (hsp : StepPres cfg p u v)
    (hp : p ∉ [1, 3, 5, 11, 26, 30, 43]) {X} (hX : X ∈ u.seq.conIF) : X ∈ v.seq.conIF :=
  hsp.conIF_pres X (fun h => by
    rw [delPhaseConIF_def] at h; rcases X with ⟨_, C⟩
    cases C <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      (try split_ifs at h) <;> subst h <;> simp at hp) hX

lemma allowedIn_single {cfg : CalcSpec RelSym}
    {r : List (ExtFormula CName RName Ind RelSym)} {s p : List (IntFormula CName RName Ind)}
    {q : List (ExtFormula CName RName Ind RelSym)}
    (hr : ∀ F ∈ r, F.AllowedIn cfg) (hs : ∀ X ∈ s, X.AllowedIn cfg)
    (hp : ∀ X ∈ p, X.AllowedIn cfg) (hq : ∀ F ∈ q, F.AllowedIn cfg) :
    (⟨r, s, p, q⟩ : ListSequent CName RName Ind RelSym).toSequent.AllowedIn cfg :=
  (allowedIn_iff _).mpr ⟨hr, hs, hp, hq⟩

lemma allowedIn_seqEF {cfg : CalcSpec RelSym} {F : ExtFormula CName RName Ind RelSym}
    (h : F.AllowedIn cfg) : (seqEF F).toSequent.AllowedIn cfg :=
  allowedIn_single (by simpa using h) (by simp) (by simp) (by simp)

lemma allowedIn_seqIF {cfg : CalcSpec RelSym} {X : IntFormula CName RName Ind}
    (h : X.AllowedIn cfg) : (seqIF (RelSym := RelSym) X).toSequent.AllowedIn cfg :=
  allowedIn_single (by simp) (by simpa using h) (by simp) (by simp)

lemma allowedIn_seqCF {cfg : CalcSpec RelSym} {X : IntFormula CName RName Ind}
    (h : X.AllowedIn cfg) : (seqCF (RelSym := RelSym) X).toSequent.AllowedIn cfg :=
  allowedIn_single (by simp) (by simp) (by simpa using h) (by simp)

lemma allowedIn_seqCE {cfg : CalcSpec RelSym} {F : ExtFormula CName RName Ind RelSym}
    (h : F.AllowedIn cfg) : (seqCE F).toSequent.AllowedIn cfg :=
  allowedIn_single (by simp) (by simp) (by simp) (by simpa using h)

lemma getDeriv [DecidableEq Ind] {cfg : CalcSpec RelSym}
    {s : ListSequent CName RName Ind RelSym} (h : Derivable cfg s.toSequent) :
    Nonempty (Deriv cfg
      (⟨↑s.antEF, ↑s.antIF, ↑s.conIF, ↑s.conEF⟩ : Sequent CName RName Ind RelSym)) := by
  rcases (derivable_def _ _).mp h with ⟨d⟩; rw [toSequent_eq] at d; exact ⟨d⟩

lemma int_ne_of_lt_weight {a b : Ind} {P Q : Concept CName RName Ind}
    (h : weightConcept P < weightConcept Q) :
    (⟨a, P⟩ : IntFormula CName RName Ind) ≠ ⟨b, Q⟩ := by
  intro heq; have := congrArg weightIF heq; simp only [weightIF_def] at this; omega

lemma count_lt_of_mem_append_erase {α : Type*} [DecidableEq α]
    {d l rem : List α} {x₀ y : α} (hy : y ∈ d) (hne : y ≠ x₀)
    (hle : List.count y rem ≤ List.count y l) :
    List.count y rem < List.count y (d ++ l.erase x₀) := by
  rw [List.count_append, List.count_erase_of_ne hne]
  have hpos : 0 < List.count y d := List.count_pos_iff.mpr hy
  omega

lemma count_lt_mem_append_erase [DecidableEq CName] [DecidableEq RName]
    [DecidableEq Ind] {d l xs : List (IntFormula CName RName Ind)}
    {x₀ y : IntFormula CName RName Ind} (hy : y ∈ d)
    (hw : weightConcept y.concept < weightConcept x₀.concept)
    (hinv : ∀ z, List.count z (x₀ :: xs) ≤ List.count z l) :
    List.count y xs < List.count y (d ++ l.erase x₀) :=
  count_lt_of_mem_append_erase hy (int_ne_of_lt_weight hw)
    (le_trans (by rw [List.count_cons]; split_ifs <;> omega) (hinv y))

lemma foldProj_validStep {α : Type*} [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ b, ∀ x ∈ proj b, ValidStep cfg p (step x)) :
    ValidStep cfg p (fun b => foldBranch (proj b) step [b]) where
  derivable b := (foldBranch_validStep (items := proj b) (hstep b)).derivable b
  allowed b := (foldBranch_validStep (items := proj b) (hstep b)).allowed b
  inds b := (foldBranch_validStep (items := proj b) (hstep b)).inds b
  pres b := (foldBranch_validStep (items := proj b) (hstep b)).pres b

lemma foldBranch_del_pres_ensures [DecidableEq Ind] {α : Type*} [DecidableEq α]
    {cfg : CalcSpec RelSym} {p : ℕ} (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x, ValidStep cfg p (step x))
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤
        List.count z (proj c))
    (Q : SearchNode CName RName Ind RelSym → Prop)
    (hQ : ∀ b c, StepPres cfg p b c → Q b → Q c)
    {n : SearchNode CName RName Ind RelSym} {x₀ : α} (hx₀ : x₀ ∈ proj n)
    (hFire : ∀ b, x₀ ∈ proj b → ∀ c ∈ step x₀ b, Q c) :
    ∀ c ∈ foldBranch (proj n) step [n], Q c :=
  foldBranch_del_ensures proj hstep hcnt (fun _ b => Q b)
    (fun _ _ _ _ hsp _ hq => hQ _ _ hsp hq) hx₀ (fun _ b hxb _ c hc => hFire b hxb c hc)

lemma foldBranch_del_mem_or [DecidableEq Ind] {α : Type*} [DecidableEq α]
    {cfg : CalcSpec RelSym} {p : ℕ} (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x, ValidStep cfg p (step x))
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤
        List.count z (proj c))
    {n : SearchNode CName RName Ind RelSym} {x₀ y₁ y₂ : α} (hx₀ : x₀ ∈ proj n)
    (hFire : ∀ xs b, x₀ ∈ proj b →
      (∀ z, List.count z (x₀ :: xs) ≤ List.count z (proj b)) → ∀ c ∈ step x₀ b,
        List.count y₁ xs < List.count y₁ (proj c) ∨
        List.count y₂ xs < List.count y₂ (proj c)) :
    ∀ c ∈ foldBranch (proj n) step [n], y₁ ∈ proj c ∨ y₂ ∈ proj c := by
  intro c hc
  have h := foldBranch_del_ensures proj hstep hcnt
    (fun rem b => List.count y₁ rem < List.count y₁ (proj b) ∨
      List.count y₂ rem < List.count y₂ (proj b))
    (fun _ _ _ _ _ hc' hp =>
      hp.elim (fun h1 => .inl (count_lt_pres hcnt hc' h1))
        (fun h2 => .inr (count_lt_pres hcnt hc' h2)))
    hx₀ hFire c hc
  exact h.elim (fun h1 => .inl (List.count_pos_iff.mp (by simpa using h1)))
    (fun h2 => .inr (List.count_pos_iff.mp (by simpa using h2)))

lemma foldBranch_del_mem_and [DecidableEq Ind] {α : Type*} [DecidableEq α]
    {cfg : CalcSpec RelSym} {p : ℕ} (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x, ValidStep cfg p (step x))
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤
        List.count z (proj c))
    {n : SearchNode CName RName Ind RelSym} {x₀ y₁ y₂ : α} (hx₀ : x₀ ∈ proj n)
    (hFire : ∀ xs b, x₀ ∈ proj b →
      (∀ z, List.count z (x₀ :: xs) ≤ List.count z (proj b)) → ∀ c ∈ step x₀ b,
        List.count y₁ xs < List.count y₁ (proj c) ∧
        List.count y₂ xs < List.count y₂ (proj c)) :
    ∀ c ∈ foldBranch (proj n) step [n], y₁ ∈ proj c ∧ y₂ ∈ proj c := by
  intro c hc
  have h := foldBranch_del_ensures proj hstep hcnt
    (fun rem b => List.count y₁ rem < List.count y₁ (proj b) ∧
      List.count y₂ rem < List.count y₂ (proj b))
    (fun _ _ _ _ _ hc' ⟨h1, h2⟩ => ⟨count_lt_pres hcnt hc' h1, count_lt_pres hcnt hc' h2⟩)
    hx₀ hFire c hc
  exact ⟨List.count_pos_iff.mp (by simpa using h.1), List.count_pos_iff.mp (by simpa using h.2)⟩

lemma foldBranch_del_exists_mem [DecidableEq Ind] {α γ : Type*} [DecidableEq α]
    {cfg : CalcSpec RelSym} {p : ℕ} (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x, ValidStep cfg p (step x))
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤
        List.count z (proj c))
    (Q : γ → SearchNode CName RName Ind RelSym → Prop) (f : γ → α)
    (hQ : ∀ w b c, StepPres cfg p b c → Q w b → Q w c)
    {n : SearchNode CName RName Ind RelSym} {x₀ : α} (hx₀ : x₀ ∈ proj n)
    (hFire : ∀ xs b, x₀ ∈ proj b →
      (∀ z, List.count z (x₀ :: xs) ≤ List.count z (proj b)) → ∀ c ∈ step x₀ b,
        ∃ w, Q w c ∧ List.count (f w) xs < List.count (f w) (proj c)) :
    ∀ c ∈ foldBranch (proj n) step [n], ∃ w, Q w c ∧ f w ∈ proj c := by
  intro c hc
  obtain ⟨w, hq, hlt⟩ := foldBranch_del_ensures proj hstep hcnt
    (fun rem u => ∃ w, Q w u ∧ List.count (f w) rem < List.count (f w) (proj u))
    (fun _ _ _ _ hsp hc' ⟨w, hq, hlt⟩ => ⟨w, hQ w _ _ hsp hq, count_lt_pres hcnt hc' hlt⟩)
    hx₀ hFire c hc
  exact ⟨w, hq, List.count_pos_iff.mp (by simpa using hlt)⟩

/-- Extractor mapping an active formula item to its node-dependent list of premise extensions. -/
abbrev StepExtr (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄)
    (α : Type*) :=
  α → Option (SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym))

/-- Single-item deleting proof-search step parameterized by projection `proj`, combiner `comb`,
configuration guard `guard`, and formula extractor `extr`. -/
def delStep {α : Type*} [DecidableEq α] [DecidableEq Ind]
    (proj : ListSequent CName RName Ind RelSym → List α)
    (comb : ListSequent CName RName Ind RelSym → α →
      ListSequent CName RName Ind RelSym → ListSequent CName RName Ind RelSym)
    (guard : CalcSpec RelSym → Bool) (cfg : CalcSpec RelSym)
    (extr : StepExtr CName RName Ind RelSym α)
    (x : α) (b : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  match extr x with
  | none => [b]
  | some add => if guard cfg && decide (x ∈ proj b.seq) then
      ((add b).map (comb b.seq x)).map (mkNode b) else [b]

lemma validStep_delIFStep [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (p : ℕ) (guard : CalcSpec RelSym → Bool)
    (extr : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind))
    (hdel : guard cfg = true → ∀ X add, extr X = some add → delPhaseAntIF cfg X = some p)
    (hd : ∀ b X add, indsSequent b.seq.toSequent ⊆ b.seen → guard cfg = true →
      extr X = some add → X ∈ b.seq.antIF →
      (∀ d ∈ add b, Derivable cfg (delIFSeq b.seq X d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b X add, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard cfg = true →
      extr X = some add → X ∈ b.seq.antIF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg)
    (X : IntFormula CName RName Ind) :
    ValidStep cfg p (delStep (·.antIF) delIFSeq guard cfg extr X) := by
  unfold delStep; cases hx : extr X with
  | none => exact validStep_const cfg p
  | some add =>
    by_cases hg : guard cfg = true
    · exact validStep_delIF (guard := fun _ => guard cfg) (hdel hg X add hx)
        (fun b hbs hgb hmem => hd b X add hbs hgb hx hmem)
        (fun b hwf hb hgb hmem => ha b X add hwf hb hgb hx hmem)
    · have hgf : guard cfg = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact validStep_const cfg p

lemma validStep_delCFStep [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (p : ℕ) (guard : CalcSpec RelSym → Bool)
    (extr : StepExtr CName RName Ind RelSym (IntFormula CName RName Ind))
    (hdel : guard cfg = true → ∀ X add, extr X = some add → delPhaseConIF cfg X = some p)
    (hd : ∀ b X add, indsSequent b.seq.toSequent ⊆ b.seen → guard cfg = true →
      extr X = some add → X ∈ b.seq.conIF →
      (∀ d ∈ add b, Derivable cfg (delCFSeq b.seq X d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b X add, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard cfg = true →
      extr X = some add → X ∈ b.seq.conIF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg)
    (X : IntFormula CName RName Ind) :
    ValidStep cfg p (delStep (·.conIF) delCFSeq guard cfg extr X) := by
  unfold delStep; cases hx : extr X with
  | none => exact validStep_const cfg p
  | some add =>
    by_cases hg : guard cfg = true
    · exact validStep_delCF (guard := fun _ => guard cfg) (hdel hg X add hx)
        (fun b hbs hgb hmem => hd b X add hbs hgb hx hmem)
        (fun b hwf hb hgb hmem => ha b X add hwf hb hgb hx hmem)
    · have hgf : guard cfg = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact validStep_const cfg p

lemma validStep_delEFStep [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (cfg : CalcSpec RelSym) (p : ℕ) (guard : CalcSpec RelSym → Bool)
    (extr : StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym))
    (hdel : ∀ F add, extr F = some add → delPhaseAntEF F = some p)
    (hd : ∀ b F add, indsSequent b.seq.toSequent ⊆ b.seen → guard cfg = true →
      extr F = some add → F ∈ b.seq.antEF →
      (∀ d ∈ add b, Derivable cfg (delEFSeq b.seq F d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b F add, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard cfg = true →
      extr F = some add → F ∈ b.seq.antEF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg p (delStep (·.antEF) delEFSeq guard cfg extr F) := by
  unfold delStep; cases hx : extr F with
  | none => exact validStep_const cfg p
  | some add =>
    exact validStep_delEF (guard := fun _ => guard cfg) (hdel F add hx)
      (fun b hbs hg hmem => hd b F add hbs hg hx hmem)
      (fun b hwf hb hg hmem => ha b F add hwf hb hg hx hmem)

lemma validStep_delCEStep [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (cfg : CalcSpec RelSym) (p : ℕ) (guard : CalcSpec RelSym → Bool)
    (extr : StepExtr CName RName Ind RelSym (ExtFormula CName RName Ind RelSym))
    (hdel : ∀ F add, extr F = some add → delPhaseConEF F = some p)
    (hd : ∀ b F add, indsSequent b.seq.toSequent ⊆ b.seen → guard cfg = true →
      extr F = some add → F ∈ b.seq.conEF →
      (∀ d ∈ add b, Derivable cfg (delCESeq b.seq F d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b F add, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard cfg = true →
      extr F = some add → F ∈ b.seq.conEF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg)
    (F : ExtFormula CName RName Ind RelSym) :
    ValidStep cfg p (delStep (·.conEF) delCESeq guard cfg extr F) := by
  unfold delStep; cases hx : extr F with
  | none => exact validStep_const cfg p
  | some add =>
    exact validStep_delCE (guard := fun _ => guard cfg) (hdel F add hx)
      (fun b hbs hg hmem => hd b F add hbs hg hx hmem)
      (fun b hwf hb hg hmem => ha b F add hwf hb hg hx hmem)

lemma count_ge_delStep {α : Type*} [DecidableEq α] [DecidableEq Ind]
    {proj : ListSequent CName RName Ind RelSym → List α}
    {comb : ListSequent CName RName Ind RelSym → α →
      ListSequent CName RName Ind RelSym → ListSequent CName RName Ind RelSym}
    (hcomb : ∀ s d x z,
      (if z = x then List.count z (proj s) - 1 else List.count z (proj s)) ≤
        List.count z (proj (comb s x d)))
    (guard : CalcSpec RelSym → Bool) (cfg : CalcSpec RelSym)
    (extr : StepExtr CName RName Ind RelSym α) (x : α)
    (b c : SearchNode CName RName Ind RelSym)
    (hc : c ∈ delStep proj comb guard cfg extr x b) (z : α) :
    (if z = x then List.count z (proj b.seq) - 1 else List.count z (proj b.seq)) ≤
      List.count z (proj c.seq) := by
  unfold delStep at hc; cases hx : extr x with
  | none => rw [hx] at hc; rw [List.mem_singleton.mp hc]; split_ifs <;> omega
  | some add =>
    rw [hx] at hc; dsimp only at hc; split_ifs at hc
    · rcases List.mem_map.mp hc with ⟨_, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨d, _, rfl⟩; exact hcomb b.seq d x z
    · rw [List.mem_singleton.mp hc]; split_ifs <;> omega

lemma mem_delStep_of_some {α : Type*} [DecidableEq α] [DecidableEq Ind]
    {proj : ListSequent CName RName Ind RelSym → List α}
    {comb : ListSequent CName RName Ind RelSym → α →
      ListSequent CName RName Ind RelSym → ListSequent CName RName Ind RelSym}
    {guard : CalcSpec RelSym → Bool} {cfg : CalcSpec RelSym}
    {extr : StepExtr CName RName Ind RelSym α} {x : α} {add} (hx : extr x = some add)
    (hg : guard cfg = true) {b c : SearchNode CName RName Ind RelSym} (hmem : x ∈ proj b.seq)
    (hc : c ∈ delStep proj comb guard cfg extr x b) :
    ∃ d ∈ add b, c = mkNode b (comb b.seq x d) := by
  unfold delStep at hc; rw [hx] at hc
  simp only [hg, hmem, decide_true, Bool.and_self, ite_true, List.mem_map] at hc
  rcases hc with ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, rfl⟩

/-- Single-item non-deleting proof-search step parameterized by flag, projection, and extractor. -/
def nonDelSingleStep {α : Type*} [DecidableEq α] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (flag : CalcSpec RelSym → Bool)
    (proj : ListSequent CName RName Ind RelSym → List α)
    (extr : α → Option (ListSequent CName RName Ind RelSym))
    (x : α) (b : SearchNode CName RName Ind RelSym) :
    List (SearchNode CName RName Ind RelSym) :=
  match extr x with
  | none => [b]
  | some d => if flag cfg && decide (x ∈ proj b.seq) then
      ([d].map (appendSeq b.seq)).map (mkNode b) else [b]

/-- Fold `nonDelSingleStep` across all items in `proj n.seq`. -/
def nonDelSingleFold {α : Type*} [DecidableEq α] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (flag : CalcSpec RelSym → Bool)
    (proj : ListSequent CName RName Ind RelSym → List α)
    (extr : α → Option (ListSequent CName RName Ind RelSym))
    (n : SearchNode CName RName Ind RelSym) : List (SearchNode CName RName Ind RelSym) :=
  foldBranch (proj n.seq) (nonDelSingleStep cfg flag proj extr) [n]

lemma nonDelSingleFold_eq {α : Type*} [DecidableEq α] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (flag : CalcSpec RelSym → Bool)
    (proj : ListSequent CName RName Ind RelSym → List α)
    (extr : α → Option (ListSequent CName RName Ind RelSym))
    (n : SearchNode CName RName Ind RelSym) :
    nonDelSingleFold cfg flag proj extr n =
      foldBranch (proj n.seq) (nonDelSingleStep cfg flag proj extr) [n] := by
  unfold nonDelSingleFold; rfl

lemma validStep_nonDelSingleStep {α : Type*} [DecidableEq α] [DecidableEq Ind]
    (cfg : CalcSpec RelSym) (p : ℕ) (flag : CalcSpec RelSym → Bool)
    (proj : ListSequent CName RName Ind RelSym → List α)
    (extr : α → Option (ListSequent CName RName Ind RelSym))
    (hd : ∀ b : SearchNode CName RName Ind RelSym, ∀ {x d},
      flag cfg = true → x ∈ proj b.seq → extr x = some d →
      Derivable cfg (appendSeq b.seq d).toSequent → Derivable cfg b.seq.toSequent)
    (ha : ∀ b : SearchNode CName RName Ind RelSym, ∀ {x d},
      cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → flag cfg = true →
      x ∈ proj b.seq → extr x = some d → d.toSequent.AllowedIn cfg) (x : α) :
    ValidStep cfg p (nonDelSingleStep cfg flag proj extr x) := by
  unfold nonDelSingleStep; cases hx : extr x with
  | none => exact validStep_const cfg p
  | some d =>
    refine validStep_full (ok := fun b => flag cfg && decide (x ∈ proj b.seq))
      (fun b hok hadd => ?_) (fun b hwf hb hok d' hd' => ?_)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hd b hok.1 hok.2 hx (hadd d (List.mem_singleton_self d))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [List.mem_singleton.mp hd']; exact ha b hwf hb hok.1 hok.2 hx

lemma nonDelSingleFold_ensures {α : Type*} [DecidableEq α] [DecidableEq Ind]
    {cfg : CalcSpec RelSym} {p : ℕ} {flag : CalcSpec RelSym → Bool}
    {proj : ListSequent CName RName Ind RelSym → List α}
    {extr : α → Option (ListSequent CName RName Ind RelSym)}
    (hvs : ∀ x, ValidStep cfg p (nonDelSingleStep cfg flag proj extr x))
    (hpEF : p ∉ [14, 37, 39]) (hpCE : p ∉ [7, 13, 17, 38, 40])
    (hpres : ∀ {b c : SearchNode CName RName Ind RelSym} {x},
      StepPres cfg p b c → x ∈ proj b.seq → x ∈ proj c.seq)
    {n c : SearchNode CName RName Ind RelSym} (hfl : flag cfg = true)
    (hc : c ∈ nonDelSingleFold cfg flag proj extr n)
    {x : α} {d : ListSequent CName RName Ind RelSym}
    (hx : x ∈ proj n.seq) (hextr : extr x = some d) :
    (∀ F ∈ d.antEF, F ∈ c.seq.antEF) ∧ (∀ F ∈ d.conEF, F ∈ c.seq.conEF) := by
  unfold nonDelSingleFold at hc
  refine foldBranch_stepPres_ensures (fun y _ => hvs y)
    (fun b => (∀ F ∈ d.antEF, F ∈ b.seq.antEF) ∧ (∀ F ∈ d.conEF, F ∈ b.seq.conEF))
    (fun _ _ hsp ⟨h1, h2⟩ =>
      ⟨fun F hF => pres_antEF hsp hpEF (h1 F hF), fun F hF => pres_conEF hsp hpCE (h2 F hF)⟩)
    hx (fun b hsp c' hc' => ?_) c hc
  unfold nonDelSingleStep at hc'; rw [hextr] at hc'
  have hxb : x ∈ proj b.seq := hpres hsp hx
  simp only [hfl, hxb, decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hc'
  subst hc'; exact ⟨fun F hF => List.mem_append_left _ hF, fun F hF => List.mem_append_left _ hF⟩

end PhaseHelpers

end

end Papers.arxiv_2206_09020
