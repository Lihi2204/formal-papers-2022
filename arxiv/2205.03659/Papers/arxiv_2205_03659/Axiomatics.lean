module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03659.SyntaxSemantics

/-!
# The Axiomatic System $\mathbb{GL}$, Soundness, and Derived $\mathbb{GL}$-Lemmas

Hilbert-style axiomatic calculus $\mathbb{GL}$ for Gödel–Löb provability logic from Maggesi and
Perini Brogi (*Mechanising Gödel-Löb provability logic in HOL Light*, `arXiv:2205.03659v2`)
under standard Lean axioms:
- Inductive axiom predicate `GLForm.GLAxiom` covering Church's propositional schemas for $\to$ and
  $\bot$, defining schemas for $\leftrightarrow$, $\top$, $\neg$, $\land$, $\lor$, the modal
  distribution schema $\mathsf{K}$, and the Gödel–Löb schema $\mathsf{GL}$.
- Inductive derivability predicate `GLForm.GLProves` ($\mathbb{GL} \vdash p$) closed under
  axioms, Modus Ponens, and the Necessitation Rule.
- Soundness with respect to transitive Noetherian frames (`GLForm.gl_transNT_valid`) and
  irreflexive transitive finite frames (`GLForm.gl_itf_valid`), yielding syntactic consistency
  (`GLForm.gl_consistent`).
- Derived propositional and modal $\mathbb{GL}$-lemmas (including `gl_modusponens_th`,
  `gl_and_elim`, `gl_box_iff_th`, $\mathsf{K}4$ derivability `gl_axiom_4`, reflexive necessity
  `gl_box_imp_box_dotbox`, and finite list conjunctions `GLForm.conjList` with modal distribution
  `GLForm.conjList_map_box`) needed for the Henkin-style completeness proof.

## Main declarations

- `GLForm.GLAxiom`: inductive predicate of $\mathbb{GL}$ axiom instances.
- `GLForm.GLProves`: inductive provability predicate $\mathbb{GL} \vdash p$.
- `GLForm.gl_transNT_valid`: soundness w.r.t. `transNTClass W`.
- `GLForm.gl_itf_valid`: soundness w.r.t. `itfClass W`.
- `GLForm.gl_consistent`: syntactic consistency $\neg (\mathbb{GL} \vdash \bot)$.
- `GLForm.gl_modusponens_th`, `GLForm.gl_and_elim`, `GLForm.gl_box_iff_th`, `GLForm.gl_axiom_4`,
  `GLForm.gl_lob_rule`, `GLForm.gl_box_imp_box_dotbox`: derived propositional and modal theorems.
- `GLForm.conjList`, `GLForm.conjList_cons`, `GLForm.conjList_map_box`: finite list conjunction
  and modal distribution $\mathbb{GL} \vdash \Box\bigwedge X \leftrightarrow \bigwedge\Box X$.

## Source correspondence

- `GL2.tex`, Section 3 (Axiomatizing GL):
  `GLForm.GLAxiom` (`GLaxiom`), `GLForm.GLProves` (`GLproves`).
- `GL2.tex`, Section 3.1 (Soundness lemma):
  `GLForm.gl_transNT_valid` (`GL_TRANSNT_VALID`), `GLForm.gl_itf_valid` (`GL_ITF_VALID`),
  `GLForm.gl_consistent` (`GL_consistent`).
- `GL2.tex`, Section 3.2 ($\mathbb{GL}$-lemmas):
  `GLForm.gl_modusponens_th` (`GL_modusponens_th`), `GLForm.gl_and_elim` (`GL_and_elim`),
  and propositional/normal-modal $\mathbb{GL}$-lemmas.
- `GL2.tex`, Section 4.1 (Maximal consistent lists):
  `GLForm.conjList`, `GLForm.conjList_cons` (`CONJLIST`),
  `GLForm.conjList_map_box` (`CONJLIST_MAP_BOX`).
- `GL2.tex`, Section 5 (Decidability via proof theory):
  `GLForm.gl_box_iff_th` (`GL_box_iff_th`).
-/

public section

universe w

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Axiom System and Derivability -/

/-- The twelve axiom schemas of the Hilbert-style calculus $\mathbb{GL}$. -/
inductive GLAxiom : GLForm → Prop
  /-- Propositional combinator $\mathrm{K}$: $p \to (q \to p)$. -/
  | addImp (p q : GLForm) : GLAxiom (.imp p (.imp q p))
  /-- Propositional combinator $\mathrm{S}$: $(p \to q \to r) \to (p \to q) \to (p \to r)$. -/
  | distribImp (p q r : GLForm) :
      GLAxiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  /-- Double negation elimination: $((p \to \bot) \to \bot) \to p$. -/
  | dne (p : GLForm) : GLAxiom (.imp (.imp (.imp p .false) .false) p)
  /-- Biconditional left elimination: $(p \leftrightarrow q) \to (p \to q)$. -/
  | iffImp1 (p q : GLForm) : GLAxiom (.imp (.iff p q) (.imp p q))
  /-- Biconditional right elimination: $(p \leftrightarrow q) \to (q \to p)$. -/
  | iffImp2 (p q : GLForm) : GLAxiom (.imp (.iff p q) (.imp q p))
  /-- Biconditional introduction: $(p \to q) \to (q \to p) \to (p \leftrightarrow q)$. -/
  | impIff (p q : GLForm) : GLAxiom (.imp (.imp p q) (.imp (.imp q p) (.iff p q)))
  /-- Defining axiom for truth: $\top \leftrightarrow (\bot \to \bot)$. -/
  | trueDef : GLAxiom (.iff .true (.imp .false .false))
  /-- Defining axiom for negation: $\neg p \leftrightarrow (p \to \bot)$. -/
  | notDef (p : GLForm) : GLAxiom (.iff (.not p) (.imp p .false))
  /-- Defining axiom for conjunction: $p \land q \leftrightarrow ((p \to q \to \bot) \to \bot)$. -/
  | andDef (p q : GLForm) : GLAxiom (.iff (.and p q) (.imp (.imp p (.imp q .false)) .false))
  /-- Defining axiom for disjunction: $p \lor q \leftrightarrow \neg(\neg p \land \neg q)$. -/
  | orDef (p q : GLForm) : GLAxiom (.iff (.or p q) (.not (.and (.not p) (.not q))))
  /-- Modal distribution schema $\mathsf{K}$: $\Box(p \to q) \to \Box p \to \Box q$. -/
  | boxImp (p q : GLForm) : GLAxiom (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))
  /-- Gödel–Löb schema $\mathsf{GL}$: $\Box(\Box p \to p) \to \Box p$. -/
  | lob (p : GLForm) : GLAxiom (.imp (.box (.imp (.box p) p)) (.box p))

/-- Syntactic derivability $\mathbb{GL} \vdash p$, inductively generated by `GLAxiom`, Modus
Ponens, and the Necessitation Rule. -/
inductive GLProves : GLForm → Prop
  /-- Every axiom instance is derivable. -/
  | ax {p : GLForm} (h : GLAxiom p) : GLProves p
  /-- Modus Ponens: from $\vdash p \to q$ and $\vdash p$, derive $\vdash q$. -/
  | mp {p q : GLForm} (hpq : GLProves (.imp p q)) (hp : GLProves p) : GLProves q
  /-- Necessitation Rule: from $\vdash p$, derive $\vdash \Box p$. -/
  | nec {p : GLForm} (hp : GLProves p) : GLProves (.box p)

/-! ### Soundness and Consistency -/

/-- Every axiom instance of $\mathbb{GL}$ is valid on every `IsTransNT` frame. -/
theorem glAxiom_transNT_valid {W : Type w} {p : GLForm} (h : GLAxiom p) :
    Valid (transNTClass W) p := by
  rw [valid_iff]
  intro f hf
  rw [holdsIn_iff]
  intro V w hw
  cases h with
  | addImp _ _ => simp only [holds_imp]; intro hp _; exact hp
  | distribImp _ _ _ => simp only [holds_imp]; intro h1 h2 hp; exact h1 hp (h2 hp)
  | dne _ => simp only [holds_imp, holds_false]; intro h; by_contra hp; exact h (fun hp' ↦ hp hp')
  | iffImp1 _ _ => simp only [holds_imp, holds_iff]; exact fun h ↦ h.mp
  | iffImp2 _ _ => simp only [holds_imp, holds_iff]; exact fun h ↦ h.mpr
  | impIff _ _ => simp only [holds_imp, holds_iff]; exact fun h1 h2 ↦ ⟨h1, h2⟩
  | trueDef =>
    simp only [holds_iff, holds_true, holds_imp, holds_false]
    exact ⟨fun _ hf' ↦ hf', fun _ ↦ trivial⟩
  | notDef _ => simp only [holds_iff, holds_not, holds_imp, holds_false]
  | andDef _ _ =>
    simp only [holds_iff, holds_and, holds_imp, holds_false]
    refine ⟨fun ⟨hp, hq⟩ h ↦ h hp hq, fun h ↦ ?_⟩
    by_contra hnot
    exact h (fun hp hq ↦ hnot ⟨hp, hq⟩)
  | orDef _ _ =>
    simp only [holds_iff, holds_or, holds_not, holds_and]
    refine ⟨fun h ⟨hnp, hnq⟩ ↦ h.elim hnp hnq, fun h ↦ ?_⟩
    by_contra hnot
    exact h ⟨fun hp ↦ hnot (Or.inl hp), fun hq ↦ hnot (Or.inr hq)⟩
  | boxImp _ _ =>
    simp only [holds_imp, holds_box]
    intro h1 h2 u hu
    exact h1 u hu (h2 u hu)
  | lob q =>
    rw [mem_transNTClass_iff, isTransNT_iff] at hf
    obtain ⟨_, hdom, htr, hwf⟩ := hf
    have hlob := holdsIn_iff.mp ((transNT_iff_lob f.1 f.2 hdom).mp ⟨htr, hwf⟩ q) V w hw
    rwa [lobSchema_def] at hlob

/-- Soundness with respect to transitive Noetherian frames: every $\mathbb{GL}$-derivable formula
is valid on every `IsTransNT` frame over any world type `W`. -/
theorem gl_transNT_valid {W : Type w} {p : GLForm} (h : GLProves p) :
    Valid (transNTClass W) p := by
  induction h with
  | ax hax => exact glAxiom_transNT_valid hax
  | mp _ _ ih1 ih2 => exact ih1.mp ih2
  | nec _ ih => exact ih.box

/-- Soundness with respect to irreflexive transitive finite frames: every $\mathbb{GL}$-derivable
formula is valid on every `IsITF` frame over any world type `W`. -/
theorem gl_itf_valid {W : Type w} {p : GLForm} (h : GLProves p) : Valid (itfClass W) p :=
  valid_itfClass_of_valid_transNTClass (gl_transNT_valid h)

/-- Syntactic consistency of $\mathbb{GL}$: $\mathbb{GL} \nvdash \bot$. -/
theorem gl_consistent : ¬ GLProves .false := by
  intro h
  have hvalid : Valid (itfClass Unit) .false := gl_itf_valid h
  have hitf : (Set.univ, fun (_ _ : Unit) ↦ False) ∈ itfClass Unit :=
    mem_itfClass_iff.mpr (isITF_iff.mpr
      ⟨⟨(), trivial⟩, fun _ _ h ↦ False.elim h, Set.finite_univ,
        fun _ _ h ↦ h, fun _ _ _ _ _ _ h ↦ False.elim h⟩)
  exact holds_false _ (fun _ _ ↦ False) ()
    (holdsIn_iff.mp (valid_iff.mp hvalid _ hitf) (fun _ _ ↦ False) () trivial)

/-! ### Classical Propositional $\mathbb{GL}$-Lemmas -/

/-- Propositional identity $\vdash p \to p$. -/
theorem gl_imp_refl (p : GLForm) : GLProves (.imp p p) :=
  .mp (.mp (.ax (.distribImp p (.imp p p) p)) (.ax (.addImp p (.imp p p)))) (.ax (.addImp p p))

/-- Weakening rule: from $\vdash q$ derive $\vdash p \to q$. -/
theorem gl_add_assum (p : GLForm) {q : GLForm} (hq : GLProves q) : GLProves (.imp p q) :=
  .mp (.ax (.addImp q p)) hq

/-- Syllogism (hypothetical transitivity) rule: from $\vdash p \to q$ and $\vdash q \to r$ derive
$\vdash p \to r$. -/
theorem gl_imp_trans {p q r : GLForm} (h1 : GLProves (.imp p q)) (h2 : GLProves (.imp q r)) :
    GLProves (.imp p r) :=
  .mp (.mp (.ax (.distribImp p q r)) (gl_add_assum p h2)) h1

/-- Swap antecedent rule: from $\vdash p \to q \to r$ derive $\vdash q \to p \to r$. -/
theorem gl_imp_swap {p q r : GLForm} (h : GLProves (.imp p (.imp q r))) :
    GLProves (.imp q (.imp p r)) :=
  .mp (.mp (.ax (.distribImp q (.imp p q) (.imp p r)))
    (gl_add_assum q (.mp (.ax (.distribImp p q r)) h))) (.ax (.addImp q p))

/-- Internal implication transitivity theorem: $\vdash (q \to r) \to (p \to q) \to (p \to r)$. -/
theorem gl_imp_trans_th (p q r : GLForm) :
    GLProves (.imp (.imp q r) (.imp (.imp p q) (.imp p r))) :=
  gl_imp_trans (.ax (.addImp (.imp q r) p)) (.ax (.distribImp p q r))

/-- Right-side transitivity under implication: $\vdash (p \to q) \to (q \to r) \to (p \to r)$. -/
theorem gl_imp_trans_th' (p q r : GLForm) :
    GLProves (.imp (.imp p q) (.imp (.imp q r) (.imp p r))) :=
  gl_imp_swap (gl_imp_trans_th p q r)

/-- Contraction rule: from $\vdash p \to p \to q$ derive $\vdash p \to q$. -/
theorem gl_imp_contr {p q : GLForm} (h : GLProves (.imp p (.imp p q))) : GLProves (.imp p q) :=
  .mp (.mp (.ax (.distribImp p p q)) h) (gl_imp_refl p)

/-- Ex falso quodlibet: $\vdash \bot \to p$. -/
theorem gl_ex_falso (p : GLForm) : GLProves (.imp .false p) :=
  gl_imp_trans (.ax (.addImp .false (.imp p .false))) (.ax (.dne p))

/-- Double negation introduction: $\vdash p \to (p \to \bot) \to \bot$. -/
theorem gl_dni_imp (p : GLForm) : GLProves (.imp p (.imp (.imp p .false) .false)) :=
  gl_imp_swap (gl_imp_refl (.imp p .false))

/-- Peirce's law: $\vdash ((p \to q) \to p) \to p$. -/
theorem gl_peirce (p q : GLForm) : GLProves (.imp (.imp (.imp p q) p) p) := by
  have h1 : GLProves (.imp (.imp p .false) (.imp p q)) :=
    gl_imp_trans_th p .false q |> fun h ↦ .mp h (gl_ex_falso q)
  have h2 : GLProves (.imp (.imp (.imp p q) p) (.imp (.imp p .false) p)) :=
    .mp (gl_imp_trans_th' (.imp p .false) (.imp p q) p) h1
  have h3 : GLProves (.imp (.imp (.imp p .false) p) (.imp (.imp p .false) .false)) := by
    have ha : GLProves (.imp (.imp (.imp p .false) p)
        (.imp (.imp (.imp p .false) (.imp p .false)) (.imp (.imp p .false) .false))) :=
      gl_imp_swap (.ax (.distribImp (.imp p .false) p .false))
    exact .mp (gl_imp_swap ha) (gl_imp_refl (.imp p .false))
  exact gl_imp_trans h2 (gl_imp_trans h3 (.ax (.dne p)))

/-- Contraposition rule: from $\vdash p \to q$ derive $\vdash (q \to \bot) \to (p \to \bot)$. -/
theorem gl_contrapos_imp {p q : GLForm} (h : GLProves (.imp p q)) :
    GLProves (.imp (.imp q .false) (.imp p .false)) :=
  .mp (gl_imp_trans_th' p q .false) h

/-- Proof by contradiction rule: from $\vdash (p \to \bot) \to \bot$ derive $\vdash p$. -/
theorem gl_by_contra_imp {p : GLForm} (h : GLProves (.imp (.imp p .false) .false)) : GLProves p :=
  .mp (.ax (.dne p)) h

/-- Biconditional left elimination rule. -/
theorem gl_iff_mp {p q : GLForm} (h : GLProves (.iff p q)) : GLProves (.imp p q) :=
  .mp (.ax (.iffImp1 p q)) h

/-- Biconditional right elimination rule. -/
theorem gl_iff_mpr {p q : GLForm} (h : GLProves (.iff p q)) : GLProves (.imp q p) :=
  .mp (.ax (.iffImp2 p q)) h

/-- Biconditional introduction rule. -/
theorem gl_iff_intro {p q : GLForm} (h1 : GLProves (.imp p q)) (h2 : GLProves (.imp q p)) :
    GLProves (.iff p q) :=
  .mp (.mp (.ax (.impIff p q)) h1) h2

/-- Truth is derivable: $\vdash \top$. -/
theorem gl_truth : GLProves .true :=
  .mp (gl_iff_mpr (.ax .trueDef)) (gl_imp_refl .false)

/-- Negation elimination: $\vdash \neg p \to (p \to \bot)$. -/
theorem gl_not_elim (p : GLForm) : GLProves (.imp (.not p) (.imp p .false)) :=
  gl_iff_mp (.ax (.notDef p))

/-- Negation introduction: $\vdash (p \to \bot) \to \neg p$. -/
theorem gl_not_intro (p : GLForm) : GLProves (.imp (.imp p .false) (.not p)) :=
  gl_iff_mpr (.ax (.notDef p))

/-- Double negation elimination for $\neg$: $\vdash \neg\neg p \to p$. -/
theorem gl_dne (p : GLForm) : GLProves (.imp (.not (.not p)) p) :=
  gl_imp_trans (gl_not_elim (.not p))
    (gl_imp_trans (gl_contrapos_imp (gl_not_intro p)) (.ax (.dne p)))

/-- Double negation introduction for $\neg$: $\vdash p \to \neg\neg p$. -/
theorem gl_dni (p : GLForm) : GLProves (.imp p (.not (.not p))) :=
  gl_imp_trans (gl_dni_imp p)
    (gl_imp_trans (gl_contrapos_imp (gl_not_elim p)) (gl_not_intro (.not p)))

/-- Contraposition for $\neg$: from $\vdash p \to q$ derive $\vdash \neg q \to \neg p$. -/
theorem gl_contrapos {p q : GLForm} (h : GLProves (.imp p q)) :
    GLProves (.imp (.not q) (.not p)) :=
  gl_imp_trans (gl_not_elim q) (gl_imp_trans (gl_contrapos_imp h) (gl_not_intro p))

/-- Contraposition converse: from $\vdash \neg q \to \neg p$ derive $\vdash p \to q$. -/
theorem gl_contrapos_rev {p q : GLForm} (h : GLProves (.imp (.not q) (.not p))) :
    GLProves (.imp p q) :=
  gl_imp_trans (gl_dni p) (gl_imp_trans (gl_contrapos h) (gl_dne q))

/-- Reductio ad absurdum for $\neg$: from $\vdash \neg p \to \bot$ derive $\vdash p$. -/
theorem gl_by_contra {p : GLForm} (h : GLProves (.imp (.not p) .false)) : GLProves p :=
  gl_by_contra_imp (gl_imp_trans (gl_not_intro p) h)

/-- From $\vdash p \to \neg q$ derive $\vdash q \to \neg p$. -/
theorem gl_not_swap {p q : GLForm} (h : GLProves (.imp p (.not q))) :
    GLProves (.imp q (.not p)) :=
  gl_imp_trans (gl_dni q) (gl_contrapos h)

/-- Conjunction left projection: $\vdash p \land q \to p$. -/
theorem gl_and_left (p q : GLForm) : GLProves (.imp (.and p q) p) := by
  have h2 : GLProves (.imp (.imp p .false) (.imp p (.imp q .false))) :=
    .mp (gl_imp_trans_th p .false (.imp q .false)) (.ax (.addImp .false q))
  exact gl_imp_trans (gl_iff_mp (.ax (.andDef p q)))
    (gl_imp_trans (gl_contrapos_imp h2) (.ax (.dne p)))

/-- Conjunction right projection: $\vdash p \land q \to q$. -/
theorem gl_and_right (p q : GLForm) : GLProves (.imp (.and p q) q) :=
  gl_imp_trans (gl_iff_mp (.ax (.andDef p q)))
    (gl_imp_trans (gl_contrapos_imp (.ax (.addImp (.imp q .false) p))) (.ax (.dne q)))

/-- Conjunction introduction theorem: $\vdash p \to q \to p \land q$. -/
theorem gl_and_intro_th (p q : GLForm) : GLProves (.imp p (.imp q (.and p q))) := by
  have hswap : GLProves (.imp q (.imp (.imp q .false) .false)) := gl_dni_imp q
  have hA : GLProves (.imp p (.imp (.imp p (.imp q .false)) (.imp q .false))) :=
    gl_imp_swap (gl_imp_refl (.imp p (.imp q .false)))
  have hB : GLProves (.imp q (.imp (.imp (.imp p (.imp q .false)) (.imp q .false))
      (.imp (.imp p (.imp q .false)) .false))) :=
    gl_imp_trans hswap (gl_imp_trans_th (.imp p (.imp q .false)) (.imp q .false) .false)
  have hD : GLProves (.imp p (.imp q (.imp (.imp p (.imp q .false)) .false))) :=
    gl_imp_trans hA (gl_imp_swap hB)
  exact gl_imp_trans hD
    (.mp (gl_imp_trans_th q (.imp (.imp p (.imp q .false)) .false) (.and p q))
      (gl_iff_mpr (.ax (.andDef p q))))

/-- Conjunction introduction rule: from $\vdash r \to p$ and $\vdash r \to q$ derive
$\vdash r \to p \land q$. -/
theorem gl_and_intro {r p q : GLForm} (hp : GLProves (.imp r p)) (hq : GLProves (.imp r q)) :
    GLProves (.imp r (.and p q)) :=
  .mp (.mp (.ax (.distribImp r q (.and p q))) (gl_imp_trans hp (gl_and_intro_th p q))) hq

/-- Conjunction elimination rule: from $\vdash r \to p \land q$ derive both $\vdash r \to q$ and
$\vdash r \to p$. -/
theorem gl_and_elim {p q r : GLForm} (h : GLProves (.imp r (.and p q))) :
    GLProves (.imp r q) ∧ GLProves (.imp r p) :=
  ⟨gl_imp_trans h (gl_and_right p q), gl_imp_trans h (gl_and_left p q)⟩

/-- Conjunction rule: from $\vdash p$ and $\vdash q$ derive $\vdash p \land q$. -/
theorem gl_and_pair {p q : GLForm} (hp : GLProves p) (hq : GLProves q) : GLProves (.and p q) :=
  .mp (.mp (gl_and_intro_th p q) hp) hq

/-- Uncurrying rule: from $\vdash p \to q \to r$ derive $\vdash p \land q \to r$. -/
theorem gl_uncurry {p q r : GLForm} (h : GLProves (.imp p (.imp q r))) :
    GLProves (.imp (.and p q) r) :=
  .mp (.mp (.ax (.distribImp (.and p q) q r)) (gl_imp_trans (gl_and_left p q) h))
    (gl_and_right p q)

/-- Currying rule: from $\vdash p \land q \to r$ derive $\vdash p \to q \to r$. -/
theorem gl_curry {p q r : GLForm} (h : GLProves (.imp (.and p q) r)) :
    GLProves (.imp p (.imp q r)) :=
  gl_imp_trans (gl_and_intro_th p q) (.mp (gl_imp_trans_th q (.and p q) r) h)

/-- Internal Modus Ponens theorem: $\vdash ((p \to q) \land p) \to q$. -/
theorem gl_modusponens_th (p q : GLForm) : GLProves (.imp (.and (.imp p q) p) q) :=
  gl_uncurry (gl_imp_refl (.imp p q))

/-- Case analysis rule: from $\vdash p \to r$ and $\vdash \neg p \to r$ derive $\vdash r$. -/
theorem gl_cases {p r : GLForm} (h1 : GLProves (.imp p r)) (h2 : GLProves (.imp (.not p) r)) :
    GLProves r := by
  have hnr1 : GLProves (.imp (.not r) (.not p)) := gl_contrapos h1
  have hnr2 : GLProves (.imp (.not r) (.not (.not p))) := gl_contrapos h2
  have hnr3 : GLProves (.imp (.not r) (.imp (.not p) .false)) :=
    gl_imp_trans hnr2 (gl_not_elim (.not p))
  exact gl_by_contra (.mp (.mp (.ax (.distribImp (.not r) (.not p) .false)) hnr3) hnr1)

/-- Disjunction left introduction: $\vdash p \to p \lor q$. -/
theorem gl_or_inl (p q : GLForm) : GLProves (.imp p (.or p q)) := by
  have h1 : GLProves (.imp (.and (.not p) (.not q)) (.not p)) := gl_and_left (.not p) (.not q)
  have h2 : GLProves (.imp p (.not (.and (.not p) (.not q)))) :=
    gl_imp_trans (gl_dni p) (gl_contrapos h1)
  exact gl_imp_trans h2 (gl_iff_mpr (.ax (.orDef p q)))

/-- Disjunction right introduction: $\vdash q \to p \lor q$. -/
theorem gl_or_inr (p q : GLForm) : GLProves (.imp q (.or p q)) := by
  have h1 : GLProves (.imp (.and (.not p) (.not q)) (.not q)) := gl_and_right (.not p) (.not q)
  have h2 : GLProves (.imp q (.not (.and (.not p) (.not q)))) :=
    gl_imp_trans (gl_dni q) (gl_contrapos h1)
  exact gl_imp_trans h2 (gl_iff_mpr (.ax (.orDef p q)))

/-- Disjunction elimination rule: from $\vdash p \to r$ and $\vdash q \to r$ derive
$\vdash p \lor q \to r$. -/
theorem gl_or_elim {p q r : GLForm} (hp : GLProves (.imp p r)) (hq : GLProves (.imp q r)) :
    GLProves (.imp (.or p q) r) := by
  have h1 : GLProves (.imp (.not r) (.not (.not (.and (.not p) (.not q))))) :=
    gl_imp_trans (gl_and_intro (gl_contrapos hp) (gl_contrapos hq))
      (gl_dni (.and (.not p) (.not q)))
  exact gl_imp_trans (gl_iff_mp (.ax (.orDef p q))) (gl_contrapos_rev h1)

/-- Classical law of excluded middle: $\vdash p \lor \neg p$. -/
theorem gl_em (p : GLForm) : GLProves (.or p (.not p)) :=
  gl_cases (gl_or_inl p (.not p)) (gl_or_inr p (.not p))

/-- De Morgan rule: from $\vdash \neg (p \land q)$ derive $\vdash p \to \neg q$. -/
theorem gl_not_and_imp {p q : GLForm} (h : GLProves (.not (.and p q))) :
    GLProves (.imp p (.not q)) := by
  have h1 : GLProves (.imp (.and p q) .false) := .mp (gl_not_elim (.and p q)) h
  exact gl_imp_trans (gl_curry h1) (gl_not_intro q)

/-- From $\vdash \neg (p \land q)$ and $\vdash \neg (p \land \neg q)$ derive $\vdash \neg p$. -/
theorem gl_not_of_not_and_em {p q : GLForm} (h1 : GLProves (.not (.and p q)))
    (h2 : GLProves (.not (.and p (.not q)))) : GLProves (.not p) := by
  have ha : GLProves (.imp p (.not q)) := gl_not_and_imp h1
  have hb : GLProves (.imp p (.not (.not q))) := gl_not_and_imp h2
  have hc : GLProves (.imp p (.imp (.not q) .false)) := gl_imp_trans hb (gl_not_elim (.not q))
  exact .mp (gl_not_intro p) (.mp (.mp (.ax (.distribImp p (.not q) .false)) hc) ha)

/-- Negation of implication left: $\vdash \neg (p \to q) \to p$. -/
theorem gl_not_imp_left (p q : GLForm) : GLProves (.imp (.not (.imp p q)) p) :=
  gl_contrapos_rev (gl_imp_trans (gl_not_elim p)
    (gl_imp_trans (.mp (gl_imp_trans_th p .false q) (gl_ex_falso q)) (gl_dni (.imp p q))))

/-- Negation of implication right: $\vdash \neg (p \to q) \to \neg q$. -/
theorem gl_not_imp_right (p q : GLForm) : GLProves (.imp (.not (.imp p q)) (.not q)) :=
  gl_contrapos (.ax (.addImp q p))

/-- Modus tollens from implication: $\vdash p \land \neg q \to \neg (p \to q)$. -/
theorem gl_and_not_imp_not_imp (p q : GLForm) :
    GLProves (.imp (.and p (.not q)) (.not (.imp p q))) := by
  have hbot : GLProves (.imp (.and (.and p (.not q)) (.imp p q)) .false) := by
    have h_p : GLProves (.imp (.and (.and p (.not q)) (.imp p q)) p) :=
      gl_imp_trans (gl_and_left _ _) (gl_and_left _ _)
    have h_nq : GLProves (.imp (.and (.and p (.not q)) (.imp p q)) (.imp q .false)) :=
      gl_imp_trans (gl_imp_trans (gl_and_left _ _) (gl_and_right _ _)) (gl_not_elim q)
    have h_imp : GLProves (.imp (.and (.and p (.not q)) (.imp p q)) (.imp p q)) :=
      gl_and_right _ _
    have h_q : GLProves (.imp (.and (.and p (.not q)) (.imp p q)) q) :=
      .mp (.mp (.ax (.distribImp _ p q)) h_imp) h_p
    exact .mp (.mp (.ax (.distribImp _ q .false)) h_nq) h_q
  exact gl_imp_trans (gl_curry hbot) (gl_not_intro (.imp p q))

/-- Biconditional symmetry: $\vdash (p \leftrightarrow q) \to (q \leftrightarrow p)$. -/
theorem gl_iff_symm_th (p q : GLForm) : GLProves (.imp (.iff p q) (.iff q p)) :=
  .mp (.mp (.ax (.distribImp (.iff p q) (.imp p q) (.iff q p)))
    (gl_imp_trans (.ax (.iffImp2 p q)) (.ax (.impIff q p)))) (.ax (.iffImp1 p q))

/-- Biconditional transitivity rule. -/
theorem gl_iff_trans {p q r : GLForm} (h1 : GLProves (.iff p q)) (h2 : GLProves (.iff q r)) :
    GLProves (.iff p r) :=
  gl_iff_intro (gl_imp_trans (gl_iff_mp h1) (gl_iff_mp h2))
    (gl_imp_trans (gl_iff_mpr h2) (gl_iff_mpr h1))

/-- Biconditional reflexivity: $\vdash p \leftrightarrow p$. -/
theorem gl_iff_refl (p : GLForm) : GLProves (.iff p p) :=
  gl_iff_intro (gl_imp_refl p) (gl_imp_refl p)

/-- Conjunction congruence under biconditional. -/
theorem gl_and_congr {p₁ p₂ q₁ q₂ : GLForm} (hp : GLProves (.iff p₁ p₂))
    (hq : GLProves (.iff q₁ q₂)) : GLProves (.iff (.and p₁ q₁) (.and p₂ q₂)) :=
  gl_iff_intro
    (gl_and_intro (gl_imp_trans (gl_and_left p₁ q₁) (gl_iff_mp hp))
      (gl_imp_trans (gl_and_right p₁ q₁) (gl_iff_mp hq)))
    (gl_and_intro (gl_imp_trans (gl_and_left p₂ q₂) (gl_iff_mpr hp))
      (gl_imp_trans (gl_and_right p₂ q₂) (gl_iff_mpr hq)))

/-- Conjunction commutativity: $\vdash (p \land q) \leftrightarrow (q \land p)$. -/
theorem gl_and_comm (p q : GLForm) : GLProves (.iff (.and p q) (.and q p)) :=
  gl_iff_intro (gl_and_intro (gl_and_right p q) (gl_and_left p q))
    (gl_and_intro (gl_and_right q p) (gl_and_left q p))

/-- Conjunction associativity: $\vdash ((p \land q) \land r) \leftrightarrow (p \land (q \land r))$.
-/
theorem gl_and_assoc (p q r : GLForm) :
    GLProves (.iff (.and (.and p q) r) (.and p (.and q r))) :=
  gl_iff_intro
    (gl_and_intro (gl_imp_trans (gl_and_left _ _) (gl_and_left _ _))
      (gl_and_intro (gl_imp_trans (gl_and_left _ _) (gl_and_right _ _)) (gl_and_right _ _)))
    (gl_and_intro
      (gl_and_intro (gl_and_left _ _) (gl_imp_trans (gl_and_right _ _) (gl_and_left _ _)))
      (gl_imp_trans (gl_and_right _ _) (gl_and_right _ _)))

/-! ### Normal Modal and $\mathbb{GL}$-Specific Lemmas -/

/-- Modal monotonicity rule (regularity): from $\vdash p \to q$ derive $\vdash \Box p \to \Box q$.
-/
theorem gl_imp_box {p q : GLForm} (h : GLProves (.imp p q)) : GLProves (.imp (.box p) (.box q)) :=
  .mp (.ax (.boxImp p q)) (.nec h)

/-- Modal biconditional distribution: $\vdash \Box(p \leftrightarrow q) \to (\Box p \leftrightarrow
\Box q)$. -/
theorem gl_box_iff_th (p q : GLForm) :
    GLProves (.imp (.box (.iff p q)) (.iff (.box p) (.box q))) := by
  have h1 : GLProves (.imp (.box (.iff p q)) (.imp (.box p) (.box q))) :=
    gl_imp_trans (gl_imp_box (.ax (.iffImp1 p q))) (.ax (.boxImp p q))
  have h2 : GLProves (.imp (.box (.iff p q)) (.imp (.box q) (.box p))) :=
    gl_imp_trans (gl_imp_box (.ax (.iffImp2 p q))) (.ax (.boxImp q p))
  exact .mp (.mp (.ax (.distribImp (.box (.iff p q)) (.imp (.box q) (.box p))
    (.iff (.box p) (.box q))))
    (gl_imp_trans h1 (.ax (.impIff (.box p) (.box q))))) h2

/-- Modal biconditional congruence rule: from $\vdash p \leftrightarrow q$ derive
$\vdash \Box p \leftrightarrow \Box q$. -/
theorem gl_box_iff {p q : GLForm} (h : GLProves (.iff p q)) :
    GLProves (.iff (.box p) (.box q)) :=
  gl_iff_intro (gl_imp_box (gl_iff_mp h)) (gl_imp_box (gl_iff_mpr h))

/-- Necessity distributes over conjunction:
$\vdash \Box(p \land q) \leftrightarrow \Box p \land \Box q$. -/
theorem gl_box_and (p q : GLForm) :
    GLProves (.iff (.box (.and p q)) (.and (.box p) (.box q))) := by
  refine gl_iff_intro
    (gl_and_intro (gl_imp_box (gl_and_left p q)) (gl_imp_box (gl_and_right p q))) ?_
  have h1 : GLProves (.imp (.box p) (.box (.imp q (.and p q)))) :=
    gl_imp_box (gl_and_intro_th p q)
  have h2 : GLProves (.imp (.box p) (.imp (.box q) (.box (.and p q)))) :=
    gl_imp_trans h1 (.ax (.boxImp q (.and p q)))
  exact gl_uncurry h2

/-- Positive introspection (axiom 4) is derivable in $\mathbb{GL}$: $\vdash \Box p \to \Box\Box p$.
-/
theorem gl_axiom_4 (p : GLForm) : GLProves (.imp (.box p) (.box (.box p))) := by
  let q := GLForm.and p (.box p)
  have h1 : GLProves (.imp p (.imp (.box q) q)) := by
    have ha : GLProves (.imp (.box q) (.box p)) := gl_imp_box (gl_and_left p (.box p))
    exact gl_imp_swap (gl_imp_trans ha (gl_imp_swap (gl_and_intro_th p (.box p))))
  have h2 : GLProves (.imp (.box p) (.box (.imp (.box q) q))) := gl_imp_box h1
  have h3 : GLProves (.imp (.box p) (.box q)) := gl_imp_trans h2 (.ax (.lob q))
  exact gl_imp_trans h3 (gl_imp_box (gl_and_right p (.box p)))

/-- Löb's rule: from $\vdash \Box p \to p$ derive $\vdash p$. -/
theorem gl_lob_rule {p : GLForm} (h : GLProves (.imp (.box p) p)) : GLProves p :=
  .mp h (.mp (.ax (.lob p)) (.nec h))

/-- Reflexive necessity strengthening in $\mathbb{GL}$: $\vdash \Box p \to \Box \dot{\Box} p$. -/
theorem gl_box_imp_box_dotbox (p : GLForm) : GLProves (.imp (.box p) (.box p.dotbox)) := by
  rw [dotbox_def]
  exact gl_imp_trans (gl_and_intro (gl_imp_refl (.box p)) (gl_axiom_4 p))
    (gl_iff_mpr (gl_box_and p (.box p)))

/-! ### Finite List Conjunctions -/

/-- Iterated conjunction of a list of formulas: `conjList [] = True`, `conjList [p] = p`, and
`conjList (p :: q :: tl) = p ∧ conjList (q :: tl)`. -/
def conjList : List GLForm → GLForm
  | [] => .true
  | [p] => p
  | p :: q :: tl => .and p (conjList (q :: tl))

lemma conjList_def (l : List GLForm) :
    conjList l = match l with
      | [] => .true
      | [p] => p
      | p :: q :: tl => .and p (conjList (q :: tl)) := by
  cases l with
  | nil => rfl
  | cons p tl => cases tl <;> rfl

@[simp, grind =]
theorem conjList_nil : conjList [] = .true := by rfl

@[simp, grind =]
theorem conjList_singleton (p : GLForm) : conjList [p] = p := by rfl

/-- Exact conditional recursion step `conjList (p :: X) = if X = [] then p else p ∧ conjList X`. -/
theorem conjList_cons (p : GLForm) (X : List GLForm) :
    conjList (p :: X) = if X = [] then p else .and p (conjList X) := by
  cases X <;> rfl

/-- Cons clause when the tail is nonempty. -/
theorem conjList_cons_of_ne_nil (p : GLForm) {l : List GLForm} (hl : l ≠ []) :
    conjList (p :: l) = .and p (conjList l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

/-- In $\mathbb{GL}$, `conjList (p :: l)` is provably equivalent to `p ∧ conjList l`. -/
theorem gl_conjList_cons (p : GLForm) (l : List GLForm) :
    GLProves (.iff (conjList (p :: l)) (.and p (conjList l))) := by
  cases l with
  | nil =>
    exact gl_iff_intro (gl_and_intro (gl_imp_refl p) (gl_add_assum p gl_truth))
      (gl_and_left p .true)
  | cons q tl =>
    exact gl_iff_refl (.and p (conjList (q :: tl)))

/-- Every member of a list `l` is $\mathbb{GL}$-implied by `conjList l`. -/
theorem gl_conjList_imp_mem {l : List GLForm} {p : GLForm} (hp : p ∈ l) :
    GLProves (.imp (conjList l) p) := by
  induction l with
  | nil => cases hp
  | cons q tl ih =>
    have heq := gl_iff_mp (gl_conjList_cons q tl)
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact gl_imp_trans heq (gl_and_left _ _)
    · exact gl_imp_trans heq (gl_imp_trans (gl_and_right _ _) (ih hmem))

/-- If `r` implies every member of `l` in $\mathbb{GL}$, then `r` implies `conjList l`. -/
theorem gl_imp_conjList {r : GLForm} {l : List GLForm}
    (h : ∀ p ∈ l, GLProves (.imp r p)) : GLProves (.imp r (conjList l)) := by
  induction l with
  | nil => exact gl_add_assum r gl_truth
  | cons q tl ih =>
    have hq := h q List.mem_cons_self
    have htl := ih (fun p hp ↦ h p (List.mem_cons_of_mem q hp))
    exact gl_imp_trans (gl_and_intro hq htl) (gl_iff_mpr (gl_conjList_cons q tl))

/-- Subset monotonicity of `conjList` in $\mathbb{GL}$: if every element of `A` lies in `B`, then
$\mathbb{GL} \vdash \bigwedge B \to \bigwedge A$. -/
theorem gl_conjList_imp_conjList_of_subset {A B : List GLForm} (hsub : ∀ q ∈ A, q ∈ B) :
    GLProves (.imp (conjList B) (conjList A)) :=
  gl_imp_conjList fun q hq ↦ gl_conjList_imp_mem (hsub q hq)

/-- Append characterization for `conjList` in $\mathbb{GL}$:
$\mathbb{GL} \vdash \bigwedge (A ++ B) \leftrightarrow (\bigwedge A \land \bigwedge B)$. -/
theorem gl_conjList_append (A B : List GLForm) :
    GLProves (.iff (conjList (A ++ B)) (.and (conjList A) (conjList B))) := by
  refine gl_iff_intro
    (gl_and_intro (gl_conjList_imp_conjList_of_subset fun _ h ↦ List.mem_append_left B h)
      (gl_conjList_imp_conjList_of_subset fun _ h ↦ List.mem_append_right A h)) ?_
  refine gl_imp_conjList fun q hq ↦ ?_
  rcases List.mem_append.mp hq with hA | hB
  · exact gl_imp_trans (gl_and_left _ _) (gl_conjList_imp_mem hA)
  · exact gl_imp_trans (gl_and_right _ _) (gl_conjList_imp_mem hB)

/-- Modal distribution over list conjunctions:
$\mathbb{GL} \vdash \Box\bigwedge X \leftrightarrow \bigwedge (\mathrm{map}\;\Box\;X)$. -/
theorem conjList_map_box (X : List GLForm) :
    GLProves (.iff (.box (conjList X)) (conjList (X.map .box))) := by
  induction X with
  | nil =>
    exact gl_iff_intro (gl_add_assum _ gl_truth) (gl_add_assum _ (.nec gl_truth))
  | cons p tl ih =>
    have h1 : GLProves (.iff (.box (conjList (p :: tl))) (.box (.and p (conjList tl)))) :=
      gl_box_iff (gl_conjList_cons p tl)
    have h2 : GLProves (.iff (.box (.and p (conjList tl))) (.and (.box p) (.box (conjList tl)))) :=
      gl_box_and p (conjList tl)
    have h3 : GLProves (.iff (.and (.box p) (.box (conjList tl)))
        (.and (.box p) (conjList (tl.map .box)))) :=
      gl_and_congr (gl_iff_refl (.box p)) ih
    have h4 : GLProves (.iff (.and (.box p) (conjList (tl.map .box)))
        (conjList (.box p :: tl.map .box))) :=
      gl_iff_intro (gl_iff_mpr (gl_conjList_cons (.box p) (tl.map .box)))
        (gl_iff_mp (gl_conjList_cons (.box p) (tl.map .box)))
    exact gl_iff_trans h1 (gl_iff_trans h2 (gl_iff_trans h3 h4))

end Papers.arxiv_2205_03659.GLForm
