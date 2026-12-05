module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04593.BooleanOperations
import Mathlib.Tactic.FinCases

/-!
# Duality, $C$-Minors, and $\mathsf{I}$-Minor Elimination for Boolean Operations

This module formalizes the general Section 5 lemmas from Miguel Couceiro and Erkko Lehtonen,
*Galois theory for analogical classifiers* (`arXiv:2205.04593v1`): the duality principle, basic
preservation criteria, $\mathsf{I}$-invariance, $C$-minors, $\mathsf{I}$-minor exclusion lemmas,
the constant-class criterion, general $\mathsf{I}$-minor elimination theorems outside
$\mathsf{C}, \mathsf{L}, \mathsf{\Omega(1)}, \mathsf{I}, \mathsf{N}$, and the proof note showing
that $\uparrow$ and $\downarrow$ have no $\mathsf{I}$-minors in
$\{\mathrm{id}, +, \leftrightarrow, \nrightarrow, \rightarrow\}$. All proofs are carried out under
standard Lean axioms.

## Main declarations

- `preserves_iff_dualOp_preserves_negRel`, `pol_eq_dualSet_pol_negRel`,
  `analogicalClassifiers_eq_dualSet_negRel`: duality principle
  $\mathrm{Pol}(R, S) = \mathrm{Pol}(\overline{R}, \overline{S})^{\mathrm{d}}$.
- `idOp_mem_pol_iff`, `negOp_mem_pol_iff`, `constOp_mem_pol_of_const_mem`,
  `classC_subset_pol_of_consts_mem`, `pol_singleton_mono`: inclusion and monotonicity criteria.
- `IsCMinor`, `IsMinorEquiv`, `not_mem_of_idOp_or_negOp_not_mem`,
  `tripleSumOp_not_mem_of_xorOp_not_mem`, `medianOp_not_mem_of_andOp_or_orOp_not_mem`:
  $C$-minors and $\mathsf{I}$-minor exclusion lemmas.
- `pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem`, `exists_classI_minor_of_not_mem_classL`,
  `exists_classI_minor_binary_of_not_mem_classOmegaOne`, `exists_classI_minor_of_not_mem_classI`,
  `exists_classI_minor_of_not_mem_classN`: $\mathsf{I}$-minor elimination theorems.
- `nandOp_not_mem_classN_and_not_isCMinor_classI`,
  `norOp_not_mem_classN_and_not_isCMinor_classI`: non-existence of $\mathsf{I}$-minors in
  $\{\mathrm{id}, +, \leftrightarrow, \rightarrow, \nrightarrow\}$ for $\uparrow$ and $\downarrow$.

## Source correspondence

- Section 5, Lemma 11 (`\label{lem:dual}`, lines 670–683):
  `preserves_iff_dualOp_preserves_negRel`, `pol_eq_dualSet_pol_negRel`,
  `analogicalClassifiers_eq_dualSet_negRel`.
- Section 5, Fact 12 (`\label{lem:inc}`, lines 686–697): `idOp_mem_pol_iff`,
  `negOp_mem_pol_iff`, `constOp_mem_pol_of_const_mem`.
- Section 5, lines 703–709 & Lemma 13 (`\label{lem:Pol-easy}`, lines 711–742): `IsCMinor`,
  `IsMinorEquiv`, `not_mem_of_idOp_or_negOp_not_mem`, `tripleSumOp_not_mem_of_xorOp_not_mem`,
  `medianOp_not_mem_of_andOp_or_orOp_not_mem`,
  `not_mem_pol_boolAnalogy_of_idOp_or_negOp_not_mem`,
  `tripleSumOp_not_mem_pol_boolAnalogy_of_xorOp_not_mem`,
  `medianOp_not_mem_pol_boolAnalogy_of_andOp_or_orOp_not_mem`.
- Section 5, Lemma 14 (`\label{lem:C}`, lines 744–755) & $\mathsf{I}$-minor elimination:
  `pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem`,
  `pol_boolAnalogy_eq_classC_of_idOp_not_mem_of_negOp_not_mem`,
  `exists_classI_minor_of_not_mem_classL`, `exists_classI_minor_binary_of_not_mem_classOmegaOne`,
  `exists_classI_minor_of_not_mem_classI`, `exists_classI_minor_of_not_mem_classN`.

## Formalization Notes

- In Section 5, proof of Proposition 22 (line 994), the prose states that every Boolean function
  outside $\mathsf{N} \cup \{\mathrm{id}\}$ has an $\mathsf{I}$-minor in
  $\{+, \leftrightarrow, \nrightarrow, \rightarrow\}$. Because operations in $\mathsf{I}$ are
  monotone, the antitone Sheffer operations $\uparrow$ and $\downarrow$ have no $\mathsf{I}$-minors
  in $\{\mathrm{id}, +, \leftrightarrow, \rightarrow, \nrightarrow\}$
  (`nandOp_not_mem_classN_and_not_isCMinor_classI`,
  `norOp_not_mem_classN_and_not_isCMinor_classI`); instead, every operation outside $\mathsf{N}$
  has an $\mathsf{I}$-minor in $\{\mathrm{id}, \uparrow, \downarrow\}$
  (`exists_classI_minor_of_not_mem_classN`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

/-! ### Duality lemma and basic preservation facts -/

/-- An operation $f$ preserves a Boolean relational constraint $(R, S)$ if and only if its dual
$f^{\mathrm{d}}$ preserves the negated constraint $(\overline{R}, \overline{S})$. -/
theorem preserves_iff_dualOp_preserves_negRel {m : ℕ+} (R S : Rel Bool m) (f : MultiOp Bool) :
    Preserves f ⟨m, R, S⟩ ↔ Preserves (dualOp f) ⟨m, negRel R, negRel S⟩ := by
  rcases f with ⟨n, φ⟩; constructor
  · intro hf cols hcols
    rw [mem_negRel_iff]
    have h_eq : negTuple (evalMatrix (dualOp ⟨n, φ⟩).toFun cols) =
        evalMatrix φ (fun i ↦ negTuple (cols i)) := by
      funext j
      change (!(!(φ (negTuple fun i ↦ cols i j)))) = φ (fun i ↦ !(cols i j))
      rw [Bool.not_not]; rfl
    rw [h_eq]; exact hf (fun i ↦ negTuple (cols i)) hcols
  · intro hf cols hcols
    have h := hf (fun i ↦ negTuple (cols i)) (fun i ↦ by simpa using hcols i)
    rw [mem_negRel_iff] at h
    have h_eq : negTuple (evalMatrix (dualOp ⟨n, φ⟩).toFun (fun i ↦ negTuple (cols i))) =
        evalMatrix φ cols := by
      funext j
      change (!(!(φ (negTuple fun i ↦ !(cols i j))))) = φ (fun i ↦ cols i j)
      rw [Bool.not_not]; exact congrArg φ (funext fun i ↦ Bool.not_not (cols i j))
    rwa [h_eq] at h

/-- Duality identity for polymorphism classes of Boolean relational constraints:
$\mathrm{Pol}(R, S) = \mathrm{Pol}(\overline{R}, \overline{S})^{\mathrm{d}}$. -/
theorem pol_eq_dualSet_pol_negRel {m : ℕ+} (R S : Rel Bool m) :
    pol {⟨m, R, S⟩} = dualSet (pol {⟨m, negRel R, negRel S⟩}) := by
  ext f; simp only [mem_pol_iff, Set.mem_singleton_iff, forall_eq, mem_dualSet_iff]
  exact preserves_iff_dualOp_preserves_negRel R S f

/-- Duality identity for Boolean analogical classifier classes:
$\mathsf{AP}(R, S) = \mathsf{AP}(\overline{R}, \overline{S})^{\mathrm{d}}$. -/
theorem analogicalClassifiers_eq_dualSet_negRel (R S : QuatRel Bool) :
    analogicalClassifiers R S = dualSet (analogicalClassifiers (negRel R) (negRel S)) := by
  rw [analogicalClassifiers_eq_pol_derivedRel, analogicalClassifiers_eq_pol_derivedRel,
    ← negRel_derivedRel]; exact pol_eq_dualSet_pol_negRel R (derivedRel S)

/-- The unary identity operation $\mathrm{id}$ belongs to $\mathrm{Pol}(R, S)$ if and only if
$R \subseteq S$. -/
theorem idOp_mem_pol_iff {m : ℕ+} (R S : Rel Bool m) :
    idOp ∈ pol {⟨m, R, S⟩} ↔ R ⊆ S := by
  simp only [mem_pol_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h a ha ↦ h (fun _ ↦ a) (fun _ ↦ ha), fun h cols hcols ↦ h (hcols 0)⟩

/-- The unary negation operation $\neg$ belongs to $\mathrm{Pol}(R, S)$ if and only if
$\overline{R} \subseteq S$. -/
theorem negOp_mem_pol_iff {m : ℕ+} (R S : Rel Bool m) :
    negOp ∈ pol {⟨m, R, S⟩} ↔ negRel R ⊆ S := by
  simp only [mem_pol_iff, Set.mem_singleton_iff, forall_eq]; constructor
  · intro h a ha
    have h' : evalMatrix (fun x : Fin (1 : ℕ+) → Bool ↦ !(x 0)) (fun _ ↦ negTuple a) ∈ S :=
      h (fun _ ↦ negTuple a) (fun _ ↦ ha)
    have h_eq : evalMatrix (fun x : Fin (1 : ℕ+) → Bool ↦ !(x 0)) (fun _ ↦ negTuple a) = a :=
      funext fun j ↦ Bool.not_not (a j)
    rwa [h_eq] at h'
  · intro h cols hcols
    change negTuple (cols 0) ∈ S
    exact h (by simpa using hcols 0)

/-- For $b \in \{0, 1\}$, if the constant tuple $(b, \dots, b)$ belongs to $S$, then every
$n$-ary constant operation with value $b$ belongs to $\mathrm{Pol}(R, S)$. -/
theorem constOp_mem_pol_of_const_mem {m n : ℕ+} (R S : Rel Bool m) (b : Bool)
    (hb : (fun _ : Fin m ↦ b) ∈ S) : constOp n b ∈ pol {⟨m, R, S⟩} := by
  simp only [mem_pol_iff, Set.mem_singleton_iff, forall_eq]; exact fun _ _ ↦ hb

/-- If both constant tuples $\mathbf{0}$ and $\mathbf{1}$ belong to $S$, then
$\mathsf{C} \subseteq \mathrm{Pol}(R, S)$. -/
theorem classC_subset_pol_of_consts_mem {m : ℕ+} (R S : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ S) (h1 : (fun _ : Fin m ↦ true) ∈ S) :
    classC ⊆ pol {⟨m, R, S⟩} := by
  rintro f ⟨b, hf⟩; rw [hf]; cases b <;> [exact constOp_mem_pol_of_const_mem R S false h0;
    exact constOp_mem_pol_of_const_mem R S true h1]

/-- Relaxation monotonicity of polymorphism classes for a single relational constraint: if
$R_1 \subseteq R_2$ and $S_2 \subseteq S_1$, then $\mathrm{Pol}(R_2, S_2) \subseteq
\mathrm{Pol}(R_1, S_1)$. -/
theorem pol_singleton_mono {A B : Type*} {m : ℕ+} {R₁ R₂ : Rel A m} {S₁ S₂ : Rel B m}
    (hR : R₁ ⊆ R₂) (hS : S₂ ⊆ S₁) : pol {⟨m, R₂, S₂⟩} ⊆ pol {⟨m, R₁, S₁⟩} := by
  intro f hf c hc cols hcols; rw [Set.mem_singleton_iff] at hc; subst hc
  exact hS (hf ⟨m, R₂, S₂⟩ (Set.mem_singleton _) cols fun i ↦ hR (hcols i))

/-! ### $\mathsf{I}$-invariance, $C$-minors, and exclusion lemmas -/

/-- Any Boolean relation $R \subseteq \{0, 1\}^m$ containing the constant tuples $\mathbf{0}$ and
$\mathbf{1}$ is invariant under $\mathsf{I}$ ($R \in \mathrm{Inv}\ \mathsf{I}$). -/
theorem mem_invRel_classI_of_consts_mem {m : ℕ+} (R : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ R) (h1 : (fun _ : Fin m ↦ true) ∈ R) :
    ⟨m, R⟩ ∈ invRel classI := by
  rintro f hf cols hcols
  rw [mem_classI_iff] at hf
  rcases hf with hf | hf
  · rw [mem_projections_iff] at hf; rcases hf with ⟨i, hi⟩
    have h_eq : evalMatrix f.toFun cols = cols i := funext fun j ↦ hi (fun k ↦ cols k j)
    change evalMatrix f.toFun cols ∈ R; rw [h_eq]; exact hcols i
  · exact classC_subset_pol_of_consts_mem R R h0 h1 hf ⟨m, R, R⟩ (Set.mem_singleton _) cols hcols

/-- If the constant tuples $\mathbf{0}$ and $\mathbf{1}$ belong to $R$, then $\mathrm{Pol}(R, S)$
is stable under right composition with $\mathsf{I}$. -/
theorem isRightStable_pol_classI {m : ℕ+} (R S : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ R := by decide)
    (h1 : (fun _ : Fin m ↦ true) ∈ R := by decide) :
    IsRightStable (pol {⟨m, R, S⟩}) classI := by
  have hinv := mem_invRel_classI_of_consts_mem R h0 h1
  rintro h ⟨n, f, g, hf, hg, hh⟩ c hc cols hcols
  rw [Set.mem_singleton_iff] at hc; subst hc; rw [hh, evalMatrix_compFunc]
  exact hf ⟨m, R, S⟩ (Set.mem_singleton _) (fun i ↦ evalMatrix (g i) cols)
    (fun i ↦ hinv ⟨h.arity, g i⟩ (hg i) cols hcols)

/-- If $\mathbf{0}, \mathbf{1} \in S$ and $R \subseteq S$, then
$\mathsf{I} \subseteq \mathrm{Pol}(R, S)$. -/
theorem classI_subset_pol_of_subset {m : ℕ+} (R S : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ S := by decide)
    (h1 : (fun _ : Fin m ↦ true) ∈ S := by decide) (hRS : R ⊆ S) :
    classI ⊆ pol {⟨m, R, S⟩} := by
  rintro f hf
  rw [mem_classI_iff] at hf
  rcases hf with hf | hf
  · rw [mem_projections_iff] at hf; rcases hf with ⟨i, hi⟩
    intro c hc cols hcols; rw [Set.mem_singleton_iff] at hc; subst hc
    have h_eq : evalMatrix f.toFun cols = cols i := funext fun j ↦ hi (fun k ↦ cols k j)
    change evalMatrix f.toFun cols ∈ S; rw [h_eq]; exact hRS (hcols i)
  · exact classC_subset_pol_of_consts_mem R S h0 h1 hf

/-- If $\mathbf{0}, \mathbf{1} \in S$ and $\overline{R} \subseteq S$, then
$\mathsf{N} \subseteq \mathrm{Pol}(R, S)$. -/
theorem classN_subset_pol_of_negRel_subset {m : ℕ+} (R S : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ S := by decide)
    (h1 : (fun _ : Fin m ↦ true) ∈ S := by decide)
    (hRS : negRel R ⊆ S) : classN ⊆ pol {⟨m, R, S⟩} := by
  rintro f hf
  rw [mem_classN_iff] at hf
  rcases hf with hf | hf
  · rw [mem_outerNegSet_projections_iff] at hf; rcases hf with ⟨i, hi⟩
    intro c hc cols hcols; rw [Set.mem_singleton_iff] at hc; subst hc
    have h_eq : evalMatrix f.toFun cols = negTuple (cols i) :=
      funext fun j ↦ hi (fun k ↦ cols k j)
    change evalMatrix f.toFun cols ∈ S; rw [h_eq]; exact hRS (by simpa using hcols i)
  · exact classC_subset_pol_of_consts_mem R S h0 h1 hf

/-- If $\mathbf{0}, \mathbf{1} \in S$, $R \subseteq S$, and $\overline{R} \subseteq S$, then
$\mathsf{\Omega(1)} \subseteq \mathrm{Pol}(R, S)$. -/
theorem classOmegaOne_subset_pol {m : ℕ+} (R S : Rel Bool m)
    (h0 : (fun _ : Fin m ↦ false) ∈ S := by decide)
    (h1 : (fun _ : Fin m ↦ true) ∈ S := by decide)
    (hRS : R ⊆ S) (hnegRS : negRel R ⊆ S) : classOmegaOne ⊆ pol {⟨m, R, S⟩} := by
  rintro f hf
  rw [mem_classOmegaOne_iff] at hf
  rcases hf with hf | hf | hf
  · exact classI_subset_pol_of_subset R S h0 h1 hRS (mem_classI_iff.mpr (Or.inl hf))
  · exact classN_subset_pol_of_negRel_subset R S h0 h1 hnegRS (mem_classN_iff.mpr (Or.inl hf))
  · exact classC_subset_pol_of_consts_mem R S h0 h1 hf

/-- A function $f \in \mathcal{F}_{AB}$ is a $C$-minor of $g \in \mathcal{F}_{AB}$ (for
$C \subseteq \mathcal{O}_A$) if $f \in \{g\} C$. -/
def IsCMinor {A B : Type*} (C : Set (MultiOp A)) (f g : MultiFunc A B) : Prop :=
  f ∈ compSet {g} C

theorem isCMinor_iff {A B : Type*} (C : Set (MultiOp A)) (f g : MultiFunc A B) :
    IsCMinor C f g ↔
      ∃ (n : ℕ+) (φ : (Fin n → A) → B) (h : Fin n → (Fin f.arity → A) → A),
        (⟨n, φ⟩ : MultiFunc A B) = g ∧
        (∀ i, (⟨f.arity, h i⟩ : MultiOp A) ∈ C) ∧
        f.toFun = compFunc φ h := by
  simp [IsCMinor, mem_compSet_iff]

/-- Two functions $f, g \in \mathcal{F}_{AB}$ are minor-equivalent ($f \equiv g$) if each is a
minor of the other. -/
def IsMinorEquiv {A B : Type*} (f g : MultiFunc A B) : Prop := IsMinor f g ∧ IsMinor g f

theorem isMinorEquiv_iff {A B : Type*} (f g : MultiFunc A B) :
    IsMinorEquiv f g ↔ IsMinor f g ∧ IsMinor g f := Iff.rfl

/-- For $C = \mathcal{J}_A$, being a $C$-minor coincides with being a minor ($f \le g$). -/
theorem isCMinor_projections_iff_isMinor {A B : Type*} (f g : MultiFunc A B) :
    IsCMinor (projections A) f g ↔ IsMinor f g :=
  (isMinor_iff_mem_compSet_projections f g).symm

/-- If $C$ is closed under composition ($C C \subseteq C$), the $C$-minor relation is
transitive. -/
theorem IsCMinor.trans {A B : Type*} {C : Set (MultiOp A)} (hC : compSet C C ⊆ C)
    {f g h : MultiFunc A B} (hfg : IsCMinor C f g) (hgh : IsCMinor C g h) : IsCMinor C f h :=
  compSet_mono_right {h} hC (compSet_assoc {h} C C (compSet_mono_left C
    (Set.singleton_subset_iff.mpr hgh) hfg))

/-- If $K \subseteq \mathcal{F}_{AB}$ is right-stable under $C$, $f$ is a $C$-minor of $g$, and
$f \notin K$, then $g \notin K$. -/
theorem not_mem_of_isCMinor_not_mem {A B : Type*} {K : Set (MultiFunc A B)}
    {C : Set (MultiOp A)} (hK : IsRightStable K C) {f g : MultiFunc A B}
    (hfg : IsCMinor C f g) (hf : f ∉ K) : g ∉ K :=
  fun hg ↦ hf (hK (compSet_mono_left C (Set.singleton_subset_iff.mpr hg) hfg))

private theorem isCMinor_classI_of_fix_left (u : MultiOp Bool) (hu : u.arity = 1)
    (φ : (Fin (2 : ℕ+) → Bool) → Bool) (b : Bool)
    (h : ∀ x : Bool, u.toFun (fun _ ↦ x) = φ ![b, x] := by decide) : IsCMinor classI u ⟨2, φ⟩ := by
  rcases u with ⟨n, ψ⟩; dsimp at hu; subst hu; dsimp at h
  refine ⟨2, φ, ![fun _ ↦ b, fun a ↦ a 0], rfl, ?_, funext fun a ↦ ?_⟩
  · intro (i : Fin 2); fin_cases i <;>
      [exact mem_classI_iff.mpr (Or.inr (constOp_mem_classC 1 b));
       exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 1 0))]
  · have ha : a = fun _ ↦ a 0 := by funext (i : Fin 1); fin_cases i; rfl
    exact (congrArg ψ ha).trans ((h (a 0)).trans (congrArg φ (by
      funext (i : Fin 2); fin_cases i <;> rfl)))

private theorem isCMinor_classI_of_fix_right (u : MultiOp Bool) (hu : u.arity = 1)
    (φ : (Fin (2 : ℕ+) → Bool) → Bool) (b : Bool)
    (h : ∀ x : Bool, u.toFun (fun _ ↦ x) = φ ![x, b] := by decide) : IsCMinor classI u ⟨2, φ⟩ := by
  rcases u with ⟨n, ψ⟩; dsimp at hu; subst hu; dsimp at h
  refine ⟨2, φ, ![fun a ↦ a 0, fun _ ↦ b], rfl, ?_, funext fun a ↦ ?_⟩
  · intro (i : Fin 2); fin_cases i <;>
      [exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 1 0));
       exact mem_classI_iff.mpr (Or.inr (constOp_mem_classC 1 b))]
  · have ha : a = fun _ ↦ a 0 := by funext (i : Fin 1); fin_cases i; rfl
    exact (congrArg ψ ha).trans ((h (a 0)).trans (congrArg φ (by
      funext (i : Fin 2); fin_cases i <;> rfl)))

private theorem isCMinor_classI_of_ternary_fix_last (φ : (Fin (2 : ℕ+) → Bool) → Bool)
    (ψ : (Fin (3 : ℕ+) → Bool) → Bool) (b : Bool)
    (h : ∀ x y : Bool, φ ![x, y] = ψ ![x, y, b] := by decide) : IsCMinor classI ⟨2, φ⟩ ⟨3, ψ⟩ := by
  refine ⟨3, ψ, ![fun a ↦ a 0, fun a ↦ a 1, fun _ ↦ b], rfl, ?_, funext fun a ↦ ?_⟩
  · intro (i : Fin 3); fin_cases i <;>
      [exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 2 0));
       exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 2 1));
       exact mem_classI_iff.mpr (Or.inr (constOp_mem_classC 2 b))]
  · have ha : a = ![a 0, a 1] := by funext (i : Fin 2); fin_cases i <;> rfl
    change φ a = ψ (fun i ↦ (![fun x : Fin (2 : ℕ+) → Bool ↦ x 0, fun x ↦ x 1, fun _ ↦ b] i) a)
    rw [ha, h (a 0) (a 1)]; congr 1; funext (i : Fin 3); fin_cases i <;> rfl

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $+$. -/
theorem isCMinor_classI_idOp_xorOp : IsCMinor classI idOp xorOp :=
  isCMinor_classI_of_fix_right idOp idOp_arity xorOp.toFun false

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $\leftrightarrow$. -/
theorem isCMinor_classI_idOp_iffOp : IsCMinor classI idOp iffOp :=
  isCMinor_classI_of_fix_right idOp idOp_arity iffOp.toFun true

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $\rightarrow$. -/
theorem isCMinor_classI_idOp_impOp : IsCMinor classI idOp impOp :=
  isCMinor_classI_of_fix_left idOp idOp_arity impOp.toFun true

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $\nrightarrow$. -/
theorem isCMinor_classI_idOp_nimpOp : IsCMinor classI idOp nimpOp :=
  isCMinor_classI_of_fix_right idOp idOp_arity nimpOp.toFun false

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $\wedge$. -/
theorem isCMinor_classI_idOp_andOp : IsCMinor classI idOp andOp :=
  isCMinor_classI_of_fix_right idOp idOp_arity andOp.toFun true

/-- The identity operation $\mathrm{id}$ is an $\mathsf{I}$-minor of $\vee$. -/
theorem isCMinor_classI_idOp_orOp : IsCMinor classI idOp orOp :=
  isCMinor_classI_of_fix_right idOp idOp_arity orOp.toFun false

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $+$. -/
theorem isCMinor_classI_negOp_xorOp : IsCMinor classI negOp xorOp :=
  isCMinor_classI_of_fix_right negOp negOp_arity xorOp.toFun true

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $\leftrightarrow$. -/
theorem isCMinor_classI_negOp_iffOp : IsCMinor classI negOp iffOp :=
  isCMinor_classI_of_fix_right negOp negOp_arity iffOp.toFun false

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $\rightarrow$. -/
theorem isCMinor_classI_negOp_impOp : IsCMinor classI negOp impOp :=
  isCMinor_classI_of_fix_right negOp negOp_arity impOp.toFun false

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $\nrightarrow$. -/
theorem isCMinor_classI_negOp_nimpOp : IsCMinor classI negOp nimpOp :=
  isCMinor_classI_of_fix_left negOp negOp_arity nimpOp.toFun true

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $\uparrow$. -/
theorem isCMinor_classI_negOp_nandOp : IsCMinor classI negOp nandOp :=
  isCMinor_classI_of_fix_right negOp negOp_arity nandOp.toFun true

/-- The negation operation $\neg$ is an $\mathsf{I}$-minor of $\downarrow$. -/
theorem isCMinor_classI_negOp_norOp : IsCMinor classI negOp norOp :=
  isCMinor_classI_of_fix_right negOp negOp_arity norOp.toFun false

/-- Binary addition $+$ is an $\mathsf{I}$-minor of the ternary triple sum $\oplus_3$. -/
theorem isCMinor_classI_xorOp_tripleSumOp : IsCMinor classI xorOp tripleSumOp :=
  isCMinor_classI_of_ternary_fix_last xorOp.toFun tripleSumOp.toFun false

/-- Conjunction $\wedge$ is an $\mathsf{I}$-minor of the ternary median operation $\mu$. -/
theorem isCMinor_classI_andOp_medianOp : IsCMinor classI andOp medianOp :=
  isCMinor_classI_of_ternary_fix_last andOp.toFun medianOp.toFun false

/-- Disjunction $\vee$ is an $\mathsf{I}$-minor of the ternary median operation $\mu$. -/
theorem isCMinor_classI_orOp_medianOp : IsCMinor classI orOp medianOp :=
  isCMinor_classI_of_ternary_fix_last orOp.toFun medianOp.toFun true

/-- If $K$ is right-stable under $\mathsf{I}$ and either $\mathrm{id} \notin K$ or $\neg \notin K$,
then $+, \leftrightarrow, \rightarrow, \nrightarrow \notin K$. -/
theorem not_mem_of_idOp_or_negOp_not_mem {K : Set (MultiOp Bool)} (hK : IsRightStable K classI)
    (h : idOp ∉ K ∨ negOp ∉ K) : xorOp ∉ K ∧ iffOp ∉ K ∧ impOp ∉ K ∧ nimpOp ∉ K := by
  rcases h with hid | hneg
  · exact ⟨not_mem_of_isCMinor_not_mem hK isCMinor_classI_idOp_xorOp hid,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_idOp_iffOp hid,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_idOp_impOp hid,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_idOp_nimpOp hid⟩
  · exact ⟨not_mem_of_isCMinor_not_mem hK isCMinor_classI_negOp_xorOp hneg,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_negOp_iffOp hneg,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_negOp_impOp hneg,
      not_mem_of_isCMinor_not_mem hK isCMinor_classI_negOp_nimpOp hneg⟩

/-- If $K$ is right-stable under $\mathsf{I}$ and $+ \notin K$, then $\oplus_3 \notin K$. -/
theorem tripleSumOp_not_mem_of_xorOp_not_mem {K : Set (MultiOp Bool)}
    (hK : IsRightStable K classI) (h : xorOp ∉ K) : tripleSumOp ∉ K :=
  not_mem_of_isCMinor_not_mem hK isCMinor_classI_xorOp_tripleSumOp h

/-- If $K$ is right-stable under $\mathsf{I}$ and either $\wedge \notin K$ or $\vee \notin K$, then
$\mu \notin K$. -/
theorem medianOp_not_mem_of_andOp_or_orOp_not_mem {K : Set (MultiOp Bool)}
    (hK : IsRightStable K classI) (h : andOp ∉ K ∨ orOp ∉ K) : medianOp ∉ K :=
  h.elim (not_mem_of_isCMinor_not_mem hK isCMinor_classI_andOp_medianOp)
    (not_mem_of_isCMinor_not_mem hK isCMinor_classI_orOp_medianOp)

/-- Specialization of the binary exclusion criterion to $\mathrm{Pol}(R_i, R'_j)$ for any
$i, j \in [5]$. -/
theorem not_mem_pol_boolAnalogy_of_idOp_or_negOp_not_mem (i j : Fin 5)
    (h : idOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} ∨
      negOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))}) :
    xorOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} ∧
    iffOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} ∧
    impOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} ∧
    nimpOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} :=
  not_mem_of_idOp_or_negOp_not_mem
    (isRightStable_pol_classI (boolAnalogy i) (derivedRel (boolAnalogy j))
      (const_mem_boolAnalogy i false) (const_mem_boolAnalogy i true)) h

/-- Specialization of the triple-sum exclusion criterion to $\mathrm{Pol}(R_i, R'_j)$ for any
$i, j \in [5]$. -/
theorem tripleSumOp_not_mem_pol_boolAnalogy_of_xorOp_not_mem (i j : Fin 5)
    (h : xorOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))}) :
    tripleSumOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} :=
  tripleSumOp_not_mem_of_xorOp_not_mem
    (isRightStable_pol_classI (boolAnalogy i) (derivedRel (boolAnalogy j))
      (const_mem_boolAnalogy i false) (const_mem_boolAnalogy i true)) h

/-- Specialization of the median exclusion criterion to $\mathrm{Pol}(R_i, R'_j)$ for any
$i, j \in [5]$. -/
theorem medianOp_not_mem_pol_boolAnalogy_of_andOp_or_orOp_not_mem (i j : Fin 5)
    (h : andOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} ∨
      orOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))}) :
    medianOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} :=
  medianOp_not_mem_of_andOp_or_orOp_not_mem
    (isRightStable_pol_classI (boolAnalogy i) (derivedRel (boolAnalogy j))
      (const_mem_boolAnalogy i false) (const_mem_boolAnalogy i true)) h

/-! ### $\mathsf{I}$-minor elimination theorems and constant-class lemma -/

private def interpTuple {n : ℕ} (x y : Fin n → Bool) (m : ℕ) : Fin n → Bool :=
  fun i ↦ if (i : ℕ) < m then y i else x i

private theorem exists_interp_step_ne {α : Type*} {n : ℕ} (φ : (Fin n → Bool) → α)
    (x y : Fin n → Bool) :
    ∀ m ≤ n, φ x ≠ φ (interpTuple x y m) →
      ∃ (k : ℕ) (_ : k < n), φ (interpTuple x y k) ≠ φ (interpTuple x y (k + 1)) := by
  intro m hm hne; induction m with
  | zero => exact False.elim (hne rfl)
  | succ m ih =>
    by_cases h : φ x = φ (interpTuple x y m)
    · exact ⟨m, hm, h ▸ hne⟩
    · exact ih (Nat.le_of_lt hm) h

/-- One-coordinate-flip lemma on $\{0, 1\}^n$: if
$\varphi \colon (\mathrm{Fin}\ n \to \mathrm{Bool}) \to \alpha$ takes distinct values at two
tuples $x, y$, then there exist a coordinate $k \in \mathrm{Fin}\ n$ and a tuple
$w \in \{0, 1\}^n$ such that $\varphi(w[k \mapsto 0]) \neq \varphi(w[k \mapsto 1])$. -/
theorem exists_update_ne_of_ne {α : Type*} {n : ℕ} (φ : (Fin n → Bool) → α)
    {x y : Fin n → Bool} (hne : φ x ≠ φ y) :
    ∃ (k : Fin n) (w : Fin n → Bool),
      φ (Function.update w k false) ≠ φ (Function.update w k true) := by
  have hny : interpTuple x y n = y := funext fun i ↦ by simp [interpTuple, i.isLt]
  rw [← hny] at hne
  rcases exists_interp_step_ne φ x y n le_rfl hne with ⟨m, hm, hmne⟩
  let k : Fin n := ⟨m, hm⟩; let w : Fin n → Bool := interpTuple x y m; refine ⟨k, w, ?_⟩
  have hw0 : interpTuple x y m = Function.update w k (x k) := by
    funext i; by_cases hik : i = k <;> [ (subst hik; simp [w, k, interpTuple]);
      simp [Function.update, hik, w]]
  have hw1 : interpTuple x y (m + 1) = Function.update w k (y k) := by
    funext i; by_cases hik : i = k
    · subst hik; simp [k, interpTuple]
    · have hne_val : (i : ℕ) ≠ m := fun h ↦ hik (Fin.ext h)
      have hiff : ((i : ℕ) < m + 1) ↔ ((i : ℕ) < m) :=
        ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne_val, Nat.lt_succ_of_lt⟩
      simp [Function.update, hik, w, interpTuple, hiff]
  rw [hw0, hw1] at hmne; intro heq; apply hmne; cases x k <;> cases y k <;> simp [heq]

private def unarySub (f : MultiOp Bool) (k : Fin f.arity) (w : Fin f.arity → Bool) :
    MultiOp Bool := ⟨1, fun a ↦ f.toFun (Function.update w k (a 0))⟩

private theorem isCMinor_classI_unarySub (f : MultiOp Bool) (k : Fin f.arity)
    (w : Fin f.arity → Bool) : IsCMinor classI (unarySub f k w) f := by
  refine ⟨f.arity, f.toFun, fun i ↦ if i = k then (fun a ↦ a 0) else (fun _ ↦ w i), rfl, ?_, ?_⟩
  · intro i; by_cases hik : i = k <;> simp only [hik, ↓reduceIte] <;>
      [exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 1 0));
       exact mem_classI_iff.mpr (Or.inr (constOp_mem_classC 1 (w i)))]
  · funext a
    change f.toFun (Function.update w k (a 0)) =
      f.toFun (fun i ↦ (if i = k then (fun x : Fin (1 : ℕ+) → Bool ↦ x 0) else fun _ ↦ w i) a)
    congr 1; funext i; by_cases hik : i = k <;>
      [ (subst hik; simp [Function.update]; rfl); simp [Function.update, hik]]

/-- Every Boolean operation $f \notin \mathsf{C}$ has a unary $\mathsf{I}$-minor in
$\{\mathrm{id}, \neg\}$. -/
theorem exists_classI_minor_idOp_or_negOp_of_not_mem_classC {f : MultiOp Bool}
    (hf : f ∉ classC) : IsCMinor classI idOp f ∨ IsCMinor classI negOp f := by
  have hne : ∃ x y : Fin f.arity → Bool, f.toFun x ≠ f.toFun y := by
    by_contra! h
    exact hf (mem_classC_iff.mpr ⟨f.toFun (fun _ ↦ false), fun a ↦ h a (fun _ ↦ false)⟩)
  rcases hne with ⟨x, y, hxy⟩; rcases exists_update_ne_of_ne f.toFun hxy with ⟨k, w, hkw⟩
  have hminor := isCMinor_classI_unarySub f k w
  cases h0 : f.toFun (Function.update w k false) <;>
    cases h1 : f.toFun (Function.update w k true)
  · exact False.elim (hkw (h0.trans h1.symm))
  · left; have heq : unarySub f k w = idOp := MultiFunc.ext rfl (heq_of_eq (funext fun a ↦ by
      change f.toFun (Function.update w k (a 0)) = a 0; cases a 0 <;> simp [h0, h1]))
    rwa [← heq]
  · right; have heq : unarySub f k w = negOp := MultiFunc.ext rfl (heq_of_eq (funext fun a ↦ by
      change f.toFun (Function.update w k (a 0)) = !(a 0); cases a 0 <;> simp [h0, h1]))
    rwa [← heq]
  · exact False.elim (hkw (h0.trans h1.symm))

/-- If $\mathbf{0}, \mathbf{1} \in R$, $\mathbf{0}, \mathbf{1} \in S$, and
$\mathrm{id}, \neg \notin \mathrm{Pol}(R, S)$, then $\mathrm{Pol}(R, S) = \mathsf{C}$. -/
theorem pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem {m : ℕ+} (R S : Rel Bool m)
    (hR0 : (fun _ : Fin m ↦ false) ∈ R := by decide)
    (hR1 : (fun _ : Fin m ↦ true) ∈ R := by decide)
    (hS0 : (fun _ : Fin m ↦ false) ∈ S := by decide)
    (hS1 : (fun _ : Fin m ↦ true) ∈ S := by decide)
    (hid : idOp ∉ pol {⟨m, R, S⟩}) (hneg : negOp ∉ pol {⟨m, R, S⟩}) :
    pol {⟨m, R, S⟩} = classC := by
  apply Set.Subset.antisymm
  · intro f hf; by_contra hfC; have hstab := isRightStable_pol_classI R S hR0 hR1
    rcases exists_classI_minor_idOp_or_negOp_of_not_mem_classC hfC with hmin | hmin <;>
      [exact not_mem_of_isCMinor_not_mem hstab hmin hid hf;
       exact not_mem_of_isCMinor_not_mem hstab hmin hneg hf]
  · exact classC_subset_pol_of_consts_mem R S hS0 hS1

/-- Specialization of the constant-class lemma to $\mathrm{Pol}(R_i, R'_j)$ for any
$i, j \in [5]$: if $\mathrm{id}, \neg \notin \mathrm{Pol}(R_i, R'_j)$, then
$\mathrm{Pol}(R_i, R'_j) = \mathsf{C}$. -/
theorem pol_boolAnalogy_eq_classC_of_idOp_not_mem_of_negOp_not_mem (i j : Fin 5)
    (hid : idOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))})
    (hneg : negOp ∉ pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))}) :
    pol {constraintOfQuat (boolAnalogy i) (derivedRel (boolAnalogy j))} = classC :=
  pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem
    (boolAnalogy i) (derivedRel (boolAnalogy j))
    (const_mem_boolAnalogy i false) (const_mem_boolAnalogy i true)
    (const_mem_derivedRel_boolAnalogy j false) (const_mem_derivedRel_boolAnalogy j true)
    hid hneg

private def binarySub (f : MultiOp Bool) (k₁ k₂ : Fin f.arity) (w : Fin f.arity → Bool)
    (idx₁ idx₂ : Fin (2 : ℕ+)) : MultiOp Bool :=
  ⟨2, fun a ↦ f.toFun (Function.update (Function.update w k₂ (a idx₂)) k₁ (a idx₁))⟩

private theorem isCMinor_classI_binarySub (f : MultiOp Bool) {k₁ k₂ : Fin f.arity}
    (hk : k₁ ≠ k₂) (w : Fin f.arity → Bool) (idx₁ idx₂ : Fin (2 : ℕ+)) :
    IsCMinor classI (binarySub f k₁ k₂ w idx₁ idx₂) f := by
  refine ⟨f.arity, f.toFun,
    fun i ↦ if i = k₁ then (fun a ↦ a idx₁) else if i = k₂ then (fun a ↦ a idx₂) else fun _ ↦ w i,
    rfl, ?_, ?_⟩
  · intro i; by_cases hi1 : i = k₁
    · simp only [hi1, ↓reduceIte]
      exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 2 idx₁))
    · simp only [hi1, ↓reduceIte]; by_cases hi2 : i = k₂ <;> simp only [hi2, ↓reduceIte] <;>
        [exact mem_classI_iff.mpr (Or.inl (projOp_mem_projections Bool 2 idx₂));
         exact mem_classI_iff.mpr (Or.inr (constOp_mem_classC 2 (w i)))]
  · funext a
    change f.toFun (Function.update (Function.update w k₂ (a idx₂)) k₁ (a idx₁)) =
      f.toFun (fun i ↦ (if i = k₁ then (fun x : Fin (2 : ℕ+) → Bool ↦ x idx₁)
        else if i = k₂ then (fun x ↦ x idx₂) else fun _ ↦ w i) a)
    congr 1; funext i; by_cases hi1 : i = k₁
    · subst hi1; simp [Function.update]
    · by_cases hi2 : i = k₂ <;> [ (subst hi2; simp [Function.update, hi1]);
        simp [Function.update, hi1, hi2]]

private theorem binary_op_eq_of_values (h op : MultiOp Bool) (hh : h.arity = 2)
    (hop : op.arity = 2)
    (h00 : h.toFun (hh ▸ ![false, false]) = op.toFun (hop ▸ ![false, false]))
    (h01 : h.toFun (hh ▸ ![false, true]) = op.toFun (hop ▸ ![false, true]))
    (h10 : h.toFun (hh ▸ ![true, false]) = op.toFun (hop ▸ ![true, false]))
    (h11 : h.toFun (hh ▸ ![true, true]) = op.toFun (hop ▸ ![true, true])) : h = op := by
  rcases h with ⟨n₁, φ₁⟩; rcases op with ⟨n₂, φ₂⟩; dsimp at hh hop; subst hh hop
  refine MultiFunc.ext rfl (heq_of_eq (funext fun a ↦ ?_))
  have ha : a = ![a 0, a 1] := by funext (i : Fin 2); fin_cases i <;> rfl
  rw [ha]; cases a 0 <;> cases a 1 <;> [exact h00; exact h01; exact h10; exact h11]

open scoped Papers.arxiv_2205_04593

private def diffAt (f : MultiOp Bool) (k : Fin f.arity) (x : Fin f.arity → Bool) : Bool :=
  xor (f.toFun (Function.update x k false)) (f.toFun (Function.update x k true))

private theorem mem_classL_of_forall_diffAt_const (f : MultiOp Bool)
    (h : ∀ (k : Fin f.arity) (x : Fin f.arity → Bool),
      diffAt f k x = diffAt f k (fun _ ↦ false)) : f ∈ classL := by
  let c₀ : Bool := f.toFun (fun _ ↦ false)
  let S : Finset (Fin f.arity) :=
    Finset.univ.filter (fun k ↦ diffAt f k (fun _ ↦ false) = true)
  refine mem_classL_iff.mpr ⟨c₀, S, fun a ↦ ?_⟩
  let g : (Fin f.arity → Bool) → Bool := fun x ↦ S.fold xor c₀ (fun i ↦ x i)
  let δ : (Fin f.arity → Bool) → Bool := fun x ↦ xor (f.toFun x) (g x)
  have hδ_const : ∀ x : Fin f.arity → Bool, δ x = δ (fun _ ↦ false) := by
    intro x; by_contra hne
    rcases exists_update_ne_of_ne δ hne with ⟨k, w, hkw⟩
    apply hkw; have hfk := h k w; have hgk := fold_xor_diffAt S c₀ k w
    have hSk : decide (k ∈ S) = diffAt f k (fun _ ↦ false) := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases diffAt f k (fun _ ↦ false) <;> rfl
    rw [hSk, ← hfk] at hgk; dsimp [δ, g, diffAt] at hgk ⊢; revert hgk
    cases f.toFun (Function.update w k false) <;>
      cases f.toFun (Function.update w k true) <;>
      cases S.fold xor c₀ (fun i ↦ Function.update w k false i) <;>
      cases S.fold xor c₀ (fun i ↦ Function.update w k true i) <;> decide
  have hδ0 : δ (fun _ ↦ false) = false := by
    dsimp [δ, g, c₀]; rw [fold_xor_const_false]; cases f.toFun (fun _ ↦ false) <;> rfl
  have hδa : δ a = false := (hδ_const a).trans hδ0
  dsimp [δ, g] at hδa; revert hδa
  cases f.toFun a <;> cases S.fold xor c₀ (fun i ↦ a i) <;> decide

/-- Every Boolean operation $f \notin \mathsf{L}$ has a binary $\mathsf{I}$-minor in
$\{\wedge, \vee, \uparrow, \downarrow, \rightarrow, \nrightarrow\}$. -/
theorem exists_classI_minor_of_not_mem_classL {f : MultiOp Bool} (hf : f ∉ classL) :
    ∃ g ∈ ({andOp, orOp, nandOp, norOp, impOp, nimpOp} : Set (MultiOp Bool)),
      IsCMinor classI g f := by
  have hndiff : ∃ (k₁ : Fin f.arity) (x : Fin f.arity → Bool),
      diffAt f k₁ x ≠ diffAt f k₁ (fun _ ↦ false) := by
    by_contra! h; exact hf (mem_classL_of_forall_diffAt_const f h)
  rcases hndiff with ⟨k₁, x, hx⟩
  rcases exists_update_ne_of_ne (diffAt f k₁) hx with ⟨k₂, w, hkw⟩
  have hk12 : k₁ ≠ k₂ := by
    rintro rfl; apply hkw; dsimp [diffAt]
    rw [Function.update_idem, Function.update_idem, Function.update_idem, Function.update_idem]
  have hmin01 := isCMinor_classI_binarySub f hk12 w 0 1
  have hmin10 := isCMinor_classI_binarySub f hk12 w 1 0
  let eqv01 := binary_op_eq_of_values (binarySub f k₁ k₂ w 0 1)
  let eqv10 := binary_op_eq_of_values (binarySub f k₁ k₂ w 1 0)
  dsimp [diffAt] at hkw
  cases h00 : f.toFun (Function.update (Function.update w k₂ false) k₁ false) <;>
    cases h01 : f.toFun (Function.update (Function.update w k₂ true) k₁ false) <;>
    cases h10 : f.toFun (Function.update (Function.update w k₂ false) k₁ true) <;>
    cases h11 : f.toFun (Function.update (Function.update w k₂ true) k₁ true) <;>
    simp [h00, h01, h10, h11] at hkw
  · exact ⟨andOp, by simp, eqv01 andOp rfl andOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · exact ⟨nimpOp, by simp, eqv01 nimpOp rfl nimpOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · exact ⟨nimpOp, by simp, eqv10 nimpOp rfl nimpOp_arity h00 h10 h01 h11 ▸ hmin10⟩
  · exact ⟨orOp, by simp, eqv01 orOp rfl orOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · exact ⟨norOp, by simp, eqv01 norOp rfl norOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · exact ⟨impOp, by simp, eqv10 impOp rfl impOp_arity h00 h10 h01 h11 ▸ hmin10⟩
  · exact ⟨impOp, by simp, eqv01 impOp rfl impOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · exact ⟨nandOp, by simp, eqv01 nandOp rfl nandOp_arity h00 h01 h10 h11 ▸ hmin01⟩

/-- Every Boolean operation $f \notin \mathsf{\Omega(1)}$ has a binary $\mathsf{I}$-minor in
$\{\wedge, \vee, \uparrow, \downarrow, \rightarrow, \nrightarrow, +, \leftrightarrow\}$. -/
theorem exists_classI_minor_binary_of_not_mem_classOmegaOne {f : MultiOp Bool}
    (hf : f ∉ classOmegaOne) :
    ∃ g ∈ ({andOp, orOp, nandOp, norOp, impOp, nimpOp, xorOp, iffOp} : Set (MultiOp Bool)),
      IsCMinor classI g f := by
  by_cases hfL : f ∈ classL
  · have hfC : f ∉ classC := fun h ↦ hf (mem_classOmegaOne_iff.mpr (Or.inr (Or.inr h)))
    have hne : ∃ x y : Fin f.arity → Bool, f.toFun x ≠ f.toFun y := by
      by_contra! h
      exact hfC (mem_classC_iff.mpr ⟨f.toFun (fun _ ↦ false), fun a ↦ h a (fun _ ↦ false)⟩)
    rcases hne with ⟨x, y, hxy⟩
    rcases exists_update_ne_of_ne f.toFun hxy with ⟨k₁, x₀, hx₀⟩
    let P : (Fin f.arity → Bool) → Bool × Bool :=
      fun z ↦ (f.toFun (Function.update z k₁ false), f.toFun (Function.update z k₁ true))
    have hPne : ∃ y₀ : Fin f.arity → Bool, P x₀ ≠ P y₀ := by
      by_contra! hP; apply hf; rw [mem_classOmegaOne_iff]
      cases hb0 : f.toFun (Function.update x₀ k₁ false) <;>
        cases hb1 : f.toFun (Function.update x₀ k₁ true)
      · exact False.elim (hx₀ (hb0.trans hb1.symm))
      · left; rw [mem_projections_iff]; refine ⟨k₁, fun a ↦ ?_⟩
        have ha := hP a; dsimp [P] at ha; rw [hb0, hb1, Prod.mk.injEq] at ha
        have hupd := Function.update_eq_self k₁ a
        cases hk : a k₁ <;> [rw [← hupd, hk, ← ha.1]; rw [← hupd, hk, ← ha.2]]
      · right; left; rw [mem_outerNegSet_projections_iff]; refine ⟨k₁, fun a ↦ ?_⟩
        have ha := hP a; dsimp [P] at ha; rw [hb0, hb1, Prod.mk.injEq] at ha
        have hupd := Function.update_eq_self k₁ a
        cases hk : a k₁ <;> [rw [← hupd, hk, ← ha.1]; rw [← hupd, hk, ← ha.2]] <;> rfl
      · exact False.elim (hx₀ (hb0.trans hb1.symm))
    rcases hPne with ⟨y₀, hy₀⟩
    let Q : (Fin f.arity → Bool) → Bool := fun z ↦ decide (P z = P x₀)
    have hQne : Q x₀ ≠ Q y₀ := by simp [Q, hy₀.symm]
    rcases exists_update_ne_of_ne Q hQne with ⟨k₂, w, hkw⟩
    have hk12 : k₁ ≠ k₂ := by
      rintro rfl
      have hP : P (Function.update w k₁ false) = P (Function.update w k₁ true) := by
        dsimp [P]
        rw [Function.update_idem, Function.update_idem, Function.update_idem, Function.update_idem]
      exact hkw (congrArg (fun p ↦ decide (p = P x₀)) hP)
    have hmin01 := isCMinor_classI_binarySub f hk12 w 0 1
    let eqv01 := binary_op_eq_of_values (binarySub f k₁ k₂ w 0 1)
    rw [mem_classL_iff] at hfL
    rcases hfL with ⟨c₀, S, hS⟩
    have hdiff : ∀ z : Fin f.arity → Bool,
        xor (f.toFun (Function.update z k₁ false))
          (f.toFun (Function.update z k₁ true)) = true := by
      intro z; have hz := fold_xor_diffAt S c₀ k₁ z; have hx0 := fold_xor_diffAt S c₀ k₁ x₀
      rw [← hS, ← hS] at hz hx0; rw [hz, ← hx0]; revert hx₀
      cases f.toFun (Function.update x₀ k₁ false) <;>
        cases f.toFun (Function.update x₀ k₁ true) <;> decide
    have hd0 := hdiff (Function.update w k₂ false)
    have hd1 := hdiff (Function.update w k₂ true)
    have hv_dep2 : (f.toFun (Function.update (Function.update w k₂ false) k₁ false),
        f.toFun (Function.update (Function.update w k₂ false) k₁ true)) ≠
        (f.toFun (Function.update (Function.update w k₂ true) k₁ false),
        f.toFun (Function.update (Function.update w k₂ true) k₁ true)) := fun h_eq ↦
      hkw (congrArg (fun p ↦ decide (p = P x₀)) h_eq)
    cases h00 : f.toFun (Function.update (Function.update w k₂ false) k₁ false) <;>
      cases h01 : f.toFun (Function.update (Function.update w k₂ true) k₁ false) <;>
      cases h10 : f.toFun (Function.update (Function.update w k₂ false) k₁ true) <;>
      cases h11 : f.toFun (Function.update (Function.update w k₂ true) k₁ true) <;>
      simp [h00, h01, h10, h11] at hd0 hd1 hv_dep2
    · exact ⟨xorOp, by simp, eqv01 xorOp rfl xorOp_arity h00 h01 h10 h11 ▸ hmin01⟩
    · exact ⟨iffOp, by simp, eqv01 iffOp rfl iffOp_arity h00 h01 h10 h11 ▸ hmin01⟩
  · rcases exists_classI_minor_of_not_mem_classL hfL with ⟨g, hg, hgf⟩
    refine ⟨g, ?_, hgf⟩; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every Boolean operation $f \notin \mathsf{I}$ has an $\mathsf{I}$-minor in
$\{\neg, \wedge, \vee\}$. -/
theorem exists_classI_minor_of_not_mem_classI {f : MultiOp Bool} (hf : f ∉ classI) :
    IsCMinor classI negOp f ∨ IsCMinor classI andOp f ∨ IsCMinor classI orOp f := by
  by_cases hOmega : f ∈ classOmegaOne
  · rw [mem_classOmegaOne_iff] at hOmega
    rcases hOmega with hproj | hneg | hC
    · exact False.elim (hf (mem_classI_iff.mpr (Or.inl hproj)))
    · left; rw [mem_outerNegSet_projections_iff] at hneg; rcases hneg with ⟨i, hi⟩
      have hmin := isCMinor_classI_unarySub f i (fun _ ↦ false)
      have heq : unarySub f i (fun _ ↦ false) = negOp :=
        MultiFunc.ext rfl (heq_of_eq (funext fun a ↦ by
          change f.toFun (Function.update (fun _ ↦ false) i (a 0)) = !(a 0)
          rw [hi, Function.update_self]))
      rwa [← heq]
    · exact False.elim (hf (mem_classI_iff.mpr (Or.inr hC)))
  · rcases exists_classI_minor_binary_of_not_mem_classOmegaOne hOmega with ⟨g, hg, hgf⟩
    have htr := isClone_classI.1
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact Or.inr (Or.inl hgf); exact Or.inr (Or.inr hgf);
       exact Or.inl (isCMinor_classI_negOp_nandOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_negOp_norOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_negOp_impOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_negOp_nimpOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_negOp_xorOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_negOp_iffOp.trans htr hgf)]

/-- Every Boolean operation $f \notin \mathsf{N}$ has an $\mathsf{I}$-minor in
$\{\mathrm{id}, \uparrow, \downarrow\}$. -/
theorem exists_classI_minor_of_not_mem_classN {f : MultiOp Bool} (hf : f ∉ classN) :
    IsCMinor classI idOp f ∨ IsCMinor classI nandOp f ∨ IsCMinor classI norOp f := by
  by_cases hOmega : f ∈ classOmegaOne
  · rw [mem_classOmegaOne_iff] at hOmega
    rcases hOmega with hproj | hneg | hC
    · left; rw [mem_projections_iff] at hproj; rcases hproj with ⟨i, hi⟩
      have hmin := isCMinor_classI_unarySub f i (fun _ ↦ false)
      have heq : unarySub f i (fun _ ↦ false) = idOp :=
        MultiFunc.ext rfl (heq_of_eq (funext fun a ↦ by
          change f.toFun (Function.update (fun _ ↦ false) i (a 0)) = a 0
          rw [hi, Function.update_self]))
      rwa [← heq]
    · exact False.elim (hf (mem_classN_iff.mpr (Or.inl hneg)))
    · exact False.elim (hf (mem_classN_iff.mpr (Or.inr hC)))
  · rcases exists_classI_minor_binary_of_not_mem_classOmegaOne hOmega with ⟨g, hg, hgf⟩
    have htr := isClone_classI.1
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact Or.inl (isCMinor_classI_idOp_andOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_idOp_orOp.trans htr hgf);
       exact Or.inr (Or.inl hgf); exact Or.inr (Or.inr hgf);
       exact Or.inl (isCMinor_classI_idOp_impOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_idOp_nimpOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_idOp_xorOp.trans htr hgf);
       exact Or.inl (isCMinor_classI_idOp_iffOp.trans htr hgf)]

/-! ### Monotonicity preservation under $\mathsf{I}$-minors and Sheffer-function counterexamples -/

/-- A Boolean operation $f \colon \{0, 1\}^n \to \{0, 1\}$ is monotone if $a \le b$ componentwise
implies $f(a) \le f(b)$. -/
def IsMonotoneBoolOp (f : MultiOp Bool) : Prop :=
  ∀ a b : Fin f.arity → Bool, (∀ i, a i ≤ b i) → f.toFun a ≤ f.toFun b

/-- A Boolean operation $f \colon \{0, 1\}^n \to \{0, 1\}$ is antitone if $a \le b$ componentwise
implies $f(b) \le f(a)$. -/
def IsAntitoneBoolOp (f : MultiOp Bool) : Prop :=
  ∀ a b : Fin f.arity → Bool, (∀ i, a i ≤ b i) → f.toFun b ≤ f.toFun a

/-- Every operation in $\mathsf{I}$ (projections and constants) is monotone. -/
theorem isMonotoneBoolOp_of_mem_classI {f : MultiOp Bool} (hf : f ∈ classI) :
    IsMonotoneBoolOp f := by
  rw [mem_classI_iff] at hf
  rcases hf with hf | hf
  · rw [mem_projections_iff] at hf
    rcases hf with ⟨i, hi⟩
    intro a b hab
    rw [hi a, hi b]
    exact hab i
  · rw [mem_classC_iff] at hf
    rcases hf with ⟨c, hc⟩
    intro a b _
    rw [hc a, hc b]

/-- Every $\mathsf{I}$-minor of an antitone Boolean operation is antitone. -/
theorem isAntitoneBoolOp_of_isCMinor_classI {f g : MultiOp Bool} (hg : IsAntitoneBoolOp g)
    (hfg : IsCMinor classI f g) : IsAntitoneBoolOp f := by
  rw [isCMinor_iff] at hfg
  rcases hfg with ⟨n, φ, gs, rfl, hgs, hf⟩
  intro a b hab
  rw [hf, compFunc_apply, compFunc_apply]
  exact hg (fun i ↦ gs i a) (fun i ↦ gs i b) fun i ↦
    isMonotoneBoolOp_of_mem_classI (hgs i) a b hab

private theorem isAntitoneBoolOp_nandOp : IsAntitoneBoolOp nandOp := by
  intro a b hab
  change (!(b 0 && b 1)) ≤ (!(a 0 && a 1))
  have h0 := hab 0
  have h1 := hab 1
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp_all

private theorem isAntitoneBoolOp_norOp : IsAntitoneBoolOp norOp := by
  intro a b hab
  change (!(b 0 || b 1)) ≤ (!(a 0 || a 1))
  have h0 := hab 0
  have h1 := hab 1
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp_all

private theorem not_isAntitone_of_witness (f : MultiOp Bool) (a b : Fin f.arity → Bool)
    (hanti : IsAntitoneBoolOp f)
    (hle : ∀ i, a i ≤ b i := by intro i; fin_cases i <;> decide)
    (hnot : ¬ (f.toFun b ≤ f.toFun a) := by decide) : False :=
  hnot (hanti a b hle)

/-- The binary Sheffer stroke $\uparrow$ does not belong to $\mathsf{N}$, and none of
$\mathrm{id}, +, \leftrightarrow, \rightarrow, \nrightarrow$ is an $\mathsf{I}$-minor of
$\uparrow$ (counterexample to the prose claim on line 994 of Section 5). -/
theorem nandOp_not_mem_classN_and_not_isCMinor_classI :
    nandOp ∉ classN ∧
    ∀ f ∈ ({idOp, xorOp, iffOp, impOp, nimpOp} : Set (MultiOp Bool)),
      ¬ IsCMinor classI f nandOp := by
  refine ⟨?_, ?_⟩
  · rw [mem_classN_iff, mem_outerNegSet_projections_iff, mem_classC_iff]
    rintro (⟨i, hi⟩ | ⟨c, hc⟩)
    · fin_cases i
      · have h := hi ![true, false]
        change (!(true && false)) = (!true) at h
        exact absurd h (by decide)
      · have h := hi ![false, true]
        change (!(false && true)) = (!true) at h
        exact absurd h (by decide)
    · have h0 := hc ![false, false]
      have h1 := hc ![true, true]
      change (!(false && false)) = c at h0
      change (!(true && true)) = c at h1
      rw [← h0] at h1
      exact absurd h1 (by decide)
  · intro f hf hmin
    have hanti := isAntitoneBoolOp_of_isCMinor_classI isAntitoneBoolOp_nandOp hmin
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact not_isAntitone_of_witness idOp ![false] ![true] hanti
    · exact not_isAntitone_of_witness xorOp ![false, false] ![false, true] hanti
    · exact not_isAntitone_of_witness iffOp ![false, true] ![true, true] hanti
    · exact not_isAntitone_of_witness impOp ![true, false] ![true, true] hanti
    · exact not_isAntitone_of_witness nimpOp ![false, false] ![true, false] hanti

/-- The binary Peirce arrow $\downarrow$ does not belong to $\mathsf{N}$, and none of
$\mathrm{id}, +, \leftrightarrow, \rightarrow, \nrightarrow$ is an $\mathsf{I}$-minor of
$\downarrow$. -/
theorem norOp_not_mem_classN_and_not_isCMinor_classI :
    norOp ∉ classN ∧
    ∀ f ∈ ({idOp, xorOp, iffOp, impOp, nimpOp} : Set (MultiOp Bool)),
      ¬ IsCMinor classI f norOp := by
  refine ⟨?_, ?_⟩
  · rw [mem_classN_iff, mem_outerNegSet_projections_iff, mem_classC_iff]
    rintro (⟨i, hi⟩ | ⟨c, hc⟩)
    · fin_cases i
      · have h := hi ![false, true]
        change (!(false || true)) = (!false) at h
        exact absurd h (by decide)
      · have h := hi ![true, false]
        change (!(true || false)) = (!false) at h
        exact absurd h (by decide)
    · have h0 := hc ![false, false]
      have h1 := hc ![true, true]
      change (!(false || false)) = c at h0
      change (!(true || true)) = c at h1
      rw [← h0] at h1
      exact absurd h1 (by decide)
  · intro f hf hmin
    have hanti := isAntitoneBoolOp_of_isCMinor_classI isAntitoneBoolOp_norOp hmin
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact not_isAntitone_of_witness idOp ![false] ![true] hanti
    · exact not_isAntitone_of_witness xorOp ![false, false] ![false, true] hanti
    · exact not_isAntitone_of_witness iffOp ![false, true] ![true, true] hanti
    · exact not_isAntitone_of_witness impOp ![true, false] ![true, true] hanti
    · exact not_isAntitone_of_witness nimpOp ![false, false] ![true, false] hanti

end Papers.arxiv_2205_04593
