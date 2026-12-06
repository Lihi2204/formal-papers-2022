module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.LinearFormula
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Invariants, Certificates of Invariance, and Generalizations (G1)–(G3)

Formalization of Section 2.2 (`main.tex:550-667`) and the generalization constructions of Sections
3.2–3.4 (`main.tex:937-1013`) of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property
Directed Reachability for Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.IsInvariant`, `Papers.arxiv_2208_03043.IsInductive`: linear
  invariants and inductive predicates (`main.tex:558-563`), reusing `Cslib.LTS.TrInv`.
- `Papers.arxiv_2208_03043.IsCertificateOfInvariance`: inductive invariant certificates
  (`lemma:certificate`, `main.tex:579-586`).
- `Papers.arxiv_2208_03043.IsMonotonic`, `Papers.arxiv_2208_03043.IsPositiveLowerBound`:
  upward-closed (monotonic) predicates (`IsUpperSet`) and their syntactic positive lower-bound
  fragment (`main.tex:614-616`, `939-943`).
- `Papers.arxiv_2208_03043.IsGeneralization`: valid generalization of a scenario `(m, σ, F)`
  (`main.tex:606-609`).
- `Papers.arxiv_2208_03043.transitionGenFormula`,
  `Papers.arxiv_2208_03043.iterTransitionGenFormula`,
  `Papers.arxiv_2208_03043.boundedSatGenFormula`,
  `Papers.arxiv_2208_03043.saturatedGenFormula`: syntactic formulas `G_σ`, `G_σ^k`, `G_σ^{≤k}`,
  and `G_σ^⋆` (`lemma:g`, `main.tex:618-651`, `976-1012`).

## Main results

- `Papers.arxiv_2208_03043.isInductive_iff_unsat`: SMT unsatisfiability characterization of
  inductiveness (`main.tex:565-568`).
- `Papers.arxiv_2208_03043.certificate_of_invariance`: **Lemma 1 (Certificate of Invariance)**
  (`lemma:certificate`, `main.tex:579-586`), together with
  `certificate_of_invariance_unprimed_false` documenting the missing prime typo on `main.tex:583`.
- `Papers.arxiv_2208_03043.generalization_G1`,
  `Papers.arxiv_2208_03043.generalization_G2`,
  `Papers.arxiv_2208_03043.generalization_G3`: **Lemma 2 (Generalization)** (`lemma:g`,
  `main.tex:618-655`), plus `iterTransitionGenFormula_one_ne_transitionGen` documenting the
  `0`-vs-`1` index discrepancy on `main.tex:1000,1003`.
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

variable {P : Type u} {T : Type v}

/-! ### Linear Invariants, Inductive Predicates, and Safety Encodings (`main.tex:550-577`) -/

/-- **Definition (Linear Invariant)** (`main.tex:558-560`): a linear predicate `F` is an invariant
on `(N, m₀)` iff `m ⊨ F` for every reachable marking `m ∈ R(N, m₀)`. -/
def IsInvariant (M : MarkedPetriNet P T) (F : LIAFormula P) : Prop :=
  ∀ m ∈ M.reachableSet, F.models m

/-- Semantic characterization of `IsInvariant`. -/
theorem isInvariant_iff (M : MarkedPetriNet P T) (F : LIAFormula P) :
    IsInvariant M F ↔ ∀ m ∈ M.reachableSet, F.models m := by rfl

/-- **Definition (Inductive Predicate)** (`main.tex:560-563`): a linear predicate `F` is inductive
on `N` iff `m ⊨ F` and `m → m'` entail `m' ⊨ F`, defined directly as `Cslib.LTS.TrInv`. -/
def IsInductive (N : PetriNet P T) (F : LIAFormula P) : Prop :=
  N.toLTS.TrInv F.models

/-- Explicit single-step characterization of `IsInductive`. -/
theorem isInductive_iff_step (N : PetriNet P T) (F : LIAFormula P) :
    IsInductive N F ↔ ∀ m t m', N.Fires m t m' → F.models m → F.models m' :=
  ⟨fun h m t m' htr hm ↦ h m t m' ((N.toLTS_tr m t m').mpr htr) hm,
    fun h m t m' htr hm ↦ h m t m' ((N.toLTS_tr m t m').mp htr) hm⟩

/-- Logical/SMT characterization of inductiveness (`main.tex:565-568`): `F` is inductive on `N` iff
`F(p) ∧ T(p, p') ∧ ¬F(p')` is `unsat`. -/
theorem isInductive_iff_unsat [Fintype P] [Fintype T] (N : PetriNet P T) (F : LIAFormula P) :
    IsInductive N F ↔
      ((F.onLeft.and (transFormula N).toLIA).and F.onRight.not).Unsat := by
  rw [isInductive_iff_step, BoundedLIAFormula.unsat_pair_iff]
  constructor
  · intro hind m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula] at h
    rcases h with ⟨⟨hm, rfl | ⟨t, htr⟩⟩, hnot⟩
    · exact hnot hm
    · exact hnot (hind m t m' ((N.toLTS_tr m t m').mp htr) hm)
  · intro hunsat m t m' htr hm
    by_contra hnot
    refine hunsat m m' ?_
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula]
    exact ⟨⟨hm, Or.inr ⟨t, (N.toLTS_tr m t m').mpr htr⟩⟩, hnot⟩

/-- An inductive predicate satisfied by the initial marking `m₀` is an invariant
(`main.tex:568-571`), proved directly via `Cslib.LTS.mtrInv_of_trInv`. -/
theorem isInvariant_of_isInductive (M : MarkedPetriNet P T) (F : LIAFormula P)
    (hind : IsInductive M.net F) (hinit : F.models M.init) : IsInvariant M F := by
  intro m hm
  rw [MarkedPetriNet.mem_reachableSet_iff] at hm
  rcases hm with ⟨σ, hσ⟩
  exact Cslib.LTS.mtrInv_of_trInv hind M.init σ m hσ hinit

/-- Quasi-liveness / dead transition encoding (`main.tex:552-554`): transition `t` is never enabled
on any reachable marking iff `¬ENBL_t` is an invariant. -/
theorem deadTransition_iff_isInvariant [Fintype P] (M : MarkedPetriNet P T) (t : T) :
    (∀ m ∈ M.reachableSet, ¬M.net.IsEnabled t m) ↔
      IsInvariant M (enblFormula M.net t).toLIA.not := by
  refine forall_congr' fun m ↦ imp_congr_right fun (_ : m ∈ M.reachableSet) ↦ ?_
  rw [BoundedLIAFormula.models_not, BoundedLIAFormula.models_toLIA, models_enblFormula M.net t m]

/-- Deadlock-freedom encoding (`main.tex:554`): no reachable marking is terminal in `M.net.toLTS`
iff `⋁_{t ∈ T} ENBL_t` is an invariant. -/
theorem deadlockFree_iff_isInvariant [Fintype P] [Fintype T] (M : MarkedPetriNet P T) :
    (∀ m ∈ M.reachableSet, ¬M.net.toLTS.IsTerminal m) ↔
      IsInvariant M
        (QFLIAFormula.disjList (Finset.univ.toList.map fun t ↦ enblFormula M.net t)).toLIA := by
  refine forall₂_congr fun m _ ↦ ?_
  rw [BoundedLIAFormula.models_toLIA, QFLIAFormula.models_disjList]
  constructor
  · intro hnotterm
    have hex : ∃ t m', M.net.Fires m t m' := by
      by_contra hnone
      push Not at hnone
      exact hnotterm (fun t m' htr ↦ hnone t m' ((M.net.toLTS_tr m t m').mp htr))
    rcases hex with ⟨t, m', htr⟩
    have hen : M.net.IsEnabled t m := ((M.net.fires_iff m t m').mp htr).1
    refine ⟨enblFormula M.net t,
      List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩,
      (models_enblFormula M.net t m).mpr hen⟩
  · rintro ⟨φ, hφ, hmod⟩ hterm
    rcases List.mem_map.mp hφ with ⟨t, _, rfl⟩
    have hen : M.net.IsEnabled t m := (models_enblFormula M.net t m).mp hmod
    have htr : M.net.Fires m t (fun p ↦ m p - M.net.pre t p + M.net.post t p) :=
      (M.net.fires_iff _ _ _).mpr ⟨hen, fun _ ↦ rfl⟩
    exact hterm t _ ((M.net.toLTS_tr _ _ _).mpr htr)

/-- Marking unreachability encoding (`main.tex:555-556`): `m* ∉ R(N, m₀)` iff `¬EQ_{m*}` is an
invariant. -/
theorem unreachable_iff_isInvariant [Fintype P] (M : MarkedPetriNet P T) (mStar : Marking P) :
    mStar ∉ M.reachableSet ↔ IsInvariant M (eqMarkingFormula mStar).toLIA.not := by
  simp only [IsInvariant, BoundedLIAFormula.models_not, BoundedLIAFormula.models_toLIA,
    models_eqMarkingFormula]
  exact ⟨fun h m hm heq ↦ h (heq ▸ hm), fun h hm ↦ h mStar hm rfl⟩

/-- Coverability encoding (`main.tex:555-556`, `944-945`): no reachable marking covers `m*` iff
`¬GEQ_{m*}` is an invariant. -/
theorem uncoverable_iff_isInvariant [Fintype P] (M : MarkedPetriNet P T) (mStar : Marking P) :
    (∀ m ∈ M.reachableSet, ¬(mStar ≤ m)) ↔ IsInvariant M (geqFormula mStar).toLIA.not := by
  refine forall_congr' fun m ↦ imp_congr_right fun (_ : m ∈ M.reachableSet) ↦ ?_
  rw [BoundedLIAFormula.models_not, BoundedLIAFormula.models_toLIA, models_geqFormula]

/-! ### Lemma 1: Certificate of Invariance (`lemma:certificate`, `main.tex:579-586`) -/

/-- A linear predicate `R` is a **Certificate of Invariance** for `F` on `(N, m₀)`
(`lemma:certificate`, `main.tex:579-586`, with the primed inductiveness condition `¬R(p')` matching
`main.tex:567`). -/
structure IsCertificateOfInvariance [Fintype P] [Fintype T]
    (M : MarkedPetriNet P T) (F R : LIAFormula P) : Prop where
  /-- Condition (i): `R` holds at the initial marking `m₀` (`R(m₀)` valid). -/
  init : R.models M.init
  /-- Condition (ii): `R` is inductive (`R(p) ∧ T(p, p') ∧ ¬R(p')` unsat). -/
  inductive_unsat : ((R.onLeft.and (transFormula M.net).toLIA).and R.onRight.not).Unsat
  /-- Condition (iii): `R` entails `F` (`R ∧ ¬F` unsat). -/
  entails_unsat : (R.and F.not).Unsat

/-- **Lemma 1 (Certificate of Invariance)** (`lemma:certificate`, `main.tex:579-586`):
exhibiting a certificate `R` (initial, inductive, and entailing `F`) implies that `F` is an
invariant on `(N, m₀)`. -/
theorem certificate_of_invariance [Fintype P] [Fintype T]
    (M : MarkedPetriNet P T) (F R : LIAFormula P)
    (hcert : IsCertificateOfInvariance M F R) : IsInvariant M F := by
  have hind : IsInductive M.net R := (isInductive_iff_unsat M.net R).mpr hcert.inductive_unsat
  have hinvR : IsInvariant M R := isInvariant_of_isInductive M R hind hcert.init
  intro m hm
  have hRm : R.models m := hinvR m hm
  by_contra hnotF
  refine (BoundedLIAFormula.unsat_iff _).mp hcert.entails_unsat m ?_
  rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not]
  exact ⟨hRm, hnotF⟩

/-- Counterexample showing that the literal unprimed typo `R(p) ∧ T(p, p') ∧ ¬R(p)` on
`main.tex:583` makes condition (ii) tautologically true and renders the unprimed statement of
Lemma 1 false. -/
theorem certificate_of_invariance_unprimed_false :
    ∃ (M : MarkedPetriNet Unit Unit) (F R : LIAFormula Unit),
      R.models M.init ∧
      ((R.onLeft.and (transFormula M.net).toLIA).and R.onLeft.not).Unsat ∧
      (R.and F.not).Unsat ∧
      ¬IsInvariant M F := by
  let N : PetriNet Unit Unit := { pre := fun _ _ ↦ 1, post := fun _ _ ↦ 0 }
  let M : MarkedPetriNet Unit Unit := { net := N, init := fun _ ↦ 1 }
  let F : LIAFormula Unit := (QFLIAFormula.atom .ge (.var ()) (.const 1)).toLIA
  refine ⟨M, F, F, ?_, ?_, ?_, ?_⟩
  · simp [F, M]
  · rw [BoundedLIAFormula.unsat_iff]
    intro mm h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    exact h.2 h.1.1
  · rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at h
    exact h.2 h.1
  · intro hinv
    have hstep : N.Fires M.init () (fun _ ↦ 0) :=
      (N.fires_iff _ _ _).mpr ⟨(N.isEnabled_iff _ _).mpr fun _ ↦ le_rfl, fun _ ↦ rfl⟩
    have hreach : (fun _ : Unit ↦ 0) ∈ M.reachableSet :=
      (M.mem_reachableSet_iff _).mpr (N.reachable_of_fires hstep)
    have hmod := hinv (fun _ ↦ 0) hreach
    simp [F] at hmod

/-! ### Monotonic Predicates and Lemma 2: Generalizations (G1)–(G3) (`main.tex:606-666`) -/

/-- A linear predicate `F` is **monotonic** (increasing / upward-closed) iff `⟦F⟧` is an upper set
in `ℕ^P` (`main.tex:614-616`, `939-941`), defined directly via Mathlib's `IsUpperSet`. -/
def IsMonotonic (F : LIAFormula P) : Prop :=
  IsUpperSet F.sem

/-- Semantic characterization of `IsMonotonic` as `IsUpperSet F.sem`. -/
theorem isMonotonic_iff_isUpperSet (F : LIAFormula P) :
    IsMonotonic F ↔ IsUpperSet F.sem := by rfl

/-- Order characterization of monotonicity (`main.tex:614-615`). -/
theorem isMonotonic_iff_le (F : LIAFormula P) :
    IsMonotonic F ↔ ∀ m₁ m₂ : Marking P, m₁ ≤ m₂ → F.models m₁ → F.models m₂ := by
  unfold IsMonotonic IsUpperSet
  simp only [BoundedLIAFormula.mem_sem_iff]

/-- Additive characterization of monotonicity (`main.tex:940-941`):
`m₁ ⊨ F` entails `m₁ + m₂ ⊨ F` for all markings `m₁, m₂`. -/
theorem isMonotonic_iff_add (F : LIAFormula P) :
    IsMonotonic F ↔ ∀ m₁ m₂ : Marking P, F.models m₁ → F.models (m₁ + m₂) := by
  rw [isMonotonic_iff_le]
  constructor
  · intro h m₁ m₂ hm₁
    exact h m₁ (m₁ + m₂) (fun p ↦ Nat.le_add_right (m₁ p) (m₂ p)) hm₁
  · intro h m₁ m₂ hle hm₁
    have heq : m₂ = m₁ + (fun p ↦ m₂ p - m₁ p) := by
      ext p
      have hp : m₁ p ≤ m₂ p := hle p
      simp only [Pi.add_apply]
      omega
    rw [heq]
    exact h m₁ _ hm₁

/-- Every `GEQ_m` predicate is monotonic (`main.tex:948-950`). -/
theorem isMonotonic_geqFormula [Fintype P] (m : Marking P) :
    IsMonotonic (geqFormula m).toLIA := by
  rw [isMonotonic_iff_le]
  intro m₁ m₂ hle hm₁
  simp only [BoundedLIAFormula.models_toLIA, models_geqFormula] at hm₁ ⊢
  exact le_trans hm₁ hle

/-- A linear expression has nonnegative variable coefficients (monotone in all places). -/
inductive IsNonnegCoeffExpr : LinearExpr P → Prop
  /-- Any integer constant is monotone in the marking. -/
  | const (c : ℤ) : IsNonnegCoeffExpr (.const c)
  /-- Any place variable `p` has coefficient `+1 ≥ 0`. -/
  | var (p : P) : IsNonnegCoeffExpr (.var p)
  /-- Sums of monotone expressions are monotone. -/
  | add {e₁ e₂ : LinearExpr P} :
      IsNonnegCoeffExpr e₁ → IsNonnegCoeffExpr e₂ → IsNonnegCoeffExpr (.add e₁ e₂)
  /-- Nonnegative scalar multiples of monotone expressions are monotone. -/
  | smul {c : ℤ} {e : LinearExpr P} :
      0 ≤ c → IsNonnegCoeffExpr e → IsNonnegCoeffExpr (.smul c e)

theorem IsNonnegCoeffExpr.eval_mono {e : LinearExpr P} (he : IsNonnegCoeffExpr e)
    {m₁ m₂ : Marking P} (hle : m₁ ≤ m₂) :
    e.eval (fun p ↦ (m₁ p : ℤ)) ≤ e.eval (fun p ↦ (m₂ p : ℤ)) := by
  induction he with
  | const c => simp only [LinearExpr.eval_const]; exact le_rfl
  | var p => simp only [LinearExpr.eval_var]; exact Int.ofNat_le.mpr (hle p)
  | add _ _ ih₁ ih₂ => simp only [LinearExpr.eval_add]; exact add_le_add ih₁ ih₂
  | smul hc _ ih => simp only [LinearExpr.eval_smul]; exact mul_le_mul_of_nonneg_left ih hc

/-- Sufficient syntactic condition for monotonicity (`main.tex:941-943`): positive Boolean
combinations of nonnegative-coefficient lower bounds `∑ cᵢ pᵢ ≥ a`. -/
inductive IsPositiveLowerBound : QFLIAFormula P → Prop
  /-- Atomic lower bound `e ≥ a` where `e` has nonnegative coefficients. -/
  | ge_const {e : LinearExpr P} (he : IsNonnegCoeffExpr e) (a : ℤ) :
      IsPositiveLowerBound (.atom .ge e (.const a))
  /-- Logical truth `⊤`. -/
  | top : IsPositiveLowerBound .top
  /-- Logical falsehood `⊥`. -/
  | bot : IsPositiveLowerBound .bot
  /-- Conjunction of positive lower-bound formulas. -/
  | and {φ ψ : QFLIAFormula P} :
      IsPositiveLowerBound φ → IsPositiveLowerBound ψ → IsPositiveLowerBound (.and φ ψ)
  /-- Disjunction of positive lower-bound formulas. -/
  | or {φ ψ : QFLIAFormula P} :
      IsPositiveLowerBound φ → IsPositiveLowerBound ψ → IsPositiveLowerBound (.or φ ψ)

/-- Every syntactic positive lower-bound formula is monotonic (`main.tex:941-943`). -/
theorem IsPositiveLowerBound.isMonotonic {φ : QFLIAFormula P} (hφ : IsPositiveLowerBound φ) :
    IsMonotonic φ.toLIA := by
  rw [isMonotonic_iff_le]
  induction hφ with
  | ge_const he a =>
    intro m₁ m₂ hle hm₁
    simp only [BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom, RelOp.eval_ge,
      LinearExpr.eval_const] at hm₁ ⊢
    exact le_trans hm₁ (he.eval_mono hle)
  | top =>
    intro _ _ _ _
    simp
  | bot =>
    intro _ _ _ hm₁
    simp at hm₁
  | and _ _ ih₁ ih₂ =>
    intro m₁ m₂ hle hm₁
    simp only [BoundedLIAFormula.models_toLIA, QFLIAFormula.models_and] at hm₁ ⊢
    exact ⟨(BoundedLIAFormula.models_toLIA _ _).mp (ih₁ m₁ m₂ hle
      ((BoundedLIAFormula.models_toLIA _ _).mpr hm₁.1)),
      (BoundedLIAFormula.models_toLIA _ _).mp (ih₂ m₁ m₂ hle
        ((BoundedLIAFormula.models_toLIA _ _).mpr hm₁.2))⟩
  | or _ _ ih₁ ih₂ =>
    intro m₁ m₂ hle hm₁
    simp only [BoundedLIAFormula.models_toLIA, QFLIAFormula.models_or] at hm₁ ⊢
    exact hm₁.elim
      (fun h1 ↦ Or.inl ((BoundedLIAFormula.models_toLIA _ _).mp
        (ih₁ m₁ m₂ hle ((BoundedLIAFormula.models_toLIA _ _).mpr h1))))
      (fun h2 ↦ Or.inr ((BoundedLIAFormula.models_toLIA _ _).mp
        (ih₂ m₁ m₂ hle ((BoundedLIAFormula.models_toLIA _ _).mpr h2))))

/-- **Definition (Generalization)** (`main.tex:606-609`): a predicate `G` is a generalization of
the trio `(m, σ, F)` iff `m ⊨ G` and every model `m₁ ⊨ G` can reach some `m₂ ⊨ F`. -/
def IsGeneralization (N : PetriNet P T) (m : Marking P) (_σ : List T)
    (F G : LIAFormula P) : Prop :=
  G.models m ∧ ∀ m₁, G.models m₁ → ∃ m₂, N.Reachable m₁ m₂ ∧ F.models m₂

/-- Semantic characterization of `IsGeneralization`. -/
theorem isGeneralization_iff (N : PetriNet P T) (m : Marking P) (σ : List T)
    (F G : LIAFormula P) :
    IsGeneralization N m σ F G ↔
      G.models m ∧ ∀ m₁, G.models m₁ → ∃ m₂, N.Reachable m₁ m₂ ∧ F.models m₂ := by rfl

/-- **Lemma 2, Part (G1) — State-Based Generalization** (`lemma:g`, `main.tex:624-627`,
`948-950`): if `m =[σ]=> m'`, `m' ⊨ F`, and `F` is monotonic, then `m₁ ⊨ GEQ_m` implies there is
`m₂ ≥ m'` such that `m₁ =[σ]=> m₂` and `m₂ ⊨ F`. -/
theorem generalization_G1 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') (hmono : IsMonotonic F) :
    (geqFormula m).toLIA.models m ∧
      ∀ m₁, (geqFormula m).toLIA.models m₁ →
        ∃ m₂, m' ≤ m₂ ∧ N.FiresSeq m₁ σ m₂ ∧ F.models m₂ := by
  refine ⟨by simp [models_geqFormula], fun m₁ hm₁ ↦ ?_⟩
  rw [BoundedLIAFormula.models_toLIA, models_geqFormula] at hm₁
  let d : Marking P := fun p ↦ m₁ p - m p
  have hm₁_eq : m₁ = m + d := by
    ext p
    have hp : m p ≤ m₁ p := hm₁ p
    simp only [Pi.add_apply, d]
    omega
  refine ⟨m' + d, fun p ↦ Nat.le_add_right (m' p) (d p), ?_,
    (isMonotonic_iff_add F).mp hmono m' d hF⟩
  rw [hm₁_eq]
  exact PetriNet.firesSeq_add d hseq

/-- Under the hypotheses of Lemma 2 (G1), `GEQ_m` is a valid generalization of `(m, σ, F)`. -/
theorem isGeneralization_G1 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') (hmono : IsMonotonic F) :
    IsGeneralization N m σ F (geqFormula m).toLIA := by
  rcases generalization_G1 hseq hF hmono with ⟨hm, hgen⟩
  refine ⟨hm, fun m₁ hm₁ ↦ ?_⟩
  rcases hgen m₁ hm₁ with ⟨m₂, _, hfires, hFm₂⟩
  exact ⟨m₂, N.reachable_of_firesSeq hfires, hFm₂⟩

/-- **Transition-based generalization formula `G_σ`** (`lemma:g` (G2), `main.tex:628-630`,
`976-977`):
`G_σ(p) := GEQ_{H(σ)}(p) ∧ F(p + Δ(σ))`. -/
noncomputable def transitionGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) : LIAFormula P :=
  (geqFormula (N.hurdle σ)).toLIA.and
    (F.subst fun p ↦ .add (.var p) (.const (N.seqDisplacement σ p)))

/-- Exact semantic characterization of `G_σ`: `m₁ ⊨ G_σ` if and only if there exists `m₂` with
`m₁ =[σ]=> m₂` and `m₂ ⊨ F`. -/
theorem models_transitionGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (m₁ : Marking P) :
    (transitionGenFormula N σ F).models m₁ ↔
      ∃ m₂, N.FiresSeq m₁ σ m₂ ∧ F.models m₂ := by
  unfold transitionGenFormula
  rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_toLIA, models_geqFormula]
  constructor
  · rintro ⟨hhurdle, hsubst⟩
    rcases (N.exists_firesSeq_iff_hurdle m₁ σ).mpr hhurdle with ⟨m₂, hfires⟩
    have hdisp : ∀ p, (m₂ p : ℤ) = (m₁ p : ℤ) + N.seqDisplacement σ p :=
      ((N.firesSeq_iff_hurdle m₁ σ m₂).mp hfires).2
    refine ⟨m₂, hfires, (BoundedLIAFormula.models_subst_of_marking (m := m₁) (m' := m₂)
      (fun p ↦ by simp [hdisp p])).mp hsubst⟩
  · rintro ⟨m₂, hfires, hFm₂⟩
    rcases (N.firesSeq_iff_hurdle m₁ σ m₂).mp hfires with ⟨hhurdle, hdisp⟩
    exact ⟨hhurdle, (BoundedLIAFormula.models_subst_of_marking (m := m₁) (m' := m₂)
      (fun p ↦ by simp [hdisp p])).mpr hFm₂⟩

/-- **Lemma 2, Part (G2) — Transition-Based Generalization** (`lemma:g`, `main.tex:628-631`,
`974-977`): if `m =[σ]=> m'` and `m' ⊨ F`, then `m ⊨ G_σ` and every `m₁ ⊨ G_σ` satisfies
`∃ m₂, m₁ =[σ]=> m₂ ∧ m₂ ⊨ F`. -/
theorem generalization_G2 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') :
    (transitionGenFormula N σ F).models m ∧
      ∀ m₁, (transitionGenFormula N σ F).models m₁ →
        ∃ m₂, N.FiresSeq m₁ σ m₂ ∧ F.models m₂ :=
  ⟨(models_transitionGenFormula N σ F m).mpr ⟨m', hseq, hF⟩,
    fun m₁ hm₁ ↦ (models_transitionGenFormula N σ F m₁).mp hm₁⟩

/-- Under the hypotheses of Lemma 2 (G2), `G_σ` is a valid generalization of `(m, σ, F)`. -/
theorem isGeneralization_G2 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') :
    IsGeneralization N m σ F (transitionGenFormula N σ F) := by
  rcases generalization_G2 hseq hF with ⟨hm, hgen⟩
  refine ⟨hm, fun m₁ hm₁ ↦ ?_⟩
  rcases hgen m₁ hm₁ with ⟨m₂, hfires, hFm₂⟩
  exact ⟨m₂, N.reachable_of_firesSeq hfires, hFm₂⟩

/-- Fixed-iteration transition-based generalization formula `G_σ^k` (`main.tex:997-999`):
`G_σ^k(p) := (⋀_{p ∈ P} p ≥ H(σ)(p) + k · (-Δ(σ))⁺(p)) ∧ F(p + (k + 1) · Δ(σ))`. -/
noncomputable def iterTransitionGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (k : ℕ) : LIAFormula P :=
  (geqFormula (fun p ↦ N.hurdle σ p + k * posPart (-N.seqDisplacement σ) p)).toLIA.and
    (F.subst fun p ↦ .add (.var p) (.const (((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p)))

/-- Exact semantic characterization of `G_σ^k`: `m₁ ⊨ G_σ^k` iff there exists `m₂` with
`m₁ =[σ^{k+1}]=> m₂` and `m₂ ⊨ F` (`main.tex:995-1000`). -/
theorem models_iterTransitionGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (k : ℕ) (m₁ : Marking P) :
    (iterTransitionGenFormula N σ F k).models m₁ ↔
      ∃ m₂, N.FiresSeq m₁ (repeatSeq σ (k + 1)) m₂ ∧ F.models m₂ := by
  unfold iterTransitionGenFormula
  rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_toLIA, models_geqFormula]
  have hhurdle_eq :
      (fun p ↦ N.hurdle σ p + k * posPart (-N.seqDisplacement σ) p) =
        N.hurdle (repeatSeq σ (k + 1)) := by
    ext p
    exact (N.hurdle_repeatSeq_succ σ k p).symm
  constructor
  · rintro ⟨hhurdle, hsubst⟩
    have hle : N.hurdle (repeatSeq σ (k + 1)) ≤ m₁ := hhurdle_eq ▸ hhurdle
    rcases (N.exists_firesSeq_iff_hurdle m₁ (repeatSeq σ (k + 1))).mpr hle with ⟨m₂, hfires⟩
    have hdisp : ∀ p, (m₂ p : ℤ) = (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p :=
      ((N.firesSeq_repeatSeq_succ_iff m₁ σ k m₂).mp hfires).2
    refine ⟨m₂, hfires, (BoundedLIAFormula.models_subst_of_marking (m := m₁) (m' := m₂)
      (fun p ↦ by simp [hdisp p])).mp hsubst⟩
  · rintro ⟨m₂, hfires, hFm₂⟩
    rcases (N.firesSeq_repeatSeq_succ_iff m₁ σ k m₂).mp hfires with ⟨hhurdle, hdisp⟩
    exact ⟨hhurdle, (BoundedLIAFormula.models_subst_of_marking (m := m₁) (m' := m₂)
      (fun p ↦ by simp [hdisp p])).mpr hFm₂⟩

/-- At `k = 0`, `G_σ^0` coincides semantically with `G_σ` (since `σ^{0+1} = σ`). -/
theorem iterTransitionGenFormula_zero_iff [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (m₁ : Marking P) :
    (iterTransitionGenFormula N σ F 0).models m₁ ↔
      (transitionGenFormula N σ F).models m₁ := by
  rw [models_iterTransitionGenFormula N, models_transitionGenFormula N, repeatSeq_one]

/-- Counterexample showing that `G_σ^1` is not in general equivalent to `G_σ` (documenting the
`0`-vs-`1` index discrepancy in the parenthetical `(Notice that G^1_σ = G_σ)` on `main.tex:1000`
and the lower index `1` in `G^{≤k}_σ = G^1_σ ∨ ⋯ ∨ G^k_σ` on `main.tex:1003`). -/
theorem iterTransitionGenFormula_one_ne_transitionGen :
    ∃ (N : PetriNet Unit Unit) (σ : List Unit) (F : LIAFormula Unit) (m m' : Marking Unit),
      N.FiresSeq m σ m' ∧ F.models m' ∧
      (transitionGenFormula N σ F).models m ∧
      ¬(iterTransitionGenFormula N σ F 1).models m := by
  let N : PetriNet Unit Unit := { pre := fun _ _ ↦ 2, post := fun _ _ ↦ 0 }
  let F : LIAFormula Unit := (QFLIAFormula.atom .eq (.var ()) (.const 0)).toLIA
  let m : Marking Unit := fun _ ↦ 2
  let m' : Marking Unit := fun _ ↦ 0
  have hstep : N.Fires m () m' :=
    (N.fires_iff m () m').mpr ⟨(N.isEnabled_iff () m).mpr fun _ ↦ le_rfl, fun _ ↦ rfl⟩
  have hseq : N.FiresSeq m [()] m' := N.firesSeq_single hstep
  refine ⟨N, [()], F, m, m', hseq, by simp [F, m'], ?_, ?_⟩
  · exact (models_transitionGenFormula N [()] F m).mpr ⟨m', hseq, by simp [F, m']⟩
  · rw [models_iterTransitionGenFormula]
    rintro ⟨m₂, hfires, _⟩
    have hle := ((N.firesSeq_repeatSeq_succ_iff m [()] 1 m₂).mp hfires).1 ()
    have hpos : (posPart (-N.seqDisplacement [()]) () : ℤ) = 2 := by
      rw [posPart_cast_eq_max, Pi.neg_apply, PetriNet.seqDisplacement_singleton,
        PetriNet.displacement_apply]
      norm_num [N]
    have hhurdle : N.hurdle [()] () = 2 := by simp [N]
    have hm : m () = 2 := rfl
    omega

/-- Bounded saturated transition-based generalization `G_σ^{≤k} := ⋁_{j=0}^k G_σ^j` (repaired
from the `0`-vs-`1` indexing slip on `main.tex:1003` so that `G_σ^0 = G_σ` is included and `m`
itself satisfies `G_σ^{≤k}`). -/
noncomputable def boundedSatGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (k : ℕ) : LIAFormula P :=
  BoundedLIAFormula.disjList ((List.range (k + 1)).map (iterTransitionGenFormula N σ F))

/-- `G_σ^{≤k}` is a valid generalization of `(m, σ, F)` (`main.tex:1002-1006`). -/
theorem isGeneralization_boundedSatGen [Fintype P] {N : PetriNet P T} {m m' : Marking P}
    {σ : List T} {F : LIAFormula P} (k : ℕ)
    (hseq : N.FiresSeq m σ m') (hF : F.models m') :
    IsGeneralization N m σ F (boundedSatGenFormula N σ F k) := by
  unfold boundedSatGenFormula
  refine ⟨?_, ?_⟩
  · rw [BoundedLIAFormula.models_disjList]
    refine ⟨iterTransitionGenFormula N σ F 0,
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ k), rfl⟩, ?_⟩
    rw [iterTransitionGenFormula_zero_iff, models_transitionGenFormula]
    exact ⟨m', hseq, hF⟩
  · intro m₁ hm₁
    rw [BoundedLIAFormula.models_disjList] at hm₁
    rcases hm₁ with ⟨φ, hφ, hmod⟩
    rcases List.mem_map.mp hφ with ⟨j, _, rfl⟩
    rcases (models_iterTransitionGenFormula N σ F j m₁).mp hmod with ⟨m₂, hfires, hFm₂⟩
    exact ⟨m₂, N.reachable_of_firesSeq hfires, hFm₂⟩

/-- Auxiliary `BoundedLIAFormula P 1` expressing the body of (G3):
`(⋀_{p ∈ P} p ≥ a(p) + k · b(p)) ∧ F(p + (k + 1) · Δ(σ))` with bound variable `k : ℕ` at index `0`
(`lemma:g` (G3), `main.tex:632-644`). -/
private noncomputable def saturatedGenBody [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) : BoundedLIAFormula P 1 :=
  let a := N.hurdle σ
  let b := posPart (-N.seqDisplacement σ)
  let guard : BoundedLIAFormula P 1 :=
    Finset.univ.toList.foldr
      (fun p acc ↦
        BoundedLIAFormula.and
          (BoundedLIAFormula.atom .ge
            (.var (Sum.inl p))
            (.add (.const (a p : ℤ)) (.smul (b p : ℤ) (.var (Sum.inr 0)))))
          acc)
      BoundedLIAFormula.top
  let shiftedF : BoundedLIAFormula P 1 :=
    F.substFreeInto fun p ↦
      .add (.var (Sum.inl p))
        (.smul (N.seqDisplacement σ p) (.add (.var (Sum.inr 0)) (.const 1)))
  guard.and shiftedF

private theorem eval_saturatedGenGuard [Fintype P] (a b : Marking P) (m₁ : Marking P) (k : ℕ) :
    (Finset.univ.toList.foldr
      (fun p acc ↦
        BoundedLIAFormula.and
          (BoundedLIAFormula.atom .ge
            (.var (Sum.inl p))
            (.add (.const (a p : ℤ)) (.smul (b p : ℤ) (.var (Sum.inr 0)))))
          acc)
      (BoundedLIAFormula.top : BoundedLIAFormula P 1)).eval (fun p ↦ (m₁ p : ℤ)) (fun _ ↦ k) ↔
      ∀ p, a p + k * b p ≤ m₁ p := by
  have hfold : ∀ (l : List P),
      (l.foldr
        (fun p acc ↦
          BoundedLIAFormula.and
            (BoundedLIAFormula.atom .ge
              (.var (Sum.inl p))
              (.add (.const (a p : ℤ)) (.smul (b p : ℤ) (.var (Sum.inr 0)))))
            acc)
        (BoundedLIAFormula.top : BoundedLIAFormula P 1)).eval
          (fun p ↦ (m₁ p : ℤ)) (fun _ ↦ k) ↔
        ∀ p ∈ l, a p + k * b p ≤ m₁ p := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.foldr_cons, BoundedLIAFormula.eval_and, BoundedLIAFormula.eval_atom,
        LinearExpr.eval_var, LinearExpr.eval_add, LinearExpr.eval_const, LinearExpr.eval_smul,
        Sum.elim_inl, Sum.elim_inr, RelOp.eval_ge, ih, List.mem_cons, forall_eq_or_imp]
      refine and_congr_left fun _ ↦ ?_
      constructor <;> intro h
      · exact Int.ofNat_le.mp (by push_cast; linarith)
      · have h' : ((a p + k * b p : ℕ) : ℤ) ≤ (m₁ p : ℤ) := Int.ofNat_le.mpr h
        push_cast at h'
        linarith
  rw [hfold]
  simp

/-- **Saturated transition-based generalization formula `G_σ^⋆`** (`lemma:g` (G3),
`main.tex:637-643`, `1011`):
`G_σ^⋆(p) := ∃ k : ℕ, (⋀_{p ∈ P} p ≥ H(σ)(p) + k · (-Δ(σ))⁺(p)) ∧ F(p + (k + 1) · Δ(σ))`. -/
noncomputable def saturatedGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) : LIAFormula P :=
  (saturatedGenBody N σ F).existsNat

/-- Exact semantic characterization of `G_σ^⋆`: `m₁ ⊨ G_σ^⋆` if and only if there exist `k : ℕ`
and `m₂` such that `m₁ =[σ^{k+1}]=> m₂` and `m₂ ⊨ F`. -/
theorem models_saturatedGenFormula [Fintype P] (N : PetriNet P T) (σ : List T)
    (F : LIAFormula P) (m₁ : Marking P) :
    (saturatedGenFormula N σ F).models m₁ ↔
      ∃ k : ℕ, ∃ m₂, N.FiresSeq m₁ (repeatSeq σ (k + 1)) m₂ ∧ F.models m₂ := by
  unfold saturatedGenFormula saturatedGenBody
  rw [BoundedLIAFormula.models_existsNat]
  refine exists_congr fun k ↦ ?_
  rw [BoundedLIAFormula.eval_and, eval_saturatedGenGuard]
  have hshift :
      (F.substFreeInto (m := 1) fun p ↦
        .add (.var (Sum.inl p))
          (.smul (N.seqDisplacement σ p) (.add (.var (Sum.inr (0 : Fin 1))) (.const 1)))).eval
        (fun p ↦ (m₁ p : ℤ)) (fun _ ↦ k) ↔
      F.eval (fun p ↦ (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p) Fin.elim0 := by
    have happ : Fin.append (fun _ : Fin 1 ↦ k) (Fin.elim0 : Fin 0 → ℕ) = (fun _ : Fin 1 ↦ k) := by
      funext i
      have hi : i = Fin.castAdd 0 i := by ext; simp
      rw [hi, Fin.append_left]
    rw [← happ, BoundedLIAFormula.eval_substFreeInto]
    have hfun :
        (fun p ↦
          (LinearExpr.add (LinearExpr.var (Sum.inl p))
            (LinearExpr.smul (N.seqDisplacement σ p)
              (LinearExpr.add (LinearExpr.var (Sum.inr 0)) (LinearExpr.const 1)))).eval
            (Sum.elim (fun q ↦ (m₁ q : ℤ)) (fun _ : Fin 1 ↦ (k : ℤ)))) =
        (fun p ↦ (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p) := by
      funext p
      simp only [LinearExpr.eval_add, LinearExpr.eval_var, LinearExpr.eval_smul,
        LinearExpr.eval_const, Sum.elim_inl, Sum.elim_inr, Nat.cast_add, Nat.cast_one]
      ring
    rw [hfun]
  rw [hshift]
  constructor
  · rintro ⟨hhurdle, hFm⟩
    have hle : N.hurdle (repeatSeq σ (k + 1)) ≤ m₁ := fun p ↦ by
      rw [N.hurdle_repeatSeq_succ σ k p]
      exact hhurdle p
    rcases (N.exists_firesSeq_iff_hurdle m₁ (repeatSeq σ (k + 1))).mpr hle with ⟨m₂, hfires⟩
    have hdisp : ∀ p, (m₂ p : ℤ) = (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p :=
      ((N.firesSeq_repeatSeq_succ_iff m₁ σ k m₂).mp hfires).2
    refine ⟨m₂, hfires, ?_⟩
    have hfun : (fun p ↦ (m₂ p : ℤ)) =
        (fun p ↦ (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p) := by
      funext p; exact hdisp p
    rw [BoundedLIAFormula.models_iff_eval, hfun]
    exact hFm
  · rintro ⟨m₂, hfires, hFm₂⟩
    rcases (N.firesSeq_repeatSeq_succ_iff m₁ σ k m₂).mp hfires with ⟨hhurdle, hdisp⟩
    refine ⟨hhurdle, ?_⟩
    have hfun : (fun p ↦ (m₁ p : ℤ) + ((k + 1 : ℕ) : ℤ) * N.seqDisplacement σ p) =
        (fun p ↦ (m₂ p : ℤ)) := by
      funext p; exact (hdisp p).symm
    rw [hfun]
    exact (BoundedLIAFormula.models_iff_eval F m₂).mp hFm₂

/-- **Lemma 2, Part (G3) — Saturated Transition-Based Generalization** (`lemma:g`,
`main.tex:632-650`, `1008-1012`): if `m =[σ]=> m'` and `m' ⊨ F`, then `m ⊨ G_σ^⋆` and every
`m₁ ⊨ G_σ^⋆` satisfies `∃ k m₂, m₁ =[σ^{k+1}]=> m₂ ∧ m₂ ⊨ F`. -/
theorem generalization_G3 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') :
    (saturatedGenFormula N σ F).models m ∧
      ∀ m₁, (saturatedGenFormula N σ F).models m₁ →
        ∃ k : ℕ, ∃ m₂, N.FiresSeq m₁ (repeatSeq σ (k + 1)) m₂ ∧ F.models m₂ :=
  ⟨(models_saturatedGenFormula N σ F m).mpr ⟨0, m', by simpa using hseq, hF⟩,
    fun m₁ hm₁ ↦ (models_saturatedGenFormula N σ F m₁).mp hm₁⟩

/-- Under the hypotheses of Lemma 2 (G3), `G_σ^⋆` is a valid generalization of `(m, σ, F)`. -/
theorem isGeneralization_G3 [Fintype P] {N : PetriNet P T} {m m' : Marking P} {σ : List T}
    {F : LIAFormula P} (hseq : N.FiresSeq m σ m') (hF : F.models m') :
    IsGeneralization N m σ F (saturatedGenFormula N σ F) := by
  rcases generalization_G3 hseq hF with ⟨hm, hgen⟩
  refine ⟨hm, fun m₁ hm₁ ↦ ?_⟩
  rcases hgen m₁ hm₁ with ⟨k, m₂, hfires, hFm₂⟩
  exact ⟨m₂, N.reachable_of_firesSeq hfires, hFm₂⟩

end Papers.arxiv_2208_03043
