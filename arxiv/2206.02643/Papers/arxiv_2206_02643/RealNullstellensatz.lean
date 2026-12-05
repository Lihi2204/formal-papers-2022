module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import Papers.arxiv_2206_02643.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
public import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Krivine–Stengle Real Nullstellensatz, Gröbner Elimination, and Polynomial Image Zariski Closure

Formalizes the real algebraic geometry preliminaries and the variety-image Zariski-closure
algorithm from Sections 2.1, 2.2, and 3 of Ngoc Hoang Anh Mai, *A symbolic algorithm for exact
polynomial optimization strengthened with Fritz John conditions* (under standard Lean axioms):

- **Section 2.1 (Ideals and Real Nullstellensatz)**: membership in the real radical `√^ℝ I` via
  `-f^{2m} ∈ Σ^2[x] + I` (`mem_realRadical_iff_neg_pow_mem_sumSq_add`), the Krivine–Stengle Real
  Nullstellensatz `√^ℝ I = I(V(I))` (`realRadical_eq_vanishingIdeal_zeroLocus`,
  `realRadical_eq_vanishingIdeal_zeroLocus_of_finite`) recalled from
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical`, zero-locus invariance
  (`zeroLocus_realRadical_eq`), real-radical ideal characterization
  (`isReal_iff_eq_vanishingIdeal_zeroLocus`), and Zariski closure properties
  (`zariskiClosure_eq_zeroLocus_vanishingIdeal`, `zariskiClosure_isSmallest_zeroLocus`).
- **Section 2.2 (Gröbner elimination and projection)**: lexicographic Gröbner elimination
  (`elimSuffixEmbed`, `groebner_elim_lex`, `groebner_elim_lex_span`) and graph-lift projection
  (`graphLift`, `liftOption`, `proj_zeroLocus_graph_eq_image`, `graphLiftTop`, `liftWithTop`,
  `proj_zeroLocus_graphTop_eq_image`).
- **Section 3 (Algorithm 1 and soundness)**: finite real-radical and lexicographic Gröbner-basis
  specification (`IsAlgImageOutput`), nonconstructive existence (`algImage`, `algImage_finite`,
  `algImage_spec`), variety equality along Algorithm 1
  (`zeroLocus_check_eq_zeroLocus_graph_and_gb`), Zariski-closure correctness
  (`zeroLocus_of_isAlgImageOutput`, `zeroLocus_algImage_eq_zariskiClosure`), and the one-sided
  inclusion without the real radical (`zariskiClosure_subset_zeroLocus_no_radical`).

## Main declarations

- `Papers.arxiv_2206_02643.mem_realRadical_iff_neg_pow_mem_sumSq_add`,
  `Papers.arxiv_2206_02643.realRadical_eq_vanishingIdeal_zeroLocus`,
  `Papers.arxiv_2206_02643.realRadical_eq_vanishingIdeal_zeroLocus_of_finite`,
  `Papers.arxiv_2206_02643.zeroLocus_realRadical_eq`,
  `Papers.arxiv_2206_02643.isReal_iff_eq_vanishingIdeal_zeroLocus`,
  `Papers.arxiv_2206_02643.zariskiClosure_eq_zeroLocus_vanishingIdeal`,
  `Papers.arxiv_2206_02643.zariskiClosure_isSmallest_zeroLocus`:
  real radical, Krivine–Stengle Real Nullstellensatz, and real Zariski closure.
- `Papers.arxiv_2206_02643.elimSuffixEmbed`,
  `Papers.arxiv_2206_02643.groebner_elim_lex`,
  `Papers.arxiv_2206_02643.groebner_elim_lex_span`: lexicographic Gröbner elimination.
- `Papers.arxiv_2206_02643.graphLift`, `Papers.arxiv_2206_02643.liftOption`,
  `Papers.arxiv_2206_02643.proj_zeroLocus_graph_eq_image`,
  `Papers.arxiv_2206_02643.graphLiftTop`, `Papers.arxiv_2206_02643.liftWithTop`,
  `Papers.arxiv_2206_02643.proj_zeroLocus_graphTop_eq_image`: graph lift and projection lemma.
- `Papers.arxiv_2206_02643.IsAlgImageOutput`, `Papers.arxiv_2206_02643.algImage`,
  `Papers.arxiv_2206_02643.algImage_finite`, `Papers.arxiv_2206_02643.algImage_spec`,
  `Papers.arxiv_2206_02643.zeroLocus_check_eq_zeroLocus_graph_and_gb`,
  `Papers.arxiv_2206_02643.zeroLocus_of_isAlgImageOutput`,
  `Papers.arxiv_2206_02643.zeroLocus_algImage_eq_zariskiClosure`,
  `Papers.arxiv_2206_02643.zariskiClosure_subset_zeroLocus_no_radical`:
  Algorithm 1 specification, finiteness, correctness, and no-radical inclusion.
-/

public section

open MvPolynomial Set

namespace Papers.arxiv_2206_02643

/-! ### 1. Section 2.1: Real Radical, Krivine–Stengle Real Nullstellensatz, and Zariski Closure -/

/-- Membership in the real radical `√^ℝ I` via `-f^{2m} ∈ Σ^2[x] + I` (Section 2.1). -/
theorem mem_realRadical_iff_neg_pow_mem_sumSq_add {σ : Type*}
    {I : Ideal (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ} :
    f ∈ I.realRadical ↔
      ∃ (m : ℕ) (s : MvPolynomial σ ℝ),
        s ∈ Subsemiring.sumSq (MvPolynomial σ ℝ) ∧ ∃ h ∈ I, -f ^ (2 * m) = s + h := by
  rw [Ideal.mem_realRadical_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, s, hs, hmem⟩
    refine ⟨m, s, Subsemiring.mem_sumSq.2 hs, -(f ^ (2 * m) + s), I.neg_mem hmem, ?_⟩
    ring
  · rintro ⟨m, s, hs, h, hh, heq⟩
    refine ⟨m, s, Subsemiring.mem_sumSq.1 hs, ?_⟩
    have hmem : f ^ (2 * m) + s = -h := by linear_combination -heq
    rw [hmem]
    exact I.neg_mem hh

/-- Krivine–Stengle Real Nullstellensatz: for any ideal `I ⊆ ℝ[x_1, …, x_n]`, the real radical
`√^ℝ I` equals the vanishing ideal `I(V(I))`. -/
theorem realRadical_eq_vanishingIdeal_zeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    I.realRadical = vanishingIdeal ℝ (zeroLocus ℝ I) :=
  (MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical I).symm

/-- Krivine–Stengle Real Nullstellensatz on any finite variable index type `σ`. -/
theorem realRadical_eq_vanishingIdeal_zeroLocus_of_finite {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℝ)) :
    I.realRadical = vanishingIdeal ℝ (zeroLocus ℝ I) :=
  (MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical I).symm

/-- The real zero locus of the real radical `√^ℝ I` coincides with `V(I)`. -/
theorem zeroLocus_realRadical_eq {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) :
    zeroLocus ℝ I.realRadical = zeroLocus ℝ I :=
  MvPolynomial.zeroLocus_realRadical I

/-- An ideal `I ⊆ ℝ[x]` on finitely many variables is real radical if and only if
`I = I(V(I))`. -/
theorem isReal_iff_eq_vanishingIdeal_zeroLocus {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℝ)) :
    I.IsReal ↔ I = vanishingIdeal ℝ (zeroLocus ℝ I) := by
  rw [Ideal.isReal_iff_realRadical_eq_self, realRadical_eq_vanishingIdeal_zeroLocus_of_finite]
  exact eq_comm

/-- The real Zariski closure `Z(A)` equals `V(I(A))` (Section 2.1). -/
theorem zariskiClosure_eq_zeroLocus_vanishingIdeal {σ : Type*} (A : Set (σ → ℝ)) :
    zariskiClosure ℝ A = zeroLocus ℝ (vanishingIdeal ℝ A) :=
  MvPolynomial.zariskiClosure_apply A

/-- `Z(A)` is contained in every real algebraic variety `V(J)` containing `A` (Section 2.1). -/
theorem zariskiClosure_isSmallest_zeroLocus {σ : Type*} {A : Set (σ → ℝ)}
    {J : Ideal (MvPolynomial σ ℝ)} (h : A ⊆ zeroLocus ℝ J) :
    zariskiClosure ℝ A ⊆ zeroLocus ℝ J :=
  (MvPolynomial.zariskiClosure_le_zeroLocus_iff).2 h

/-! ### 2. Section 2.2: Gröbner Elimination Lemma and Projection Lemma -/

/-- Embedding `Fin (n - j) ↪ Fin n` selecting the trailing variables `x_{j+1}, …, x_n` (0-indexed
`j, …, n - 1`). -/
@[expose] def elimSuffixEmbed (n j : ℕ) (hj : j ≤ n) : Fin (n - j) → Fin n :=
  fun i ↦ ⟨j + i.1, by omega⟩

private lemma strictMono_elimSuffixEmbed (n j : ℕ) (hj : j ≤ n) :
    StrictMono (elimSuffixEmbed n j hj) :=
  fun _ _ hab ↦ Fin.mk_lt_mk.2 (by omega)

private lemma isUpperSet_range_elimSuffixEmbed (n j : ℕ) (hj : j ≤ n) :
    IsUpperSet (Set.range (elimSuffixEmbed n j hj)) := by
  rintro a b hab ⟨i, rfl⟩
  rw [Fin.le_def] at hab
  dsimp [elimSuffixEmbed] at hab
  refine ⟨⟨b.1 - j, by omega⟩, Fin.ext ?_⟩
  change j + (b.1 - j) = b.1
  omega

/-- **Gröbner elimination lemma** (Section 2.2): if `G` is a lexicographic Gröbner basis of
`I ⊆ ℝ[x_1, …, x_n]` (`x_1 ≻ … ≻ x_n`), then `G ∩ ℝ[x_{j+1}, …, x_n]` is a lexicographic Gröbner
basis of the elimination ideal `I ∩ ℝ[x_{j+1}, …, x_n]`. -/
theorem groebner_elim_lex {n : ℕ} {G : Set (MvPolynomial (Fin n) ℝ)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} (h : MonomialOrder.lex.IsGroebnerBasis G I)
    (j : ℕ) (hj : j ≤ n) :
    MonomialOrder.lex.IsGroebnerBasis
      (rename (elimSuffixEmbed n j hj) ⁻¹' G) (I.comap (rename (elimSuffixEmbed n j hj))) :=
  h.comap_rename_lex (strictMono_elimSuffixEmbed n j hj) (isUpperSet_range_elimSuffixEmbed n j hj)

/-- The eliminated Gröbner basis `G ∩ ℝ[x_{j+1}, …, x_n]` generates the elimination ideal
`I ∩ ℝ[x_{j+1}, …, x_n]`. -/
theorem groebner_elim_lex_span {n : ℕ} {G : Set (MvPolynomial (Fin n) ℝ)}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} (h : MonomialOrder.lex.IsGroebnerBasis G I)
    (j : ℕ) (hj : j ≤ n) :
    I.comap (rename (elimSuffixEmbed n j hj)) =
      Ideal.span (rename (elimSuffixEmbed n j hj) ⁻¹' G) :=
  (groebner_elim_lex h j hj).ideal_eq_span

/-- Graph polynomial `x_{n+1} - f(x)` in `ℝ[x, x_{n+1}]` modeled on `Option (Fin n)` with `none`
representing `x_{n+1}`. -/
@[expose] noncomputable def graphLift {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  X none - rename some f

/-- Lift a set of polynomials in `ℝ[x]` into `ℝ[x, x_{n+1}]` along `some`. -/
@[expose] noncomputable def liftOption {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) :
    Set (MvPolynomial (Option (Fin n)) ℝ) :=
  rename some '' S

/-- **Projection lemma** (Section 2.2): projecting the real variety `V(S, x_{n+1} - f)` onto the
last coordinate `x_{n+1}` yields the polynomial image `f(V(S))`. -/
theorem proj_zeroLocus_graph_eq_image {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) :
    (fun z : Option (Fin n) → ℝ ↦ z none) ''
      (zeroLocus ℝ (Ideal.span (liftOption S ∪ {graphLift f})) : Set (Option (Fin n) → ℝ)) =
      (fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ)) := by
  ext t
  simp only [mem_image, zeroLocus_span, mem_union, mem_singleton_iff, liftOption, graphLift]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ some, fun q hq ↦ ?_, ?_⟩
    · have h1 := hz (rename some q) (Or.inl ⟨q, hq, rfl⟩)
      simpa [aeval_rename] using h1
    · have h2 := hz (X none - rename some f) (Or.inr rfl)
      simp only [map_sub, aeval_X, aeval_rename, sub_eq_zero] at h2
      simpa [aeval_def] using h2.symm
  · rintro ⟨x, hx, rfl⟩
    let z : Option (Fin n) → ℝ := fun o ↦ match o with | none => eval x f | some i => x i
    have hz_some : z ∘ some = x := funext fun _ ↦ rfl
    refine ⟨z, fun p hp ↦ ?_, rfl⟩
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · rw [aeval_rename, hz_some]
      exact hx q hq
    · rw [map_sub, aeval_X, aeval_rename, hz_some, sub_eq_zero]
      exact (aeval_def x f).symm

/-- Graph polynomial `x_{n+1} - f(x)` in `ℝ[x, x_{n+1}]` modeled on `WithTop (Fin n)` with `⊤`
representing `x_{n+1}` so that `x_1 ≻ … ≻ x_n ≻ x_{n+1}` under `MonomialOrder.lex`. -/
@[expose] noncomputable def graphLiftTop {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (WithTop (Fin n)) ℝ :=
  X ⊤ - rename WithTop.some f

/-- Lift a set of polynomials in `ℝ[x]` into `ℝ[x, x_{n+1}]` along `WithTop.some`. -/
@[expose] noncomputable def liftWithTop {n : ℕ} (S : Set (MvPolynomial (Fin n) ℝ)) :
    Set (MvPolynomial (WithTop (Fin n)) ℝ) :=
  rename WithTop.some '' S

/-- Projection lemma on `WithTop (Fin n)`: projecting `V(S, x_{n+1} - f)` onto `⊤` yields
`f(V(S))`. -/
theorem proj_zeroLocus_graphTop_eq_image {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) :
    (fun z : WithTop (Fin n) → ℝ ↦ z ⊤) ''
      (zeroLocus ℝ (Ideal.span (liftWithTop S ∪ {graphLiftTop f})) : Set (WithTop (Fin n) → ℝ)) =
      (fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ)) := by
  ext t
  simp only [mem_image, zeroLocus_span, mem_union, mem_singleton_iff, liftWithTop, graphLiftTop]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ WithTop.some, fun q hq ↦ ?_, ?_⟩
    · have h1 := hz (rename WithTop.some q) (Or.inl ⟨q, hq, rfl⟩)
      simpa [aeval_rename] using h1
    · have h2 := hz (X ⊤ - rename WithTop.some f) (Or.inr rfl)
      simp only [map_sub, aeval_X, aeval_rename, sub_eq_zero] at h2
      simpa [aeval_def] using h2.symm
  · rintro ⟨x, hx, rfl⟩
    let z : WithTop (Fin n) → ℝ := fun o ↦ match o with | ⊤ => eval x f | (i : Fin n) => x i
    have hz_some : z ∘ WithTop.some = x := funext fun _ ↦ rfl
    refine ⟨z, fun p hp ↦ ?_, rfl⟩
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · rw [aeval_rename, hz_some]
      exact hx q hq
    · rw [map_sub, aeval_X, aeval_rename, hz_some, sub_eq_zero]
      exact (aeval_def x f).symm

/-! ### 3. Section 3: Algorithm 1, Correctness (`V(ĥ) = Z(f(V(h)))`), and No-Radical Remark -/

private lemma finite_withTop_fin (n : ℕ) : Finite (WithTop (Fin n)) :=
  Finite.of_equiv (Option (Fin n))
    ⟨fun o ↦ match o with | none => ⊤ | some i => (i : WithTop (Fin n)),
     WithTop.recTopCoe none some,
     fun o ↦ by cases o <;> rfl,
     fun o ↦ by cases o <;> rfl⟩

/-- Specification of **Algorithm 1** (Section 3): `Hhat ⊆ ℝ[x_{n+1}]` is obtained by choosing a
finite generating set `Hcheck` of `√^ℝ I(S, x_{n+1} - f)`, computing a finite lexicographic
Gröbner basis `HG` of `I(Hcheck)` with `x_1 ≻ … ≻ x_n ≻ x_{n+1}`, and intersecting `HG` with
`ℝ[x_{n+1}]`. -/
@[expose] def IsAlgImageOutput {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) (Hhat : Set (Polynomial ℝ)) : Prop :=
  ∃ Hcheck HG : Set (MvPolynomial (WithTop (Fin n)) ℝ),
    Hcheck.Finite ∧ HG.Finite ∧
    Ideal.span Hcheck = (Ideal.span (liftWithTop S ∪ {graphLiftTop f})).realRadical ∧
    MonomialOrder.lex.IsGroebnerBasis HG (Ideal.span Hcheck) ∧
    Hhat = (fun p : Polynomial ℝ ↦ Polynomial.aeval (X (⊤ : WithTop (Fin n))) p) ⁻¹' HG

/-- Nonconstructive realization of **Algorithm 1** (Section 3) via Hilbert's basis theorem and
existence of finite lexicographic Gröbner bases. -/
noncomputable def algImage {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) : Set (Polynomial ℝ) :=
  have _ : Finite (WithTop (Fin n)) := finite_withTop_fin n
  let Irad := (Ideal.span (liftWithTop S ∪ {graphLiftTop f})).realRadical
  let Hcheck : Finset (MvPolynomial (WithTop (Fin n)) ℝ) :=
    Classical.choose ((isNoetherianRing_iff_ideal_fg _).1 inferInstance Irad)
  let Icheck : Ideal (MvPolynomial (WithTop (Fin n)) ℝ) := Ideal.span ↑Hcheck
  let HG : Finset (MvPolynomial (WithTop (Fin n)) ℝ) :=
    Classical.choose (MonomialOrder.lex.exists_finset_isGroebnerBasis Icheck)
  (fun p : Polynomial ℝ ↦
    Polynomial.aeval (X (⊤ : WithTop (Fin n)) : MvPolynomial (WithTop (Fin n)) ℝ) p) ⁻¹' ↑HG

/-- `algImage f S` satisfies `IsAlgImageOutput f S`. -/
theorem algImage_spec {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    IsAlgImageOutput f S (algImage f S) := by
  have _ : Finite (WithTop (Fin n)) := finite_withTop_fin n
  let Irad := (Ideal.span (liftWithTop S ∪ {graphLiftTop f})).realRadical
  have hfg : Irad.FG := (isNoetherianRing_iff_ideal_fg _).1 inferInstance Irad
  let Hcheck : Finset (MvPolynomial (WithTop (Fin n)) ℝ) := Classical.choose hfg
  have hHcheck : Ideal.span (Hcheck : Set (MvPolynomial (WithTop (Fin n)) ℝ)) = Irad :=
    Classical.choose_spec hfg
  let Icheck : Ideal (MvPolynomial (WithTop (Fin n)) ℝ) := Ideal.span ↑Hcheck
  have hgb_ex := MonomialOrder.lex.exists_finset_isGroebnerBasis Icheck
  let HG : Finset (MvPolynomial (WithTop (Fin n)) ℝ) := Classical.choose hgb_ex
  have hHG : MonomialOrder.lex.IsGroebnerBasis ↑HG Icheck := Classical.choose_spec hgb_ex
  exact ⟨↑Hcheck, ↑HG, Hcheck.finite_toSet, HG.finite_toSet, hHcheck, hHG, rfl⟩

private lemma isUpperSet_range_top_unit (n : ℕ) :
    IsUpperSet (Set.range (fun _ : Unit ↦ (⊤ : WithTop (Fin n)))) := by
  rintro a b hab ⟨_, rfl⟩
  exact ⟨(), le_antisymm hab le_top⟩

private lemma strictMono_top_unit (n : ℕ) :
    StrictMono (fun _ : Unit ↦ (⊤ : WithTop (Fin n))) :=
  fun a b hab ↦ absurd (Subsingleton.elim a b) (ne_of_lt hab)

private lemma rename_top_eq_aeval_unique {n : ℕ} (q : MvPolynomial Unit ℝ) :
    rename (fun _ : Unit ↦ (⊤ : WithTop (Fin n))) q =
      Polynomial.aeval (X (⊤ : WithTop (Fin n))) (uniqueAlgEquiv ℝ Unit q) := by
  have hhom : (rename (fun _ : Unit ↦ (⊤ : WithTop (Fin n))) :
      MvPolynomial Unit ℝ →ₐ[ℝ] MvPolynomial (WithTop (Fin n)) ℝ) =
      (Polynomial.aeval (X (⊤ : WithTop (Fin n)))).comp (uniqueAlgEquiv ℝ Unit).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro u
    cases u
    simp
  exact AlgHom.congr_fun hhom q

/-- Any output `Hhat` of Algorithm 1 is finite. -/
theorem IsAlgImageOutput.finite {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {S : Set (MvPolynomial (Fin n) ℝ)} {Hhat : Set (Polynomial ℝ)}
    (h : IsAlgImageOutput f S Hhat) : Hhat.Finite := by
  obtain ⟨_, HG, _, hHGfin, _, _, rfl⟩ := h
  refine hHGfin.preimage fun p₁ _ p₂ _ heq ↦ ?_
  obtain ⟨q₁, rfl⟩ := (uniqueAlgEquiv ℝ Unit).surjective p₁
  obtain ⟨q₂, rfl⟩ := (uniqueAlgEquiv ℝ Unit).surjective p₂
  rw [← rename_top_eq_aeval_unique, ← rename_top_eq_aeval_unique] at heq
  have hren := rename_injective (fun _ : Unit ↦ (⊤ : WithTop (Fin n)))
    (fun a b _ ↦ Subsingleton.elim a b) heq
  exact congrArg (uniqueAlgEquiv ℝ Unit) hren

/-- The univariate polynomial set `algImage f S` returned by Algorithm 1 is finite. -/
theorem algImage_finite {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) :
    (algImage f S).Finite :=
  (algImage_spec f S).finite

private lemma eval_uniqueAlgEquiv {t : ℝ} (q : MvPolynomial Unit ℝ) :
    (uniqueAlgEquiv ℝ Unit q).eval t = aeval (fun _ : Unit ↦ t) q := by
  have hhom : (Polynomial.aeval t).comp (uniqueAlgEquiv ℝ Unit).toAlgHom =
      aeval (R := ℝ) (fun _ : Unit ↦ t) := by
    apply MvPolynomial.algHom_ext
    intro u
    cases u
    simp
  simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hhom q

private lemma forall_eval_eq_zero_iff_of_groebner_top {n : ℕ}
    {HG : Set (MvPolynomial (WithTop (Fin n)) ℝ)} {I' : Ideal (MvPolynomial (WithTop (Fin n)) ℝ)}
    {Hhat : Set (Polynomial ℝ)} (hGB : MonomialOrder.lex.IsGroebnerBasis HG I')
    (hHhat : Hhat = (fun p : Polynomial ℝ ↦ Polynomial.aeval (X (⊤ : WithTop (Fin n))) p) ⁻¹' HG)
    (t : ℝ) :
    (∀ p ∈ Hhat, p.eval t = 0) ↔
      ∀ q : MvPolynomial Unit ℝ,
        rename (fun _ : Unit ↦ (⊤ : WithTop (Fin n))) q ∈ I' →
          aeval (fun _ : Unit ↦ t) q = 0 := by
  let eTop : Unit → WithTop (Fin n) := fun _ ↦ ⊤
  have hElim : I'.comap (rename eTop) = Ideal.span (rename eTop ⁻¹' HG) :=
    (hGB.comap_rename_lex (strictMono_top_unit n) (isUpperSet_range_top_unit n)).ideal_eq_span
  have hHhat_iff : ∀ q : MvPolynomial Unit ℝ,
      uniqueAlgEquiv ℝ Unit q ∈ Hhat ↔ q ∈ rename eTop ⁻¹' HG := by
    intro q
    rw [hHhat, Set.mem_preimage, Set.mem_preimage, rename_top_eq_aeval_unique]
  refine ⟨fun h q hqI ↦ ?_, fun h p hp ↦ ?_⟩
  · have hqSpan : q ∈ Ideal.span (rename eTop ⁻¹' HG) := hElim ▸ hqI
    rw [← eval_uniqueAlgEquiv]
    have hzero : (fun _ : Unit ↦ t) ∈ zeroLocus ℝ (Ideal.span (rename eTop ⁻¹' HG)) := by
      rw [zeroLocus_span]
      intro r hr
      rw [← eval_uniqueAlgEquiv]
      exact h (uniqueAlgEquiv ℝ Unit r) ((hHhat_iff r).2 hr)
    rw [eval_uniqueAlgEquiv]
    exact mem_zeroLocus_iff.1 hzero q hqSpan
  · obtain ⟨q, rfl⟩ := (uniqueAlgEquiv ℝ Unit).surjective p
    rw [eval_uniqueAlgEquiv]
    apply h q
    change q ∈ I'.comap (rename eTop)
    rw [hElim]
    exact Ideal.subset_span ((hHhat_iff q).1 hp)

/-- Variety equality along Steps 1–2 of Algorithm 1 (Section 3): for any `Hcheck` generating
`√^ℝ I(S, x_{n+1} - f)` and any lexicographic Gröbner basis `HG` of `I(Hcheck)`,
`V(Hcheck) = V(S, x_{n+1} - f) = V(HG)`. -/
theorem zeroLocus_check_eq_zeroLocus_graph_and_gb {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {S : Set (MvPolynomial (Fin n) ℝ)} {Hcheck HG : Set (MvPolynomial (WithTop (Fin n)) ℝ)}
    (hHcheck : Ideal.span Hcheck = (Ideal.span (liftWithTop S ∪ {graphLiftTop f})).realRadical)
    (hGB : MonomialOrder.lex.IsGroebnerBasis HG (Ideal.span Hcheck)) :
    zeroLocus ℝ (Ideal.span Hcheck) =
        zeroLocus ℝ (Ideal.span (liftWithTop S ∪ {graphLiftTop f})) ∧
      zeroLocus ℝ (Ideal.span (liftWithTop S ∪ {graphLiftTop f})) =
        zeroLocus ℝ (Ideal.span HG) := by
  have h1 : zeroLocus ℝ (Ideal.span Hcheck) =
      zeroLocus ℝ (Ideal.span (liftWithTop S ∪ {graphLiftTop f})) := by
    rw [hHcheck, zeroLocus_realRadical_eq]
  refine ⟨h1, ?_⟩
  rw [← h1, hGB.ideal_eq_span]

/-- **Correctness of Algorithm 1** (Section 3): for any output `Hhat` satisfying
`IsAlgImageOutput f S Hhat`, the common real zero set `V(Hhat)` equals the Zariski closure
`Z(f(V(S)))` (identifying `ℝ` with `Unit → ℝ`). -/
theorem zeroLocus_of_isAlgImageOutput {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {S : Set (MvPolynomial (Fin n) ℝ)} {Hhat : Set (Polynomial ℝ)}
    (h : IsAlgImageOutput f S Hhat) :
    {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} =
      {t : ℝ | (fun _ : Unit ↦ t) ∈
        zariskiClosure ℝ
          ((fun y : ℝ ↦ fun _ : Unit ↦ y) ''
            ((fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ))))} := by
  let _ : Finite (WithTop (Fin n)) := finite_withTop_fin n
  obtain ⟨Hcheck, HG, _, _, hHcheck, hGB, hHhat⟩ := h
  let J := Ideal.span (liftWithTop S ∪ {graphLiftTop f})
  have hIdeal : Ideal.span Hcheck = vanishingIdeal ℝ (zeroLocus ℝ J) :=
    hHcheck.trans (realRadical_eq_vanishingIdeal_zeroLocus_of_finite J)
  ext t
  simp only [mem_ofPred_eq, forall_eval_eq_zero_iff_of_groebner_top hGB hHhat t,
    mem_zariskiClosure_iff, hIdeal, mem_vanishingIdeal_iff]
  refine ⟨fun h q hqImg ↦ h q fun z hz ↦ ?_, fun h q hqZ ↦ h q ?_⟩
  · have hzTop : (fun _ : Unit ↦ z ⊤) ∈
        (fun y : ℝ ↦ fun _ : Unit ↦ y) ''
          ((fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ))) := by
      rw [← proj_zeroLocus_graphTop_eq_image f S]
      exact ⟨z ⊤, ⟨z, hz, rfl⟩, rfl⟩
    simpa [aeval_rename, Function.comp_def] using hqImg _ hzTop
  · rintro _ ⟨y, hy, rfl⟩
    rw [← proj_zeroLocus_graphTop_eq_image f S] at hy
    rcases hy with ⟨z, hz, rfl⟩
    simpa [aeval_rename, Function.comp_def] using hqZ z hz

/-- `algImage f S` cuts out the exact Zariski closure `Z(f(V(S)))`. -/
theorem zeroLocus_algImage_eq_zariskiClosure {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) :
    {t : ℝ | ∀ p ∈ algImage f S, p.eval t = 0} =
      {t : ℝ | (fun _ : Unit ↦ t) ∈
        zariskiClosure ℝ
          ((fun y : ℝ ↦ fun _ : Unit ↦ y) ''
            ((fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ))))} :=
  zeroLocus_of_isAlgImageOutput (algImage_spec f S)

/-- **Remark 8** (one-sided inclusion): if Step 1 of Algorithm 1 uses `Hcheck := S ∪ {x_{n+1} - f}`
directly without taking the real radical, the resulting univariate polynomials cut out a set
containing `Z(f(V(S)))` (`Z(f(V(S))) ⊆ V(Hhat)`). -/
theorem zariskiClosure_subset_zeroLocus_no_radical {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {S : Set (MvPolynomial (Fin n) ℝ)} {HG : Set (MvPolynomial (WithTop (Fin n)) ℝ)}
    {Hhat : Set (Polynomial ℝ)}
    (hGB : MonomialOrder.lex.IsGroebnerBasis HG
      (Ideal.span (liftWithTop S ∪ {graphLiftTop f})))
    (hHhat : Hhat =
      (fun p : Polynomial ℝ ↦ Polynomial.aeval (X (⊤ : WithTop (Fin n))) p) ⁻¹' HG) :
    {t : ℝ | (fun _ : Unit ↦ t) ∈
      zariskiClosure ℝ
        ((fun y : ℝ ↦ fun _ : Unit ↦ y) ''
          ((fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ))))} ⊆
      {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} := by
  intro t ht
  rw [mem_ofPred_eq, forall_eval_eq_zero_iff_of_groebner_top hGB hHhat t]
  rw [mem_ofPred_eq, mem_zariskiClosure_iff] at ht
  intro q hqJ
  apply ht q
  rintro _ ⟨y, hy, rfl⟩
  rw [← proj_zeroLocus_graphTop_eq_image f S] at hy
  rcases hy with ⟨z, hz, rfl⟩
  have hvan : rename (fun _ : Unit ↦ (⊤ : WithTop (Fin n))) q ∈
      vanishingIdeal ℝ (zeroLocus ℝ (Ideal.span (liftWithTop S ∪ {graphLiftTop f}))) :=
    le_vanishingIdeal_zeroLocus _ hqJ
  simpa [aeval_rename, Function.comp_def] using mem_vanishingIdeal_iff.1 hvan z hz

end Papers.arxiv_2206_02643
