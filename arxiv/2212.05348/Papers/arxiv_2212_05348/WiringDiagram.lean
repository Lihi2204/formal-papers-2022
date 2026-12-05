module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v1), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Unsigned and Signed Wiring Diagrams and Unate Functions

Formalization of polynomial dynamical systems, essential coordinate dependence, unsigned and signed
variable supports, unate functions, and unsigned and signed network wiring diagrams from Section 2.1
of `arXiv:2212.05348v1` (`main.tex`).

## Main declarations

- **Polynomial dynamical systems**: `evalSystem`, `IsPolynomialDynamicalSystem`,
  `isPolynomialDynamicalSystem_of_finiteField`.
- **Coordinate supports and unate functions**: `DependsOnCoord`, `varSupport`,
  `apply_eq_of_eqOn_varSupport`, `varSupport_subset_iff`, `IsCoordNondec`, `IsCoordNoninc`,
  `IsActivator`, `IsInhibitor`, `IsUnate`,
  `isUnate_iff_not_dependsOnCoord_or_isActivator_or_isInhibitor`, `posVarSupport`,
  `negVarSupport`, `signedVarSupport`, `dropSigns`, `IsSignConflictFree`,
  `disjoint_posVarSupport_negVarSupport`, `isSignConflictFree_signedVarSupport`,
  `IsUnate.posVarSupport_union_negVarSupport_eq_varSupport`,
  `IsUnate.dropSigns_signedVarSupport_eq_varSupport`.
- **Network wiring diagrams and Section 2.1 examples**: `HasWiringEdge`, `HasPosWiringEdge`,
  `HasNegWiringEdge`, `hasWiringEdge_eq_of_varSupport_eq`,
  `hasSignedWiringEdge_eq_of_signedVarSupport_eq`, `not_hasPosWiringEdge_and_hasNegWiringEdge`,
  `example23BoolFn`, `example23TernaryFn`, `example24BoolNet`.

## Source correspondence

- Definition of polynomial dynamical system (`main.tex:92–94`): `evalSystem`,
  `IsPolynomialDynamicalSystem`, `isPolynomialDynamicalSystem_of_finiteField`.
- Definition of support of a unate function, wiring diagrams, and initial examples
  (, `main.tex:97–136`): `DependsOnCoord`, `varSupport`, `IsUnate`,
  `posVarSupport`, `negVarSupport`, `signedVarSupport`, `dropSigns`, `IsSignConflictFree`,
  `HasWiringEdge`, `HasPosWiringEdge`, `HasNegWiringEdge`, `example23BoolFn`,
  `example23TernaryFn`, `example24BoolNet`.

## Formalization Notes

None in this module (in the caption of Figure 1 at `main.tex:134`, the final label is printed as
`supp^{sgn}(f_2)={x_1,x_3}` for `f_3`; formalized as `signedVarSupport_example24BoolNet_two`).
-/

@[expose] public section

namespace Papers.arxiv_2212_05348

open MvPolynomial

section PolynomialDynamicalSystem

variable {ι R : Type*} [CommSemiring R]

/-- Coordinatewise evaluation of an $\iota$-indexed polynomial tuple $P$ at $x : \iota \to R$. -/
noncomputable def evalSystem (P : ι → MvPolynomial ι R) (x : ι → R) : ι → R :=
  fun i ↦ MvPolynomial.eval x (P i)

lemma evalSystem_def (P : ι → MvPolynomial ι R) (x : ι → R) :
    evalSystem P x = fun i ↦ MvPolynomial.eval x (P i) := rfl

@[simp, grind =]
lemma evalSystem_apply (P : ι → MvPolynomial ι R) (x : ι → R) (i : ι) :
    evalSystem P x i = MvPolynomial.eval x (P i) := rfl

/-- A map $F : (\iota \to R) \to (\iota \to R)$ is a polynomial dynamical system if it is given by
coordinatewise evaluation of an $\iota$-tuple of multivariate polynomials over $R$. -/
def IsPolynomialDynamicalSystem (F : (ι → R) → (ι → R)) : Prop :=
  ∃ P : ι → MvPolynomial ι R, F = evalSystem P

lemma isPolynomialDynamicalSystem_def (F : (ι → R) → (ι → R)) :
    IsPolynomialDynamicalSystem F ↔ ∃ P : ι → MvPolynomial ι R, F = evalSystem P := Iff.rfl

@[simp, grind =]
lemma isPolynomialDynamicalSystem_iff {F : (ι → R) → (ι → R)} :
    IsPolynomialDynamicalSystem F ↔ ∃ P : ι → MvPolynomial ι R, F = evalSystem P := Iff.rfl

end PolynomialDynamicalSystem

/-- Over a finite field $K$ and finite index set $\iota$, every map
$F : (\iota \to K) \to (\iota \to K)$ is a polynomial dynamical system via multivariate Lagrange
interpolation. -/
theorem isPolynomialDynamicalSystem_of_finiteField {ι K : Type*} [Field K] [Finite K] [Finite ι]
    (F : (ι → K) → (ι → K)) : IsPolynomialDynamicalSystem F := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype ι := Fintype.ofFinite ι
  have hexp : Fintype.card K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  refine ⟨fun i ↦ ∑ a : ι → K,
    C (F a i) * ∏ j : ι, (1 - (X j - C (a j)) ^ (Fintype.card K - 1)), ?_⟩
  ext x i
  simp only [evalSystem_apply, map_sum, map_mul, eval_C, map_prod, map_sub, map_one, map_pow,
    eval_X]
  symm
  rw [Finset.sum_eq_single x (fun a _ hax ↦ ?_) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  · simp [sub_self, zero_pow hexp]
  · have ⟨j₀, hj₀⟩ : ∃ j, x j ≠ a j := by
      by_contra! hall; exact hax (funext fun j ↦ (hall j).symm)
    have hpow : (x j₀ - a j₀) ^ (Fintype.card K - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one (x j₀ - a j₀) (sub_ne_zero.mpr hj₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hpow, sub_self]), mul_zero]

section CoordinateSupport

variable {ι α β : Type*}

/-- Essential coordinate dependence of $f : (\iota \to \alpha) \to \beta$ on coordinate $i$. -/
def DependsOnCoord (f : (ι → α) → β) (i : ι) : Prop :=
  ∃ x y : ι → α, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

lemma dependsOnCoord_def (f : (ι → α) → β) (i : ι) :
    DependsOnCoord f i ↔ ∃ x y : ι → α, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y := Iff.rfl

@[simp, grind =]
lemma dependsOnCoord_iff {f : (ι → α) → β} {i : ι} :
    DependsOnCoord f i ↔ ∃ x y : ι → α, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y := Iff.rfl

/-- If $f$ does not depend on coordinate $i$, inputs agreeing away from $i$ have equal outputs. -/
theorem apply_eq_of_not_dependsOnCoord {f : (ι → α) → β} {i : ι} (hi : ¬ DependsOnCoord f i)
    {x y : ι → α} (hxy : ∀ j, j ≠ i → x j = y j) : f x = f y := by
  by_contra hne; exact hi ⟨x, y, hxy, hne⟩

/-- The unsigned variable support $\mathrm{supp}(f)$ of $f : (\iota \to \alpha) \to \beta$. -/
def varSupport (f : (ι → α) → β) : Set ι := {i : ι | DependsOnCoord f i}

lemma varSupport_def (f : (ι → α) → β) : varSupport f = {i : ι | DependsOnCoord f i} := rfl

@[simp, grind =]
lemma mem_varSupport_iff {f : (ι → α) → β} {i : ι} : i ∈ varSupport f ↔ DependsOnCoord f i :=
  Iff.rfl

@[simp]
lemma varSupport_const (c : β) : varSupport (fun _ : ι → α ↦ c) = ∅ := by ext i; simp

private lemma rel_of_coord_update [Finite ι] {R : β → β → Prop} (hrefl : ∀ b, R b b)
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) {f : (ι → α) → β} {P : (ι → α) → Prop}
    {y : ι → α} [DecidableEq ι]
    (hstep : ∀ z i, P z → z i ≠ y i →
      R (f z) (f (Function.update z i (y i))) ∧ P (Function.update z i (y i)))
    {x : ι → α} (hx : P x) : R (f x) (f y) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ n z, (Finset.univ.filter fun i ↦ z i ≠ y i).card = n → P z → R (f z) (f y) from
    this _ x rfl hx
  intro n
  induction n with
  | zero =>
    intro z hcard _
    have hzy : z = y := funext fun i ↦ by
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j ↦ z j ≠ y j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact Finset.card_eq_zero.mp hcard ▸ hi |> Finset.notMem_empty i
    exact hzy ▸ hrefl (f z)
  | succ n ih =>
    intro z hcard hz
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
    obtain ⟨hr, hz'⟩ := hstep z i₀ hz (Finset.mem_filter.mp hi₀).2
    have hfilt : (Finset.univ.filter fun j ↦ Function.update z i₀ (y i₀) j ≠ y j) =
        (Finset.univ.filter fun j ↦ z j ≠ y j).erase i₀ := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    exact htrans hr (ih _ (by rw [hfilt, Finset.card_erase_of_mem hi₀, hcard]; omega) hz')

/-- Over a finite index set $\iota$, inputs agreeing on `varSupport f` yield equal outputs. -/
theorem apply_eq_of_eqOn_varSupport [Finite ι] {f : (ι → α) → β} {x y : ι → α}
    (h : ∀ i ∈ varSupport f, x i = y i) : f x = f y := by
  classical
  refine rel_of_coord_update (fun _ ↦ rfl) (fun _ _ _ h1 h2 ↦ h1.trans h2)
    (P := fun z ↦ ∀ i ∈ varSupport f, z i = y i) (fun z i hz hne ↦ ⟨?_, fun j hj ↦ ?_⟩) h
  · exact apply_eq_of_not_dependsOnCoord (fun hd ↦ hne (hz i hd))
      fun j hj ↦ (Function.update_of_ne hj _ _).symm
  · by_cases hji : j = i <;> simp [hji, hz j hj]

/-- Over a finite index set $\iota$, `varSupport f ⊆ Y` iff $f$ is determined by coordinates in
$Y$. -/
theorem varSupport_subset_iff [Finite ι] {f : (ι → α) → β} {Y : Set ι} :
    varSupport f ⊆ Y ↔ ∀ ⦃x y : ι → α⦄, (∀ i ∈ Y, x i = y i) → f x = f y := by
  refine ⟨fun hsub x y hxy ↦
    apply_eq_of_eqOn_varSupport fun i hi ↦ hxy i (hsub hi), fun h i hi ↦ ?_⟩
  by_contra hiY
  obtain ⟨x, y, hxy, hne⟩ := hi
  exact hne (h fun j hj ↦ hxy j fun hji ↦ hiY (hji ▸ hj))

end CoordinateSupport

section UnateAndSignedSupport

variable {ι α β : Type*} [Preorder α] [Preorder β]

/-- Coordinatewise nondecreasing behavior of $f$ in coordinate $i$. -/
def IsCoordNondec (f : (ι → α) → β) (i : ι) : Prop :=
  ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f x ≤ f y

lemma isCoordNondec_def (f : (ι → α) → β) (i : ι) :
    IsCoordNondec f i ↔ ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f x ≤ f y :=
  Iff.rfl

@[simp, grind =]
lemma isCoordNondec_iff {f : (ι → α) → β} {i : ι} :
    IsCoordNondec f i ↔ ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f x ≤ f y :=
  Iff.rfl

/-- Coordinatewise nonincreasing behavior of $f$ in coordinate $i$. -/
def IsCoordNoninc (f : (ι → α) → β) (i : ι) : Prop :=
  ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f y ≤ f x

lemma isCoordNoninc_def (f : (ι → α) → β) (i : ι) :
    IsCoordNoninc f i ↔ ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f y ≤ f x :=
  Iff.rfl

@[simp, grind =]
lemma isCoordNoninc_iff {f : (ι → α) → β} {i : ι} :
    IsCoordNoninc f i ↔ ∀ ⦃x y : ι → α⦄, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → f y ≤ f x :=
  Iff.rfl

/-- Coordinate $i$ is an activator of $f$ if $f$ is nondecreasing in $i$ and depends on $i$. -/
def IsActivator (f : (ι → α) → β) (i : ι) : Prop := IsCoordNondec f i ∧ DependsOnCoord f i

lemma isActivator_def (f : (ι → α) → β) (i : ι) :
    IsActivator f i ↔ IsCoordNondec f i ∧ DependsOnCoord f i := Iff.rfl

@[simp, grind =]
lemma isActivator_iff {f : (ι → α) → β} {i : ι} :
    IsActivator f i ↔ IsCoordNondec f i ∧ DependsOnCoord f i := Iff.rfl

/-- Coordinate $i$ is an inhibitor of $f$ if $f$ is nonincreasing in $i$ and depends on $i$. -/
def IsInhibitor (f : (ι → α) → β) (i : ι) : Prop := IsCoordNoninc f i ∧ DependsOnCoord f i

lemma isInhibitor_def (f : (ι → α) → β) (i : ι) :
    IsInhibitor f i ↔ IsCoordNoninc f i ∧ DependsOnCoord f i := Iff.rfl

@[simp, grind =]
lemma isInhibitor_iff {f : (ι → α) → β} {i : ι} :
    IsInhibitor f i ↔ IsCoordNoninc f i ∧ DependsOnCoord f i := Iff.rfl

/-- A function $f$ is unate if in each coordinate it is either nondecreasing or nonincreasing. -/
def IsUnate (f : (ι → α) → β) : Prop := ∀ i : ι, IsCoordNondec f i ∨ IsCoordNoninc f i

lemma isUnate_def (f : (ι → α) → β) :
    IsUnate f ↔ ∀ i : ι, IsCoordNondec f i ∨ IsCoordNoninc f i := Iff.rfl

@[simp, grind =]
lemma isUnate_iff {f : (ι → α) → β} :
    IsUnate f ↔ ∀ i : ι, IsCoordNondec f i ∨ IsCoordNoninc f i := Iff.rfl

/-- A function is unate iff each coordinate is either non-influential, an activator, or an
inhibitor. -/
theorem isUnate_iff_not_dependsOnCoord_or_isActivator_or_isInhibitor {f : (ι → α) → β} :
    IsUnate f ↔ ∀ i : ι, ¬ DependsOnCoord f i ∨ IsActivator f i ∨ IsInhibitor f i := by
  refine ⟨fun hf i ↦ ?_, fun hf i ↦ ?_⟩
  · by_cases hd : DependsOnCoord f i
    · exact (hf i).elim (fun h ↦ .inr (.inl ⟨h, hd⟩)) (fun h ↦ .inr (.inr ⟨h, hd⟩))
    · exact .inl hd
  · rcases hf i with hndep | hact | hinh
    · exact .inl fun _ _ hxy _ ↦ (apply_eq_of_not_dependsOnCoord hndep hxy).le
    · exact .inl hact.1
    · exact .inr hinh.1

/-- The positive support $\mathrm{supp}^+(f)$ consisting of activators of $f$. -/
def posVarSupport (f : (ι → α) → β) : Set ι := {i : ι | IsActivator f i}

lemma posVarSupport_def (f : (ι → α) → β) : posVarSupport f = {i : ι | IsActivator f i} := rfl

@[simp, grind =]
lemma mem_posVarSupport_iff {f : (ι → α) → β} {i : ι} : i ∈ posVarSupport f ↔ IsActivator f i :=
  Iff.rfl

@[simp]
lemma posVarSupport_const (c : β) : posVarSupport (fun _ : ι → α ↦ c) = ∅ := by ext i; simp

/-- The negative support $\mathrm{supp}^-(f)$ consisting of inhibitors of $f$. -/
def negVarSupport (f : (ι → α) → β) : Set ι := {i : ι | IsInhibitor f i}

lemma negVarSupport_def (f : (ι → α) → β) : negVarSupport f = {i : ι | IsInhibitor f i} := rfl

@[simp, grind =]
lemma mem_negVarSupport_iff {f : (ι → α) → β} {i : ι} : i ∈ negVarSupport f ↔ IsInhibitor f i :=
  Iff.rfl

@[simp]
lemma negVarSupport_const (c : β) : negVarSupport (fun _ : ι → α ↦ c) = ∅ := by ext i; simp

/-- The signed support $\mathrm{supp}^{\mathrm{sgn}}(f) \subseteq \iota \oplus \iota$, encoding
activators via `Sum.inl` and inhibitors via `Sum.inr`. -/
def signedVarSupport (f : (ι → α) → β) : Set (ι ⊕ ι) :=
  (Sum.inl '' posVarSupport f) ∪ (Sum.inr '' negVarSupport f)

lemma signedVarSupport_def (f : (ι → α) → β) :
    signedVarSupport f = (Sum.inl '' posVarSupport f) ∪ (Sum.inr '' negVarSupport f) := rfl

@[simp, grind =]
lemma inl_mem_signedVarSupport_iff {f : (ι → α) → β} {i : ι} :
    Sum.inl i ∈ signedVarSupport f ↔ i ∈ posVarSupport f := by simp [signedVarSupport_def]

@[simp, grind =]
lemma inr_mem_signedVarSupport_iff {f : (ι → α) → β} {i : ι} :
    Sum.inr i ∈ signedVarSupport f ↔ i ∈ negVarSupport f := by simp [signedVarSupport_def]

@[simp]
lemma signedVarSupport_const (c : β) : signedVarSupport (fun _ : ι → α ↦ c) = ∅ := by
  simp [signedVarSupport_def]

/-- Over a finite index set $\iota$, a unate function $f$ satisfies $f(x) \le f(y)$ whenever
$x_i \le y_i$ on `posVarSupport f` and $y_i \le x_i$ on `negVarSupport f`. -/
theorem IsUnate.apply_le_of_posVarSupport_le_of_negVarSupport_ge [Finite ι] {f : (ι → α) → β}
    (hf : IsUnate f) {x y : ι → α} (hpos : ∀ i ∈ posVarSupport f, x i ≤ y i)
    (hneg : ∀ i ∈ negVarSupport f, y i ≤ x i) : f x ≤ f y := by
  classical
  refine rel_of_coord_update (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans)
    (P := fun z ↦ (∀ i ∈ posVarSupport f, z i ≤ y i) ∧ (∀ i ∈ negVarSupport f, y i ≤ z i))
    (fun z i hz _ ↦ ⟨?_, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩) ⟨hpos, hneg⟩
  · have hzz' : ∀ j, j ≠ i → z j = Function.update z i (y i) j :=
      fun j hj ↦ (Function.update_of_ne hj _ _).symm
    rcases (isUnate_iff_not_dependsOnCoord_or_isActivator_or_isInhibitor.mp hf) i with
      hndep | hact | hinh
    · exact (apply_eq_of_not_dependsOnCoord hndep hzz').le
    · exact hact.1 hzz' (by simpa using hz.1 i hact)
    · exact hinh.1 (fun j hj ↦ (hzz' j hj).symm) (by simpa using hz.2 i hinh)
  · by_cases hji : j = i <;> simp [hji, hz.1 j hj]
  · by_cases hji : j = i <;> simp [hji, hz.2 j hj]

end UnateAndSignedSupport

section DropSignsAndConflictFree

/-- Projection $W \mapsto W^*$ forgetting variable signs on $\iota \oplus \iota$. -/
def dropSigns {ι : Type*} (W : Set (ι ⊕ ι)) : Set ι := (Sum.elim id id) '' W

lemma dropSigns_def {ι : Type*} (W : Set (ι ⊕ ι)) : dropSigns W = (Sum.elim id id) '' W := rfl

@[simp, grind =]
lemma mem_dropSigns_iff {ι : Type*} {W : Set (ι ⊕ ι)} {i : ι} :
    i ∈ dropSigns W ↔ Sum.inl i ∈ W ∨ Sum.inr i ∈ W := by simp [dropSigns_def, Sum.exists]

@[simp]
lemma dropSigns_empty {ι : Type*} : dropSigns (∅ : Set (ι ⊕ ι)) = ∅ := by simp [dropSigns_def]

@[simp]
lemma dropSigns_singleton_inl {ι : Type*} (i : ι) :
    dropSigns ({Sum.inl i} : Set (ι ⊕ ι)) = {i} := by simp [dropSigns_def]

@[simp]
lemma dropSigns_singleton_inr {ι : Type*} (i : ι) :
    dropSigns ({Sum.inr i} : Set (ι ⊕ ι)) = {i} := by simp [dropSigns_def]

lemma dropSigns_union {ι : Type*} (W₁ W₂ : Set (ι ⊕ ι)) :
    dropSigns (W₁ ∪ W₂) = dropSigns W₁ ∪ dropSigns W₂ := Set.image_union _ W₁ W₂

/-- Sign-dropping is monotone under set inclusion. -/
theorem dropSigns_mono {ι : Type*} {W₁ W₂ : Set (ι ⊕ ι)} (h : W₁ ⊆ W₂) :
    dropSigns W₁ ⊆ dropSigns W₂ := Set.image_mono h

/-- A signed variable set $W \subseteq \iota \oplus \iota$ is sign-conflict-free if no variable
appears with both signs. -/
def IsSignConflictFree {ι : Type*} (W : Set (ι ⊕ ι)) : Prop :=
  ∀ i : ι, ¬ (Sum.inl i ∈ W ∧ Sum.inr i ∈ W)

lemma isSignConflictFree_def {ι : Type*} (W : Set (ι ⊕ ι)) :
    IsSignConflictFree W ↔ ∀ i : ι, ¬ (Sum.inl i ∈ W ∧ Sum.inr i ∈ W) := Iff.rfl

@[simp, grind =]
lemma isSignConflictFree_iff {ι : Type*} {W : Set (ι ⊕ ι)} :
    IsSignConflictFree W ↔ ∀ i : ι, ¬ (Sum.inl i ∈ W ∧ Sum.inr i ∈ W) := Iff.rfl

lemma isSignConflictFree_empty {ι : Type*} : IsSignConflictFree (∅ : Set (ι ⊕ ι)) := by simp

/-- Any subset of a sign-conflict-free set is sign-conflict-free. -/
theorem IsSignConflictFree.mono {ι : Type*} {W₁ W₂ : Set (ι ⊕ ι)} (hW₂ : IsSignConflictFree W₂)
    (h : W₁ ⊆ W₂) : IsSignConflictFree W₁ :=
  fun i ⟨hl, hr⟩ ↦ hW₂ i ⟨h hl, h hr⟩

end DropSignsAndConflictFree

section LinearOrderSupports

variable {ι α β : Type*} [LinearOrder α] [PartialOrder β]

/-- Over a linearly ordered input alphabet and partially ordered codomain, the positive and
negative supports of $f$ are disjoint. -/
theorem disjoint_posVarSupport_negVarSupport (f : (ι → α) → β) :
    Disjoint (posVarSupport f) (negVarSupport f) := by
  rw [Set.disjoint_left]
  rintro i ⟨hnd, x, y, hxy, hne⟩ ⟨hni, _⟩
  rcases le_total (x i) (y i) with hle | hle
  · exact hne (le_antisymm (hnd hxy hle) (hni hxy hle))
  · have hyx : ∀ j, j ≠ i → y j = x j := fun j hj ↦ (hxy j hj).symm
    exact hne (le_antisymm (hni hyx hle) (hnd hyx hle))

/-- Over a linearly ordered input alphabet and partially ordered codomain, `signedVarSupport f` is
sign-conflict-free. -/
theorem isSignConflictFree_signedVarSupport (f : (ι → α) → β) :
    IsSignConflictFree (signedVarSupport f) := by
  rw [isSignConflictFree_iff]
  rintro i ⟨hl, hr⟩
  exact Set.disjoint_left.mp (disjoint_posVarSupport_negVarSupport f)
    (inl_mem_signedVarSupport_iff.mp hl) (inr_mem_signedVarSupport_iff.mp hr)

/-- For a unate function $f$, the union of `posVarSupport f` and `negVarSupport f` equals
`varSupport f`. -/
theorem IsUnate.posVarSupport_union_negVarSupport_eq_varSupport {f : (ι → α) → β}
    (hf : IsUnate f) : posVarSupport f ∪ negVarSupport f = varSupport f := by
  ext i
  simp only [Set.mem_union, mem_posVarSupport_iff, mem_negVarSupport_iff, isActivator_iff,
    isInhibitor_iff, mem_varSupport_iff]
  rcases hf i with hnd | hni <;> tauto

/-- For a unate function $f$, dropping signs from `signedVarSupport f` recovers `varSupport f`. -/
theorem IsUnate.dropSigns_signedVarSupport_eq_varSupport {f : (ι → α) → β} (hf : IsUnate f) :
    dropSigns (signedVarSupport f) = varSupport f := by
  rw [← hf.posVarSupport_union_negVarSupport_eq_varSupport]
  ext i; simp

private lemma signedVarSupport_eq_of_partition {f : (ι → α) → β} {P N : Set ι}
    (hP : ∀ i ∈ P, IsActivator f i) (hN : ∀ i ∈ N, IsInhibitor f i)
    (h0 : ∀ i, i ∉ P → i ∉ N → ¬ DependsOnCoord f i) :
    signedVarSupport f = (Sum.inl '' P) ∪ (Sum.inr '' N) := by
  have hdisj := Set.disjoint_left.mp (disjoint_posVarSupport_negVarSupport f)
  have hpos : posVarSupport f = P := by
    ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ hP i hi⟩
    by_contra hiP
    by_cases hiN : i ∈ N
    · exact hdisj hi (hN i hiN)
    · exact h0 i hiP hiN hi.2
  have hneg : negVarSupport f = N := by
    ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ hN i hi⟩
    by_contra hiN
    by_cases hiP : i ∈ P
    · exact hdisj (hP i hiP) hi
    · exact h0 i hiP hiN hi.2
  rw [signedVarSupport_def, hpos, hneg]

end LinearOrderSupports

section NetworkWiringDiagram

/-- Directed edge $i \to j$ in the unsigned wiring diagram of
$F : (\iota \to \alpha) \to (\iota \to \alpha)$. -/
def HasWiringEdge {ι α : Type*} (F : (ι → α) → (ι → α)) (i j : ι) : Prop :=
  i ∈ varSupport (fun x ↦ F x j)

lemma hasWiringEdge_def {ι α : Type*} (F : (ι → α) → (ι → α)) (i j : ι) :
    HasWiringEdge F i j ↔ i ∈ varSupport (fun x ↦ F x j) := Iff.rfl

@[simp, grind =]
lemma hasWiringEdge_iff {ι α : Type*} {F : (ι → α) → (ι → α)} {i j : ι} :
    HasWiringEdge F i j ↔ i ∈ varSupport (fun x ↦ F x j) := Iff.rfl

/-- Positive (activating) directed edge $i \to j$ in the signed wiring diagram of $F$. -/
def HasPosWiringEdge {ι α : Type*} [Preorder α] (F : (ι → α) → (ι → α)) (i j : ι) : Prop :=
  i ∈ posVarSupport (fun x ↦ F x j)

lemma hasPosWiringEdge_def {ι α : Type*} [Preorder α] (F : (ι → α) → (ι → α)) (i j : ι) :
    HasPosWiringEdge F i j ↔ i ∈ posVarSupport (fun x ↦ F x j) := Iff.rfl

@[simp, grind =]
lemma hasPosWiringEdge_iff {ι α : Type*} [Preorder α] {F : (ι → α) → (ι → α)} {i j : ι} :
    HasPosWiringEdge F i j ↔ i ∈ posVarSupport (fun x ↦ F x j) := Iff.rfl

/-- Negative (inhibiting) directed edge $i \dashv j$ in the signed wiring diagram of $F$. -/
def HasNegWiringEdge {ι α : Type*} [Preorder α] (F : (ι → α) → (ι → α)) (i j : ι) : Prop :=
  i ∈ negVarSupport (fun x ↦ F x j)

lemma hasNegWiringEdge_def {ι α : Type*} [Preorder α] (F : (ι → α) → (ι → α)) (i j : ι) :
    HasNegWiringEdge F i j ↔ i ∈ negVarSupport (fun x ↦ F x j) := Iff.rfl

@[simp, grind =]
lemma hasNegWiringEdge_iff {ι α : Type*} [Preorder α] {F : (ι → α) → (ι → α)} {i j : ι} :
    HasNegWiringEdge F i j ↔ i ∈ negVarSupport (fun x ↦ F x j) := Iff.rfl

/-- The global unsigned wiring diagram is reconstructed uniquely from local coordinate supports. -/
theorem hasWiringEdge_eq_of_varSupport_eq {ι α : Type*} {F₁ F₂ : (ι → α) → (ι → α)}
    (h : ∀ j, varSupport (fun x ↦ F₁ x j) = varSupport (fun x ↦ F₂ x j)) :
    HasWiringEdge F₁ = HasWiringEdge F₂ := by
  ext i j; simp [h j]

/-- The global signed wiring diagram is reconstructed uniquely from local signed supports. -/
theorem hasSignedWiringEdge_eq_of_signedVarSupport_eq {ι α : Type*} [Preorder α]
    {F₁ F₂ : (ι → α) → (ι → α)}
    (h : ∀ j, signedVarSupport (fun x ↦ F₁ x j) = signedVarSupport (fun x ↦ F₂ x j)) :
    HasPosWiringEdge F₁ = HasPosWiringEdge F₂ ∧ HasNegWiringEdge F₁ = HasNegWiringEdge F₂ := by
  refine ⟨?_, ?_⟩ <;> ext i j
  · rw [hasPosWiringEdge_iff, hasPosWiringEdge_iff, ← inl_mem_signedVarSupport_iff,
      ← inl_mem_signedVarSupport_iff, h j]
  · rw [hasNegWiringEdge_iff, hasNegWiringEdge_iff, ← inr_mem_signedVarSupport_iff,
      ← inr_mem_signedVarSupport_iff, h j]

/-- Over a linearly ordered state space, no edge $(i, j)$ is simultaneously activating and
inhibiting. -/
theorem not_hasPosWiringEdge_and_hasNegWiringEdge {ι α : Type*} [LinearOrder α]
    (F : (ι → α) → (ι → α)) (i j : ι) :
    ¬ (HasPosWiringEdge F i j ∧ HasNegWiringEdge F i j) := fun ⟨hp, hn⟩ ↦
  Set.disjoint_left.mp (disjoint_posVarSupport_negVarSupport (fun x ↦ F x j)) hp hn

end NetworkWiringDiagram

section Examples23And24

/-- The Boolean function $f(x_1, x_2, x_3) = x_1 \wedge \neg x_3$ on $\{0, 1\}^3$. -/
def example23BoolFn (x : Fin 3 → Bool) : Bool := x 0 && !x 2

lemma example23BoolFn_def (x : Fin 3 → Bool) : example23BoolFn x = (x 0 && !x 2) := rfl

@[simp, grind =]
lemma example23BoolFn_apply (x : Fin 3 → Bool) : example23BoolFn x = (x 0 && !x 2) := rfl

/-- The Boolean function $f(x_1, x_2, x_3) = x_1 \wedge \neg x_3$ is unate. -/
theorem isUnate_example23BoolFn : IsUnate example23BoolFn := by
  intro i; fin_cases i
  · refine .inl fun x y hxy hle ↦ ?_
    change x 0 ≤ y 0 at hle
    simp only [example23BoolFn_apply, hxy 2 (by decide)]
    revert hle; cases x 0 <;> cases y 0 <;> cases y 2 <;> decide
  · exact .inl fun x y hxy _ ↦ by
      simp [example23BoolFn_apply, hxy 0 (by decide), hxy 2 (by decide)]
  · refine .inr fun x y hxy hle ↦ ?_
    change x 2 ≤ y 2 at hle
    simp only [example23BoolFn_apply, hxy 0 (by decide)]
    revert hle; cases y 0 <;> cases x 2 <;> cases y 2 <;> decide

/-- The signed support of $f(x_1, x_2, x_3) = x_1 \wedge \neg x_3$ is $\{x_1, \overline{x_3}\}$. -/
theorem signedVarSupport_example23BoolFn :
    signedVarSupport example23BoolFn = {Sum.inl 0, Sum.inr 2} := by
  have h := signedVarSupport_eq_of_partition (f := example23BoolFn) (P := {0}) (N := {2})
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hiP hiN ⟨x, y, hxy, hne⟩ ↦ ?_)
  · rw [h]; ext w; simp; tauto
  · rw [Set.mem_singleton_iff.mp hi]
    refine ⟨(isUnate_example23BoolFn 0).resolve_right fun hni ↦ ?_,
      ![false, false, false], ![true, false, false], fun j hj ↦ by fin_cases j <;> simp_all,
      by decide⟩
    exact absurd (@hni ![false, false, false] ![true, false, false]
      (fun j hj ↦ by fin_cases j <;> simp_all) (by decide)) (by decide)
  · rw [Set.mem_singleton_iff.mp hi]
    refine ⟨(isUnate_example23BoolFn 2).resolve_left fun hnd ↦ ?_,
      ![true, false, false], ![true, false, true], fun j hj ↦ by fin_cases j <;> simp_all,
      by decide⟩
    exact absurd (@hnd ![true, false, false] ![true, false, true]
      (fun j hj ↦ by fin_cases j <;> simp_all) (by decide)) (by decide)
  · fin_cases i
    · exact hiP rfl
    · exact hne (by simp [example23BoolFn_apply, hxy 0 (by decide), hxy 2 (by decide)])
    · exact hiN rfl

/-- The ternary function $g(x_1, x_2, x_3, x_4) = \max(\min(x_1, 2 - x_2), x_4)$ on
$\{0, 1, 2\}^4$. -/
def example23TernaryFn (x : Fin 4 → Fin 3) : Fin 3 := max (min (x 0) (2 - x 1)) (x 3)

lemma example23TernaryFn_def (x : Fin 4 → Fin 3) :
    example23TernaryFn x = max (min (x 0) (2 - x 1)) (x 3) := rfl

@[simp, grind =]
lemma example23TernaryFn_apply (x : Fin 4 → Fin 3) :
    example23TernaryFn x = max (min (x 0) (2 - x 1)) (x 3) := rfl

private lemma fin3_two_sub_antitone {a b : Fin 3} (h : a ≤ b) : (2 : Fin 3) - b ≤ 2 - a := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- The ternary function $g(x_1, x_2, x_3, x_4) = \max(\min(x_1, 2 - x_2), x_4)$ is unate. -/
theorem isUnate_example23TernaryFn : IsUnate example23TernaryFn := by
  intro i; fin_cases i
  · exact .inl fun x y hxy hle ↦ by
      simp only [example23TernaryFn_apply, hxy 1 (by decide), hxy 3 (by decide)]
      exact max_le_max_right _ (min_le_min_right _ hle)
  · exact .inr fun x y hxy hle ↦ by
      simp only [example23TernaryFn_apply, hxy 0 (by decide), hxy 3 (by decide)]
      exact max_le_max_right _ (min_le_min_left _ (fin3_two_sub_antitone hle))
  · exact .inl fun x y hxy _ ↦ by
      simp [example23TernaryFn_apply, hxy 0 (by decide), hxy 1 (by decide), hxy 3 (by decide)]
  · exact .inl fun x y hxy hle ↦ by
      simp only [example23TernaryFn_apply, hxy 0 (by decide), hxy 1 (by decide)]
      exact max_le_max_left _ hle

/-- The signed support of $g(x_1, x_2, x_3, x_4) = \max(\min(x_1, 2 - x_2), x_4)$ is
$\{x_1, \overline{x_2}, x_4\}$. -/
theorem signedVarSupport_example23TernaryFn :
    signedVarSupport example23TernaryFn = {Sum.inl 0, Sum.inr 1, Sum.inl 3} := by
  have h := signedVarSupport_eq_of_partition (f := example23TernaryFn) (P := {0, 3}) (N := {1})
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hiP hiN ⟨x, y, hxy, hne⟩ ↦ ?_)
  · rw [h]; ext w; simp; tauto
  · rcases hi with rfl | rfl
    · refine ⟨fun x y hxy hle ↦ ?_, ![0, 0, 0, 0], ![1, 0, 0, 0],
        fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
      simp only [example23TernaryFn_apply, hxy 1 (by decide), hxy 3 (by decide)]
      exact max_le_max_right _ (min_le_min_right _ hle)
    · refine ⟨fun x y hxy hle ↦ ?_, ![0, 0, 0, 0], ![0, 0, 0, 1],
        fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
      simp only [example23TernaryFn_apply, hxy 0 (by decide), hxy 1 (by decide)]
      exact max_le_max_left _ hle
  · rw [Set.mem_singleton_iff.mp hi]
    refine ⟨fun x y hxy hle ↦ ?_, ![2, 0, 0, 0], ![2, 2, 0, 0],
      fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
    simp only [example23TernaryFn_apply, hxy 0 (by decide), hxy 3 (by decide)]
    exact max_le_max_right _ (min_le_min_left _ (fin3_two_sub_antitone hle))
  · fin_cases i
    · exact hiP (by simp)
    · exact hiN rfl
    · exact hne (by simp [example23TernaryFn_apply, hxy 0 (by decide), hxy 1 (by decide),
        hxy 3 (by decide)])
    · exact hiP (by simp)

/-- The 3-node Boolean network $F(x_1, x_2, x_3) = (x_2, x_1 \wedge \neg x_3, x_1 \vee x_3)$ on
$\{0, 1\}^3$. -/
def example24BoolNet (x : Fin 3 → Bool) : Fin 3 → Bool := ![x 1, x 0 && !x 2, x 0 || x 2]

lemma example24BoolNet_def (x : Fin 3 → Bool) :
    example24BoolNet x = ![x 1, x 0 && !x 2, x 0 || x 2] := rfl

@[simp, grind =]
lemma example24BoolNet_apply (x : Fin 3 → Bool) (j : Fin 3) :
    example24BoolNet x j = (![x 1, x 0 && !x 2, x 0 || x 2] : Fin 3 → Bool) j := rfl

/-- The signed support of $F_1(x) = x_2$ in `example24BoolNet` is $\{x_2\}$. -/
theorem signedVarSupport_example24BoolNet_zero :
    signedVarSupport (fun x ↦ example24BoolNet x 0) = {Sum.inl 1} := by
  have h := signedVarSupport_eq_of_partition (f := fun x ↦ example24BoolNet x 0)
    (P := {1}) (N := ∅) (fun i hi ↦ ?_) (fun _ hi ↦ hi.elim) (fun i hiP _ ⟨x, y, hxy, hne⟩ ↦ ?_)
  · simpa using h
  · rw [Set.mem_singleton_iff.mp hi]
    exact ⟨fun _ _ _ hle ↦ by simpa using hle, ![false, false, false], ![false, true, false],
      fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
  · fin_cases i
    · exact hne (by simpa using hxy 1 (by decide))
    · exact hiP rfl
    · exact hne (by simpa using hxy 1 (by decide))

/-- The signed support of $F_2(x) = x_1 \wedge \neg x_3$ in `example24BoolNet` is
$\{x_1, \overline{x_3}\}$. -/
theorem signedVarSupport_example24BoolNet_one :
    signedVarSupport (fun x ↦ example24BoolNet x 1) = {Sum.inl 0, Sum.inr 2} :=
  signedVarSupport_example23BoolFn

/-- The signed support of $F_3(x) = x_1 \vee x_3$ in `example24BoolNet` is $\{x_1, x_3\}$. -/
theorem signedVarSupport_example24BoolNet_two :
    signedVarSupport (fun x ↦ example24BoolNet x 2) = {Sum.inl 0, Sum.inl 2} := by
  have h := signedVarSupport_eq_of_partition (f := fun x ↦ example24BoolNet x 2)
    (P := {0, 2}) (N := ∅) (fun i hi ↦ ?_) (fun _ hi ↦ hi.elim)
    (fun i hiP _ ⟨x, y, hxy, hne⟩ ↦ ?_)
  · rw [h]; ext w; simp
  · rcases hi with rfl | rfl
    · refine ⟨fun x y hxy hle ↦ ?_, ![false, false, false], ![true, false, false],
        fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
      change (x 0 || x 2) ≤ (y 0 || y 2)
      rw [hxy 2 (by decide)]
      revert hle; cases x 0 <;> cases y 0 <;> cases y 2 <;> decide
    · refine ⟨fun x y hxy hle ↦ ?_, ![false, false, false], ![false, false, true],
        fun j hj ↦ by fin_cases j <;> simp_all, by decide⟩
      change (x 0 || x 2) ≤ (y 0 || y 2)
      rw [hxy 0 (by decide)]
      revert hle; cases y 0 <;> cases x 2 <;> cases y 2 <;> decide
  · fin_cases i
    · exact hiP (by simp)
    · exact hne (by simp [hxy 0 (by decide), hxy 2 (by decide)])
    · exact hiP (by simp)

/-- Exact characterization of positive wiring edges of `example24BoolNet`. -/
theorem hasPosWiringEdge_example24BoolNet_iff {i j : Fin 3} :
    HasPosWiringEdge example24BoolNet i j ↔
      (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := by
  rw [hasPosWiringEdge_iff, ← inl_mem_signedVarSupport_iff]
  fin_cases j
  · change Sum.inl i ∈ signedVarSupport (fun x ↦ example24BoolNet x 0) ↔ _
    rw [signedVarSupport_example24BoolNet_zero]; simp
  · change Sum.inl i ∈ signedVarSupport (fun x ↦ example24BoolNet x 1) ↔ _
    rw [signedVarSupport_example24BoolNet_one]; simp
  · change Sum.inl i ∈ signedVarSupport (fun x ↦ example24BoolNet x 2) ↔ _
    rw [signedVarSupport_example24BoolNet_two]; simp

/-- Exact characterization of negative wiring edges of `example24BoolNet`. -/
theorem hasNegWiringEdge_example24BoolNet_iff {i j : Fin 3} :
    HasNegWiringEdge example24BoolNet i j ↔ i = 2 ∧ j = 1 := by
  rw [hasNegWiringEdge_iff, ← inr_mem_signedVarSupport_iff]
  fin_cases j
  · change Sum.inr i ∈ signedVarSupport (fun x ↦ example24BoolNet x 0) ↔ _
    rw [signedVarSupport_example24BoolNet_zero]; simp
  · change Sum.inr i ∈ signedVarSupport (fun x ↦ example24BoolNet x 1) ↔ _
    rw [signedVarSupport_example24BoolNet_one]; simp
  · change Sum.inr i ∈ signedVarSupport (fun x ↦ example24BoolNet x 2) ↔ _
    rw [signedVarSupport_example24BoolNet_two]; simp

end Examples23And24

end Papers.arxiv_2212_05348
