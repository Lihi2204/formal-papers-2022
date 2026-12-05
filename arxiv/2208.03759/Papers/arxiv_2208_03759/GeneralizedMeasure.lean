module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Implication in weakly and dually weakly orthomodular lattices",
arXiv:2208.03759, https://arxiv.org/abs/2208.03759 (DOI: 10.1007/978-3-030-52163-9_4).
Original paper copyright (c) 2022 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.WeaklyOrthomodular.OrthomodularBridge
public import Mathlib.Basic.Real.Basic

/-!
# Generalized Measures on Weakly and Dually Weakly Orthomodular Lattices

Formalization of the generalized-measure characterization of weakly and dually weakly orthomodular
lattices from Ivan Chajda and Helmut Länger, *Implication in weakly and dually weakly orthomodular
lattices* (`main.tex`), covering:

- The generalized measure sets $S_1(\mathbf{L})$ and $S_2(\mathbf{L})$ and their
  nonemptiness via constant functions.
- Characterization of weak orthomodularity via principal-filter preimages $s^{-1}(\{1\}) = [x)$
  for $s \in S_1(\mathbf{L})$ and of dual weak orthomodularity via principal-ideal preimages
  $s^{-1}(\{0\}) = (x]$ for $s \in S_2(\mathbf{L})$.
- Measure conditions (i)–(iv), verification that (iii) and (iv) follow from (i) in ortholattices,
  sufficient criteria `s ∈ S₁(L)` and `s ∈ S₂(L)` on complemented lattices, and the concrete
  five-element modular lattice example $\mathrm{M}_3$ (`ModularM (Fin 3)`) with cyclic unary
  operation and measure $s(0)=0, s(a)=s(b)=s(c)=1/2, s(1)=1$.

## Main declarations

- `Papers.arxiv_2208_03759.unitZero`, `Papers.arxiv_2208_03759.unitOne`:
  canonical endpoints `0, 1 ∈ Set.Icc (0 : ℝ) 1`.
- `Papers.arxiv_2208_03759.generalizedMeasureSet₁`,
  `Papers.arxiv_2208_03759.generalizedMeasureSet₂`: generalized measure sets
  $S_1(\mathbf{L})$ and $S_2(\mathbf{L})$.
- `Papers.arxiv_2208_03759.isWeaklyOrthomodular_iff_generalizedMeasureSet₁`,
  `Papers.arxiv_2208_03759.isDuallyWeaklyOrthomodular_iff_generalizedMeasureSet₂`:
  characterization of weak and dual weak orthomodularity via generalized measures.
- `Papers.arxiv_2208_03759.IsMeasureTop`,
  `Papers.arxiv_2208_03759.IsMeasureComplAdditive`,
  `Papers.arxiv_2208_03759.IsMeasureCondThree`,
  `Papers.arxiv_2208_03759.IsMeasureCondFour`: generalized measure axioms (i)–(iv).
- `Papers.arxiv_2208_03759.mem_generalizedMeasureSet₁_of_condThree`,
  `Papers.arxiv_2208_03759.mem_generalizedMeasureSet₂_of_condFour`: sufficiency of (i)–(iii)
  for $S_1(\mathbf{L})$ and (i), (ii), (iv) for $S_2(\mathbf{L})$.
- `Papers.arxiv_2208_03759.m3CyclicCompl`,
  `Papers.arxiv_2208_03759.m3CyclicMeasure`,
  `Papers.arxiv_2208_03759.m3CyclicMeasure_mem_inter`,
  `Papers.arxiv_2208_03759.isWeaklyOrthomodular_m3CyclicCompl`,
  `Papers.arxiv_2208_03759.isDuallyWeaklyOrthomodular_m3CyclicCompl`,
  `Papers.arxiv_2208_03759.m3CyclicCompl_generalizedMeasure_witness`: concrete five-element
  example and non-vacuity witnesses on $\mathrm{M}_3$ (`ModularM (Fin 3)`).

## Source correspondence

References `main.tex`:
- Definition (`\label{def3}`, lines 346–352) and nonemptiness remark (line 354):
  `generalizedMeasureSet₁`, `generalizedMeasureSet₁_def`, `generalizedMeasureSet₂`,
  `generalizedMeasureSet₂_def`, `const_mem_generalizedMeasureSet₁`,
  `const_mem_generalizedMeasureSet₂`, `generalizedMeasureSet₁_nonempty`,
  `generalizedMeasureSet₂_nonempty`.
- Theorem (lines 356–362): `isWeaklyOrthomodular_iff_generalizedMeasureSet₁`,
  `isDuallyWeaklyOrthomodular_iff_generalizedMeasureSet₂`.
- Conditions (i)–(iv) and De Morgan remark (lines 374–386): `IsMeasureTop`,
  `IsMeasureComplAdditive`, `IsMeasureCondThree`, `IsMeasureCondFour`,
  `isMeasureCondThree_of_deMorgan`, `isMeasureCondFour_of_deMorgan`,
  `isMeasureCondThree_of_ortholattice`, `isMeasureCondFour_of_ortholattice`.
- Proposition (lines 390–392): `mem_generalizedMeasureSet₁_of_condThree`,
  `mem_generalizedMeasureSet₂_of_condFour`.
- Example on $\mathrm{M}_3$ (lines 418–460): `m3CyclicCompl`, `isComplementation_m3CyclicCompl`,
  `m3CyclicMeasure`, `isMeasureTop_m3CyclicMeasure`, `isMeasureComplAdditive_m3CyclicMeasure`,
  `isMeasureCondThree_m3CyclicMeasure`, `isMeasureCondFour_m3CyclicMeasure`,
  `m3CyclicMeasure_mem_inter`, `isWeaklyOrthomodular_m3CyclicCompl`,
  `isDuallyWeaklyOrthomodular_m3CyclicCompl`, `m3CyclicCompl_generalizedMeasure_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03759

open PaperLib

section UnitEndpoints

/-- Endpoint `0` of the real unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose] def unitZero : Set.Icc (0 : ℝ) 1 :=
  ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- Endpoint `1` of the real unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose] def unitOne : Set.Icc (0 : ℝ) 1 :=
  ⟨1, ⟨zero_le_one, le_rfl⟩⟩

/-- Coercion of `unitZero` to `ℝ` equals `0`. -/
@[simp, grind =]
lemma coe_unitZero : (unitZero : ℝ) = 0 :=
  rfl

/-- Coercion of `unitOne` to `ℝ` equals `1`. -/
@[simp, grind =]
lemma coe_unitOne : (unitOne : ℝ) = 1 :=
  rfl

/-- The endpoints `unitZero` and `unitOne` of `Set.Icc (0 : ℝ) 1` are distinct. -/
lemma unitZero_ne_unitOne : unitZero ≠ unitOne := by
  intro h
  have hreal : (0 : ℝ) = 1 := congrArg Subtype.val h
  exact zero_ne_one hreal

end UnitEndpoints

section GeneralizedMeasureSets

variable {L : Type*} [Lattice L]

/-- The set $S_1(\mathbf{L})$ of functions $s : L \to [0, 1]$ satisfying
$s(x \sqcup (y \sqcap c(x))) = s(y)$ whenever $x \le y$. -/
def generalizedMeasureSet₁ (c : L → L) : Set (L → Set.Icc (0 : ℝ) 1) :=
  { s | ∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ (y ⊓ c x)) = s y }

/-- Definitional expansion of `generalizedMeasureSet₁`. -/
lemma generalizedMeasureSet₁_def (c : L → L) :
    generalizedMeasureSet₁ c = { s | ∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ (y ⊓ c x)) = s y } := by
  rfl

/-- Membership characterization for `generalizedMeasureSet₁`. -/
@[simp, grind =]
lemma mem_generalizedMeasureSet₁_iff {c : L → L} {s : L → Set.Icc (0 : ℝ) 1} :
    s ∈ generalizedMeasureSet₁ c ↔ ∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ (y ⊓ c x)) = s y :=
  Iff.rfl

/-- The set $S_2(\mathbf{L})$ of functions $s : L \to [0, 1]$ satisfying
$s(y \sqcap (x \sqcup c(y))) = s(x)$ whenever $x \le y$. -/
def generalizedMeasureSet₂ (c : L → L) : Set (L → Set.Icc (0 : ℝ) 1) :=
  { s | ∀ ⦃x y : L⦄, x ≤ y → s (y ⊓ (x ⊔ c y)) = s x }

/-- Definitional expansion of `generalizedMeasureSet₂`. -/
lemma generalizedMeasureSet₂_def (c : L → L) :
    generalizedMeasureSet₂ c = { s | ∀ ⦃x y : L⦄, x ≤ y → s (y ⊓ (x ⊔ c y)) = s x } := by
  rfl

/-- Membership characterization for `generalizedMeasureSet₂`. -/
@[simp, grind =]
lemma mem_generalizedMeasureSet₂_iff {c : L → L} {s : L → Set.Icc (0 : ℝ) 1} :
    s ∈ generalizedMeasureSet₂ c ↔ ∀ ⦃x y : L⦄, x ≤ y → s (y ⊓ (x ⊔ c y)) = s x :=
  Iff.rfl

/-- Every constant function $L \to [0, 1]$ belongs to `generalizedMeasureSet₁ c`. -/
lemma const_mem_generalizedMeasureSet₁ (c : L → L) (r : Set.Icc (0 : ℝ) 1) :
    (fun _ : L ↦ r) ∈ generalizedMeasureSet₁ c :=
  fun _ _ _ ↦ rfl

/-- Every constant function $L \to [0, 1]$ belongs to `generalizedMeasureSet₂ c`. -/
lemma const_mem_generalizedMeasureSet₂ (c : L → L) (r : Set.Icc (0 : ℝ) 1) :
    (fun _ : L ↦ r) ∈ generalizedMeasureSet₂ c :=
  fun _ _ _ ↦ rfl

/-- The generalized measure set `generalizedMeasureSet₁ c` is always nonempty. -/
theorem generalizedMeasureSet₁_nonempty (c : L → L) : (generalizedMeasureSet₁ c).Nonempty :=
  ⟨fun _ ↦ unitZero, const_mem_generalizedMeasureSet₁ c unitZero⟩

/-- The generalized measure set `generalizedMeasureSet₂ c` is always nonempty. -/
theorem generalizedMeasureSet₂_nonempty (c : L → L) : (generalizedMeasureSet₂ c).Nonempty :=
  ⟨fun _ ↦ unitOne, const_mem_generalizedMeasureSet₂ c unitOne⟩

private lemma isMin_iff_forall_le {x : L} : IsMin x ↔ ∀ y : L, x ≤ y :=
  ⟨fun hx _ ↦ (hx inf_le_left).trans inf_le_right, fun hx _ _ ↦ hx _⟩

private lemma isMax_iff_forall_le {x : L} : IsMax x ↔ ∀ y : L, y ≤ x :=
  ⟨fun hx _ ↦ le_sup_right.trans (hx le_sup_left), fun hx _ _ ↦ hx _⟩

/-- Part (i) of the generalized-measure theorem: `c` is weakly orthomodular on `L` if and only
if for every non-minimum $x \in L$, there exists $s \in S_1(\mathbf{L})$ with
$s^{-1}(\{1\}) = [x)$. -/
theorem isWeaklyOrthomodular_iff_generalizedMeasureSet₁ (c : L → L) :
    IsWeaklyOrthomodular c ↔
      ∀ x : L, ¬ IsMin x → ∃ s ∈ generalizedMeasureSet₁ c, s ⁻¹' {unitOne} = Set.Ici x := by
  classical
  constructor
  · intro hc x _
    refine ⟨fun y ↦ if x ≤ y then unitOne else unitZero, fun a b hab ↦ ?_, ?_⟩
    · rw [((isWeaklyOrthomodular_iff_le_imp.mp hc) hab).symm]
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
      by_cases hxy : x ≤ y
      · simp [hxy]
      · simp [hxy, unitZero_ne_unitOne]
  · intro h
    rw [isWeaklyOrthomodular_iff_le_imp]
    intro a b hab
    by_cases hbmin : IsMin b
    · have hba : b ≤ a := isMin_iff_forall_le.mp hbmin a
      exact (le_antisymm (sup_le hab inf_le_left) (hba.trans le_sup_left)).symm
    · obtain ⟨s, hs, hpre⟩ := h b hbmin
      have hsb : s b = unitOne := by
        have hbmem : b ∈ s ⁻¹' {unitOne} := by rw [hpre]; exact le_rfl
        simpa using hbmem
      have hsval : s (a ⊔ (b ⊓ c a)) = unitOne := (hs hab).trans hsb
      have hmem : a ⊔ (b ⊓ c a) ∈ s ⁻¹' {unitOne} := by simpa using hsval
      rw [hpre, Set.mem_Ici] at hmem
      exact le_antisymm hmem (sup_le hab inf_le_left)

/-- Part (ii) of the generalized-measure theorem: `c` is dually weakly orthomodular on `L` if and
only if for every non-maximum $x \in L$, there exists $s \in S_2(\mathbf{L})$ with
$s^{-1}(\{0\}) = (x]$. -/
theorem isDuallyWeaklyOrthomodular_iff_generalizedMeasureSet₂ (c : L → L) :
    IsDuallyWeaklyOrthomodular c ↔
      ∀ x : L, ¬ IsMax x → ∃ s ∈ generalizedMeasureSet₂ c, s ⁻¹' {unitZero} = Set.Iic x := by
  classical
  constructor
  · intro hc x _
    refine ⟨fun y ↦ if y ≤ x then unitZero else unitOne, fun a b hab ↦ ?_, ?_⟩
    · rw [((isDuallyWeaklyOrthomodular_iff_le_imp.mp hc) hab).symm]
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
      by_cases hyx : y ≤ x
      · simp [hyx]
      · simp [hyx, unitZero_ne_unitOne.symm]
  · intro h
    rw [isDuallyWeaklyOrthomodular_iff_le_imp]
    intro a b hab
    by_cases hamax : IsMax a
    · have hba : b ≤ a := isMax_iff_forall_le.mp hamax b
      exact le_antisymm (le_inf hab le_sup_left) (inf_le_left.trans hba)
    · obtain ⟨s, hs, hpre⟩ := h a hamax
      have hsa : s a = unitZero := by
        have hamem : a ∈ s ⁻¹' {unitZero} := by rw [hpre]; exact le_rfl
        simpa using hamem
      have hsval : s (b ⊓ (a ⊔ c b)) = unitZero := (hs hab).trans hsa
      have hmem : b ⊓ (a ⊔ c b) ∈ s ⁻¹' {unitZero} := by simpa using hsval
      rw [hpre, Set.mem_Iic] at hmem
      exact le_antisymm (le_inf hab le_sup_left) hmem

end GeneralizedMeasureSets

section MeasureConditions

variable {L : Type*} [Lattice L]

/-- Measure condition (i): `s ⊤ = 1`. -/
def IsMeasureTop [OrderTop L] (s : L → Set.Icc (0 : ℝ) 1) : Prop :=
  s ⊤ = unitOne

/-- Definitional expansion of `IsMeasureTop`. -/
lemma isMeasureTop_def [OrderTop L] (s : L → Set.Icc (0 : ℝ) 1) :
    IsMeasureTop s = (s ⊤ = unitOne) := by
  rfl

/-- Logical equivalence unfolding `IsMeasureTop`. -/
@[simp, grind =]
lemma isMeasureTop_iff [OrderTop L] {s : L → Set.Icc (0 : ℝ) 1} :
    IsMeasureTop s ↔ s ⊤ = unitOne :=
  Iff.rfl

/-- Measure condition (ii): if $x \le y$, then $s(x \sqcup c(y)) = s(x) + s(c(y))$. -/
def IsMeasureComplAdditive (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ ⦃x y : L⦄, x ≤ y → (s (x ⊔ c y) : ℝ) = (s x : ℝ) + (s (c y) : ℝ)

/-- Definitional expansion of `IsMeasureComplAdditive`. -/
lemma isMeasureComplAdditive_def (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) :
    IsMeasureComplAdditive c s =
      (∀ ⦃x y : L⦄, x ≤ y → (s (x ⊔ c y) : ℝ) = (s x : ℝ) + (s (c y) : ℝ)) := by
  rfl

/-- Logical equivalence unfolding `IsMeasureComplAdditive`. -/
@[simp, grind =]
lemma isMeasureComplAdditive_iff {c : L → L} {s : L → Set.Icc (0 : ℝ) 1} :
    IsMeasureComplAdditive c s ↔
      ∀ ⦃x y : L⦄, x ≤ y → (s (x ⊔ c y) : ℝ) = (s x : ℝ) + (s (c y) : ℝ) :=
  Iff.rfl

/-- Measure condition (iii): if $x \le y$, then $s((x \sqcup c(y)) \sqcup (c(x) \sqcap y)) = 1$. -/
def IsMeasureCondThree (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ ⦃x y : L⦄, x ≤ y → s ((x ⊔ c y) ⊔ (c x ⊓ y)) = unitOne

/-- Definitional expansion of `IsMeasureCondThree`. -/
lemma isMeasureCondThree_def (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) :
    IsMeasureCondThree c s = (∀ ⦃x y : L⦄, x ≤ y → s ((x ⊔ c y) ⊔ (c x ⊓ y)) = unitOne) := by
  rfl

/-- Logical equivalence unfolding `IsMeasureCondThree`. -/
@[simp, grind =]
lemma isMeasureCondThree_iff {c : L → L} {s : L → Set.Icc (0 : ℝ) 1} :
    IsMeasureCondThree c s ↔ ∀ ⦃x y : L⦄, x ≤ y → s ((x ⊔ c y) ⊔ (c x ⊓ y)) = unitOne :=
  Iff.rfl

/-- Measure condition (iv): if $x \le y$, then
$s(x \sqcup c(y \sqcap (x \sqcup c(y)))) = 1$. -/
def IsMeasureCondFour (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ c (y ⊓ (x ⊔ c y))) = unitOne

/-- Definitional expansion of `IsMeasureCondFour`. -/
lemma isMeasureCondFour_def (c : L → L) (s : L → Set.Icc (0 : ℝ) 1) :
    IsMeasureCondFour c s = (∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ c (y ⊓ (x ⊔ c y))) = unitOne) := by
  rfl

/-- Logical equivalence unfolding `IsMeasureCondFour`. -/
@[simp, grind =]
lemma isMeasureCondFour_iff {c : L → L} {s : L → Set.Icc (0 : ℝ) 1} :
    IsMeasureCondFour c s ↔ ∀ ⦃x y : L⦄, x ≤ y → s (x ⊔ c (y ⊓ (x ⊔ c y))) = unitOne :=
  Iff.rfl

/-- De Morgan remark: in a lattice with `⊤` and an involutive operation `c` satisfying the
De Morgan meet law `c (x ⊓ y) = c x ⊔ c y` and `x ⊔ c x = ⊤`, condition (i) (`s ⊤ = 1`) implies
condition (iii). -/
theorem isMeasureCondThree_of_deMorgan [OrderTop L] {c : L → L}
    (hdem : ∀ x y : L, c (x ⊓ y) = c x ⊔ c y) (hinv : Function.Involutive c)
    (hsup : ∀ x : L, x ⊔ c x = ⊤) {s : L → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s) :
    IsMeasureCondThree c s := by
  intro x y _
  have htop : (x ⊔ c y) ⊔ (c x ⊓ y) = ⊤ := by
    calc
      (x ⊔ c y) ⊔ (c x ⊓ y) = c (c x ⊓ y) ⊔ (c x ⊓ y) := by rw [hdem, hinv x]
      _ = (c x ⊓ y) ⊔ c (c x ⊓ y) := sup_comm _ _
      _ = ⊤ := hsup _
  rw [htop]
  exact h1

/-- De Morgan remark: in a lattice with `⊤` and a unary operation `c` satisfying the De Morgan
meet law `c (x ⊓ y) = c x ⊔ c y` and `x ⊔ c x = ⊤`, condition (i) (`s ⊤ = 1`) implies
condition (iv). -/
theorem isMeasureCondFour_of_deMorgan [OrderTop L] {c : L → L}
    (hdem : ∀ x y : L, c (x ⊓ y) = c x ⊔ c y) (hsup : ∀ x : L, x ⊔ c x = ⊤)
    {s : L → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s) :
    IsMeasureCondFour c s := by
  intro x y _
  have htop : x ⊔ c (y ⊓ (x ⊔ c y)) = ⊤ := by
    calc
      x ⊔ c (y ⊓ (x ⊔ c y)) = x ⊔ (c y ⊔ c (x ⊔ c y)) := by rw [hdem]
      _ = (x ⊔ c y) ⊔ c (x ⊔ c y) := (sup_assoc _ _ _).symm
      _ = ⊤ := hsup _
  rw [htop]
  exact h1

/-- De Morgan remark: in an ortholattice, condition (i) (`s ⊤ = 1`) implies condition (iii). -/
theorem isMeasureCondThree_of_ortholattice {O : Type*} [Ortholattice O]
    {s : O → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s) :
    IsMeasureCondThree Compl.compl s :=
  isMeasureCondThree_of_deMorgan Ortholattice.compl_inf Ortholattice.compl_compl
    Ortholattice.sup_compl_eq_top h1

/-- De Morgan remark: in an ortholattice, condition (i) (`s ⊤ = 1`) implies condition (iv). -/
theorem isMeasureCondFour_of_ortholattice {O : Type*} [Ortholattice O]
    {s : O → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s) :
    IsMeasureCondFour Compl.compl s :=
  isMeasureCondFour_of_deMorgan Ortholattice.compl_inf Ortholattice.sup_compl_eq_top h1

/-- Part 1 of the generalized-measure proposition: on a complemented lattice, conditions (i), (ii),
and (iii) imply $s \in S_1(\mathbf{L})$. -/
theorem mem_generalizedMeasureSet₁_of_condThree [BoundedOrder L] {c : L → L}
    (hc : IsComplementation c) {s : L → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s)
    (h2 : IsMeasureComplAdditive c s) (h3 : IsMeasureCondThree c s) :
    s ∈ generalizedMeasureSet₁ c := by
  have hcomp : ∀ x : L, (s (c x) : ℝ) = 1 - (s x : ℝ) := fun x ↦ by
    have hadd := h2 (le_refl x)
    rw [hc.1 x, h1, coe_unitOne] at hadd
    linarith
  intro a b hab
  have hle : a ⊔ (c a ⊓ b) ≤ b := sup_le hab inf_le_right
  have hadd := h2 hle
  have hsup : (a ⊔ (c a ⊓ b)) ⊔ c b = (a ⊔ c b) ⊔ (c a ⊓ b) := by ac_rfl
  rw [hsup, h3 hab, coe_unitOne, hcomp b] at hadd
  apply Subtype.ext
  have hswap : a ⊔ (b ⊓ c a) = a ⊔ (c a ⊓ b) := by rw [inf_comm]
  rw [hswap]
  linarith

/-- Part 2 of the generalized-measure proposition: on a complemented lattice, conditions (i), (ii),
and (iv) imply $s \in S_2(\mathbf{L})$. -/
theorem mem_generalizedMeasureSet₂_of_condFour [BoundedOrder L] {c : L → L}
    (hc : IsComplementation c) {s : L → Set.Icc (0 : ℝ) 1} (h1 : IsMeasureTop s)
    (h2 : IsMeasureComplAdditive c s) (h4 : IsMeasureCondFour c s) :
    s ∈ generalizedMeasureSet₂ c := by
  have hcomp : ∀ x : L, (s (c x) : ℝ) = 1 - (s x : ℝ) := fun x ↦ by
    have hadd := h2 (le_refl x)
    rw [hc.1 x, h1, coe_unitOne] at hadd
    linarith
  intro a b hab
  have hle : a ≤ b ⊓ (a ⊔ c b) := le_inf hab le_sup_left
  have hadd := h2 hle
  rw [h4 hab, coe_unitOne, hcomp (b ⊓ (a ⊔ c b))] at hadd
  apply Subtype.ext
  linarith

end MeasureConditions

section M3Example

/-- Cyclic complementation on the five-element modular lattice $\mathrm{M}_3$ (`ModularM (Fin 3)`):
$0' = 1$, $a' = b$, $b' = c$, $c' = a$, $1' = 0$. -/
@[expose] def m3CyclicCompl : ModularM (Fin 3) → ModularM (Fin 3)
  | .bot => .top
  | .atom 0 => .atom 1
  | .atom 1 => .atom 2
  | .atom 2 => .atom 0
  | .top => .bot

/-- Evaluation of `m3CyclicCompl` on `bot`. -/
@[simp, grind =] lemma m3CyclicCompl_bot : m3CyclicCompl .bot = .top := rfl
/-- Evaluation of `m3CyclicCompl` on `atom 0`. -/
@[simp, grind =] lemma m3CyclicCompl_atom0 : m3CyclicCompl (.atom 0) = .atom 1 := rfl
/-- Evaluation of `m3CyclicCompl` on `atom 1`. -/
@[simp, grind =] lemma m3CyclicCompl_atom1 : m3CyclicCompl (.atom 1) = .atom 2 := rfl
/-- Evaluation of `m3CyclicCompl` on `atom 2`. -/
@[simp, grind =] lemma m3CyclicCompl_atom2 : m3CyclicCompl (.atom 2) = .atom 0 := rfl
/-- Evaluation of `m3CyclicCompl` on `top`. -/
@[simp, grind =] lemma m3CyclicCompl_top : m3CyclicCompl .top = .bot := rfl

/-- `m3CyclicCompl` is a complementation on `ModularM (Fin 3)`. -/
theorem isComplementation_m3CyclicCompl : IsComplementation m3CyclicCompl := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases x with _ | i | _
    · simp
    · fin_cases i
      · exact ModularM.atom_sup_atom_of_ne (by decide)
      · exact ModularM.atom_sup_atom_of_ne (by decide)
      · exact ModularM.atom_sup_atom_of_ne (by decide)
    · simp
  · rcases x with _ | i | _
    · simp
    · fin_cases i
      · exact ModularM.atom_inf_atom_of_ne (by decide)
      · exact ModularM.atom_inf_atom_of_ne (by decide)
      · exact ModularM.atom_inf_atom_of_ne (by decide)
    · simp

/-- Real-valued generalized measure on `ModularM (Fin 3)` sending `0 ↦ 0`, atoms to `1/2`, and
`1 ↦ 1`. -/
noncomputable def m3CyclicMeasure : ModularM (Fin 3) → Set.Icc (0 : ℝ) 1
  | .bot => unitZero
  | .atom _ => ⟨(1 : ℝ) / 2, by norm_num⟩
  | .top => unitOne

/-- Evaluation of `m3CyclicMeasure` on `bot`. -/
@[simp, grind =] lemma m3CyclicMeasure_bot : m3CyclicMeasure .bot = unitZero := by rfl
/-- Evaluation of `m3CyclicMeasure` on any atom. -/
@[simp, grind =]
lemma m3CyclicMeasure_atom (i : Fin 3) :
    m3CyclicMeasure (.atom i) = ⟨(1 : ℝ) / 2, by norm_num⟩ := by rfl
/-- Evaluation of `m3CyclicMeasure` on `top`. -/
@[simp, grind =] lemma m3CyclicMeasure_top : m3CyclicMeasure .top = unitOne := by rfl

/-- `m3CyclicMeasure` satisfies condition (i): `s 1 = 1`. -/
theorem isMeasureTop_m3CyclicMeasure : IsMeasureTop m3CyclicMeasure := by
  rfl

private lemma m3CyclicCompl_atom (i : Fin 3) : m3CyclicCompl (.atom i) = .atom (i + 1) := by
  fin_cases i <;> rfl

private lemma fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

private lemma m3_le_cases {x y : ModularM (Fin 3)} (hxy : x ≤ y) :
    x = .bot ∨ y = .top ∨ x = y :=
  ModularM.le_def.mp hxy

/-- `m3CyclicMeasure` satisfies condition (ii): $s(x \sqcup y') = s(x) + s(y')$ for $x \le y$. -/
theorem isMeasureComplAdditive_m3CyclicMeasure :
    IsMeasureComplAdditive m3CyclicCompl m3CyclicMeasure := by
  intro x y hxy
  rcases m3_le_cases hxy with rfl | rfl | rfl
  · rcases y with _ | j | _
    · simp
    · rw [m3CyclicCompl_atom, ModularM.bot_sup]
      simp only [m3CyclicMeasure_atom, m3CyclicMeasure_bot, coe_unitZero, zero_add]
    · simp
  · rcases x with _ | i | _
    · simp
    · rw [m3CyclicCompl_top, ModularM.sup_bot]
      simp only [m3CyclicMeasure_atom, m3CyclicMeasure_bot, coe_unitZero, add_zero]
    · simp
  · rw [isComplementation_m3CyclicCompl.1 x]
    rcases x with _ | i | _
    · simp
    · rw [m3CyclicCompl_atom, ModularM.top_eq]
      simp only [m3CyclicMeasure_top, m3CyclicMeasure_atom, coe_unitOne]
      norm_num
    · simp

/-- `m3CyclicMeasure` satisfies condition (iii). -/
theorem isMeasureCondThree_m3CyclicMeasure :
    IsMeasureCondThree m3CyclicCompl m3CyclicMeasure := by
  intro x y hxy
  rcases m3_le_cases hxy with rfl | rfl | rfl
  · rcases y with _ | j | _
    · simp
    · rw [m3CyclicCompl_bot, m3CyclicCompl_atom, ModularM.bot_sup, ModularM.top_inf,
        ModularM.atom_sup_atom_of_ne (fin3_ne_add_one j).symm]
      rfl
    · simp
  · rcases x with _ | i | _
    · simp
    · rw [m3CyclicCompl_top, m3CyclicCompl_atom, ModularM.sup_bot, ModularM.inf_top,
        ModularM.atom_sup_atom_of_ne (fin3_ne_add_one i)]
      rfl
    · simp
  · rw [isComplementation_m3CyclicCompl.1 x]
    simp

/-- `m3CyclicMeasure` satisfies condition (iv). -/
theorem isMeasureCondFour_m3CyclicMeasure :
    IsMeasureCondFour m3CyclicCompl m3CyclicMeasure := by
  intro x y hxy
  rcases m3_le_cases hxy with rfl | rfl | rfl
  · rcases y with _ | j | _
    · simp
    · rw [ModularM.bot_sup, m3CyclicCompl_atom, ModularM.bot_sup,
        ModularM.atom_inf_atom_of_ne (fin3_ne_add_one j), m3CyclicCompl_bot]
      rfl
    · simp
  · rcases x with _ | i | _
    · simp
    · rw [m3CyclicCompl_top, ModularM.sup_bot, ModularM.top_inf, m3CyclicCompl_atom,
        ModularM.atom_sup_atom_of_ne (fin3_ne_add_one i)]
      rfl
    · simp
  · rw [isComplementation_m3CyclicCompl.1 x, inf_top_eq, isComplementation_m3CyclicCompl.1 x]
    rfl

/-- Concrete membership witness for the $\mathrm{M}_3$ example:
`m3CyclicMeasure ∈ generalizedMeasureSet₁ m3CyclicCompl ∩ generalizedMeasureSet₂ m3CyclicCompl`. -/
theorem m3CyclicMeasure_mem_inter :
    m3CyclicMeasure ∈
      generalizedMeasureSet₁ m3CyclicCompl ∩ generalizedMeasureSet₂ m3CyclicCompl :=
  ⟨mem_generalizedMeasureSet₁_of_condThree isComplementation_m3CyclicCompl
      isMeasureTop_m3CyclicMeasure isMeasureComplAdditive_m3CyclicMeasure
      isMeasureCondThree_m3CyclicMeasure,
   mem_generalizedMeasureSet₂_of_condFour isComplementation_m3CyclicCompl
      isMeasureTop_m3CyclicMeasure isMeasureComplAdditive_m3CyclicMeasure
      isMeasureCondFour_m3CyclicMeasure⟩

/-- `m3CyclicCompl` is weakly orthomodular on `ModularM (Fin 3)`. -/
theorem isWeaklyOrthomodular_m3CyclicCompl : IsWeaklyOrthomodular m3CyclicCompl := by
  rw [isWeaklyOrthomodular_iff_le_imp]
  intro a b hab
  rcases m3_le_cases hab with rfl | rfl | rfl
  · simp [ModularM.bot_sup, ModularM.inf_top]
  · rw [ModularM.top_inf, isComplementation_m3CyclicCompl.1 a]
    rfl
  · exact sup_inf_self.symm

/-- `m3CyclicCompl` is dually weakly orthomodular on `ModularM (Fin 3)`. -/
theorem isDuallyWeaklyOrthomodular_m3CyclicCompl : IsDuallyWeaklyOrthomodular m3CyclicCompl := by
  rw [isDuallyWeaklyOrthomodular_iff_le_imp]
  intro a b hab
  rcases m3_le_cases hab with rfl | rfl | rfl
  · rw [ModularM.bot_sup, isComplementation_m3CyclicCompl.2 b]
    rfl
  · simp [ModularM.sup_bot, ModularM.top_inf]
  · exact inf_sup_self.symm

/-- Concrete non-vacuity witness for `isWeaklyOrthomodular_iff_generalizedMeasureSet₁` and
`isDuallyWeaklyOrthomodular_iff_generalizedMeasureSet₂` on $\mathrm{M}_3$ with `m3CyclicCompl`. -/
theorem m3CyclicCompl_generalizedMeasure_witness :
    (∀ x : ModularM (Fin 3), ¬ IsMin x →
      ∃ s ∈ generalizedMeasureSet₁ m3CyclicCompl, s ⁻¹' {unitOne} = Set.Ici x) ∧
    (∀ x : ModularM (Fin 3), ¬ IsMax x →
      ∃ s ∈ generalizedMeasureSet₂ m3CyclicCompl, s ⁻¹' {unitZero} = Set.Iic x) :=
  ⟨(isWeaklyOrthomodular_iff_generalizedMeasureSet₁ m3CyclicCompl).mp
      isWeaklyOrthomodular_m3CyclicCompl,
   (isDuallyWeaklyOrthomodular_iff_generalizedMeasureSet₂ m3CyclicCompl).mp
      isDuallyWeaklyOrthomodular_m3CyclicCompl⟩

end M3Example

end Papers.arxiv_2208_03759
