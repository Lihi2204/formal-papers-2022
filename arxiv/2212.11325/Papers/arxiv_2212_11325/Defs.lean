module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, "Bent functions and
   strongly regular graphs", arXiv:2212.11325 (v1), https://arxiv.org/abs/2212.11325v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Autocorrelation
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Boolean Functions, Bent Nonlinearity, and Cayley Graph Carriers

This module formalizes the foundational definitions and basic algebraic identities from Sections 2
and 3 of Valentino Smaldore, *Bent functions and strongly regular graphs* (`arXiv:2212.11325v1`),
connecting them directly to the canonical `Mathlib` and `PaperLib` carriers for Hamming
distance, Walsh transforms, bent Boolean functions, and additive Cayley graphs.

## Main declarations

* `Papers.arxiv_2212_11325.boolSupport`: support
  $\Omega_f = \{w \in \mathbb{Z}_2^n \mid f(w) = 1\}$ of $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$.
* `Papers.arxiv_2212_11325.IsLinearBoolFunc`, `Papers.arxiv_2212_11325.IsAffineBoolFunc`,
  `Papers.arxiv_2212_11325.affineBoolSet`: linear and affine Boolean functions and the set
  $\mathcal{A}$.
* `Papers.arxiv_2212_11325.nonlinearity`: nonlinearity
  $Nl(f) = \min_{\phi \in \mathcal{A}} d_H(f, \phi)$.
* `Papers.arxiv_2212_11325.IsBent`, `Papers.arxiv_2212_11325.IsPerfectlyNonlinear`,
  `Papers.arxiv_2212_11325.isBent_iff_isPerfectlyNonlinear`: bent Boolean functions defined by
  $Nl(f) = \frac{2^n - 2^{n/2}}{2}$, perfectly nonlinear ($PN$) Boolean functions whose nonzero
  directional derivatives are balanced, and their equivalence with `BooleanFunction.IsZModBent`.
* `Papers.arxiv_2212_11325.groupChar`, `Papers.arxiv_2212_11325.abstractFourier`,
  `Papers.arxiv_2212_11325.walshSpectrum`: character basis $Q_w(x) = (-1)^{w \cdot x}$, rational
  abstract Fourier transform $f^*(w)$, and Walsh spectrum.
* `Papers.arxiv_2212_11325.IsCayleySubset`, `Papers.arxiv_2212_11325.cayleyGraphRight`,
  `Papers.arxiv_2212_11325.boolCayleyGraph`, `Papers.arxiv_2212_11325.boolCayleyMatrix`,
  `Papers.arxiv_2212_11325.cayleyEigenvalue`: group Cayley subsets, right-translation Cayley
  graphs, the Boolean Cayley simple graph `SimpleGraph.addCayley`, the loop-allowing `(0,1)`
  Cayley matrix of Section 3, and character spectral coefficients $\lambda_w$.

## Source correspondence

* `main.tex` lines 50–70: Boolean support $\Omega_f$, linear and
  affine functions, nonlinearity $Nl(f)$, bent functions, abstract Fourier transform
  $f^*$, and Walsh spectrum.
* `main.tex` lines 75–92: Cayley subsets, Cayley graphs, Boolean
  Cayley graph $G_f = \mathrm{Cay}(\mathbb{Z}_2^n, \Omega_f)$, and spectral coefficients
  $\lambda_w$.

## Formalization Notes

None in the definitions of Sections 2–3; the loop convention on line 82 versus loopless strongly
regular graphs in Section 4 is bridged explicitly via
`adjMatrix_boolCayleyGraph_eq_boolCayleyMatrix` under $f(0) = 0$.
-/

public section

namespace Papers.arxiv_2212_11325

section SupportAndAffine

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

private lemma add_self_zmod2_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-- The support $\Omega_f = \{w \in \mathbb{Z}_2^n \mid f(w) \neq 0\}$ of a Boolean function
$f : \mathbb{Z}_2^n \to \mathbb{Z}_2$. -/
def boolSupport {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun w ↦ f w ≠ 0

/-- Definitional expansion of `boolSupport`. -/
lemma boolSupport_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolSupport f = Finset.univ.filter fun w ↦ f w ≠ 0 := by rfl

/-- A vector belongs to `boolSupport f` if and only if $f(w) = 1$. -/
@[simp, grind =]
lemma mem_boolSupport_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {w : Fin n → ZMod 2} :
    w ∈ boolSupport f ↔ f w = 1 := by
  simp [boolSupport_def, zmod2_ne_zero_iff]

/-- A vector belongs to `boolSupport f` if and only if $f(w) \neq 0$. -/
lemma mem_boolSupport_iff_ne_zero {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {w : Fin n → ZMod 2} :
    w ∈ boolSupport f ↔ f w ≠ 0 := by
  simp [boolSupport_def]

/-- Coerced set membership in `boolSupport f`. -/
lemma mem_coe_boolSupport_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {w : Fin n → ZMod 2} :
    w ∈ (boolSupport f : Set (Fin n → ZMod 2)) ↔ f w = 1 :=
  mem_boolSupport_iff

/-- A Boolean function $l : \mathbb{Z}_2^n \to \mathbb{Z}_2$ is *linear* if
$l(x + y) = l(x) + l(y)$ for all $x, y \in \mathbb{Z}_2^n$. -/
def IsLinearBoolFunc {n : ℕ} (l : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ x y : Fin n → ZMod 2, l (x + y) = l x + l y

/-- Definitional expansion of `IsLinearBoolFunc`. -/
lemma isLinearBoolFunc_def {n : ℕ} (l : (Fin n → ZMod 2) → ZMod 2) :
    IsLinearBoolFunc l = ∀ x y : Fin n → ZMod 2, l (x + y) = l x + l y := by rfl

/-- Unfolding equivalence for `IsLinearBoolFunc`. -/
@[simp, grind =]
lemma isLinearBoolFunc_iff {n : ℕ} {l : (Fin n → ZMod 2) → ZMod 2} :
    IsLinearBoolFunc l ↔ ∀ x y : Fin n → ZMod 2, l (x + y) = l x + l y := by rfl

/-- Every linear Boolean function maps $0$ to $0$. -/
theorem IsLinearBoolFunc.map_zero {n : ℕ} {l : (Fin n → ZMod 2) → ZMod 2}
    (hl : IsLinearBoolFunc l) : l 0 = 0 := by
  have h := congrArg (· - l 0) (hl 0 0)
  simpa using h.symm

/-- Over $\mathbb{Z}_2^n$, additive Boolean functions are precisely the inner-product functionals
$x \mapsto a \cdot x$. -/
theorem isLinearBoolFunc_iff_exists_dotProduct {n : ℕ} (l : (Fin n → ZMod 2) → ZMod 2) :
    IsLinearBoolFunc l ↔ ∃ a : Fin n → ZMod 2, ∀ x : Fin n → ZMod 2, l x = dotProduct a x := by
  constructor
  · intro hl
    have hsmul : ∀ (c : ZMod 2) (x : Fin n → ZMod 2), l (c • x) = c * l x := by
      intro c x
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [hl.map_zero]
      · simp
    let L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := l, map_add' := hl, map_smul' := hsmul }
    refine ⟨fun i ↦ L (Pi.single i 1), fun x ↦ ?_⟩
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    change L (∑ i : Fin n, x i • Pi.single i (1 : ZMod 2)) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rintro ⟨a, ha⟩ x y
    simp [ha, dotProduct_add]

/-- A Boolean function $\phi : \mathbb{Z}_2^n \to \mathbb{Z}_2$ is *affine* if it is the sum of a
linear Boolean function and a constant in $\mathbb{Z}_2$. -/
def IsAffineBoolFunc {n : ℕ} (φ : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ l : (Fin n → ZMod 2) → ZMod 2, IsLinearBoolFunc l ∧ ∃ c : ZMod 2, ∀ x, φ x = l x + c

/-- Definitional expansion of `IsAffineBoolFunc`. -/
lemma isAffineBoolFunc_def {n : ℕ} (φ : (Fin n → ZMod 2) → ZMod 2) :
    IsAffineBoolFunc φ =
      (∃ l : (Fin n → ZMod 2) → ZMod 2, IsLinearBoolFunc l ∧ ∃ c : ZMod 2, ∀ x, φ x = l x + c) :=
  by rfl

/-- Unfolding equivalence for `IsAffineBoolFunc`. -/
@[simp, grind =]
lemma isAffineBoolFunc_iff {n : ℕ} {φ : (Fin n → ZMod 2) → ZMod 2} :
    IsAffineBoolFunc φ ↔
      ∃ l : (Fin n → ZMod 2) → ZMod 2, IsLinearBoolFunc l ∧ ∃ c : ZMod 2, ∀ x, φ x = l x + c :=
  by rfl

/-- Characterization of affine Boolean functions as $x \mapsto a \cdot x + c$. -/
theorem isAffineBoolFunc_iff_exists_dotProduct {n : ℕ} (φ : (Fin n → ZMod 2) → ZMod 2) :
    IsAffineBoolFunc φ ↔
      ∃ (a : Fin n → ZMod 2) (c : ZMod 2), ∀ x : Fin n → ZMod 2, φ x = dotProduct a x + c := by
  rw [isAffineBoolFunc_iff]
  constructor
  · rintro ⟨l, hl, c, hφ⟩
    obtain ⟨a, ha⟩ := (isLinearBoolFunc_iff_exists_dotProduct l).mp hl
    exact ⟨a, c, fun x ↦ by rw [hφ x, ha x]⟩
  · rintro ⟨a, c, hφ⟩
    refine ⟨fun x ↦ dotProduct a x, ?_, c, hφ⟩
    exact (isLinearBoolFunc_iff_exists_dotProduct _).mpr ⟨a, fun _ ↦ rfl⟩

/-- The set $\mathcal{A}$ of all affine Boolean functions on $\mathbb{Z}_2^n$. -/
def affineBoolSet (n : ℕ) : Set ((Fin n → ZMod 2) → ZMod 2) :=
  {φ | IsAffineBoolFunc φ}

/-- Definitional expansion of `affineBoolSet`. -/
lemma affineBoolSet_def (n : ℕ) : affineBoolSet n = {φ | IsAffineBoolFunc φ} := by rfl

/-- Membership in `affineBoolSet n` unfolds to `IsAffineBoolFunc`. -/
@[simp, grind =]
lemma mem_affineBoolSet_iff {n : ℕ} {φ : (Fin n → ZMod 2) → ZMod 2} :
    φ ∈ affineBoolSet n ↔ IsAffineBoolFunc φ := by rfl

/-- Constant Boolean functions are affine. -/
theorem isAffineBoolFunc_const {n : ℕ} (c : ZMod 2) :
    IsAffineBoolFunc (fun _ : Fin n → ZMod 2 ↦ c) :=
  ⟨0, fun _ _ ↦ by simp, c, fun _ ↦ by simp⟩

/-- The set $\mathcal{A}$ of affine Boolean functions is nonempty. -/
theorem affineBoolSet_nonempty (n : ℕ) : (affineBoolSet n).Nonempty :=
  ⟨fun _ ↦ 0, isAffineBoolFunc_const 0⟩

/-- Adding an affine Boolean function preserves `affineBoolSet` membership. -/
theorem IsAffineBoolFunc.add {n : ℕ} {φ ψ : (Fin n → ZMod 2) → ZMod 2}
    (hφ : IsAffineBoolFunc φ) (hψ : IsAffineBoolFunc ψ) : IsAffineBoolFunc (φ + ψ) := by
  obtain ⟨a, c, ha⟩ := (isAffineBoolFunc_iff_exists_dotProduct φ).mp hφ
  obtain ⟨b, d, hb⟩ := (isAffineBoolFunc_iff_exists_dotProduct ψ).mp hψ
  refine (isAffineBoolFunc_iff_exists_dotProduct _).mpr ⟨a + b, c + d, fun x ↦ ?_⟩
  simp only [Pi.add_apply, ha, hb, add_dotProduct]
  ring

end SupportAndAffine

section NonlinearityAndBent

/-- The *nonlinearity* $Nl(f) = \min_{\phi \in \mathcal{A}} |\{x \in \mathbb{Z}_2^n \mid
f(x) \neq \phi(x)\}|$ of a Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$, expressed via
`hammingDist`. -/
noncomputable def nonlinearity {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  sInf (hammingDist f '' affineBoolSet n)

lemma nonlinearity_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    nonlinearity f = sInf (hammingDist f '' affineBoolSet n) := by rfl

private lemma sum_zmodWalshTransform_sq_univ {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∑ a : Fin n → ZMod 2, BooleanFunction.zmodWalshTransform f a ^ 2 = 1 := by
  have h := BooleanFunction.sum_zmodWalshTransform_sq f
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  have hsum : (@Finset.univ (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube).sum
      (fun a ↦ BooleanFunction.zmodWalshTransform f a ^ 2) =
      ∑ a : Fin n → ZMod 2, BooleanFunction.zmodWalshTransform f a ^ 2 := by
    rw [hinst]
  exact hsum.symm.trans h

/-- Every affine Boolean function $\phi \in \mathcal{A}$ has Hamming distance at least $Nl(f)$
from $f$. -/
theorem nonlinearity_le_hammingDist {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    {φ : (Fin n → ZMod 2) → ZMod 2} (hφ : φ ∈ affineBoolSet n) :
    nonlinearity f ≤ hammingDist f φ :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- There exists an affine Boolean function $\phi \in \mathcal{A}$ attaining $Nl(f)$. -/
theorem exists_affine_hammingDist_eq_nonlinearity {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ φ ∈ affineBoolSet n, hammingDist f φ = nonlinearity f :=
  (Set.mem_image _ _ _).mp (Nat.sInf_mem ((affineBoolSet_nonempty n).image _))

/-- Greatest-lower-bound characterization of `nonlinearity`. -/
theorem le_nonlinearity_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {k : ℕ} :
    k ≤ nonlinearity f ↔ ∀ φ ∈ affineBoolSet n, k ≤ hammingDist f φ := by
  constructor
  · intro hk φ hφ
    exact hk.trans (nonlinearity_le_hammingDist f hφ)
  · intro h
    obtain ⟨φ, hφ, hφeq⟩ := exists_affine_hammingDist_eq_nonlinearity f
    rw [← hφeq]
    exact h φ hφ

private lemma hammingDist_affine_eq_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (a : Fin n → ZMod 2) :
    ((hammingDist f (fun x ↦ dotProduct a x) : ℝ) =
        ((2 : ℝ) ^ n - (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a) / 2) ∧
      ((hammingDist f (fun x ↦ dotProduct a x + 1) : ℝ) =
        ((2 : ℝ) ^ n + (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a) / 2) := by
  have hw := BooleanFunction.zmodWalshTransform_eq_one_sub_two_div_two_pow_mul_hammingNorm f a
  rw [Fintype.card_fin] at hw
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  have hnorm_inst : @hammingNorm (Fin n → ZMod 2) (fun _ ↦ ZMod 2)
      BooleanFunction.instFintypeZModCube (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (fun x ↦ f x + dotProduct a x) =
      hammingNorm (fun x ↦ f x + dotProduct a x) := by
    rw [hinst]
  rw [hnorm_inst] at hw
  have hdist0 : hammingDist f (fun x ↦ dotProduct a x) =
      hammingNorm (fun x ↦ f x + dotProduct a x) := by
    simp only [hammingDist, hammingNorm]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (f x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (dotProduct a x) with h2 | h2 <;>
      simp [h1, h2, CharTwo.add_self_eq_zero]
  have hdist1 : hammingDist f (fun x ↦ dotProduct a x + 1) +
      hammingDist f (fun x ↦ dotProduct a x) = 2 ^ n := by
    simp only [hammingDist]
    have hcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_fin]
    rw [← hcard]
    have hcompl : Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ f x ≠ dotProduct a x + 1) =
        Finset.univ \ Finset.univ.filter (fun x ↦ f x ≠ dotProduct a x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      rcases zmod2_eq_zero_or_one (f x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (dotProduct a x) with h2 | h2 <;>
        simp [h1, h2, CharTwo.add_self_eq_zero]
    rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hlin : (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a =
      (2 : ℝ) ^ n - 2 * (hammingNorm (fun x ↦ f x + dotProduct a x) : ℝ) := by
    rw [hw]; field_simp [hpow]
  constructor
  · rw [hdist0]; linarith
  · have hsumR : (hammingDist f (fun x ↦ dotProduct a x + 1) : ℝ) +
        (hammingDist f (fun x ↦ dotProduct a x) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast hdist1
    rw [hdist0] at hsumR; linarith

/-- Spectral bound on nonlinearity for every Walsh frequency $a \in \mathbb{Z}_2^n$:
$Nl(f) \le \frac{1}{2}(2^n - 2^n |W_f(a)|)$. -/
theorem nonlinearity_le_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    (nonlinearity f : ℝ) ≤
      ((2 : ℝ) ^ n - (2 : ℝ) ^ n * |BooleanFunction.zmodWalshTransform f a|) / 2 := by
  obtain ⟨h0, h1⟩ := hammingDist_affine_eq_walsh f a
  have hle0 : (nonlinearity f : ℝ) ≤ (hammingDist f (fun x ↦ dotProduct a x) : ℝ) := by
    exact_mod_cast nonlinearity_le_hammingDist f
      ((isAffineBoolFunc_iff_exists_dotProduct _).mpr ⟨a, 0, fun x ↦ by simp⟩)
  have hle1 : (nonlinearity f : ℝ) ≤ (hammingDist f (fun x ↦ dotProduct a x + 1) : ℝ) := by
    exact_mod_cast nonlinearity_le_hammingDist f
      ((isAffineBoolFunc_iff_exists_dotProduct _).mpr ⟨a, 1, fun _ ↦ rfl⟩)
  rcases le_or_gt 0 (BooleanFunction.zmodWalshTransform f a) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg]
    linarith
  · rw [abs_of_neg hneg]
    linarith

/-- Universal covering-radius upper bound on Boolean nonlinearity:
$Nl(f) \le \frac{2^n - 2^{n/2}}{2}$. -/
theorem nonlinearity_le_bent_bound {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (nonlinearity f : ℝ) ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2 := by
  have hparseval := sum_zmodWalshTransform_sq_univ f
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrpow_sq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hpow_mul : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  by_contra hgt
  push Not at hgt
  have hall : ∀ a : Fin n → ZMod 2,
      |BooleanFunction.zmodWalshTransform f a| < (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    intro a
    have hle := nonlinearity_le_walsh f a
    have hlt : (2 : ℝ) ^ n * |BooleanFunction.zmodWalshTransform f a| <
        (2 : ℝ) ^ ((n : ℝ) / 2) := by linarith
    rw [← hpow_mul] at hlt
    exact lt_of_mul_lt_mul_left hlt hpow_pos.le
  have hsq_lt : ∀ a : Fin n → ZMod 2,
      BooleanFunction.zmodWalshTransform f a ^ 2 < ((2 : ℝ) ^ n)⁻¹ := by
    intro a
    rw [← sq_abs, ← hrpow_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
      exact hall a)
  have hs_ne : (Finset.univ : Finset (Fin n → ZMod 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsum_lt : ∑ a : Fin n → ZMod 2, BooleanFunction.zmodWalshTransform f a ^ 2 <
      ∑ _a : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hs_ne fun a _ ↦ hsq_lt a
  have hcard : ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_fin]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hpow_pos.ne'] at hsum_lt
  linarith [hparseval]

/-- A Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$ is a *bent function* if its
nonlinearity satisfies $Nl(f) = \frac{2^n - 2^{n/2}}{2}$. -/
def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (nonlinearity f : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2

lemma isBent_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f = ((nonlinearity f : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2) := by rfl

@[simp, grind =]
lemma isBent_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBent f ↔ (nonlinearity f : ℝ) = ((2 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) / 2)) / 2 := by rfl

/-- Nonlinearity-based bentness $Nl(f) = \frac{2^n - 2^{n/2}}{2}$ is equivalent to the canonical
Walsh-flatness predicate `BooleanFunction.IsZModBent`. -/
theorem isBent_iff_isZModBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f ↔ BooleanFunction.IsZModBent f := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_mul : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hrpow_sq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [isBent_iff, BooleanFunction.isZModBent_iff, Fintype.card_fin]
  constructor
  · intro hbent
    have hle_all : ∀ a : Fin n → ZMod 2,
        |BooleanFunction.zmodWalshTransform f a| ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      intro a
      have hle := nonlinearity_le_walsh f a
      rw [hbent] at hle
      have hmul : (2 : ℝ) ^ n * |BooleanFunction.zmodWalshTransform f a| ≤
          (2 : ℝ) ^ ((n : ℝ) / 2) := by linarith
      rw [← hpow_mul] at hmul
      exact le_of_mul_le_mul_left hmul hpow_pos
    have hsq_le : ∀ a : Fin n → ZMod 2,
        BooleanFunction.zmodWalshTransform f a ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ := by
      intro a
      rw [← sq_abs, ← hrpow_sq]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
        exact hle_all a)
    intro a
    by_contra hne
    have hlt : |BooleanFunction.zmodWalshTransform f a| < (2 : ℝ) ^ (-(n : ℝ) / 2) :=
      lt_of_le_of_ne (hle_all a) hne
    have hsq_lt : BooleanFunction.zmodWalshTransform f a ^ 2 < ((2 : ℝ) ^ n)⁻¹ := by
      rw [← sq_abs, ← hrpow_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
        exact hlt)
    have hsum_lt : ∑ b : Fin n → ZMod 2, BooleanFunction.zmodWalshTransform f b ^ 2 <
        ∑ _b : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ :=
      Finset.sum_lt_sum (fun b _ ↦ hsq_le b) ⟨a, Finset.mem_univ a, hsq_lt⟩
    have hcard : ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hpow_pos.ne'] at hsum_lt
    linarith [sum_zmodWalshTransform_sq_univ f]
  · intro hwalsh
    apply le_antisymm (nonlinearity_le_bent_bound f)
    obtain ⟨φ, hφ, hφeq⟩ := exists_affine_hammingDist_eq_nonlinearity f
    obtain ⟨a, c, hc⟩ := (isAffineBoolFunc_iff_exists_dotProduct φ).mp hφ
    have hdist_eq : hammingDist f φ = hammingDist f (fun x ↦ dotProduct a x + c) := by
      congr 1; ext x; exact hc x
    rw [← hφeq, hdist_eq]
    obtain ⟨h0, h1⟩ := hammingDist_affine_eq_walsh f a
    have habs := hwalsh a
    have hmul_abs : |(2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a| =
        (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [abs_mul, abs_of_pos hpow_pos, habs, hpow_mul]
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [add_zero]
      rw [h0]
      have hle := le_abs_self ((2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a)
      linarith
    · rw [h1]
      have hle := neg_le_abs ((2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f a)
      linarith

/-- Every bent function on $\mathbb{Z}_2^n$ requires $n$ to be even. -/
theorem IsBent.even {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) : Even n := by
  simpa [Fintype.card_fin] using ((isBent_iff_isZModBent f).mp hf).even_card

/-- Natural-number nonlinearity formula $Nl(f) = (2^n - 2^{n/2}) / 2$ for a bent function. -/
theorem IsBent.nonlinearity_eq {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) :
    nonlinearity f = (2 ^ n - 2 ^ (n / 2)) / 2 := by
  obtain ⟨m, rfl⟩ := hf.even
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  have hle : 2 ^ m ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hdvd : 2 ∣ (2 ^ (m + m) - 2 ^ m) := by
    rcases m with _ | m
    · simp
    · have h1 : 2 ∣ 2 ^ (m + 1 + (m + 1)) := ⟨2 ^ (2 * m + 1), by ring⟩
      have h2 : 2 ∣ 2 ^ (m + 1) := ⟨2 ^ m, by ring⟩
      exact Nat.dvd_sub h1 h2
  have hreal := hf
  rw [isBent_iff] at hreal
  have hrpow : (2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [show ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hrpow] at hreal
  have hcast : (((2 ^ (m + m) - 2 ^ m) / 2 : ℕ) : ℝ) =
      ((2 : ℝ) ^ (m + m) - (2 : ℝ) ^ m) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat]
  exact_mod_cast hreal.trans hcast.symm

/-- A Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$ is *perfectly nonlinear* ($PN$)
if every nonzero directional derivative $x \mapsto f(x + u) + f(x)$ ($u \neq 0$) is balanced. -/
def IsPerfectlyNonlinear {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ u : Fin n → ZMod 2, u ≠ 0 → BooleanFunction.IsZModBalanced (fun x ↦ f (x + u) + f x)

/-- Definitional expansion of `IsPerfectlyNonlinear`. -/
lemma isPerfectlyNonlinear_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsPerfectlyNonlinear f =
      (∀ u : Fin n → ZMod 2, u ≠ 0 →
        BooleanFunction.IsZModBalanced (fun x ↦ f (x + u) + f x)) := by rfl

/-- Unfolding equivalence for `IsPerfectlyNonlinear`. -/
@[simp, grind =]
lemma isPerfectlyNonlinear_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsPerfectlyNonlinear f ↔
      ∀ u : Fin n → ZMod 2, u ≠ 0 →
        BooleanFunction.IsZModBalanced (fun x ↦ f (x + u) + f x) := by rfl

/-- A Boolean function is bent if and only if it is perfectly nonlinear ($PN$), i.e., every
nonzero directional derivative $x \mapsto f(x + u) + f(x)$ ($u \neq 0$) is balanced. -/
theorem isBent_iff_isPerfectlyNonlinear {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBent f ↔ IsPerfectlyNonlinear f := by
  rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero,
    isPerfectlyNonlinear_iff]
  refine forall₂_congr fun u _ ↦ ?_
  rw [BooleanFunction.isZModBalanced_iff]
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  have hwalsh_eq :
      BooleanFunction.zmodWalshTransform (fun x ↦ f (x + u) + f x) 0 =
        BooleanFunction.zmodAutoCorr f u := by
    rw [BooleanFunction.zmodWalshTransform_apply, BooleanFunction.zmodFourier_apply,
      BooleanFunction.zmodAutoCorr_apply, hinst, BooleanFunction.autoCorrG_apply]
    simp only [dotProduct_zero, BooleanFunction.zmod2Sign_def, ↓reduceIte, mul_one,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [add_comm (f (x + u)) (f x)]
  rw [hwalsh_eq]

end NonlinearityAndBent

section AbstractFourierAndCayley

/-- The additive character $Q_w(x) = (-1)^{w \cdot x}$ on $\mathbb{Z}_2^n$ with values in
$\mathbb{Q}$. -/
def groupChar {n : ℕ} (w x : Fin n → ZMod 2) : ℚ :=
  (-1 : ℚ) ^ (dotProduct w x).val

lemma groupChar_def {n : ℕ} (w x : Fin n → ZMod 2) :
    groupChar w x = (-1 : ℚ) ^ (dotProduct w x).val := by rfl

@[simp, grind =]
lemma groupChar_zero_left {n : ℕ} (x : Fin n → ZMod 2) : groupChar 0 x = 1 := by
  simp [groupChar_def]

@[simp, grind =]
lemma groupChar_zero_right {n : ℕ} (w : Fin n → ZMod 2) : groupChar w 0 = 1 := by
  simp [groupChar_def]

lemma groupChar_comm {n : ℕ} (w x : Fin n → ZMod 2) : groupChar w x = groupChar x w := by
  simp [groupChar_def, dotProduct_comm]

private lemma zmod2_val_add_even_odd (a b : ZMod 2) :
    (-1 : ℚ) ^ (a + b).val = (-1 : ℚ) ^ a.val * (-1 : ℚ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · rw [CharTwo.add_self_eq_zero]; norm_num [ZMod.val_zero, ZMod.val_one]

/-- Character multiplicativity $Q_w(x + y) = Q_w(x) Q_w(y)$. -/
theorem groupChar_add_right {n : ℕ} (w x y : Fin n → ZMod 2) :
    groupChar w (x + y) = groupChar w x * groupChar w y := by
  simp only [groupChar_def, dotProduct_add, zmod2_val_add_even_odd]

/-- Dual character multiplicativity $Q_{u + v}(x) = Q_u(x) Q_v(x)$. -/
theorem groupChar_add_left {n : ℕ} (u v x : Fin n → ZMod 2) :
    groupChar (u + v) x = groupChar u x * groupChar v x := by
  simp only [groupChar_def, add_dotProduct, zmod2_val_add_even_odd]

@[simp, grind =]
lemma groupChar_mul_self {n : ℕ} (w x : Fin n → ZMod 2) : groupChar w x * groupChar w x = 1 := by
  rw [← groupChar_add_right, add_self_zmod2_vec, groupChar_zero_right]

/-- The rational-valued *Abstract Fourier Transform*
$f^*(w) = 2^{-n} \sum_{x \in \mathbb{Z}_2^n} (-1)^{w \cdot x} f(x)$ of a Boolean function $f$. -/
def abstractFourier {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) : ℚ :=
  (∑ x : Fin n → ZMod 2, groupChar w x * ((f x).val : ℚ)) / (2 : ℚ) ^ n

lemma abstractFourier_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    abstractFourier f w =
      (∑ x : Fin n → ZMod 2, groupChar w x * ((f x).val : ℚ)) / (2 : ℚ) ^ n := by rfl

/-- Zero-frequency identity $f^*(0) = |\Omega_f| / 2^n$. -/
@[simp, grind =]
theorem abstractFourier_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    abstractFourier f 0 = ((boolSupport f).card : ℚ) / (2 : ℚ) ^ n := by
  rw [abstractFourier_def]
  congr 1
  have hval : ∀ x : Fin n → ZMod 2,
      groupChar 0 x * ((f x).val : ℚ) = if x ∈ boolSupport f then 1 else 0 := by
    intro x
    rw [groupChar_zero_left, one_mul]
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · have hx : x ∉ boolSupport f := by simp [mem_boolSupport_iff, h0]
      simp [hx, h0]
    · have hx : x ∈ boolSupport f := by simp [mem_boolSupport_iff, h1]
      simp [hx, h1, ZMod.val_one]
  simp_rw [hval, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The *Walsh spectrum* $\{f^*(w) \mid w \in \mathbb{Z}_2^n\} \subseteq \mathbb{Q}$ of a Boolean
function $f$. -/
def walshSpectrum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Set ℚ :=
  Set.range (abstractFourier f)

lemma walshSpectrum_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    walshSpectrum f = Set.range (abstractFourier f) := by rfl

@[simp, grind =]
lemma mem_walshSpectrum_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {q : ℚ} :
    q ∈ walshSpectrum f ↔ ∃ w : Fin n → ZMod 2, abstractFourier f w = q := by rfl

/-- A subset $C$ of a group $\Gamma$ is a *Cayley subset* if $1 \notin C$ and $C$ is closed under
inversion. -/
def IsCayleySubset {Γ : Type*} [Group Γ] (C : Set Γ) : Prop :=
  (1 : Γ) ∉ C ∧ ∀ g ∈ C, g⁻¹ ∈ C

lemma isCayleySubset_def {Γ : Type*} [Group Γ] (C : Set Γ) :
    IsCayleySubset C = ((1 : Γ) ∉ C ∧ ∀ g ∈ C, g⁻¹ ∈ C) := by rfl

@[simp, grind =]
lemma isCayleySubset_iff {Γ : Type*} [Group Γ] {C : Set Γ} :
    IsCayleySubset C ↔ (1 : Γ) ∉ C ∧ ∀ g ∈ C, g⁻¹ ∈ C := by rfl

/-- The right-translation Cayley graph $\mathrm{Cay}(\Gamma, C)$ on a group $\Gamma$, in which
distinct vertices $g \neq h$ are adjacent iff $g h^{-1} \in C$ or $h g^{-1} \in C$ (reducing to
$g h^{-1} \in C$ when $C$ is a Cayley subset). -/
def cayleyGraphRight {Γ : Type*} [Group Γ] (C : Set Γ) : SimpleGraph Γ :=
  SimpleGraph.fromRel fun g h ↦ g * h⁻¹ ∈ C

lemma cayleyGraphRight_def {Γ : Type*} [Group Γ] (C : Set Γ) :
    cayleyGraphRight C = SimpleGraph.fromRel fun g h ↦ g * h⁻¹ ∈ C := by rfl

/-- For a Cayley subset $C \subseteq \Gamma$, two vertices $g, h \in \Gamma$ are adjacent in
`cayleyGraphRight C` if and only if $g h^{-1} \in C$. -/
theorem cayleyGraphRight_adj_iff {Γ : Type*} [Group Γ] {C : Set Γ} (hC : IsCayleySubset C)
    (g h : Γ) : (cayleyGraphRight C).Adj g h ↔ g * h⁻¹ ∈ C := by
  rw [cayleyGraphRight_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hmem | hmem⟩
    · exact hmem
    · have hinv := hC.2 _ hmem
      simpa [mul_inv_rev, inv_inv] using hinv
  · intro hmem
    refine ⟨?_, Or.inl hmem⟩
    rintro rfl
    rw [mul_inv_cancel] at hmem
    exact hC.1 hmem

/-- On a commutative group, `cayleyGraphRight C` coincides with `SimpleGraph.mulCayley C`. -/
theorem cayleyGraphRight_eq_mulCayley {Γ : Type*} [CommGroup Γ] (C : Set Γ) :
    cayleyGraphRight C = SimpleGraph.mulCayley C := by
  ext g h
  rw [cayleyGraphRight_def, SimpleGraph.fromRel_adj, SimpleGraph.mulCayley_adj]
  simp [mul_comm, or_comm]

/-- The simple Cayley graph $G_f = \mathrm{Cay}(\mathbb{Z}_2^n, \Omega_f)$ associated to a Boolean
function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$, realized on the canonical `SimpleGraph.addCayley`
carrier. -/
def boolCayleyGraph {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.addCayley (boolSupport f : Set (Fin n → ZMod 2))

lemma boolCayleyGraph_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolCayleyGraph f = SimpleGraph.addCayley (boolSupport f : Set (Fin n → ZMod 2)) := by rfl

/-- Adjacency in `boolCayleyGraph f`: distinct $u, v \in \mathbb{Z}_2^n$ are adjacent iff
$f(u + v) = 1$. -/
@[simp, grind =]
theorem boolCayleyGraph_adj {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (u v : Fin n → ZMod 2) :
    (boolCayleyGraph f).Adj u v ↔ u ≠ v ∧ f (u + v) = 1 := by
  rw [boolCayleyGraph_def, SimpleGraph.addCayley_adj]
  have h1 : -u + v = u + v := by ext i; simp [CharTwo.neg_eq]
  have h2 : -v + u = u + v := by ext i; simp [CharTwo.neg_eq, add_comm]
  rw [h1, h2, or_self, mem_coe_boolSupport_iff]

/-- Adjacency in `boolCayleyGraph f` is decidable. -/
instance instDecidableRelBoolCayleyGraphAdj {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    DecidableRel (boolCayleyGraph f).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ f (u + v) = 1) (boolCayleyGraph_adj f u v).symm

/-- When $f(0) = 0$, two vertices $u, v \in \mathbb{Z}_2^n$ are adjacent in `boolCayleyGraph f`
if and only if $f(u + v) = 1$. -/
theorem boolCayleyGraph_adj_of_map_zero {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf0 : f 0 = 0)
    (u v : Fin n → ZMod 2) :
    (boolCayleyGraph f).Adj u v ↔ f (u + v) = 1 := by
  rw [boolCayleyGraph_adj]
  refine ⟨And.right, fun h1 ↦ ⟨?_, h1⟩⟩
  rintro rfl
  rw [add_self_zmod2_vec, hf0] at h1
  exact zero_ne_one h1

/-- The loop-allowing $(0, 1)$-adjacency matrix $A_f$ of $\mathrm{Cay}(\mathbb{Z}_2^n, \Omega_f)$,
with entry $(A_f)_{u, v} = 1$ iff $f(u + v) = 1$. -/
def boolCayleyMatrix (R : Type*) [Semiring R] {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) R :=
  Matrix.of fun u v ↦ if f (u + v) = 1 then 1 else 0

lemma boolCayleyMatrix_def (R : Type*) [Semiring R] {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolCayleyMatrix R f = Matrix.of fun u v ↦ if f (u + v) = 1 then 1 else 0 := by rfl

@[simp, grind =]
lemma boolCayleyMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    boolCayleyMatrix R f u v = if f (u + v) = 1 then 1 else 0 := by rfl

/-- When $f(0) = 0$, the adjacency matrix of the loopless simple graph `boolCayleyGraph f`
coincides with `boolCayleyMatrix R f`. -/
theorem adjMatrix_boolCayleyGraph_eq_boolCayleyMatrix (R : Type*) [Semiring R] {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf0 : f 0 = 0) :
    (boolCayleyGraph f).adjMatrix R = boolCayleyMatrix R f := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply, boolCayleyMatrix_apply]
  exact if_congr (boolCayleyGraph_adj_of_map_zero hf0 u v) rfl rfl

/-- The spectral coefficient $\lambda_w = \sum_{x \in \mathbb{Z}_2^n} (-1)^{w \cdot x} f(x)$
associated to the character $Q_w$. -/
def cayleyEigenvalue {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) : ℚ :=
  ∑ x : Fin n → ZMod 2, groupChar w x * ((f x).val : ℚ)

lemma cayleyEigenvalue_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w = ∑ x : Fin n → ZMod 2, groupChar w x * ((f x).val : ℚ) := by rfl

/-- Relation between $\lambda_w$ and the normalized Walsh transform $W_f(w)$: for $w \neq 0$,
$\lambda_w = -2^{n-1} W_f(w)$, and at $w = 0$, $2 |\Omega_f| = 2^n (1 - W_f(0))$. -/
theorem cayleyEigenvalue_eq_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (((cayleyEigenvalue f 0 : ℚ) : ℝ) =
        ((2 : ℝ) ^ n - (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f 0) / 2) ∧
      ∀ w : Fin n → ZMod 2, w ≠ 0 →
        ((cayleyEigenvalue f w : ℚ) : ℝ) =
          -((2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f w) / 2 := by
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  have hchar : ∀ w x : Fin n → ZMod 2,
      ((groupChar w x : ℚ) : ℝ) = BooleanFunction.zmod2Sign (dotProduct x w) := by
    intro w x
    rw [groupChar_def, dotProduct_comm]
    rcases zmod2_eq_zero_or_one (dotProduct x w) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp [ZMod.val_one]
  have hsign : ∀ x : Fin n → ZMod 2,
      BooleanFunction.zmod2Sign (f x) = 1 - 2 * (((f x).val : ℚ) : ℝ) := by
    intro x
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · rw [h0]; simp
    · rw [h1, ZMod.val_one]; simp; norm_num
  have hwalsh_sum : ∀ w : Fin n → ZMod 2,
      (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f w =
        (∑ x : Fin n → ZMod 2, ((groupChar w x : ℚ) : ℝ)) -
          2 * ((cayleyEigenvalue f w : ℚ) : ℝ) := by
    intro w
    rw [BooleanFunction.zmodWalshTransform_apply, BooleanFunction.zmodFourier_apply,
      Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hsum_eq : (@Finset.univ (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube).sum
        (fun x ↦ BooleanFunction.zmod2Sign (f x) * BooleanFunction.zmod2Sign (dotProduct x w)) =
        ∑ x : Fin n → ZMod 2,
          BooleanFunction.zmod2Sign (f x) * BooleanFunction.zmod2Sign (dotProduct x w) := by
      rw [hinst]
    rw [hsum_eq, cayleyEigenvalue_def, Rat.cast_sum]
    have hterms : ∀ x : Fin n → ZMod 2,
        BooleanFunction.zmod2Sign (f x) * BooleanFunction.zmod2Sign (dotProduct x w) =
          ((groupChar w x : ℚ) : ℝ) - 2 * (((groupChar w x : ℚ) : ℝ) * (((f x).val : ℚ) : ℝ)) := by
      intro x
      rw [hsign x, ← hchar w x]
      ring
    simp_rw [hterms, Finset.sum_sub_distrib, ← Finset.mul_sum, Rat.cast_mul]
  constructor
  · have h0 := hwalsh_sum 0
    have hsum0 : (∑ x : Fin n → ZMod 2, ((groupChar 0 x : ℚ) : ℝ)) = (2 : ℝ) ^ n := by
      simp [Fintype.card_fin]
    linarith
  · intro w hw
    have hw_sum := hwalsh_sum w
    obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    have hsum_zero : (∑ x : Fin n → ZMod 2, ((groupChar w x : ℚ) : ℝ)) = 0 := by
      let e : Fin n → ZMod 2 := Pi.single i 1
      have hinv : ∑ x : Fin n → ZMod 2, ((groupChar w (x + e) : ℚ) : ℝ) =
          ∑ x : Fin n → ZMod 2, ((groupChar w x : ℚ) : ℝ) :=
        Finset.sum_bij (fun x _ ↦ x + e) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun y _ ↦ ⟨y + e, Finset.mem_univ _, by rw [add_assoc, add_self_zmod2_vec, add_zero]⟩)
          (fun _ _ ↦ rfl)
      have hneg_term : ∀ x : Fin n → ZMod 2,
          ((groupChar w (x + e) : ℚ) : ℝ) = -((groupChar w x : ℚ) : ℝ) := by
        intro x
        rw [groupChar_add_right, Rat.cast_mul]
        have hwi : w i = 1 := zmod2_ne_zero_iff.mp hi
        have hsingle : groupChar w e = -1 := by
          simp [e, groupChar_def, hwi, ZMod.val_one]
        rw [hsingle]; ring
      simp_rw [hneg_term, Finset.sum_neg_distrib] at hinv
      linarith
    linarith

end AbstractFourierAndCayley

end Papers.arxiv_2212_11325
