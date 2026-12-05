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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2212_11325.Defs

/-!
# Spectral Theory of the Boolean Cayley Graph $\mathrm{Cay}(\mathbb{Z}_2^n, \Omega_f)$

This module formalizes the binary-expansion tuple indexing from Section 2 and the complete
Walsh–Hadamard diagonalization and spectral invariants of the Cayley graph
$G_f = \mathrm{Cay}(\mathbb{Z}_2^n, \Omega_f)$ from Section 3 (`main.tex` lines 51, 68–70,
86–100) of Valentino Smaldore, *Bent functions and strongly regular graphs*
(`arXiv:2212.11325v1`).

## Main declarations

* `Papers.arxiv_2212_11325.binaryExpansionEquiv`, `Papers.arxiv_2212_11325.boolTupleRepr`,
  `Papers.arxiv_2212_11325.abstractFourier_binaryExpansion_zero`: explicit binary-expansion
  bijection $b : \{0, \ldots, 2^n - 1\} \xrightarrow{\sim} \mathbb{Z}_2^n$, the $2^n$-tuple
  representation $f_i = f(b(i))$, and $f^*(b(0)) = |\Omega_f| / 2^n$.
* `Papers.arxiv_2212_11325.sum_groupChar_mul`,
  `Papers.arxiv_2212_11325.sum_abstractFourier_mul_groupChar`,
  `Papers.arxiv_2212_11325.hadamardMatrix`,
  `Papers.arxiv_2212_11325.hadamardMatrix_mul_self`: orthogonality of the character basis
  $Q_w(x) = (-1)^{w \cdot x}$, Fourier expansion $f(x) = \sum_w f^*(w) Q_w(x)$, and Hadamard
  identity $H_n^2 = 2^n I$.
* `Papers.arxiv_2212_11325.groupChar_ne_zero`,
  `Papers.arxiv_2212_11325.boolCayleyMatrix_mulVec_groupChar`,
  `Papers.arxiv_2212_11325.boolCayleyMatrix_mulVec_groupChar_binaryExpansion`,
  `Papers.arxiv_2212_11325.cayleyEigenvalue_eq_two_pow_mul_abstractFourier`,
  `Papers.arxiv_2212_11325.charpoly_boolCayleyMatrix`: nonzero character eigenvector equation
  $A_f Q_w = \lambda_w Q_w$ (and $b(i)$-indexed form), Fourier scaling $\lambda_w = 2^n f^*(w)$,
  and characteristic polynomial factorization $\chi_{A_f}(X) = \prod_w (X - \lambda_w)$.
* `Papers.arxiv_2212_11325.cayleyEigenvalue_zero_eq_card`,
  `Papers.arxiv_2212_11325.abs_cayleyEigenvalue_le_zero`,
  `Papers.arxiv_2212_11325.card_cayleyEigenvalue_eq_zero_freq`,
  `Papers.arxiv_2212_11325.rootMultiplicity_cayleyEigenvalue_zero`: largest spectral coefficient
  $\lambda_0 = |\Omega_f|$ and its exact frequency and characteristic-polynomial root multiplicity
  $2^{n - \dim \langle \Omega_f \rangle}$.
* `Papers.arxiv_2212_11325.boolCayleyGraph_reachable_iff_sub_mem_span`,
  `Papers.arxiv_2212_11325.connectedComponentEquivQuotient`,
  `Papers.arxiv_2212_11325.card_connectedComponent_boolCayleyGraph`,
  `Papers.arxiv_2212_11325.boolCayleyGraph_card_verts_ne_coset_count_fin1`: reachability modulo
  $\langle \Omega_f \rangle$, coset bijection between connected components of $G_f$ and
  $\mathbb{Z}_2^n / \langle \Omega_f \rangle$, and counterexample distinguishing vertex count from
  coset component count.
* `Papers.arxiv_2212_11325.rank_boolCayleyMatrix_eq_card_ne_zero`: equality between the rank of
  $A_f$ and the number of nonzero spectral coefficients.
* `Papers.arxiv_2212_11325.exists_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm`,
  `Papers.arxiv_2212_11325.existsUnique_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm`:
  equivalence between existence (and unique existence when $G_f$ is connected) of $-\lambda_0$ in
  the spectrum and symmetry of the Walsh spectrum about $0$.

## Source correspondence

* `main.tex` lines 51, 67–70: binary expansion $b(i)$ and
  $2^n$-tuple representation (`binaryExpansionEquiv`, `boolTupleRepr`), character orthogonality and
  Fourier expansion (`sum_groupChar_mul`, `sum_abstractFourier_mul_groupChar`), and
  $f^*(b(0)) = |\Omega_f| / 2^n$ (`abstractFourier_binaryExpansion_zero`).
* `main.tex` lines 86–100: coset connected components
  (`connectedComponentEquivQuotient`, `card_connectedComponent_boolCayleyGraph`),
  Bernasconi–Codenotti eigenvector formula (`\cite[Theorem 1]{srg1}`: `groupChar_ne_zero`,
  `boolCayleyMatrix_mulVec_groupChar`, `boolCayleyMatrix_mulVec_groupChar_binaryExpansion`,
  `cayleyEigenvalue_eq_two_pow_mul_abstractFourier`), and the three spectral characterizations
  (`\cite[Proposition 2]{srg1}`: `cayleyEigenvalue_zero_eq_card`, `abs_cayleyEigenvalue_le_zero`,
  `card_cayleyEigenvalue_eq_zero_freq`, `rootMultiplicity_cayleyEigenvalue_zero`,
  `rank_boolCayleyMatrix_eq_card_ne_zero`,
  `exists_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm`,
  `existsUnique_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm`).

## Formalization Notes

On `main.tex` line 86, the prose phrase "$2^{n - \dim \langle \Omega_f \rangle}$ vertices which are
the cosets of $\langle \Omega_f \rangle$" is a verbal slip for *connected components* (since line
85 fixes $V(G_f) = \mathbb{Z}_2^n$ of size $2^n$); verified by
`boolCayleyGraph_card_verts_ne_coset_count_fin1` and repaired by `connectedComponentEquivQuotient`
and `card_connectedComponent_boolCayleyGraph`.
-/

public section

namespace Papers.arxiv_2212_11325

open scoped Matrix

section BinaryExpansion

private lemma sum_zmod2_val_mul_two_pow_lt :
    ∀ {n : ℕ} (w : Fin n → ZMod 2), (∑ j : Fin n, (w j).val * 2 ^ j.val) < 2 ^ n
  | 0, _ => by simp
  | n + 1, w => by
    rw [Fin.sum_univ_castSucc]
    have hprev := sum_zmod2_val_mul_two_pow_lt (fun j : Fin n ↦ w j.castSucc)
    have hlast : (w (Fin.last n)).val < 2 := ZMod.val_lt (w (Fin.last n))
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hmul : (w (Fin.last n)).val * 2 ^ n ≤ 2 ^ n := by
      simpa using Nat.mul_le_mul_right (2 ^ n) (by omega : (w (Fin.last n)).val ≤ 1)
    omega

private lemma sum_bit_mul_two_pow :
    ∀ (n m : ℕ), m < 2 ^ n → (∑ j : Fin n, (m / 2 ^ j.val % 2) * 2 ^ j.val) = m
  | 0, m, hm => by simp at hm; simp [hm]
  | n + 1, m, hm => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have htail : (∑ i : Fin n, (m / 2 ^ (i.val + 1) % 2) * 2 ^ (i.val + 1)) =
        (∑ i : Fin n, ((m / 2) / 2 ^ i.val % 2) * 2 ^ i.val) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 ^ (i.val + 1) = 2 * 2 ^ i.val by ring, ← Nat.div_div_eq_div_mul]
      ring
    rw [htail, sum_bit_mul_two_pow n (m / 2) (by rw [pow_succ'] at hm; omega)]
    omega

/-- Binary-expansion bijection $b : \{0, \ldots, 2^n - 1\} \xrightarrow{\sim} \mathbb{Z}_2^n$
mapping each index $i \in \mathrm{Fin}(2^n)$ to its $n$-tuple of binary digits
$j \mapsto \lfloor i / 2^j \rfloor \bmod 2$. -/
def binaryExpansionEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  let toF : Fin (2 ^ n) → (Fin n → ZMod 2) := fun i j ↦ ((i.val / 2 ^ j.val : ℕ) : ZMod 2)
  let invF : (Fin n → ZMod 2) → Fin (2 ^ n) :=
    fun w ↦ ⟨∑ j : Fin n, (w j).val * 2 ^ j.val, sum_zmod2_val_mul_two_pow_lt w⟩
  have hleft : Function.LeftInverse invF toF := fun i ↦ by
    ext; simp only [invF, toF, ZMod.val_natCast]; exact sum_bit_mul_two_pow n i.val i.isLt
  have hbij : Function.Bijective toF :=
    (Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨hleft.injective, by simp [Fintype.card_fin]⟩
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := fun w ↦ by obtain ⟨i, rfl⟩ := hbij.2 w; rw [hleft i] }

@[simp, grind =]
lemma binaryExpansionEquiv_apply {n : ℕ} (i : Fin (2 ^ n)) (j : Fin n) :
    binaryExpansionEquiv n i j = ((i.val / 2 ^ j.val : ℕ) : ZMod 2) := by rfl

@[simp, grind =]
lemma binaryExpansionEquiv_symm_apply_val {n : ℕ} (w : Fin n → ZMod 2) :
    ((binaryExpansionEquiv n).symm w).val = ∑ j : Fin n, (w j).val * 2 ^ j.val := by rfl

/-- The binary expansion $b(0)$ of $0 \in \mathrm{Fin}(2^n)$ is the zero vector in
$\mathbb{Z}_2^n$. -/
@[simp, grind =]
theorem binaryExpansionEquiv_zero_fin (n : ℕ) : binaryExpansionEquiv n 0 = 0 := by
  ext j; simp

/-- Explicit zero-witness form of `binaryExpansionEquiv_zero_fin`. -/
theorem binaryExpansionEquiv_zero (n : ℕ) :
    binaryExpansionEquiv n ⟨0, Nat.two_pow_pos n⟩ = 0 := by simp

/-- The $2^n$-tuple vector representation $(f_0, f_1, \ldots, f_{2^n - 1})$ of a Boolean function
$f : \mathbb{Z}_2^n \to \mathbb{Z}_2$, given by $f_i = f(b(i))$. -/
def boolTupleRepr {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (i : Fin (2 ^ n)) : ZMod 2 :=
  f (binaryExpansionEquiv n i)

lemma boolTupleRepr_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolTupleRepr f = fun i ↦ f (binaryExpansionEquiv n i) := by rfl

@[simp, grind =]
lemma boolTupleRepr_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (i : Fin (2 ^ n)) :
    boolTupleRepr f i = f (binaryExpansionEquiv n i) := by rfl

/-- Binary-expansion zero-frequency identity $f^*(b(0)) = |\Omega_f| / 2^n$. -/
theorem abstractFourier_binaryExpansion_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    abstractFourier f (binaryExpansionEquiv n ⟨0, Nat.two_pow_pos n⟩) =
      ((boolSupport f).card : ℚ) / (2 : ℚ) ^ n := by simp

end BinaryExpansion

section CharacterOrthogonality

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_zero_or_one x with rfl | rfl <;> simp

private lemma vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma vec_neg_eq {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  funext fun i ↦ CharTwo.neg_eq (x i)

private lemma vec_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  ext i; simp [sub_eq_add_neg, CharTwo.neg_eq]

private lemma vec_add_eq_zero_iff {n : ℕ} {x y : Fin n → ZMod 2} : x + y = 0 ↔ x = y :=
  ⟨fun h ↦ by simpa [add_assoc, vec_add_self] using congrArg (· + y) h,
    fun h ↦ h ▸ vec_add_self x⟩

/-- Character sum over $\mathbb{Z}_2^n$: $\sum_{x \in \mathbb{Z}_2^n} Q_w(x)$ equals $2^n$ if
$w = 0$ and $0$ otherwise. -/
theorem sum_groupChar {n : ℕ} (w : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, groupChar w x) = if w = 0 then (2 : ℚ) ^ n else 0 := by
  by_cases hw : w = 0
  · subst hw; simp [Fintype.card_fin]
  · simp only [hw, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hinv : ∑ x : Fin n → ZMod 2, groupChar w (x + e) =
        ∑ x : Fin n → ZMod 2, groupChar w x :=
      Finset.sum_bij (fun x _ ↦ x + e) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun y _ ↦ ⟨y + e, Finset.mem_univ _, by rw [add_assoc, vec_add_self, add_zero]⟩)
        (fun _ _ ↦ rfl)
    have hwi : w i = 1 := zmod2_ne_zero_iff_eq_one.mp hi
    have hsingle : groupChar w e = -1 := by simp [e, groupChar_def, hwi, ZMod.val_one]
    have hneg : ∀ x : Fin n → ZMod 2, groupChar w (x + e) = -groupChar w x := fun x ↦ by
      rw [groupChar_add_right, hsingle]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hinv
    linarith

/-- Character orthogonality on $\mathbb{Z}_2^n$:
$\sum_{x \in \mathbb{Z}_2^n} Q_u(x) Q_v(x) = 2^n \delta_{u, v}$. -/
theorem sum_groupChar_mul {n : ℕ} (u v : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, groupChar u x * groupChar v x) =
      if u = v then (2 : ℚ) ^ n else 0 := by
  simp_rw [← groupChar_add_left]
  rw [sum_groupChar]
  simp [vec_add_eq_zero_iff]

/-- Fourier expansion of a Boolean function in the character basis:
$\sum_{w \in \mathbb{Z}_2^n} f^*(w) Q_w(x) = f(x)$ over $\mathbb{Q}$. -/
theorem sum_abstractFourier_mul_groupChar {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ w : Fin n → ZMod 2, abstractFourier f w * groupChar w x) = ((f x).val : ℚ) := by
  have hsum : (∑ w : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2, groupChar w y * ((f y).val : ℚ)) * groupChar w x) =
      ((f x).val : ℚ) * (2 : ℚ) ^ n := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ y : Fin n → ZMod 2,
        (∑ w : Fin n → ZMod 2, groupChar w y * ((f y).val : ℚ) * groupChar w x) =
          ((f y).val : ℚ) * ∑ w : Fin n → ZMod 2, groupChar y w * groupChar x w := fun y ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [groupChar_comm w y, groupChar_comm w x]; ring
    simp_rw [hterm, sum_groupChar_mul, mul_ite, mul_zero]
    simp
  simp_rw [abstractFourier_def, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, mul_inv_cancel_right₀ (by positivity : (2 : ℚ) ^ n ≠ 0)]

/-- The $2^n \times 2^n$ Walsh–Hadamard matrix $H_n$ over $\mathbb{Q}$ with entries
$(H_n)_{u, v} = Q_u(v) = (-1)^{u \cdot v}$. -/
def hadamardMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℚ :=
  Matrix.of groupChar

lemma hadamardMatrix_def (n : ℕ) : hadamardMatrix n = Matrix.of groupChar := by rfl

@[simp, grind =]
lemma hadamardMatrix_apply {n : ℕ} (u v : Fin n → ZMod 2) :
    hadamardMatrix n u v = groupChar u v := by rfl

/-- Symmetry of the Walsh–Hadamard matrix $H_n^{\mathsf{T}} = H_n$. -/
@[simp]
theorem transpose_hadamardMatrix (n : ℕ) : (hadamardMatrix n)ᵀ = hadamardMatrix n := by
  ext u v; simp [groupChar_comm]

/-- Fundamental Hadamard identity $H_n^2 = 2^n I$. -/
theorem hadamardMatrix_mul_self (n : ℕ) :
    hadamardMatrix n * hadamardMatrix n = ((2 : ℚ) ^ n) • (1 : Matrix (Fin n → ZMod 2) _ ℚ) := by
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [hadamardMatrix_apply, groupChar_comm _ v]
  rw [sum_groupChar_mul]
  by_cases huv : u = v <;> simp [huv]

/-- Bundled invertible matrix unit for `hadamardMatrix n` over $\mathbb{Q}$ with explicit inverse
$2^{-n} H_n$. -/
def hadamardGL (n : ℕ) : Matrix.GeneralLinearGroup (Fin n → ZMod 2) ℚ where
  val := hadamardMatrix n
  inv := ((2 : ℚ) ^ n)⁻¹ • hadamardMatrix n
  val_inv := by
    rw [Matrix.mul_smul, hadamardMatrix_mul_self, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  inv_val := by
    rw [Matrix.smul_mul, hadamardMatrix_mul_self, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

@[simp]
lemma hadamardGL_val (n : ℕ) : (hadamardGL n).val = hadamardMatrix n := by rfl

lemma hadamardGL_inv_val (n : ℕ) :
    (hadamardGL n)⁻¹.val = ((2 : ℚ) ^ n)⁻¹ • hadamardMatrix n := by rfl

/-- Explicit inverse of the Walsh–Hadamard matrix $H_n^{-1} = 2^{-n} H_n$ over $\mathbb{Q}$. -/
@[simp]
theorem hadamardMatrix_inv (n : ℕ) :
    (hadamardMatrix n)⁻¹ = ((2 : ℚ) ^ n)⁻¹ • hadamardMatrix n := by
  rw [← hadamardGL_val, ← Matrix.coe_units_inv, hadamardGL_inv_val, hadamardGL_val]

/-- The Walsh–Hadamard matrix $H_n$ has invertible determinant over $\mathbb{Q}$. -/
theorem isUnit_det_hadamardMatrix (n : ℕ) : IsUnit (hadamardMatrix n).det :=
  (Matrix.isUnit_iff_isUnit_det (hadamardMatrix n)).mp (hadamardGL n).isUnit

end CharacterOrthogonality

section EigenvectorAndDiagonalization

/-- Every character $Q_w$ is nonzero on $\mathbb{Z}_2^n$ (since $Q_w(0) = 1$). -/
theorem groupChar_ne_zero {n : ℕ} (w : Fin n → ZMod 2) : groupChar w ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  simp at h0

/-- Every character $Q_w$ is an eigenvector of `boolCayleyMatrix ℚ f` with eigenvalue
$\lambda_w = \mathrm{cayleyEigenvalue}\;f\;w$. -/
theorem boolCayleyMatrix_mulVec_groupChar {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    boolCayleyMatrix ℚ f *ᵥ groupChar w = cayleyEigenvalue f w • groupChar w := by
  ext u
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, cayleyEigenvalue_def]
  have hval : ∀ v : Fin n → ZMod 2,
      boolCayleyMatrix ℚ f u v = ((f (u + v)).val : ℚ) := fun v ↦ by
    rw [boolCayleyMatrix_apply]
    rcases zmod2_zero_or_one (f (u + v)) with h | h <;> simp [h, ZMod.val_one]
  simp_rw [hval]
  have hbij : ∑ v : Fin n → ZMod 2, ((f (u + v)).val : ℚ) * groupChar w v =
      ∑ x : Fin n → ZMod 2, ((f x).val : ℚ) * groupChar w (u + x) :=
    Finset.sum_bij (fun v _ ↦ u + v) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun x _ ↦ ⟨u + x, Finset.mem_univ _, by rw [← add_assoc, vec_add_self, zero_add]⟩)
      (fun v _ ↦ by rw [← add_assoc, vec_add_self, zero_add])
  rw [hbij, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [groupChar_add_right]; ring

/-- Binary-expansion indexed eigenvector identity $A_f Q_{b(i)} = \lambda_{b(i)} Q_{b(i)}$ for
every $i \in \mathrm{Fin}(2^n)$. -/
theorem boolCayleyMatrix_mulVec_groupChar_binaryExpansion {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (i : Fin (2 ^ n)) :
    boolCayleyMatrix ℚ f *ᵥ groupChar (binaryExpansionEquiv n i) =
      cayleyEigenvalue f (binaryExpansionEquiv n i) • groupChar (binaryExpansionEquiv n i) :=
  boolCayleyMatrix_mulVec_groupChar f (binaryExpansionEquiv n i)

/-- Eigenvector identity for `(boolCayleyGraph f).adjMatrix ℚ` when $f(0) = 0$. -/
theorem adjMatrix_boolCayleyGraph_mulVec_groupChar {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) (w : Fin n → ZMod 2) :
    (boolCayleyGraph f).adjMatrix ℚ *ᵥ groupChar w = cayleyEigenvalue f w • groupChar w := by
  rw [adjMatrix_boolCayleyGraph_eq_boolCayleyMatrix ℚ hf0]
  exact boolCayleyMatrix_mulVec_groupChar f w

/-- Fourier scaling identity $\lambda_w = 2^n f^*(w)$. -/
theorem cayleyEigenvalue_eq_two_pow_mul_abstractFourier {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w = (2 : ℚ) ^ n * abstractFourier f w := by
  rw [abstractFourier_def, cayleyEigenvalue_def, mul_div_cancel₀ _ (by positivity)]

/-- Binary-expansion indexed Fourier scaling identity $\lambda_{b(i)} = 2^n f^*(b(i))$ for every
$i \in \mathrm{Fin}(2^n)$. -/
theorem cayleyEigenvalue_binaryExpansion_eq_two_pow_mul_abstractFourier {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (i : Fin (2 ^ n)) :
    cayleyEigenvalue f (binaryExpansionEquiv n i) =
      (2 : ℚ) ^ n * abstractFourier f (binaryExpansionEquiv n i) :=
  cayleyEigenvalue_eq_two_pow_mul_abstractFourier f (binaryExpansionEquiv n i)

/-- Matrix intertwining identity $A_f H_n = H_n \,\mathrm{diag}(\lambda)$. -/
theorem boolCayleyMatrix_mul_hadamardMatrix {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolCayleyMatrix ℚ f * hadamardMatrix n =
      hadamardMatrix n * Matrix.diagonal (cayleyEigenvalue f) := by
  ext u w
  rw [Matrix.mul_diagonal, hadamardMatrix_apply, groupChar_comm u w, Matrix.mul_apply]
  have heig := congrFun (boolCayleyMatrix_mulVec_groupChar f w) u
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] at heig
  simpa [hadamardMatrix_apply, groupChar_comm] using heig

/-- Exact similarity diagonalization $H_n^{-1} A_f H_n = \mathrm{diag}(\lambda)$. -/
theorem hadamard_conj_boolCayleyMatrix {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (hadamardGL n)⁻¹.val * boolCayleyMatrix ℚ f * (hadamardGL n).val =
      Matrix.diagonal (cayleyEigenvalue f) := by
  rw [Matrix.mul_assoc, hadamardGL_val, boolCayleyMatrix_mul_hadamardMatrix, ← Matrix.mul_assoc,
    ← hadamardGL_val]
  have hinv : (hadamardGL n)⁻¹.val * (hadamardGL n).val = 1 := (hadamardGL n).inv_val
  rw [hinv, Matrix.one_mul]

/-- Characteristic polynomial factorization of `boolCayleyMatrix ℚ f`:
$\chi_{A_f}(X) = \prod_{w \in \mathbb{Z}_2^n} (X - \lambda_w)$. -/
theorem charpoly_boolCayleyMatrix {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (boolCayleyMatrix ℚ f).charpoly =
      ∏ w : Fin n → ZMod 2, (Polynomial.X - Polynomial.C (cayleyEigenvalue f w)) := by
  have hdiag := congrArg Matrix.charpoly (hadamard_conj_boolCayleyMatrix f)
  rw [Matrix.charpoly_diagonal] at hdiag
  rw [← hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hunit : (hadamardGL n).val * (hadamardGL n)⁻¹.val = 1 := (hadamardGL n).val_inv
  rw [hunit, Matrix.one_mul]

end EigenvectorAndDiagonalization

section SpectralInvariantsAndComponents

/-- Support-sum formula $\lambda_w = \sum_{x \in \Omega_f} Q_w(x)$. -/
theorem cayleyEigenvalue_eq_sum_boolSupport {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w = ∑ x ∈ boolSupport f, groupChar w x := by
  rw [cayleyEigenvalue_def]
  have hterm : ∀ x : Fin n → ZMod 2,
      groupChar w x * ((f x).val : ℚ) =
        if x ∈ boolSupport f then groupChar w x else 0 := fun x ↦ by
    rcases zmod2_zero_or_one (f x) with h0 | h1
    · have hx : x ∉ boolSupport f := by simp [mem_boolSupport_iff, h0]
      simp [hx, h0]
    · have hx : x ∈ boolSupport f := by simp [mem_boolSupport_iff, h1]
      simp [hx, h1, ZMod.val_one]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Zero-frequency eigenvalue formula $\lambda_0 = |\Omega_f|$. -/
@[simp, grind =]
theorem cayleyEigenvalue_zero_eq_card {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    cayleyEigenvalue f 0 = ((boolSupport f).card : ℚ) := by
  simp [cayleyEigenvalue_eq_sum_boolSupport]

/-- Binary-expansion zero-index formula $\lambda_{b(0)} = 2^n f^*(b(0)) = |\Omega_f|$. -/
theorem cayleyEigenvalue_binaryExpansion_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    cayleyEigenvalue f (binaryExpansionEquiv n ⟨0, Nat.two_pow_pos n⟩) =
        (2 : ℚ) ^ n * abstractFourier f (binaryExpansionEquiv n ⟨0, Nat.two_pow_pos n⟩) ∧
      cayleyEigenvalue f (binaryExpansionEquiv n ⟨0, Nat.two_pow_pos n⟩) =
        ((boolSupport f).card : ℚ) :=
  ⟨cayleyEigenvalue_eq_two_pow_mul_abstractFourier f _, by simp⟩

private lemma groupChar_eq_one_or_neg_one {n : ℕ} (w x : Fin n → ZMod 2) :
    groupChar w x = 1 ∨ groupChar w x = -1 := by
  rw [groupChar_def]
  rcases zmod2_zero_or_one (dotProduct w x) with h0 | h1
  · left; simp [h0]
  · right; simp [h1, ZMod.val_one]

private lemma abs_groupChar {n : ℕ} (w x : Fin n → ZMod 2) : |groupChar w x| = 1 := by
  rcases groupChar_eq_one_or_neg_one w x with h | h <;> simp [h]

/-- Every spectral coefficient satisfies $|\lambda_w| \le \lambda_0$. -/
theorem abs_cayleyEigenvalue_le_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    |cayleyEigenvalue f w| ≤ cayleyEigenvalue f 0 := by
  rw [cayleyEigenvalue_eq_sum_boolSupport, cayleyEigenvalue_zero_eq_card]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_groupChar])

/-- Upper bound $\lambda_w \le \lambda_0$ for all $w \in \mathbb{Z}_2^n$. -/
theorem cayleyEigenvalue_le_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w ≤ cayleyEigenvalue f 0 :=
  (le_abs_self _).trans (abs_cayleyEigenvalue_le_zero f w)

/-- A frequency $w$ achieves $\lambda_w = \lambda_0$ if and only if $w \cdot x = 0$ for every
$x \in \Omega_f$. -/
theorem cayleyEigenvalue_eq_zero_freq_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w = cayleyEigenvalue f 0 ↔
      ∀ x ∈ boolSupport f, dotProduct w x = 0 := by
  rw [cayleyEigenvalue_eq_sum_boolSupport, cayleyEigenvalue_zero_eq_card]
  have hle : ∀ x ∈ boolSupport f, groupChar w x ≤ 1 := fun x _ ↦ by
    rcases groupChar_eq_one_or_neg_one w x with h | h <;> linarith
  have h1_iff : ∀ x : Fin n → ZMod 2, groupChar w x = 1 ↔ dotProduct w x = 0 := fun x ↦ by
    rw [groupChar_def]
    rcases zmod2_zero_or_one (dotProduct w x) with h0 | h1
    · simp [h0]
    · simp [h1, ZMod.val_one]; norm_num
  constructor
  · intro heq x hx
    have hdiff : ∑ y ∈ boolSupport f, ((1 : ℚ) - groupChar w y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, heq, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ sub_nonneg.mpr (hle y hy)).mp hdiff
    exact (h1_iff x).mp (sub_eq_zero.mp (hall x hx)).symm
  · intro hall
    exact (Finset.sum_congr rfl fun x hx ↦ (h1_iff x).mpr (hall x hx)).trans (by simp)

private def supportSpanRestriction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))) where
  toFun w :=
    { toFun := fun s ↦ dotProduct w s.1
      map_add' := fun s₁ s₂ ↦ dotProduct_add w s₁.1 s₂.1
      map_smul' := fun c s ↦ by simp [dotProduct_smul, smul_eq_mul] }
  map_add' w₁ w₂ := by ext s; exact add_dotProduct w₁ w₂ s.1
  map_smul' c w := by ext s; simp [smul_dotProduct, smul_eq_mul]

private lemma ker_supportSpanRestriction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    w ∈ LinearMap.ker (supportSpanRestriction f) ↔
      ∀ x ∈ boolSupport f, dotProduct w x = 0 := by
  let S := Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))
  let lw : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ dotProduct w x
      map_add' := fun x y ↦ dotProduct_add w x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
  rw [LinearMap.mem_ker]
  refine ⟨fun hw x hx ↦ ?_, fun hall ↦ ?_⟩
  · simpa [supportSpanRestriction] using LinearMap.congr_fun hw ⟨x, Submodule.subset_span hx⟩
  · have hle : S ≤ LinearMap.ker lw := Submodule.span_le.mpr fun x hx ↦ hall x hx
    ext ⟨s, hs⟩; exact hle hs

private lemma surjective_supportSpanRestriction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Function.Surjective (supportSpanRestriction f) := by
  intro φ
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (φ : _ →ₗ[ZMod 2] ZMod 2)
  obtain ⟨w, hw⟩ := (isLinearBoolFunc_iff_exists_dotProduct g).mp
    (isLinearBoolFunc_iff.mpr fun x y ↦ g.map_add x y)
  refine ⟨w, ?_⟩
  ext ⟨s, hs⟩
  simpa [supportSpanRestriction, hw s] using LinearMap.congr_fun hg ⟨s, hs⟩

/-- Multiplicity of the largest eigenvalue $\lambda_0 = |\Omega_f|$: there are exactly
$2^{n - \dim \langle \Omega_f \rangle}$ frequencies $w \in \mathbb{Z}_2^n$ with
$\lambda_w = \lambda_0$. -/
theorem card_cayleyEigenvalue_eq_zero_freq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun w ↦ cayleyEigenvalue f w = cayleyEigenvalue f 0).card =
      2 ^ (n - Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)))) := by
  classical
  have hfilter : (Finset.univ.filter fun w ↦ cayleyEigenvalue f w = cayleyEigenvalue f 0).card =
      Fintype.card (LinearMap.ker (supportSpanRestriction f)) := by
    rw [Fintype.card_subtype]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cayleyEigenvalue_eq_zero_freq_iff f w).trans (ker_supportSpanRestriction f w).symm
  rw [hfilter, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hrn := LinearMap.finrank_range_add_finrank_ker (supportSpanRestriction f)
  have hrange : LinearMap.range (supportSpanRestriction f) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_supportSpanRestriction f)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  congr 1; omega

private lemma rootMultiplicity_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (g : ι → ℚ) (μ : ℚ) :
    (∏ w ∈ s, (Polynomial.X - Polynomial.C (g w))).rootMultiplicity μ =
      (s.filter fun w ↦ g w = μ).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hne : (Polynomial.X - Polynomial.C (g a)) *
        (∏ w ∈ t, (Polynomial.X - Polynomial.C (g w))) ≠ 0 :=
      ((Polynomial.monic_X_sub_C (g a)).mul
        (Polynomial.monic_prod_of_monic t _ fun w _ ↦ Polynomial.monic_X_sub_C (g w))).ne_zero
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_X_sub_C, ih, Finset.filter_insert]
    by_cases hμ : μ = g a
    · subst hμ
      simp [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1), add_comm]
    · have hne' : g a ≠ μ := Ne.symm hμ
      simp [hμ, hne']

/-- Algebraic multiplicity of the largest eigenvalue $\lambda_0 = |\Omega_f|$ as a root of the
characteristic polynomial `(boolCayleyMatrix ℚ f).charpoly`: equals
$2^{n - \dim \langle \Omega_f \rangle}$. -/
theorem rootMultiplicity_cayleyEigenvalue_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ((boolCayleyMatrix ℚ f).charpoly).rootMultiplicity (cayleyEigenvalue f 0) =
      2 ^ (n - Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)))) := by
  rw [charpoly_boolCayleyMatrix, rootMultiplicity_prod_X_sub_C,
    card_cayleyEigenvalue_eq_zero_freq]

/-- Reachability in `boolCayleyGraph f` coincides with congruence modulo
$\langle \Omega_f \rangle \le \mathbb{Z}_2^n$. -/
theorem boolCayleyGraph_reachable_iff_sub_mem_span {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    (boolCayleyGraph f).Reachable u v ↔
      u - v ∈ Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)) := by
  let S := Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rw [sub_self]; exact S.zero_mem
    | @cons a b c hadj _ ih =>
      have hab : a + b ∈ S :=
        Submodule.subset_span (mem_boolSupport_iff.mpr ((boolCayleyGraph_adj f a b).mp hadj).2)
      have heq : a - c = (a + b) + (b - c) := by
        rw [vec_sub_eq_add, vec_sub_eq_add, add_assoc a b (b + c), ← add_assoc b b c,
          vec_add_self, zero_add]
      exact heq ▸ S.add_mem hab ih
  · intro hmem
    let R : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {d | ∀ x : Fin n → ZMod 2, (boolCayleyGraph f).Reachable x (x + d)}
        zero_mem' := fun x ↦ by simp
        add_mem' := fun {d₁ d₂} hd₁ hd₂ x ↦ by
          rw [← add_assoc]; exact (hd₁ x).trans (hd₂ (x + d₁))
        smul_mem' := fun c d hd x ↦ by
          rcases zmod2_zero_or_one c with rfl | rfl
          · simp
          · simpa using hd x }
    have hle : S ≤ R := Submodule.span_le.mpr fun d hd x ↦ by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · refine SimpleGraph.Adj.reachable ((boolCayleyGraph_adj f x (x + d)).mpr ⟨?_, ?_⟩)
        · intro hxeq
          exact hd0 (add_left_cancel (by rw [add_zero]; exact hxeq.symm))
        · rw [← add_assoc, vec_add_self, zero_add]
          exact mem_boolSupport_iff.mp hd
    have huv : v = u + (u - v) := by rw [vec_sub_eq_add, ← add_assoc, vec_add_self, zero_add]
    exact huv ▸ hle hmem u

/-- Explicit bijection between connected components of `boolCayleyGraph f` and cosets in
$\mathbb{Z}_2^n / \langle \Omega_f \rangle$. -/
noncomputable def connectedComponentEquivQuotient {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (boolCayleyGraph f).ConnectedComponent ≃
      ((Fin n → ZMod 2) ⧸ Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))) :=
  let S := Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))
  { toFun := SimpleGraph.ConnectedComponent.lift (fun u ↦ Submodule.Quotient.mk (p := S) u)
      fun u v p _ ↦ (Submodule.Quotient.eq S).mpr
        ((boolCayleyGraph_reachable_iff_sub_mem_span f u v).mp p.reachable)
    invFun := Quotient.lift (fun u ↦ (boolCayleyGraph f).connectedComponentMk u)
      fun u v hrel ↦ SimpleGraph.ConnectedComponent.eq.mpr
        ((boolCayleyGraph_reachable_iff_sub_mem_span f u v).mpr
          (by simpa [vec_sub_eq_add, vec_neg_eq, add_comm] using
            (Submodule.quotientRel_def S).mp hrel))
    left_inv := fun c ↦ by induction c using SimpleGraph.ConnectedComponent.ind with | h _ => rfl
    right_inv := fun q ↦ by induction q using Quotient.ind with | _ _ => rfl }

/-- Connected components of `boolCayleyGraph f` form a finite type via
`connectedComponentEquivQuotient`. -/
noncomputable instance instFintypeBoolCayleyGraphConnectedComponent {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    Fintype (boolCayleyGraph f).ConnectedComponent := by
  classical
  exact Fintype.ofEquiv _ (connectedComponentEquivQuotient f).symm

/-- The number of connected components of `boolCayleyGraph f` equals
$2^{n - \dim \langle \Omega_f \rangle}$. -/
theorem card_connectedComponent_boolCayleyGraph {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Fintype.card (boolCayleyGraph f).ConnectedComponent =
      2 ^ (n - Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)))) := by
  classical
  let S := Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2))
  rw [Fintype.card_congr (connectedComponentEquivQuotient f),
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hfr := Submodule.finrank_quotient_add_finrank S
  rw [Module.finrank_fin_fun] at hfr
  dsimp only [S] at hfr
  congr 1; omega

/-- On $\mathbb{Z}_2^1$, the function $f = \mathbf{1}_{\{1\}}$ has vertex set of size
$2^1 = 2 \neq 1 = 2^{1 - \dim \langle \Omega_f \rangle}$, whereas the number of connected
components of `boolCayleyGraph f` equals $2^{1 - \dim \langle \Omega_f \rangle} = 1$. -/
theorem boolCayleyGraph_card_verts_ne_coset_count_fin1 :
    let f : (Fin 1 → ZMod 2) → ZMod 2 := fun x ↦ x 0
    Fintype.card (Fin 1 → ZMod 2) ≠
        2 ^ (1 - Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (boolSupport f : Set (Fin 1 → ZMod 2)))) ∧
      Fintype.card (boolCayleyGraph f).ConnectedComponent =
        2 ^ (1 - Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (boolSupport f : Set (Fin 1 → ZMod 2)))) := by
  intro f
  refine ⟨?_, card_connectedComponent_boolCayleyGraph f⟩
  have htop : Submodule.span (ZMod 2) (boolSupport f : Set (Fin 1 → ZMod 2)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = v 0 • (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by ext i; fin_cases i; simp
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [f, mem_boolSupport_iff]))
  rw [htop, finrank_top, Module.finrank_fin_fun]
  decide

/-- The rank of `boolCayleyMatrix ℚ f` equals the number of nonzero spectral coefficients
$\lambda_w$. -/
theorem rank_boolCayleyMatrix_eq_card_ne_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (boolCayleyMatrix ℚ f).rank =
      (Finset.univ.filter fun w ↦ cayleyEigenvalue f w ≠ 0).card := by
  have hdet_inv : IsUnit ((hadamardGL n)⁻¹.val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hadamardGL n)⁻¹.isUnit
  have hdet : IsUnit ((hadamardGL n).val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hadamardGL n).isUnit
  have hconj := congrArg Matrix.rank (hadamard_conj_boolCayleyMatrix f)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet] at hconj
  have hleft : (((hadamardGL n)⁻¹.val) * boolCayleyMatrix ℚ f).rank =
      (boolCayleyMatrix ℚ f).rank := by
    rw [← Matrix.rank_transpose, Matrix.transpose_mul,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by simpa [Matrix.det_transpose] using hdet_inv),
      Matrix.rank_transpose]
  rw [hleft, Matrix.rank_diagonal, Fintype.card_subtype] at hconj
  exact hconj

/-- The rank of `boolCayleyMatrix ℚ f` equals the number of nonzero Abstract Fourier coefficients
$f^*(w)$. -/
theorem rank_boolCayleyMatrix_eq_card_abstractFourier_ne_zero {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    (boolCayleyMatrix ℚ f).rank =
      (Finset.univ.filter fun w ↦ abstractFourier f w ≠ 0).card := by
  rw [rank_boolCayleyMatrix_eq_card_ne_zero]
  congr 1; ext w
  simp [cayleyEigenvalue_eq_two_pow_mul_abstractFourier, show (2 : ℚ) ^ n ≠ 0 by positivity]

/-- Rank of `(boolCayleyGraph f).adjMatrix ℚ` when $f(0) = 0$. -/
theorem rank_adjMatrix_boolCayleyGraph_eq_card_ne_zero {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) :
    ((boolCayleyGraph f).adjMatrix ℚ).rank =
      (Finset.univ.filter fun w ↦ cayleyEigenvalue f w ≠ 0).card := by
  rw [adjMatrix_boolCayleyGraph_eq_boolCayleyMatrix ℚ hf0]
  exact rank_boolCayleyMatrix_eq_card_ne_zero f

private lemma cayleyEigenvalue_eq_neg_zero_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    cayleyEigenvalue f w = -cayleyEigenvalue f 0 ↔
      ∀ x ∈ boolSupport f, groupChar w x = -1 := by
  rw [cayleyEigenvalue_eq_sum_boolSupport, cayleyEigenvalue_zero_eq_card]
  have hge : ∀ x ∈ boolSupport f, -1 ≤ groupChar w x := fun x _ ↦ by
    rcases groupChar_eq_one_or_neg_one w x with h | h <;> linarith
  constructor
  · intro heq x hx
    have hsum : ∑ y ∈ boolSupport f, (groupChar w y + 1) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, heq, neg_add_cancel]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      fun y hy ↦ by linarith [hge y hy]).mp hsum
    linarith [hall x hx]
  · intro hall
    exact (Finset.sum_congr rfl hall).trans (by simp)

/-- A Boolean function $f$ has a spectral coefficient equal to $-\lambda_0$ if and only if its
Walsh spectrum is symmetric with respect to $0$. -/
theorem exists_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    (∃ w : Fin n → ZMod 2, cayleyEigenvalue f w = -cayleyEigenvalue f 0) ↔
      ∀ q ∈ walshSpectrum f, -q ∈ walshSpectrum f := by
  simp only [mem_walshSpectrum_iff]
  constructor
  · rintro ⟨w, hw⟩ q ⟨u, rfl⟩
    have hall := (cayleyEigenvalue_eq_neg_zero_iff f w).mp hw
    refine ⟨u + w, ?_⟩
    have hneg_eig : cayleyEigenvalue f (u + w) = -cayleyEigenvalue f u := by
      rw [cayleyEigenvalue_eq_sum_boolSupport, cayleyEigenvalue_eq_sum_boolSupport,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [groupChar_add_left, hall x hx, mul_neg_one]
    have hpow : (2 : ℚ) ^ n ≠ 0 := by positivity
    rw [cayleyEigenvalue_eq_two_pow_mul_abstractFourier,
      cayleyEigenvalue_eq_two_pow_mul_abstractFourier] at hneg_eig
    exact mul_left_cancel₀ hpow (by linarith)
  · intro hsymm
    obtain ⟨w, hw⟩ := hsymm (abstractFourier f 0) ⟨0, rfl⟩
    exact ⟨w, by rw [cayleyEigenvalue_eq_two_pow_mul_abstractFourier,
      cayleyEigenvalue_eq_two_pow_mul_abstractFourier, hw, mul_neg]⟩

/-- The Boolean Cayley graph `boolCayleyGraph f` is connected if and only if its support
$\Omega_f$ spans $\mathbb{Z}_2^n$. -/
theorem boolCayleyGraph_connected_iff_span_eq_top {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (boolCayleyGraph f).Connected ↔
      Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)) = ⊤ := by
  constructor
  · intro hconn
    rw [eq_top_iff]; intro v _
    simpa using (boolCayleyGraph_reachable_iff_sub_mem_span f v 0).mp (hconn v 0)
  · intro htop
    exact ⟨fun u v ↦ (boolCayleyGraph_reachable_iff_sub_mem_span f u v).mpr (htop ▸ trivial)⟩

/-- When $n \ge 1$ and `boolCayleyGraph f` is connected, the largest spectral coefficient
$\lambda_0 = |\Omega_f|$ is strictly positive. -/
theorem pos_cayleyEigenvalue_zero_of_connected {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hn : 1 ≤ n) (hconn : (boolCayleyGraph f).Connected) :
    0 < cayleyEigenvalue f 0 := by
  have hspan_top := (boolCayleyGraph_connected_iff_span_eq_top f).mp hconn
  rw [cayleyEigenvalue_zero_eq_card]
  have hne : (boolSupport f).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hbot : Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)) = ⊥ := by
      simp [hempty]
    rw [hspan_top] at hbot
    have h01 : (Pi.single ⟨0, hn⟩ (1 : ZMod 2)) ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      hbot ▸ trivial
    rw [Submodule.mem_bot] at h01
    have h10 := congrFun h01 ⟨0, hn⟩
    simp at h10
  exact_mod_cast hne.card_pos

/-- When `boolCayleyGraph f` is connected, $f$ has a unique spectral coefficient equal to
$-\lambda_0$ if and only if its Walsh spectrum is symmetric with respect to $0$. -/
theorem existsUnique_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hconn : (boolCayleyGraph f).Connected) :
    (∃! w : Fin n → ZMod 2, cayleyEigenvalue f w = -cayleyEigenvalue f 0) ↔
      ∀ q ∈ walshSpectrum f, -q ∈ walshSpectrum f := by
  have hspan_top := (boolCayleyGraph_connected_iff_span_eq_top f).mp hconn
  rw [← exists_cayleyEigenvalue_eq_neg_zero_iff_walshSpectrum_symm]
  refine ⟨fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw, fun w' hw' ↦ ?_⟩⟩
  have hall_w := (cayleyEigenvalue_eq_neg_zero_iff f w).mp hw
  have hall_w' := (cayleyEigenvalue_eq_neg_zero_iff f w').mp hw'
  have horth : ∀ x ∈ boolSupport f, dotProduct (w' + w) x = 0 := fun x hx ↦ by
    have hmul : groupChar (w' + w) x = 1 := by
      rw [groupChar_add_left, hall_w' x hx, hall_w x hx]; norm_num
    rw [groupChar_def] at hmul
    rcases zmod2_zero_or_one (dotProduct (w' + w) x) with h0 | h1
    · exact h0
    · exfalso; rw [h1, ZMod.val_one] at hmul; norm_num at hmul
  have hker : w' + w ∈ LinearMap.ker (supportSpanRestriction f) :=
    (ker_supportSpanRestriction f (w' + w)).mpr horth
  rw [LinearMap.mem_ker] at hker
  ext i
  have hi_mem : Pi.single i (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) (boolSupport f : Set (Fin n → ZMod 2)) := hspan_top ▸ trivial
  have hdot : dotProduct (w' + w) (Pi.single i 1) = 0 :=
    LinearMap.congr_fun hker ⟨Pi.single i 1, hi_mem⟩
  simp only [dotProduct_single, mul_one, Pi.add_apply] at hdot
  simpa [add_assoc, CharTwo.add_self_eq_zero] using congrArg (· + w i) hdot

end SpectralInvariantsAndComponents

end Papers.arxiv_2212_11325
