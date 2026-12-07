module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Symmetric Polynomials and Their Distinguished Zeros

This module formalizes the foundational definitions and results of Section 2 (first half) of
Mrinmoy Datta and Trygve Johnsen, *Codes from symmetric polynomials* (`arXiv:2201.01930v3`):

1. Arrangement counts $\mathcal{P}(n, r) = n(n - 1)\cdots(n - r + 1)$ (`arrangements`) and their
   combinatorial identities.
2. The $(m + 1)$-dimensional $k$-linear subspace $\Sigma_m \subseteq k[x_1, \dots, x_m]$ spanned
   by the elementary symmetric polynomials $\sigma_m^0, \dots, \sigma_m^m$ (`sigmaPoly`,
   `sigmaSubspace`), its permutation invariance, coordinate injectivity, basis (`esymmBasis`),
   and dimension $\dim_k \Sigma_m = m + 1$ (`finrank_sigmaSubspace`).
3. Distinguished affine points $\mathbb{A}_D(k)^m$ (`DistinguishedPoint`), distinguished points on
   finite grids $S^m$ (`gridDistinguishedPoints`), distinguished zero sets $Z_{S, D}(f)$ and
   $Z_{k, D}(f)$ (`distinguishedZeros`, `fieldDistinguishedZeros`), and the divisibility
   $m! \mid |Z_{S, D}(f)|$ for all $f \in \Sigma_m$ (`factorial_dvd_card_distinguishedZeros`).
4. The last-variable decomposition $f = f_1 + x_m f_2$ (`sigmaFirstPart`, `sigmaSecondPart`,
   `eval_snoc_sigmaPoly`), the Type I / Type II classification (`factoredTypeIPoly`,
   `IsTypeIPoly`, `IsTypeIIPoly`), and the exact distinguished zero count of factored Type I
   polynomials (`card_distinguishedZeros_factoredTypeIPoly`).
5. The sharp upper bound on $|Z_{S, D}(f)|$ for nonzero $f \in \Sigma_m$, the secondary upper
   bound for polynomials not of factored Type I form with root in $S$, the equality
   characterizations on grids $S^m$ and over finite fields, and concrete counterexamples over
   $\mathbb{F}_3$ documenting boundary conditions.

## Main declarations

* `Papers.arxiv_2201_01930.arrangements`: number of arrangements $\mathcal{P}(n, r)$ of $r$
  objects chosen from $n$ distinct objects.
* `Papers.arxiv_2201_01930.sigmaPoly`: linear combination
  $f = \sum_{i=0}^m a_i \sigma_m^i \in k[x_1, \dots, x_m]$ of elementary symmetric polynomials.
* `Papers.arxiv_2201_01930.sigmaSubspace`: the $k$-submodule $\Sigma_m$ spanned by
  $\sigma_m^0, \dots, \sigma_m^m$.
* `Papers.arxiv_2201_01930.esymmBasis`, `Papers.arxiv_2201_01930.finrank_sigmaSubspace`:
  basis of $\Sigma_m$ and $\dim_k \Sigma_m = m + 1$.
* `Papers.arxiv_2201_01930.DistinguishedPoint`,
  `Papers.arxiv_2201_01930.gridDistinguishedPoints`: distinguished points with pairwise distinct
  coordinates.
* `Papers.arxiv_2201_01930.distinguishedZeros`,
  `Papers.arxiv_2201_01930.fieldDistinguishedZeros`: distinguished zero sets $Z_{S, D}(f)$ and
  $Z_{k, D}(f)$.
* `Papers.arxiv_2201_01930.factorial_dvd_card_distinguishedZeros`: $m! \mid |Z_{S, D}(f)|$ for
  every $f \in \Sigma_m$.
* `Papers.arxiv_2201_01930.sigmaFirstPart`, `Papers.arxiv_2201_01930.sigmaSecondPart`,
  `Papers.arxiv_2201_01930.eval_snoc_sigmaPoly`: decomposition $f = f_1 + x_m f_2$.
* `Papers.arxiv_2201_01930.factoredTypeIPoly`, `Papers.arxiv_2201_01930.IsTypeIPoly`,
  `Papers.arxiv_2201_01930.IsTypeIIPoly`: Type I and Type II symmetric polynomials.
* `Papers.arxiv_2201_01930.card_distinguishedZeros_le`,
  `Papers.arxiv_2201_01930.card_distinguishedZeros_le_of_not_factoredTypeIPoly`,
  `Papers.arxiv_2201_01930.card_distinguishedZeros_eq_iff`: sharp bounds and equality
  characterization for $|Z_{S, D}(f)|$.
* `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_le`,
  `Papers.arxiv_2201_01930.card_fieldDistinguishedZeros_eq_iff`: full-field specialization.

## Source correspondence

* `main.tex`, Section 2 (, lines 178–295):
  - Arrangement counts $\mathcal{P}(n, r)$ (lines 188–195): `arrangements`,
    `arrangements_eq_choose_mul_factorial`.
  - Space $\Sigma_m$ and equation `\eqref{eff}` (lines 179–183, 197–199): `sigmaPoly`,
    `sigmaSubspace`, `esymmBasis`, `finrank_sigmaSubspace`.
  - Distinguished points $\mathbb{A}_D(k)^m$ and zero sets $Z_{S, D}(f)$, $Z_{k, D}(f)$
    (lines 184–186, 196, 294): `DistinguishedPoint`, `gridDistinguishedPoints`,
    `card_gridDistinguishedPoints`, `card_distinguishedPoint`, `distinguishedZeros`,
    `fieldDistinguishedZeros`, `factorial_dvd_card_distinguishedZeros`.
  - Decomposition `\eqref{down}`, `\eqref{onev}` and Type I / Type II classification
    (lines 200–221, 252–260): `sigmaFirstPart`, `sigmaSecondPart`, `eval_snoc_sigmaPoly`,
    `factoredTypeIPoly`, `IsTypeIPoly`, `IsTypeIIPoly`,
    `eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly`, `card_distinguishedZeros_factoredTypeIPoly`.
  - Theorem 2.1 (, `\eqref{bound}`, `\eqref{bound2}`, lines 234–276):
    `card_distinguishedZeros_le`, `card_distinguishedZeros_le_of_not_factoredTypeIPoly`,
    `card_distinguishedZeros_eq_iff`.
  - Corollary 2.2 (, lines 280–282): `card_fieldDistinguishedZeros_le`,
    `card_fieldDistinguishedZeros_eq_iff`.

## Formalization Notes

* In Theorem 2.1, the "only if" direction of the equality characterization
  $|Z_{S, D}(f)| = m \mathcal{P}(|S| - 1, m - 1)$ requires $|S| > m$ when $m \ge 2$: when
  $|S| = m \ge 2$, the secondary bound `\eqref{bound2}` coincides with `\eqref{bound}` because
  $(|S| - m) \mathcal{P}(|S| - 2, m - 2) = 0$, allowing non-Type-I polynomials to vanish on all
  $m!$ distinguished points of $S^m$ (`counterexample_basic_eq_when_card_eq_m`). Also, a nonzero
  constant $c \neq 0$ is explicitly required in $f = c \prod_{i=1}^m (x_i - b)$.
* In Section 2 (, lines 213–218) and Corollary 2.2, defining Type I
  broadly as linear dependence of $f_1$ and $f_2$ includes nonzero constant polynomials ($a_m = 0$,
  $a_0 \neq 0$), which have $0$ distinguished zeros rather than $m \mathcal{P}(q - 1, m - 1)$
  (`counterexample_cor1_nonzero_constant`). Also, as in Theorem 2.1, equality in Corollary 2.2
  when $m = q \ge 2$ can be attained by polynomials that are not of Type I (even Type II), such as
  $1 + x_1 + x_2 \in \Sigma_2(\mathbb{F}_2)$ (`counterexample_cor1_when_card_eq_m`). `IsTypeIPoly`
  formalizes the nonconstant factored Type I condition ($a_m \neq 0$), and
  `card_fieldDistinguishedZeros_eq_iff` includes the strict inequality $m < q$ needed when
  $m \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

/-! ### 1. Arrangement counts $\mathcal{P}(n, r)$ -/

/-- The number of arrangements $\mathcal{P}(n, r) = n(n - 1)\cdots(n - r + 1)$ of $r$ objects
taken from $n$ distinct objects. -/
def arrangements (n r : ℕ) : ℕ :=
  n.descFactorial r

/-- Definitional unfolding of `arrangements` as `Nat.descFactorial`. -/
theorem arrangements_def (n r : ℕ) : arrangements n r = n.descFactorial r :=
  rfl

/-- The arrangement count $\mathcal{P}(n, r)$ equals $\binom{n}{r} r!$. -/
theorem arrangements_eq_choose_mul_factorial (n r : ℕ) :
    arrangements n r = n.choose r * r.factorial := by
  rw [arrangements_def, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

@[simp, grind =]
theorem arrangements_zero (n : ℕ) : arrangements n 0 = 1 :=
  Nat.descFactorial_zero n

@[simp, grind =]
theorem arrangements_one (n : ℕ) : arrangements n 1 = n :=
  Nat.descFactorial_one n

/-- When $n < r$, there are zero arrangements of $r$ objects from $n$ distinct objects. -/
theorem arrangements_eq_zero_of_lt {n r : ℕ} (h : n < r) : arrangements n r = 0 :=
  Nat.descFactorial_eq_zero_iff_lt.mpr h

/-- The number of arrangements of $n$ objects from $n$ distinct objects is $n!$. -/
theorem arrangements_self (n : ℕ) : arrangements n n = n.factorial :=
  Nat.descFactorial_self n

/-- Recursive step $\mathcal{P}(n + 1, r + 1) = (n + 1) \mathcal{P}(n, r)$. -/
theorem arrangements_succ (n r : ℕ) :
    arrangements (n + 1) (r + 1) = (n + 1) * arrangements n r :=
  Nat.succ_descFactorial_succ n r

/-- Identity $n \mathcal{P}(n - 1, r - 1) = \mathcal{P}(n, r)$ for $1 \le n$ and $1 \le r$. -/
theorem mul_arrangements_sub_one {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    n * arrangements (n - 1) (r - 1) = arrangements n r := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using (arrangements_succ n' r').symm

/-- When $r \le n$, the arrangement count $\mathcal{P}(n, r)$ is strictly positive. -/
theorem arrangements_pos {n r : ℕ} (h : r ≤ n) : 0 < arrangements n r :=
  Nat.descFactorial_pos.mpr h

/-- Combinatorial identity $s (m - 1) \mathcal{P}(s - 2, m - 2) =
m \mathcal{P}(s - 1, m - 1) - (s - m) \mathcal{P}(s - 2, m - 2)$ for $2 \le m \le s$. -/
theorem mul_sub_one_mul_arrangements_sub_two {s m : ℕ} (hm : 2 ≤ m) (hS : m ≤ s) :
    s * (m - 1) * arrangements (s - 2) (m - 2) =
      m * arrangements (s - 1) (m - 1) - (s - m) * arrangements (s - 2) (m - 2) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = m' + 2 + d := ⟨s - (m' + 2), by omega⟩
  have harr : (m' + 1 + d) * arrangements (m' + d) m' = arrangements (m' + 1 + d) (m' + 1) := by
    simpa [Nat.add_right_comm, Nat.add_assoc] using (arrangements_succ (m' + d) m').symm
  have h1 : m' + 2 - 1 = m' + 1 := rfl
  have h2 : m' + 2 - 2 = m' := rfl
  have h3 : m' + 2 + d - 2 = m' + d := by omega
  have h4 : m' + 2 + d - 1 = m' + 1 + d := by omega
  have h5 : m' + 2 + d - (m' + 2) = d := by omega
  rw [h1, h2, h3, h4, h5, ← harr]
  apply Nat.eq_sub_of_add_eq
  ring

/-! ### 2. Elementary symmetric polynomial space $\Sigma_m$ -/

section SigmaSubspace

variable {k : Type*} [CommSemiring k] {m : ℕ}

/-- The $k$-linear combination $\sum_{i=0}^m a_i \sigma_m^i \in k[x_1, \dots, x_m]$ of the
elementary symmetric polynomials in $m$ variables with coefficients
$a : \mathrm{Fin}(m + 1) \to k$. -/
noncomputable def sigmaPoly (a : Fin (m + 1) → k) : MvPolynomial (Fin m) k :=
  ∑ i : Fin (m + 1), MvPolynomial.C (a i) * MvPolynomial.esymm (Fin m) k i.val

/-- Definitional unfolding of `sigmaPoly`. -/
theorem sigmaPoly_def (a : Fin (m + 1) → k) :
    sigmaPoly a =
      ∑ i : Fin (m + 1), MvPolynomial.C (a i) * MvPolynomial.esymm (Fin m) k i.val :=
  rfl

@[simp, grind =]
theorem sigmaPoly_zero : sigmaPoly (0 : Fin (m + 1) → k) = 0 := by
  simp [sigmaPoly]

theorem sigmaPoly_add (a b : Fin (m + 1) → k) :
    sigmaPoly (a + b) = sigmaPoly a + sigmaPoly b := by
  simp [sigmaPoly, add_mul, Finset.sum_add_distrib]

theorem sigmaPoly_smul (c : k) (a : Fin (m + 1) → k) :
    sigmaPoly (c • a) = c • sigmaPoly a := by
  simp [sigmaPoly, MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

variable (k m) in
/-- The $k$-linear subspace $\Sigma_m \subseteq k[x_1, \dots, x_m]$ generated by the elementary
symmetric polynomials $\sigma_m^0, \dots, \sigma_m^m$. -/
noncomputable def sigmaSubspace : Submodule k (MvPolynomial (Fin m) k) :=
  Submodule.span k (Set.range fun i : Fin (m + 1) ↦ MvPolynomial.esymm (Fin m) k i.val)

variable (k m) in
/-- Definitional unfolding of `sigmaSubspace`. -/
theorem sigmaSubspace_def :
    sigmaSubspace k m =
      Submodule.span k (Set.range fun i : Fin (m + 1) ↦ MvPolynomial.esymm (Fin m) k i.val) :=
  rfl

/-- Each elementary symmetric polynomial $\sigma_m^i$ ($0 \le i \le m$) lies in $\Sigma_m$. -/
theorem esymm_mem_sigmaSubspace (i : Fin (m + 1)) :
    MvPolynomial.esymm (Fin m) k i.val ∈ sigmaSubspace k m :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Every linear combination `sigmaPoly a` lies in $\Sigma_m$. -/
theorem sigmaPoly_mem_sigmaSubspace (a : Fin (m + 1) → k) :
    sigmaPoly a ∈ sigmaSubspace k m := by
  unfold sigmaPoly
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ (a i) (esymm_mem_sigmaSubspace i)

/-- A multivariate polynomial lies in $\Sigma_m$ if and only if it is of the form `sigmaPoly a`
for some coefficient tuple $a : \mathrm{Fin}(m + 1) \to k$. -/
theorem mem_sigmaSubspace_iff {f : MvPolynomial (Fin m) k} :
    f ∈ sigmaSubspace k m ↔ ∃ a : Fin (m + 1) → k, f = sigmaPoly a := by
  rw [sigmaSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · rw [← ha, sigmaPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
  · rw [ha, sigmaPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]

/-- Every polynomial in $\Sigma_m$ is symmetric under all variable permutations. -/
theorem isSymmetric_of_mem_sigmaSubspace {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) : MvPolynomial.IsSymmetric f := by
  have hle : sigmaSubspace k m ≤ (MvPolynomial.symmetricSubalgebra (Fin m) k).toSubmodule := by
    rw [sigmaSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact MvPolynomial.esymm_isSymmetric (Fin m) k i.val
  exact hle hf

/-- Evaluating a polynomial $f \in \Sigma_m$ at a permuted tuple $x \circ \sigma$ yields the same
value as evaluating at $x$. -/
theorem eval_perm_of_mem_sigmaSubspace {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) (σ : Equiv.Perm (Fin m)) (x : Fin m → k) :
    MvPolynomial.eval (x ∘ σ) f = MvPolynomial.eval x f := by
  have hsymm := isSymmetric_of_mem_sigmaSubspace hf σ
  calc
    MvPolynomial.eval (x ∘ σ) f = MvPolynomial.eval x (MvPolynomial.rename σ f) :=
      (MvPolynomial.eval_rename σ x f).symm
    _ = MvPolynomial.eval x f := by rw [hsymm]

/-- Witness subset $\{0, \dots, i - 1\} \subseteq \mathrm{Fin}\ m$ of cardinality $i$ for
$i : \mathrm{Fin}(m + 1)$. -/
private def initialFinset (i : Fin (m + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ j.val < i.val

private theorem card_initialFinset (i : Fin (m + 1)) :
    (initialFinset i).card = i.val := by
  have hmap : initialFinset i =
      Finset.map ⟨fun j : Fin i.val ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩,
        fun a b h ↦ Fin.ext (Fin.mk.injEq .. ▸ h)⟩ Finset.univ := by
    ext j
    simp only [initialFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem sum_single_one_apply (t : Finset (Fin m)) (j : Fin m) :
    (∑ l ∈ t, Finsupp.single l (1 : ℕ)) j = if j ∈ t then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem sum_single_one_injective :
    Function.Injective (fun t : Finset (Fin m) ↦ ∑ l ∈ t, Finsupp.single l (1 : ℕ)) := by
  intro t₁ t₂ h
  ext j
  have hj := DFunLike.congr_fun h j
  rw [sum_single_one_apply, sum_single_one_apply] at hj
  by_cases h1 : j ∈ t₁ <;> by_cases h2 : j ∈ t₂ <;> simp_all

private theorem coeff_initialFinset_esymm (i i' : Fin (m + 1)) :
    (MvPolynomial.esymm (Fin m) k i'.val).coeff (∑ l ∈ initialFinset i, Finsupp.single l 1) =
      if i' = i then 1 else 0 := by
  rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hi : i' = i
  · subst hi
    rw [Finset.sum_eq_single (initialFinset i')]
    · simp
    · intro t _ hne
      rw [ite_eq_right_iff.mpr fun h ↦ (hne (sum_single_one_injective h)).elim]
    · intro hnotmem
      exfalso
      apply hnotmem
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_initialFinset i'⟩
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [ite_eq_right_iff]
      intro hEq
      have htEq := sum_single_one_injective hEq
      have hcard : t.card = i.val := htEq ▸ card_initialFinset i
      exact (hi (Fin.ext (ht.2.symm.trans hcard))).elim

private theorem coeff_initialFinset_sigmaPoly (a : Fin (m + 1) → k) (i : Fin (m + 1)) :
    (sigmaPoly a).coeff (∑ l ∈ initialFinset i, Finsupp.single l 1) = a i := by
  rw [sigmaPoly_def, MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_C_mul, coeff_initialFinset_esymm]

variable (k m) in
/-- The linear combination map `sigmaPoly` is injective. -/
theorem sigmaPoly_injective [Nontrivial k] :
    Function.Injective (sigmaPoly (k := k) (m := m)) := by
  have _ : (0 : k) ≠ 1 := zero_ne_one
  intro a b h
  ext i
  rw [← coeff_initialFinset_sigmaPoly a i, ← coeff_initialFinset_sigmaPoly b i, h]

@[simp, grind =]
theorem sigmaPoly_eq_zero_iff [Nontrivial k] {a : Fin (m + 1) → k} :
    sigmaPoly a = 0 ↔ a = 0 :=
  ⟨fun h ↦ sigmaPoly_injective k m (h.trans sigmaPoly_zero.symm), fun h ↦ h ▸ sigmaPoly_zero⟩

end SigmaSubspace

section SigmaBasis

variable (k : Type*) [Field k] (m : ℕ)

/-- The elementary symmetric polynomials $\sigma_m^0, \dots, \sigma_m^m$ are linearly independent
over a field $k$. -/
theorem linearIndependent_esymm :
    LinearIndependent k (fun i : Fin (m + 1) ↦ MvPolynomial.esymm (Fin m) k i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsigma : sigmaPoly a = 0 := by
    rw [sigmaPoly_def, ← ha]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
  exact congr_fun (sigmaPoly_eq_zero_iff.mp hsigma)

/-- The canonical $k$-basis $(\sigma_m^0, \dots, \sigma_m^m)$ of $\Sigma_m$. -/
noncomputable def esymmBasis : Module.Basis (Fin (m + 1)) k (sigmaSubspace k m) :=
  Module.Basis.span (linearIndependent_esymm k m)

@[simp, grind =]
theorem coe_esymmBasis (i : Fin (m + 1)) :
    ((esymmBasis k m i : sigmaSubspace k m) : MvPolynomial (Fin m) k) =
      MvPolynomial.esymm (Fin m) k i.val :=
  Module.Basis.coe_span_apply (linearIndependent_esymm k m) i

/-- The dimension of $\Sigma_m$ over a field $k$ is $m + 1$. -/
@[simp, grind =]
theorem finrank_sigmaSubspace : Module.finrank k (sigmaSubspace k m) = m + 1 := by
  rw [Module.finrank_eq_card_basis (esymmBasis k m), Fintype.card_fin]

end SigmaBasis

/-! ### 3. Distinguished points $\mathbb{A}_D(k)^m$ and distinguished zero sets $Z_{S, D}(f)$ -/

/-- The type $\mathbb{A}_D(k)^m$ of distinguished points in $\mathbb{A}^m(k)$, i.e., tuples
$x : \mathrm{Fin}\ m \to k$ with pairwise distinct coordinates. -/
@[ext]
structure DistinguishedPoint (k : Type*) (m : ℕ) : Type _ where
  /-- The underlying coordinate tuple $x : \mathrm{Fin}\ m \to k$. -/
  val : Fin m → k
  /-- Pairwise distinctness (injectivity) of the coordinates. -/
  injective : Function.Injective val

/-- Equivalence between `DistinguishedPoint k m` and the subtype of injective tuples. -/
def distinguishedPointEquivSubtype (k : Type*) (m : ℕ) :
    DistinguishedPoint k m ≃ {x : Fin m → k // Function.Injective x} where
  toFun P := ⟨P.val, P.injective⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying tuple map `DistinguishedPoint.val` is injective. -/
theorem DistinguishedPoint.val_injective {k : Type*} {m : ℕ} :
    Function.Injective (DistinguishedPoint.val (k := k) (m := m)) :=
  fun _ _ h ↦ DistinguishedPoint.ext h

/-- `Finite` instance on `DistinguishedPoint k m` when $k$ is finite. -/
instance instFiniteDistinguishedPoint (k : Type*) [Finite k] (m : ℕ) :
    Finite (DistinguishedPoint k m) :=
  Finite.of_equiv {x : Fin m → k // Function.Injective x}
    (distinguishedPointEquivSubtype k m).symm

/-- Classical `Fintype` instance on `DistinguishedPoint k m` when $k$ is finite. -/
noncomputable instance instFintypeDistinguishedPoint (k : Type*) [Fintype k] (m : ℕ) :
    Fintype (DistinguishedPoint k m) := by
  classical
  exact Fintype.ofEquiv {x : Fin m → k // Function.Injective x}
    (distinguishedPointEquivSubtype k m).symm

/-- The finite set of distinguished points in $S^m$ for a finite subset $S \subseteq k$. -/
def gridDistinguishedPoints {k : Type*} [DecidableEq k] (S : Finset k) (m : ℕ) :
    Finset (Fin m → k) :=
  (Fintype.piFinset fun _ : Fin m ↦ S).filter Function.Injective

@[simp, grind =]
theorem mem_gridDistinguishedPoints {k : Type*} [DecidableEq k] {S : Finset k} {m : ℕ}
    {x : Fin m → k} :
    x ∈ gridDistinguishedPoints S m ↔ (∀ i, x i ∈ S) ∧ Function.Injective x := by
  simp [gridDistinguishedPoints]

private theorem injective_snoc_iff {k : Type*} {m : ℕ} {y : Fin m → k} {α : k} :
    Function.Injective (Fin.snoc (α := fun _ ↦ k) y α) ↔
      Function.Injective y ∧ ∀ i : Fin m, y i ≠ α := by
  constructor
  · intro hinj
    refine ⟨fun i j hij ↦ Fin.castSucc_inj.mp (hinj ?_), fun i hi ↦ ?_⟩
    · simpa only [Fin.snoc_castSucc] using hij
    · have hEq :
          Fin.snoc (α := fun _ ↦ k) y α i.castSucc =
            Fin.snoc (α := fun _ ↦ k) y α (Fin.last m) := by
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hi
      exact Fin.castSucc_ne_last i (hinj hEq)
  · rintro ⟨hinj, hne⟩ i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hne j hij.symm).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hne i hij).elim
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hinj hij)

private theorem mem_gridDistinguishedPoints_snoc {k : Type*} [DecidableEq k] {S : Finset k}
    {m : ℕ} {y : Fin m → k} {α : k} :
    Fin.snoc (α := fun _ ↦ k) y α ∈ gridDistinguishedPoints S (m + 1) ↔
      α ∈ S ∧ y ∈ gridDistinguishedPoints (S.erase α) m := by
  rw [mem_gridDistinguishedPoints, mem_gridDistinguishedPoints, injective_snoc_iff]
  simp only [Fin.forall_fin_succ', Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hyS, hαS⟩, hyInj, hyNe⟩
    exact ⟨hαS, fun i ↦ ⟨hyNe i, hyS i⟩, hyInj⟩
  · rintro ⟨hαS, hyErase, hyInj⟩
    exact ⟨⟨fun i ↦ (hyErase i).2, hαS⟩, hyInj, fun i ↦ (hyErase i).1⟩

/-- Decomposition of `gridDistinguishedPoints S (m + 1)` by the last coordinate $\alpha \in S$. -/
theorem gridDistinguishedPoints_succ_eq_biUnion {k : Type*} [DecidableEq k] (S : Finset k)
    (m : ℕ) :
    gridDistinguishedPoints S (m + 1) =
      S.biUnion fun α ↦
        (gridDistinguishedPoints (S.erase α) m).image
          fun y : Fin m → k ↦ Fin.snoc (α := fun _ ↦ k) y α := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x (Fin.last m), ?_, Fin.init x, ?_, Fin.snoc_init_self x⟩
    · exact (mem_gridDistinguishedPoints.mp hx).1 (Fin.last m)
    · have hsnoc : Fin.snoc (α := fun _ ↦ k) (Fin.init x) (x (Fin.last m)) ∈
          gridDistinguishedPoints S (m + 1) := by
        rwa [Fin.snoc_init_self]
      exact (mem_gridDistinguishedPoints_snoc.mp hsnoc).2
  · rintro ⟨α, hα, y, hy, rfl⟩
    exact mem_gridDistinguishedPoints_snoc.mpr ⟨hα, hy⟩

/-- The number of distinguished points in $S^m$ is $\mathcal{P}(|S|, m)$. -/
@[simp, grind =]
theorem card_gridDistinguishedPoints {k : Type*} [DecidableEq k] (S : Finset k) (m : ℕ) :
    (gridDistinguishedPoints S m).card = arrangements S.card m := by
  induction m generalizing S with
  | zero =>
    rw [arrangements_zero]
    have huniq : gridDistinguishedPoints S 0 = {Fin.elim0} := by
      ext x
      simp only [mem_gridDistinguishedPoints, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [huniq, Finset.card_singleton]
  | succ m ih =>
    rw [gridDistinguishedPoints_succ_eq_biUnion, Finset.card_biUnion]
    · have hsum : (∑ α ∈ S,
          ((gridDistinguishedPoints (S.erase α) m).image
            fun y : Fin m → k ↦ Fin.snoc (α := fun _ ↦ k) y α).card) =
          ∑ α ∈ S, arrangements (S.card - 1) m := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [Finset.card_image_of_injective]
        · rw [ih (S.erase α), Finset.card_erase_of_mem hα]
        · intro y₁ y₂ h
          funext i
          simpa only [Fin.snoc_castSucc] using congr_fun h i.castSucc
      rw [hsum, Finset.sum_const, smul_eq_mul]
      by_cases hS : 1 ≤ S.card
      · exact mul_arrangements_sub_one hS (Nat.succ_le_succ (Nat.zero_le m))
      · have hS0 : S.card = 0 := by omega
        rw [hS0, zero_mul, arrangements_eq_zero_of_lt (Nat.succ_pos m)]
    · intro α₁ _ α₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, hEq⟩
      apply hne
      simpa only [Fin.snoc_last] using (congr_fun hEq (Fin.last m)).symm

/-- The number of distinguished points in $\mathbb{A}_D(k)^m$ over a finite type $k$ is
$\mathcal{P}(|k|, m)$. -/
@[simp]
theorem card_distinguishedPoint (k : Type*) [Fintype k] (m : ℕ) :
    Fintype.card (DistinguishedPoint k m) = arrangements (Fintype.card k) m := by
  classical
  have heq : Fintype.card (DistinguishedPoint k m) =
      Fintype.card {x : Fin m → k // Function.Injective x} :=
    Fintype.card_congr (distinguishedPointEquivSubtype k m)
  have hcard : Fintype.card {x : Fin m → k // Function.Injective x} =
      (gridDistinguishedPoints (Finset.univ : Finset k) m).card := by
    refine Fintype.card_of_subtype (gridDistinguishedPoints (Finset.univ : Finset k) m)
      fun x ↦ ?_
    simp [gridDistinguishedPoints]
  rw [heq, hcard, card_gridDistinguishedPoints, Finset.card_univ]

/-- The set $Z_{S, D}(f)$ of distinguished zeros of $f \in k[x_1, \dots, x_m]$ in $S^m$. -/
noncomputable def distinguishedZeros {k : Type*} [CommSemiring k] [DecidableEq k] (S : Finset k)
    {m : ℕ} (f : MvPolynomial (Fin m) k) : Finset (Fin m → k) :=
  (gridDistinguishedPoints S m).filter fun x ↦ MvPolynomial.eval x f = 0

@[simp, grind =]
theorem mem_distinguishedZeros {k : Type*} [CommSemiring k] [DecidableEq k] {S : Finset k}
    {m : ℕ} {f : MvPolynomial (Fin m) k} {x : Fin m → k} :
    x ∈ distinguishedZeros S f ↔
      (∀ i, x i ∈ S) ∧ Function.Injective x ∧ MvPolynomial.eval x f = 0 := by
  simp [distinguishedZeros, and_assoc]

/-- The set $Z_{k, D}(f)$ of distinguished zeros of $f \in k[x_1, \dots, x_m]$ in
$\mathbb{A}^m(k)$. -/
noncomputable def fieldDistinguishedZeros {k : Type*} [CommSemiring k] [Fintype k] [DecidableEq k]
    {m : ℕ} (f : MvPolynomial (Fin m) k) : Finset (Fin m → k) :=
  distinguishedZeros Finset.univ f

@[simp, grind =]
theorem mem_fieldDistinguishedZeros {k : Type*} [CommSemiring k] [Fintype k] [DecidableEq k]
    {m : ℕ} {f : MvPolynomial (Fin m) k} {x : Fin m → k} :
    x ∈ fieldDistinguishedZeros f ↔ Function.Injective x ∧ MvPolynomial.eval x f = 0 := by
  simp [fieldDistinguishedZeros]

private def permOrbit {k : Type*} [DecidableEq k] {m : ℕ} (x : Fin m → k) :
    Finset (Fin m → k) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) ↦ x ∘ σ

private theorem self_mem_permOrbit {k : Type*} [DecidableEq k] {m : ℕ} (x : Fin m → k) :
    x ∈ permOrbit x :=
  Finset.mem_image.mpr ⟨Equiv.refl (Fin m), Finset.mem_univ _, rfl⟩

private theorem card_permOrbit {k : Type*} [DecidableEq k] {m : ℕ} {x : Fin m → k}
    (hx : Function.Injective x) : (permOrbit x).card = m.factorial := by
  rw [permOrbit, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro σ₁ σ₂ h
    exact Equiv.ext fun i ↦ hx (congr_fun h i)

private theorem permOrbit_eq_of_mem {k : Type*} [DecidableEq k] {m : ℕ} {x y : Fin m → k}
    (hy : y ∈ permOrbit x) : permOrbit y = permOrbit x := by
  rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩
  ext z
  simp only [permOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ.symm, ?_⟩⟩
  rw [← hτ]
  funext i
  simp

/-- For every symmetric polynomial $f \in \Sigma_m$ and finite subset $S \subseteq k$, the number
of distinguished zeros $|Z_{S, D}(f)|$ is divisible by $m!$. -/
theorem factorial_dvd_card_distinguishedZeros {k : Type*} [CommSemiring k] [DecidableEq k]
    (S : Finset k) {m : ℕ} {f : MvPolynomial (Fin m) k} (hf : f ∈ sigmaSubspace k m) :
    m.factorial ∣ (distinguishedZeros S f).card := by
  let orbits := (distinguishedZeros S f).image permOrbit
  have hbiUnion : distinguishedZeros S f = orbits.biUnion id := by
    ext y
    simp only [orbits, Finset.mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨fun hy ↦ ⟨permOrbit y, ⟨y, hy, rfl⟩, self_mem_permOrbit y⟩, ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩
    rw [mem_distinguishedZeros] at hx ⊢
    refine ⟨fun i ↦ hx.1 (σ i), hx.2.1.comp σ.injective, ?_⟩
    rw [eval_perm_of_mem_sigmaSubspace hf σ x, hx.2.2]
  have hdisj : (orbits : Set (Finset (Fin m → k))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((permOrbit_eq_of_mem hz₁).symm.trans (permOrbit_eq_of_mem hz₂))
  rw [hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.dvd_sum fun O hO ↦ ?_
  rcases Finset.mem_image.mp hO with ⟨x, hx, rfl⟩
  rw [id_eq, card_permOrbit (mem_distinguishedZeros.mp hx).2.1]

/-! ### 4. Last-variable decomposition and Type I / Type II classification -/

/-- The first part $f_1 = a_0 + a_1 \sigma_m^1 + \dots + a_m \sigma_m^m \in \Sigma_m$ in the
decomposition $f = f_1 + x_{m+1} f_2$ of $f = \mathrm{sigmaPoly}\ a \in \Sigma_{m+1}$. -/
noncomputable def sigmaFirstPart {k : Type*} [CommSemiring k] {m : ℕ} (a : Fin (m + 2) → k) :
    MvPolynomial (Fin m) k :=
  sigmaPoly fun i : Fin (m + 1) ↦ a i.castSucc

/-- Definitional unfolding of `sigmaFirstPart`. -/
theorem sigmaFirstPart_def {k : Type*} [CommSemiring k] {m : ℕ} (a : Fin (m + 2) → k) :
    sigmaFirstPart a = sigmaPoly fun i : Fin (m + 1) ↦ a i.castSucc :=
  rfl

/-- The second part $f_2 = a_1 + a_2 \sigma_m^1 + \dots + a_{m+1} \sigma_m^m \in \Sigma_m$ in the
decomposition $f = f_1 + x_{m+1} f_2$ of $f = \mathrm{sigmaPoly}\ a \in \Sigma_{m+1}$. -/
noncomputable def sigmaSecondPart {k : Type*} [CommSemiring k] {m : ℕ} (a : Fin (m + 2) → k) :
    MvPolynomial (Fin m) k :=
  sigmaPoly fun i : Fin (m + 1) ↦ a i.succ

/-- Definitional unfolding of `sigmaSecondPart`. -/
theorem sigmaSecondPart_def {k : Type*} [CommSemiring k] {m : ℕ} (a : Fin (m + 2) → k) :
    sigmaSecondPart a = sigmaPoly fun i : Fin (m + 1) ↦ a i.succ :=
  rfl

theorem sigmaFirstPart_mem_sigmaSubspace {k : Type*} [CommSemiring k] {m : ℕ}
    (a : Fin (m + 2) → k) : sigmaFirstPart a ∈ sigmaSubspace k m :=
  sigmaPoly_mem_sigmaSubspace _

theorem sigmaSecondPart_mem_sigmaSubspace {k : Type*} [CommSemiring k] {m : ℕ}
    (a : Fin (m + 2) → k) : sigmaSecondPart a ∈ sigmaSubspace k m :=
  sigmaPoly_mem_sigmaSubspace _

private theorem multiset_esymm_cons {k : Type*} [CommSemiring k] (y : k) (s : Multiset k)
    (j : ℕ) : (y ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + y * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_apply, Multiset.prod_cons, Multiset.sum_map_mul_left]

private theorem univ_val_map_snoc {k : Type*} {n : ℕ} (x : Fin n → k) (y : k) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Fin.snoc (α := fun _ ↦ k) x y) =
      y ::ₘ (Finset.univ : Finset (Fin n)).val.map x := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
    ext i
    induction i using Fin.lastCases <;> simp
  have hnotmem : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    simp
  rw [huniv, Finset.insert_val_of_notMem hnotmem, Finset.map_val, Multiset.map_cons,
    Fin.snoc_last, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp

private theorem eval_snoc_esymm_succ {k : Type*} [CommSemiring k] {n : ℕ} (x : Fin n → k)
    (y : k) (j : ℕ) :
    MvPolynomial.eval (Fin.snoc (α := fun _ ↦ k) x y) (MvPolynomial.esymm (Fin (n + 1)) k (j + 1)) =
      MvPolynomial.eval x (MvPolynomial.esymm (Fin n) k (j + 1)) +
        y * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) k j) := by
  change MvPolynomial.aeval (Fin.snoc (α := fun _ ↦ k) x y)
      (MvPolynomial.esymm (Fin (n + 1)) k (j + 1)) =
    MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) k (j + 1)) +
      y * MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) k j)
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, univ_val_map_snoc, multiset_esymm_cons]

private theorem eval_esymm_of_lt {k : Type*} [CommSemiring k] {n j : ℕ} (h : n < j)
    (x : Fin n → k) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) k j) = 0 := by
  change MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) k j) = 0
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  apply Multiset.esymm_of_card_lt
  simpa using h

/-- Evaluating $f = \mathrm{sigmaPoly}\ a \in \Sigma_{m+1}$ at $\mathrm{Fin.snoc}\ x\ y$ splits as
$f_1(x) + y f_2(x)$, where $f_1 = \mathrm{sigmaFirstPart}\ a$ and
$f_2 = \mathrm{sigmaSecondPart}\ a$. -/
theorem eval_snoc_sigmaPoly {k : Type*} [CommSemiring k] {m : ℕ} (a : Fin (m + 2) → k)
    (x : Fin m → k) (y : k) :
    MvPolynomial.eval (Fin.snoc (α := fun _ ↦ k) x y) (sigmaPoly (m := m + 1) a) =
      MvPolynomial.eval x (sigmaFirstPart a) + y * MvPolynomial.eval x (sigmaSecondPart a) := by
  rw [sigmaFirstPart_def, sigmaSecondPart_def]
  simp only [sigmaPoly_def, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, MvPolynomial.esymm_zero, map_one, mul_one, Fin.val_succ,
    eval_snoc_esymm_succ, mul_add]
  rw [Finset.sum_add_distrib, ← add_assoc, Finset.mul_sum]
  congr 1
  · rw [Fin.sum_univ_castSucc (n := m), Fin.sum_univ_succ (n := m)]
    simp only [Fin.castSucc_zero, Fin.val_zero, MvPolynomial.esymm_zero, map_one, mul_one,
      Fin.val_last, eval_esymm_of_lt (Nat.lt_succ_self m) x, mul_zero, add_zero]
    congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- The factored Type I polynomial $c \prod_{i=1}^m (x_i - b) \in k[x_1, \dots, x_m]$. -/
noncomputable def factoredTypeIPoly {k : Type*} [CommRing k] (c b : k) (m : ℕ) :
    MvPolynomial (Fin m) k :=
  MvPolynomial.C c * ∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C b)

/-- Definitional unfolding of `factoredTypeIPoly`. -/
theorem factoredTypeIPoly_def {k : Type*} [CommRing k] (c b : k) (m : ℕ) :
    factoredTypeIPoly c b m =
      MvPolynomial.C c * ∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C b) :=
  rfl

/-- Evaluating `factoredTypeIPoly c b m` at $x$ gives $c \prod_{i=1}^m (x_i - b)$. -/
@[simp, grind =]
theorem eval_factoredTypeIPoly {k : Type*} [CommRing k] (c b : k) (m : ℕ) (x : Fin m → k) :
    MvPolynomial.eval x (factoredTypeIPoly c b m) = c * ∏ i : Fin m, (x i - b) := by
  simp [factoredTypeIPoly]

/-- Vieta expansion of `factoredTypeIPoly c b m` as a linear combination of elementary symmetric
polynomials: $c \prod_{i=1}^m (x_i - b) = \sum_{i=0}^m c (-b)^{m - i} \sigma_m^i$. -/
theorem factoredTypeIPoly_eq_sigmaPoly {k : Type*} [CommRing k] (c b : k) (m : ℕ) :
    factoredTypeIPoly c b m =
      sigmaPoly fun i : Fin (m + 1) ↦ c * (-b) ^ (m - i.val) := by
  have hvieta :=
    congrArg (Polynomial.evalRingHom (MvPolynomial.C (-b) : MvPolynomial (Fin m) k))
      (MvPolynomial.prod_C_add_X_eq_sum_esymm k (Fin m))
  simp only [map_prod, map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C, Fintype.card_fin] at hvieta
  have hprod : (∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C b)) =
      ∏ i : Fin m, (MvPolynomial.C (-b) + MvPolynomial.X i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_neg, sub_eq_add_neg, add_comm]
  rw [factoredTypeIPoly_def, hprod, hvieta, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
    sigmaPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_pow, mul_comm (MvPolynomial.esymm (Fin m) k i.val), ← mul_assoc, ← MvPolynomial.C_mul]

/-- Every factored Type I polynomial $c \prod_{i=1}^m (x_i - b)$ lies in $\Sigma_m$. -/
theorem factoredTypeIPoly_mem_sigmaSubspace {k : Type*} [CommRing k] (c b : k) (m : ℕ) :
    factoredTypeIPoly c b m ∈ sigmaSubspace k m := by
  rw [factoredTypeIPoly_eq_sigmaPoly]
  exact sigmaPoly_mem_sigmaSubspace _

/-- A polynomial $f \in k[x_1, \dots, x_m]$ is a nonconstant Type I polynomial if
$f = c \prod_{i=1}^m (x_i - b)$ for some $c \neq 0$ and $b \in k$. -/
def IsTypeIPoly {k : Type*} [CommRing k] {m : ℕ} (f : MvPolynomial (Fin m) k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ ∃ b : k, f = factoredTypeIPoly c b m

/-- Definitional unfolding of `IsTypeIPoly`. -/
theorem isTypeIPoly_def {k : Type*} [CommRing k] {m : ℕ} (f : MvPolynomial (Fin m) k) :
    IsTypeIPoly f ↔ ∃ c : k, c ≠ 0 ∧ ∃ b : k, f = factoredTypeIPoly c b m :=
  Iff.rfl

/-- A coefficient tuple $a : \mathrm{Fin}(m + 2) \to k$ defines a Type II polynomial if its split
parts $f_1 = \mathrm{sigmaFirstPart}\ a$ and $f_2 = \mathrm{sigmaSecondPart}\ a$ are linearly
independent over $k$. -/
def IsTypeIIPoly {k : Type*} [Field k] {m : ℕ} (a : Fin (m + 2) → k) : Prop :=
  LinearIndependent k ![sigmaFirstPart a, sigmaSecondPart a]

/-- Definitional unfolding of `IsTypeIIPoly`. -/
theorem isTypeIIPoly_def {k : Type*} [Field k] {m : ℕ} (a : Fin (m + 2) → k) :
    IsTypeIIPoly a ↔ LinearIndependent k ![sigmaFirstPart a, sigmaSecondPart a] :=
  Iff.rfl

private theorem coeff_eq_last_mul_pow_of_recurrence {k : Type*} [CommSemiring k] {N : ℕ}
    {a : Fin (N + 1) → k} {α : k}
    (hrec : ∀ i : Fin N, a i.castSucc = α * a i.succ) :
    ∀ (d : ℕ), d ≤ N → ∀ (j : Fin (N + 1)), j.val = N - d → a j = a (Fin.last N) * α ^ d := by
  intro d
  induction d with
  | zero =>
    intro _ j hj
    have hjEq : j = Fin.last N := Fin.ext (by simpa using hj)
    simp [hjEq]
  | succ d ih =>
    intro hd j hj
    have hlt : j.val < N := by omega
    let i : Fin N := ⟨j.val, hlt⟩
    have hij : j = i.castSucc := Fin.ext rfl
    have hisucc : i.succ.val = N - d := by
      change j.val + 1 = N - d
      omega
    rw [hij, hrec i, ih (by omega) i.succ hisucc, pow_succ']
    ring

/-- When `sigmaSecondPart a = 0`, all coefficients $a_1, \dots, a_{m+1}$ vanish and
`sigmaPoly a` is the constant polynomial $C(a_0)$. -/
theorem sigmaPoly_eq_C_of_sigmaSecondPart_eq_zero {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 2) → k} (h2 : sigmaSecondPart a = 0) :
    sigmaPoly (m := m + 1) a = MvPolynomial.C (a 0) := by
  rw [sigmaSecondPart_def] at h2
  have ha_succ : ∀ i : Fin (m + 1), a i.succ = 0 :=
    congr_fun (sigmaPoly_eq_zero_iff.mp h2)
  rw [sigmaPoly_def, Fin.sum_univ_succ]
  simp [ha_succ]

/-- Classification of linearly dependent split parts (`¬ IsTypeIIPoly a`): either
`sigmaSecondPart a = 0` (so `sigmaPoly a = C (a 0)` is a constant polynomial), or there exists
$\alpha \in k$ such that $a_i = \alpha a_{i+1}$ for all $0 \le i \le m$ with $a_{m+1} \neq 0$,
in which case `sigmaPoly a = factoredTypeIPoly (a (Fin.last (m + 1))) (-α) (m + 1)` is a
nonconstant Type I polynomial (`IsTypeIPoly (sigmaPoly a)`). -/
theorem eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 2) → k} (h : ¬ IsTypeIIPoly a) :
    (sigmaSecondPart a = 0 ∧ sigmaPoly (m := m + 1) a = MvPolynomial.C (a 0)) ∨
      ∃ α : k, (∀ i : Fin (m + 1), a i.castSucc = α * a i.succ) ∧
        a (Fin.last (m + 1)) ≠ 0 ∧
        sigmaPoly (m := m + 1) a = factoredTypeIPoly (a (Fin.last (m + 1))) (-α) (m + 1) := by
  by_cases h2 : sigmaSecondPart a = 0
  · exact Or.inl ⟨h2, sigmaPoly_eq_C_of_sigmaSecondPart_eq_zero h2⟩
  · right
    rw [IsTypeIIPoly, Fintype.not_linearIndependent_iff] at h
    rcases h with ⟨g, hg_sum, i₀, hg_ne⟩
    rw [Fin.sum_univ_two] at hg_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add, smul_eq_zero] at hg_sum
      rcases hg_sum with h1 | h2'
      · fin_cases i₀
        · exact hg_ne h0
        · exact hg_ne h1
      · exact h2 h2'
    let α : k := -(g 0)⁻¹ * g 1
    have hrel : sigmaFirstPart a = α • sigmaSecondPart a := by
      have h1 : g 0 • sigmaFirstPart a = -(g 1 • sigmaSecondPart a) :=
        eq_neg_of_add_eq_zero_left hg_sum
      have h2' := congrArg (((g 0)⁻¹ : k) • ·) h1
      simpa [α, smul_smul, hg0] using h2'
    rw [sigmaFirstPart_def, sigmaSecondPart_def, ← sigmaPoly_smul] at hrel
    have hrec : ∀ i : Fin (m + 1), a i.castSucc = α * a i.succ :=
      congr_fun (sigmaPoly_injective k m hrel)
    have hcoeff : ∀ j : Fin (m + 2), a j = a (Fin.last (m + 1)) * α ^ (m + 1 - j.val) := by
      intro j
      exact coeff_eq_last_mul_pow_of_recurrence hrec (m + 1 - j.val) (by omega) j (by omega)
    have hlast : a (Fin.last (m + 1)) ≠ 0 := by
      intro hlast0
      apply h2
      rw [sigmaSecondPart_def, sigmaPoly_eq_zero_iff]
      ext i
      simp [hcoeff i.succ, hlast0]
    refine ⟨α, hrec, hlast, ?_⟩
    rw [factoredTypeIPoly_eq_sigmaPoly, neg_neg]
    congr 1
    ext j
    exact hcoeff j

/-- If $a : \mathrm{Fin}(m + 2) \to k$ satisfies `¬ IsTypeIIPoly a` and `sigmaSecondPart a ≠ 0`,
then `sigmaPoly a` is of Type I (`IsTypeIPoly (sigmaPoly a)`). -/
theorem isTypeIPoly_of_not_isTypeIIPoly {k : Type*} [Field k] {m : ℕ} {a : Fin (m + 2) → k}
    (h : ¬ IsTypeIIPoly a) (h2 : sigmaSecondPart a ≠ 0) :
    IsTypeIPoly (sigmaPoly (m := m + 1) a) := by
  rcases eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly h with ⟨h20, _⟩ | ⟨α, _, hlast, hfac⟩
  · exact (h2 h20).elim
  · exact ⟨a (Fin.last (m + 1)), hlast, -α, hfac⟩

/-- For a Type II coefficient tuple $a : \mathrm{Fin}(m + 2) \to k$ and any $\alpha \in k$, the
specialized polynomial $f_1 + \alpha f_2 \in \Sigma_m$ is nonzero. -/
theorem sigmaFirstPart_add_C_mul_sigmaSecondPart_ne_zero {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 2) → k} (h : IsTypeIIPoly a) (α : k) :
    sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a ≠ 0 := by
  intro hzero
  rw [IsTypeIIPoly, Fintype.linearIndependent_iff] at h
  have hlin : ∑ i : Fin 2, (![(1 : k), α] i) • (![sigmaFirstPart a, sigmaSecondPart a] i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [MvPolynomial.smul_eq_C_mul] using hzero
  have h10 : (1 : k) = 0 := h ![(1 : k), α] hlin 0
  exact one_ne_zero h10

private theorem card_gridDistinguishedPoints_filter_coord_eq {k : Type*} [DecidableEq k]
    (S : Finset k) {b : k} (hb : b ∈ S) (n : ℕ) (i : Fin (n + 1)) :
    ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x i = b).card =
      arrangements (S.card - 1) n := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  have hswap : ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x i = b).card =
      ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x (Fin.last n) = b).card := by
    have himg : ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x (Fin.last n) = b) =
        ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x i = b).image (fun x ↦ x ∘ σ) := by
      ext y
      simp only [Finset.mem_filter, mem_gridDistinguishedPoints, Finset.mem_image]
      constructor
      · rintro ⟨⟨hyS, hyInj⟩, hyLast⟩
        refine ⟨y ∘ σ, ⟨⟨fun j ↦ hyS (σ j), hyInj.comp σ.injective⟩, ?_⟩, ?_⟩
        · simp [σ, hyLast]
        · funext j
          simp [σ]
      · rintro ⟨x, ⟨⟨hxS, hxInj⟩, hxi⟩, rfl⟩
        refine ⟨⟨fun j ↦ hxS (σ j), hxInj.comp σ.injective⟩, ?_⟩
        simp [σ, hxi]
    rw [himg, Finset.card_image_of_injective]
    intro x₁ x₂ h
    funext j
    have hj := congr_fun h (σ j)
    simpa [σ] using hj
  rw [hswap]
  have hlast : ((gridDistinguishedPoints S (n + 1)).filter fun x ↦ x (Fin.last n) = b) =
      (gridDistinguishedPoints (S.erase b) n).image
        (fun y : Fin n → k ↦ Fin.snoc (α := fun _ ↦ k) y b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxb⟩
      refine ⟨Fin.init x, ?_, ?_⟩
      · have hsnoc : Fin.snoc (α := fun _ ↦ k) (Fin.init x) b ∈
            gridDistinguishedPoints S (m := n + 1) := by
          rw [← hxb, Fin.snoc_init_self]
          exact hx
        exact (mem_gridDistinguishedPoints_snoc.mp hsnoc).2
      · rw [← hxb, Fin.snoc_init_self]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_gridDistinguishedPoints_snoc.mpr ⟨hb, hy⟩, Fin.snoc_last _ _⟩
  rw [hlast, Finset.card_image_of_injective]
  · rw [card_gridDistinguishedPoints, Finset.card_erase_of_mem hb]
  · intro y₁ y₂ h
    funext j
    simpa only [Fin.snoc_castSucc] using congr_fun h j.castSucc

/-- The number of distinguished zeros of $f = c \prod_{i=1}^m (x_i - b)$ ($c \neq 0$) in $S^m$ is
$m \mathcal{P}(|S| - 1, m - 1)$ if $b \in S$, and $0$ if $b \notin S$. -/
theorem card_distinguishedZeros_factoredTypeIPoly {k : Type*} [Field k] [DecidableEq k]
    (S : Finset k) {c b : k} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hS : m ≤ S.card) :
    (distinguishedZeros S (factoredTypeIPoly c b m)).card =
      if b ∈ S then m * arrangements (S.card - 1) (m - 1) else 0 := by
  have _hScard : 1 ≤ S.card := hm.trans hS
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_cases hb : b ∈ S
  · simp only [hb, ↓reduceIte]
    let fiber (i : Fin (n + 1)) : Finset (Fin (n + 1) → k) :=
      (gridDistinguishedPoints S (n + 1)).filter fun x ↦ x i = b
    have hbiUnion :
        distinguishedZeros S (factoredTypeIPoly c b (n + 1)) =
          Finset.univ.biUnion fiber := by
      ext x
      simp only [distinguishedZeros, fiber, Finset.mem_filter, eval_factoredTypeIPoly,
        mul_eq_zero, hc, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
        sub_eq_zero, Finset.mem_biUnion, exists_and_left]
    have hdisj :
        (((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))).PairwiseDisjoint fiber := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [fiber, Finset.mem_filter, mem_gridDistinguishedPoints] at hx₁ hx₂
      exact hne (hx₁.1.2 (hx₁.2.trans hx₂.2.symm))
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hsum : ∑ i : Fin (n + 1), (fiber i).card =
        ∑ _i : Fin (n + 1), arrangements (S.card - 1) n := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact card_gridDistinguishedPoints_filter_coord_eq S hb n i
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.add_sub_cancel]
  · simp only [hb, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_distinguishedZeros, eval_factoredTypeIPoly, mul_eq_zero, or_iff_right hc,
      Finset.prod_eq_zero_iff] at hx
    rcases hx with ⟨hxS, _, i, _, hxi⟩
    exact hb (sub_eq_zero.mp hxi ▸ hxS i)

/-! ### 5. Bounds and equality characterizations for distinguished zeros -/

private theorem card_distinguishedZeros_sigmaPoly_succ {k : Type*} [CommSemiring k] [DecidableEq k]
    (S : Finset k) {m : ℕ} (a : Fin (m + 2) → k) :
    (distinguishedZeros S (sigmaPoly (m := m + 1) a)).card =
      ∑ α ∈ S,
        (distinguishedZeros (S.erase α)
          (sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a)).card := by
  have hbiUnion :
      distinguishedZeros S (sigmaPoly (m := m + 1) a) =
        S.biUnion fun α ↦
          (distinguishedZeros (S.erase α)
            (sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a)).image
            fun y : Fin m → k ↦ Fin.snoc (α := fun _ ↦ k) y α := by
    ext x
    simp only [distinguishedZeros, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hx, heval⟩
      refine ⟨x (Fin.last m), (mem_gridDistinguishedPoints.mp hx).1 (Fin.last m),
        Fin.init x, ⟨?_, ?_⟩, Fin.snoc_init_self x⟩
      · have hsnoc :
            Fin.snoc (α := fun _ ↦ k) (Fin.init x) (x (Fin.last m)) ∈
              gridDistinguishedPoints S (m + 1) := by
          rwa [Fin.snoc_init_self]
        exact (mem_gridDistinguishedPoints_snoc.mp hsnoc).2
      · have heval' :
            MvPolynomial.eval
              (Fin.snoc (α := fun _ ↦ k) (Fin.init x) (x (Fin.last m)))
              (sigmaPoly (m := m + 1) a) = 0 := by
          rwa [Fin.snoc_init_self]
        rw [eval_snoc_sigmaPoly] at heval'
        simpa using heval'
    · rintro ⟨α, hα, y, ⟨hy, heval⟩, rfl⟩
      refine ⟨mem_gridDistinguishedPoints_snoc.mpr ⟨hα, hy⟩, ?_⟩
      rw [eval_snoc_sigmaPoly]
      simpa using heval
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.card_image_of_injective]
    intro y₁ y₂ h
    funext i
    simpa only [Fin.snoc_castSucc] using congr_fun h i.castSucc
  · intro α₁ _ α₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, hEq⟩
    apply hne
    simpa only [Fin.snoc_last] using (congr_fun hEq (Fin.last m)).symm

private theorem distinguishedZeros_C_eq_empty {k : Type*} [CommSemiring k] [DecidableEq k]
    (S : Finset k) {m : ℕ} {c : k} (hc : c ≠ 0) :
    distinguishedZeros S (MvPolynomial.C c : MvPolynomial (Fin m) k) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_distinguishedZeros, MvPolynomial.eval_C] at hx
  exact hc hx.2.2

private theorem sigmaPoly_fin_one_eq_C_or_factoredTypeIPoly {k : Type*} [Field k]
    (a : Fin 2 → k) :
    (a 1 = 0 ∧ sigmaPoly (m := 1) a = MvPolynomial.C (a 0)) ∨
      (a 1 ≠ 0 ∧ sigmaPoly (m := 1) a = factoredTypeIPoly (a 1) (-a 0 / a 1) 1) := by
  by_cases ha1 : a 1 = 0
  · left
    refine ⟨ha1, ?_⟩
    rw [sigmaPoly_def, Fin.sum_univ_two]
    simp [ha1]
  · right
    refine ⟨ha1, ?_⟩
    rw [factoredTypeIPoly_eq_sigmaPoly]
    congr 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Nat.sub_zero, pow_one, neg_div, neg_neg]
      exact (mul_div_cancel₀ (a 0) ha1).symm
    · simp

/-- For any positive integer $m$, finite subset $S \subseteq k$ with $|S| \ge m$, and nonzero
polynomial $f \in \Sigma_m$, the number of distinguished zeros in $S^m$ satisfies
$|Z_{S, D}(f)| \le m \mathcal{P}(|S| - 1, m - 1)$. -/
theorem card_distinguishedZeros_le {k : Type*} [Field k] [DecidableEq k] (S : Finset k)
    {m : ℕ} (hm : 1 ≤ m) (hS : m ≤ S.card) {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) (hf0 : f ≠ 0) :
    (distinguishedZeros S f).card ≤ m * arrangements (S.card - 1) (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n generalizing S with
  | zero =>
    rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
    rcases sigmaPoly_fin_one_eq_C_or_factoredTypeIPoly a with ⟨_, hC⟩ | ⟨ha1, hfac⟩
    · have ha0 : a 0 ≠ 0 := by
        intro h0
        apply hf0
        rw [hC, h0, map_zero]
      rw [hC, distinguishedZeros_C_eq_empty S ha0, Finset.card_empty]
      exact Nat.zero_le _
    · rw [hfac, card_distinguishedZeros_factoredTypeIPoly S ha1 (le_refl 1) hS]
      split_ifs <;> simp
  | succ n ih =>
    rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
    by_cases hII : IsTypeIIPoly a
    · rw [card_distinguishedZeros_sigmaPoly_succ]
      have hle :
          (∑ α ∈ S,
            (distinguishedZeros (S.erase α)
              (sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a)).card) ≤
          ∑ _α ∈ S, (n + 1) * arrangements (S.card - 2) n := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        have hcard : n + 1 ≤ (S.erase α).card := by
          rw [Finset.card_erase_of_mem hα]
          omega
        have hmem :
            sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a ∈
              sigmaSubspace k (n + 1) := by
          refine Submodule.add_mem _ (sigmaFirstPart_mem_sigmaSubspace a) ?_
          rw [← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ α (sigmaSecondPart_mem_sigmaSubspace a)
        have hne := sigmaFirstPart_add_C_mul_sigmaSecondPart_ne_zero hII α
        have hih := ih (S.erase α) (Nat.succ_le_succ (Nat.zero_le n)) hcard hmem hne
        rwa [Finset.card_erase_of_mem hα, Nat.sub_sub, Nat.add_sub_cancel] at hih
      rw [Finset.sum_const, smul_eq_mul, ← mul_assoc] at hle
      have hid := mul_sub_one_mul_arrangements_sub_two (s := S.card) (m := n + 2) (by omega) hS
      simp only [Nat.add_sub_cancel] at hid ⊢
      exact hle.trans (hid ▸ Nat.sub_le _ _)
    · rcases eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly hII with
        ⟨_, hC⟩ | ⟨α, _, hlast, hfac⟩
      · have ha0 : a 0 ≠ 0 := by
          intro h0
          apply hf0
          rw [hC, h0, map_zero]
        rw [hC, distinguishedZeros_C_eq_empty S ha0, Finset.card_empty]
        exact Nat.zero_le _
      · rw [hfac,
          card_distinguishedZeros_factoredTypeIPoly S hlast
            (Nat.succ_le_succ (Nat.zero_le (n + 1))) hS]
        split_ifs <;> simp

/-- For $m \ge 2$, $|S| \ge m$, and a nonzero polynomial $f \in \Sigma_m$ that is not of the
form $c \prod_{i=1}^m (x_i - b)$ with $c \neq 0$ and $b \in S$, the number of distinguished zeros
satisfies
$|Z_{S, D}(f)| \le m \mathcal{P}(|S| - 1, m - 1) - (|S| - m) \mathcal{P}(|S| - 2, m - 2)$. -/
theorem card_distinguishedZeros_le_of_not_factoredTypeIPoly {k : Type*} [Field k] [DecidableEq k]
    (S : Finset k) {m : ℕ} (hm : 2 ≤ m) (hS : m ≤ S.card) {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) (hf0 : f ≠ 0)
    (hnot : ¬ ∃ c : k, c ≠ 0 ∧ ∃ b ∈ S, f = factoredTypeIPoly c b m) :
    (distinguishedZeros S f).card ≤
      m * arrangements (S.card - 1) (m - 1) - (S.card - m) * arrangements (S.card - 2) (m - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
  by_cases hII : IsTypeIIPoly a
  · rw [card_distinguishedZeros_sigmaPoly_succ]
    have hle :
        (∑ α ∈ S,
          (distinguishedZeros (S.erase α)
            (sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a)).card) ≤
        ∑ _α ∈ S, (n + 1) * arrangements (S.card - 2) n := by
      refine Finset.sum_le_sum fun α hα ↦ ?_
      have hcard : n + 1 ≤ (S.erase α).card := by
        rw [Finset.card_erase_of_mem hα]
        omega
      have hmem :
          sigmaFirstPart a + MvPolynomial.C α * sigmaSecondPart a ∈
            sigmaSubspace k (n + 1) := by
        refine Submodule.add_mem _ (sigmaFirstPart_mem_sigmaSubspace a) ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ α (sigmaSecondPart_mem_sigmaSubspace a)
      have hne := sigmaFirstPart_add_C_mul_sigmaSecondPart_ne_zero hII α
      have hbound :=
        card_distinguishedZeros_le (S.erase α) (Nat.succ_le_succ (Nat.zero_le n)) hcard hmem hne
      simpa only [Finset.card_erase_of_mem hα, Nat.sub_sub, Nat.succ_sub_one] using hbound
    rw [Finset.sum_const, smul_eq_mul, ← mul_assoc] at hle
    have hid := mul_sub_one_mul_arrangements_sub_two (s := S.card) (m := n + 2) hm hS
    simpa only [Nat.add_sub_cancel] using hle.trans_eq hid
  · rcases eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly hII with
      ⟨_, hC⟩ | ⟨α, _, hlast, hfac⟩
    · have ha0 : a 0 ≠ 0 := by
        intro h0
        apply hf0
        rw [hC, h0, map_zero]
      rw [hC, distinguishedZeros_C_eq_empty S ha0, Finset.card_empty]
      exact Nat.zero_le _
    · have hbnot : -α ∉ S := fun hbS ↦ hnot ⟨a (Fin.last (n + 2)), hlast, -α, hbS, hfac⟩
      rw [hfac,
        card_distinguishedZeros_factoredTypeIPoly S hlast
          (Nat.succ_le_succ (Nat.zero_le (n + 1))) hS]
      simp [hbnot]

/-- When $m < |S|$ (or $m = 1 \le |S|$), a nonzero polynomial $f \in \Sigma_m$ attains the upper
bound $|Z_{S, D}(f)| = m \mathcal{P}(|S| - 1, m - 1)$ if and only if
$f = c \prod_{i=1}^m (x_i - b)$ for some $c \neq 0$ and $b \in S$. -/
theorem card_distinguishedZeros_eq_iff {k : Type*} [Field k] [DecidableEq k] (S : Finset k)
    {m : ℕ} (hm : 1 ≤ m) (hS : m < S.card ∨ m = 1 ∧ 1 ≤ S.card)
    {f : MvPolynomial (Fin m) k} (hf : f ∈ sigmaSubspace k m) (hf0 : f ≠ 0) :
    (distinguishedZeros S f).card = m * arrangements (S.card - 1) (m - 1) ↔
      ∃ c : k, c ≠ 0 ∧ ∃ b ∈ S, f = factoredTypeIPoly c b m := by
  have hSle : m ≤ S.card := by omega
  constructor
  · intro hEq
    by_cases hm1 : m = 1
    · subst hm1
      rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
      rcases sigmaPoly_fin_one_eq_C_or_factoredTypeIPoly a with ⟨_, hC⟩ | ⟨ha1, hfac⟩
      · have ha0 : a 0 ≠ 0 := by
          intro h0
          apply hf0
          rw [hC, h0, map_zero]
        rw [hC, distinguishedZeros_C_eq_empty S ha0, Finset.card_empty, arrangements_zero] at hEq
        omega
      · refine ⟨a 1, ha1, -a 0 / a 1, ?_, hfac⟩
        by_contra hbnot
        rw [hfac, card_distinguishedZeros_factoredTypeIPoly S ha1 (le_refl 1) hSle] at hEq
        simp only [hbnot, ↓reduceIte, Nat.sub_self, arrangements_zero, mul_one,
          zero_ne_one] at hEq
    · have hm2 : 2 ≤ m := by omega
      have hSlt : m < S.card := by omega
      by_contra hnot
      have hle := card_distinguishedZeros_le_of_not_factoredTypeIPoly S hm2 hSle hf hf0 hnot
      have hpos1 : 0 < (S.card - m) * arrangements (S.card - 2) (m - 2) :=
        Nat.mul_pos (by omega) (arrangements_pos (by omega))
      have hpos2 : 0 < m * arrangements (S.card - 1) (m - 1) :=
        Nat.mul_pos (by omega) (arrangements_pos (by omega))
      omega
  · rintro ⟨c, hc, b, hb, rfl⟩
    rw [card_distinguishedZeros_factoredTypeIPoly S hc hm hSle]
    simp [hb]

/-- Over a finite field $k$ with $1 \le m \le |k|$, every nonzero polynomial $f \in \Sigma_m$
satisfies $|Z_{k, D}(f)| \le m \mathcal{P}(|k| - 1, m - 1)$. -/
theorem card_fieldDistinguishedZeros_le {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {m : ℕ} (hm : 1 ≤ m) (hq : m ≤ Fintype.card k) {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) (hf0 : f ≠ 0) :
    (fieldDistinguishedZeros f).card ≤ m * arrangements (Fintype.card k - 1) (m - 1) := by
  simpa only [fieldDistinguishedZeros, Finset.card_univ] using
    card_distinguishedZeros_le (Finset.univ : Finset k) hm (by simpa using hq) hf hf0

/-- Over a finite field $k$ with $1 \le m < |k|$, a nonzero polynomial $f \in \Sigma_m$ attains
$|Z_{k, D}(f)| = m \mathcal{P}(|k| - 1, m - 1)$ if and only if $f$ is a nonconstant Type I
polynomial (`IsTypeIPoly f`). -/
theorem card_fieldDistinguishedZeros_eq_iff {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card k) {f : MvPolynomial (Fin m) k}
    (hf : f ∈ sigmaSubspace k m) (hf0 : f ≠ 0) :
    (fieldDistinguishedZeros f).card = m * arrangements (Fintype.card k - 1) (m - 1) ↔
      IsTypeIPoly f := by
  have hiff :=
    card_distinguishedZeros_eq_iff (Finset.univ : Finset k) hm
      (Or.inl (by simpa using hq)) hf hf0
  simpa only [fieldDistinguishedZeros, Finset.card_univ, Finset.mem_univ, true_and,
    isTypeIPoly_def] using hiff

/-! ### 6. Counterexamples for boundary conditions -/

private theorem eval_sigmaPoly_fin_one {k : Type*} [CommSemiring k] (a : Fin 2 → k)
    (x : Fin 1 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 1) a) = a 0 + a 1 * x 0 := by
  rw [sigmaPoly_def, map_sum, Fin.sum_univ_two]
  simp

private theorem eval_sigmaPoly_fin_two {k : Type*} [CommSemiring k] (a : Fin 3 → k)
    (x : Fin 2 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 2) a) =
      a 0 + a 1 * (x 0 + x 1) + a 2 * (x 0 * x 1) := by
  have hx : x = Fin.snoc (α := fun _ ↦ k) ![x 0] (x 1) := by
    ext i
    fin_cases i <;> rfl
  nth_rw 1 [hx]
  rw [eval_snoc_sigmaPoly, sigmaFirstPart_def, sigmaSecondPart_def,
    eval_sigmaPoly_fin_one, eval_sigmaPoly_fin_one]
  change (a 0 + a 1 * x 0) + x 1 * (a 1 + a 2 * x 0) =
    a 0 + a 1 * (x 0 + x 1) + a 2 * (x 0 * x 1)
  ring

/-- When $|S| = m = 2$ over $\mathbb{F}_3$ with $S = \{0, 1\}$, the linear polynomial
$f = 1 - (x_0 + x_1) = \mathrm{sigmaPoly}\ ![1, -1, 0] \in \Sigma_2$ is nonzero and attains
$|Z_{S, D}(f)| = 2 \mathcal{P}(|S| - 1, 1) = 2$, yet $f$ is not a Type I polynomial
(`¬ IsTypeIPoly f`). -/
theorem counterexample_basic_eq_when_card_eq_m :
    let S : Finset (ZMod 3) := {0, 1}
    let f : MvPolynomial (Fin 2) (ZMod 3) := sigmaPoly ![1, -1, 0]
    f ∈ sigmaSubspace (ZMod 3) 2 ∧
      f ≠ 0 ∧
      (distinguishedZeros S f).card = 2 * arrangements (S.card - 1) 1 ∧
      ¬ IsTypeIPoly f := by
  dsimp only
  refine ⟨sigmaPoly_mem_sigmaSubspace _, ?_, ?_, ?_⟩
  · rw [ne_eq, sigmaPoly_eq_zero_iff]
    intro h
    have h0 : (![1, -1, 0] : Fin 3 → ZMod 3) 0 = 0 := congr_fun h 0
    revert h0
    decide
  · have hzeros :
        distinguishedZeros ({0, 1} : Finset (ZMod 3)) (sigmaPoly (m := 2) ![1, -1, 0]) =
          {![0, 1], ![1, 0]} := by
      ext x
      rw [mem_distinguishedZeros, eval_sigmaPoly_fin_two, Finset.mem_insert,
        Finset.mem_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      constructor
      · rintro ⟨hxS, hxInj, _heval⟩
        have hx0 := hxS 0
        have hx1 := hxS 1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
        rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
        · exfalso
          exact absurd (hxInj (h0.trans h1.symm)) (by decide)
        · left
          ext i
          fin_cases i <;> simp [h0, h1]
        · right
          ext i
          fin_cases i <;> simp [h0, h1]
        · exfalso
          exact absurd (hxInj (h0.trans h1.symm)) (by decide)
      · rintro (rfl | rfl)
        · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, by decide⟩
          intro i j hij
          fin_cases i <;> fin_cases j <;> revert hij <;> decide
        · refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, by decide⟩
          intro i j hij
          fin_cases i <;> fin_cases j <;> revert hij <;> decide
    rw [hzeros]
    decide
  · rintro ⟨c, hc, b, hEq⟩
    rw [factoredTypeIPoly_eq_sigmaPoly] at hEq
    have h2 := congr_fun (sigmaPoly_injective (ZMod 3) 2 hEq) 2
    simp only [Fin.val_two, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Nat.sub_self, pow_zero, mul_one] at h2
    exact hc h2.symm

/-- Over $\mathbb{F}_3$ with $m = 1$ and $a = ![1, 0]$, the constant polynomial
$f = \mathrm{sigmaPoly}\ a = 1$ is nonzero and its split parts $f_1 = 1$, $f_2 = 0$ are linearly
dependent (`¬ IsTypeIIPoly a`), yet
$|Z_{\mathbb{F}_3, D}(f)| = 0 \neq 1 \cdot \mathcal{P}(2, 0)$. -/
theorem counterexample_cor1_nonzero_constant :
    let a : Fin 2 → ZMod 3 := ![1, 0]
    sigmaPoly (m := 1) a ≠ 0 ∧
      ¬ IsTypeIIPoly a ∧
      (fieldDistinguishedZeros (sigmaPoly (m := 1) a)).card ≠
        1 * arrangements (Fintype.card (ZMod 3) - 1) 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, sigmaPoly_eq_zero_iff]
    intro h
    have h0 : (![1, 0] : Fin 2 → ZMod 3) 0 = 0 := congr_fun h 0
    revert h0
    decide
  · intro hII
    have hne : (![sigmaFirstPart (m := 0) (![1, 0] : Fin 2 → ZMod 3),
        sigmaSecondPart (m := 0) (![1, 0] : Fin 2 → ZMod 3)] :
        Fin 2 → MvPolynomial (Fin 0) (ZMod 3)) 1 ≠ 0 :=
      hII.ne_zero 1
    apply hne
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, sigmaSecondPart_def, sigmaPoly_eq_zero_iff]
    ext i
    fin_cases i
    rfl
  · have hempty : fieldDistinguishedZeros (sigmaPoly (m := 1) (![1, 0] : Fin 2 → ZMod 3)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_fieldDistinguishedZeros, eval_sigmaPoly_fin_one] at hx
      have heval := hx.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
        one_ne_zero] at heval
    rw [hempty]
    decide

/-- Over $\mathbb{F}_2$ ($q = m = 2$), the Type II symmetric polynomial
$f = 1 + x_1 + x_2 = \mathrm{sigmaPoly}\ ![1, 1, 0] \in \Sigma_2$ is nonzero and attains
$|Z_{\mathbb{F}_2, D}(f)| = 2 = 2 \mathcal{P}(1, 1)$, yet $f$ is neither factored Type I
(`¬ IsTypeIPoly f`) nor linearly dependent in its split parts (`IsTypeIIPoly ![1, 1, 0]`), showing
that equality in the field distinguished-zero bound requires $m < q$ when $m \ge 2$. -/
theorem counterexample_cor1_when_card_eq_m :
    let a : Fin 3 → ZMod 2 := ![1, 1, 0]
    let f : MvPolynomial (Fin 2) (ZMod 2) := sigmaPoly a
    f ∈ sigmaSubspace (ZMod 2) 2 ∧
      f ≠ 0 ∧
      IsTypeIIPoly a ∧
      (fieldDistinguishedZeros f).card = 2 * arrangements (Fintype.card (ZMod 2) - 1) 1 ∧
      ¬ IsTypeIPoly f := by
  dsimp only
  refine ⟨sigmaPoly_mem_sigmaSubspace _, ?_, ?_, ?_, ?_⟩
  · rw [ne_eq, sigmaPoly_eq_zero_iff]
    intro h
    have h0 : (![1, 1, 0] : Fin 3 → ZMod 2) 0 = 0 := congr_fun h 0
    revert h0
    decide
  · rw [isTypeIIPoly_def, Fintype.linearIndependent_iff]
    intro g hg
    have hpoly : g 0 • sigmaFirstPart (m := 1) (![1, 1, 0] : Fin 3 → ZMod 2) +
        g 1 • sigmaSecondPart (m := 1) (![1, 1, 0] : Fin 3 → ZMod 2) = 0 := by
      simpa [Fin.sum_univ_two] using hg
    rw [sigmaFirstPart_def, sigmaSecondPart_def, ← sigmaPoly_smul, ← sigmaPoly_smul,
      ← sigmaPoly_add, sigmaPoly_eq_zero_iff] at hpoly
    have h0 := congr_fun hpoly 0
    have h1 := congr_fun hpoly 1
    change g 0 * 1 + g 1 * 1 = 0 at h0
    change g 0 * 1 + g 1 * 0 = 0 at h1
    rw [mul_one, mul_zero, add_zero] at h1
    rw [h1, zero_mul, zero_add, mul_one] at h0
    intro i
    fin_cases i
    · exact h1
    · exact h0
  · have hzeros :
        fieldDistinguishedZeros (sigmaPoly (m := 2) (![1, 1, 0] : Fin 3 → ZMod 2)) =
          {![0, 1], ![1, 0]} := by
      ext x
      rw [mem_fieldDistinguishedZeros, eval_sigmaPoly_fin_two, Finset.mem_insert,
        Finset.mem_singleton]
      change Function.Injective x ∧ 1 + 1 * (x 0 + x 1) + 0 * (x 0 * x 1) = 0 ↔
        x = ![0, 1] ∨ x = ![1, 0]
      constructor
      · rintro ⟨hxInj, _⟩
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz (x 0) with h0 | h0 <;> rcases hz (x 1) with h1 | h1
        · exact absurd (hxInj (h0.trans h1.symm)) (by decide)
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; ext i; fin_cases i <;> simp [h0, h1]
        · exact absurd (hxInj (h0.trans h1.symm)) (by decide)
      · rintro (rfl | rfl)
        · refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
            by decide⟩
        · refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
            by decide⟩
    rw [hzeros]
    decide
  · rintro ⟨c, hc, b, hEq⟩
    rw [factoredTypeIPoly_eq_sigmaPoly] at hEq
    have h2 := congr_fun (sigmaPoly_injective (ZMod 2) 2 hEq) 2
    simp only [Fin.val_two, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Nat.sub_self, pow_zero, mul_one] at h2
    exact hc h2.symm

end Papers.arxiv_2201_01930
