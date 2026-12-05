module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Generalization and Alternative
   Proof of Two Identities Posed by Sun", arXiv:2206.05021 (v3),
   https://arxiv.org/abs/2206.05021v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_05021.CirculantMinors
public import Papers.arxiv_2206_05021.RootSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational-Trigonometric Circulant Families and Residue Criterion

This module formalizes the general rational-trigonometric circulant family of Section 2 of Keqin
Liu's note (`arXiv:2206.05021v3`), its conjugation symmetry, the brace residue criterion for
Condition (ii) (`\eqref{eqn:abcEquiv}`), and the explicit $a = b = 1$ solution.

## Main declarations

- `Papers.arxiv_2206_05021.generalTrigCirculantFn`: general periodic function
  $f(k) = (a + b \zeta^{ck}) / (1 - \zeta^k)$ ($n \nmid k$, $0$ otherwise) (`\eqref{eqn:findABC}`).
- `Papers.arxiv_2206_05021.isZPeriodic_generalTrigCirculantFn`,
  `Papers.arxiv_2206_05021.generalTrigCirculantFn_conj_neg_of_real`, and
  `Papers.arxiv_2206_05021.generalTrigCirculantFn_conj_neg_of_int`: $n$-periodicity and
  conjugation symmetry $f(k) = \overline{f(-k)}$ for real/integer parameters $a, b$.
- `Papers.arxiv_2206_05021.circulantFnEigenvalue_generalTrigCirculantFn`,
  `Papers.arxiv_2206_05021.det_principalMinor_generalTrigCirculantFn`,
  `Papers.arxiv_2206_05021.sum_derangements_generalTrigCirculantFn`, and
  `Papers.arxiv_2206_05021.det_principalMinor_generalTrigCirculantFn_witness`: closed-form
  eigenvalues, principal minor determinant, derangement sum, and non-degenerate witness.
- `Papers.arxiv_2206_05021.braceMod`, `Papers.arxiv_2206_05021.braceMod_of_dvd`,
  `Papers.arxiv_2206_05021.braceMod_of_not_dvd`,
  `Papers.arxiv_2206_05021.braceMod_eq_of_modEq`,
  `Papers.arxiv_2206_05021.braceMod_mem_Icc`,
  `Papers.arxiv_2206_05021.sum_generalTrigCirculantFn_zpow_eq`,
  `Papers.arxiv_2206_05021.sum_generalTrigCirculantFn_zpow_eq_zero_iff`, and
  `Papers.arxiv_2206_05021.circulantFnEigenvalue_neg_eq_zero_of_abcEquiv`: brace residue $\{s\}$
  and the solvability equivalence `\eqref{eqn:abcEquiv}`.
- `Papers.arxiv_2206_05021.generalTrigCirculantFn_example_11_abcEquiv`,
  `Papers.arxiv_2206_05021.generalTrigCirculantFn_example_11_eigenvalue_zero`,
  `Papers.arxiv_2206_05021.det_principalMinor_generalTrigCirculantFn_example_11`, and
  `Papers.arxiv_2206_05021.generalTrigCirculantFn_example_11_witness`: explicit $a = b = 1$
  solution for odd $n > 1$ and witness for $n = 5$ and $n = 3$.

## Source correspondence

- `main.tex` Section 2 (`lines 189–220`, Equations `\eqref{eqn:findABC}` and `\eqref{eqn:abcEquiv}`,
  `arXiv:2206.05021v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05021

section TrigCirculantFamilies

/-- The general rational-trigonometric periodic function of Section 2 (`main.tex` lines 189–196,
`\eqref{eqn:findABC}`):
$f_n(k) = \frac{a + b \zeta^{ck}}{1 - \zeta^k}$ when $n \nmid k$ and $0$ when $n \mid k$. -/
@[expose]
noncomputable def generalTrigCirculantFn (n : ℕ) (ζ : ℂ) (a b : ℂ) (c : ℤ) (k : ℤ) : ℂ :=
  if (n : ℤ) ∣ k then 0 else (a + b * ζ ^ (c * k)) / (1 - ζ ^ k)

@[simp]
theorem generalTrigCirculantFn_apply (n : ℕ) (ζ : ℂ) (a b : ℂ) (c : ℤ) (k : ℤ) :
    generalTrigCirculantFn n ζ a b c k =
      if (n : ℤ) ∣ k then 0 else (a + b * ζ ^ (c * k)) / (1 - ζ ^ k) :=
  rfl

/-- `generalTrigCirculantFn` is $n$-periodic whenever $\zeta$ is a primitive $n$-th root of
unity. -/
theorem isZPeriodic_generalTrigCirculantFn {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℂ) (c : ℤ) :
    IsZPeriodic n (generalTrigCirculantFn n ζ a b c) := by
  intro i j hij
  simp only [generalTrigCirculantFn]
  have hdvd_iff : ((n : ℤ) ∣ i) ↔ ((n : ℤ) ∣ j) := hij.dvd_iff
  by_cases hdi : (n : ℤ) ∣ i
  · simp only [hdi, hdvd_iff.mp hdi, ↓reduceIte]
  · simp only [hdi, mt hdvd_iff.mpr hdi, ↓reduceIte]
    have hz1 : ζ ^ i = ζ ^ j := zpow_eq_zpow_of_modEq hζ hn hij
    have hz2 : ζ ^ (c * i) = ζ ^ (c * j) :=
      zpow_eq_zpow_of_modEq hζ hn (hij.mul_left c)
    rw [hz1, hz2]

/-- Conjugation symmetry $f(k) = \overline{f(-k)}$ (`main.tex` lines 179, 196) for real
parameters $a, b \in \mathbb{R}$. -/
theorem generalTrigCirculantFn_conj_neg_of_real {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℝ) (c k : ℤ) :
    generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c k =
      star (generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c (-k)) := by
  simp only [generalTrigCirculantFn, dvd_neg]
  split_ifs with hd
  · simp
  · have hstar : ∀ m : ℤ, star (ζ ^ m) = ζ ^ (-m) := fun m ↦ by
      have hconj : (starRingEnd ℂ) ζ = ζ⁻¹ :=
        (Complex.inv_eq_conj (hζ.norm'_eq_one hn.ne')).symm
      calc
        star (ζ ^ m) = (starRingEnd ℂ) (ζ ^ m) := rfl
        _ = ((starRingEnd ℂ) ζ) ^ m := map_zpow₀ (starRingEnd ℂ) ζ m
        _ = (ζ⁻¹) ^ m := by rw [hconj]
        _ = (ζ ^ m)⁻¹ := inv_zpow ζ m
        _ = ζ ^ (-m) := (zpow_neg ζ m).symm
    have hre : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ Complex.conj_ofReal x
    have hneg_ck : -(c * (-k)) = c * k := by ring
    have hneg_k : -(-k) = k := neg_neg k
    rw [star_div₀, star_add, star_mul, star_sub, star_one, hre a, hre b,
      hstar (c * (-k)), hstar (-k), hneg_ck, hneg_k, mul_comm (ζ ^ (c * k)) (b : ℂ)]

/-- Conjugation symmetry $f(k) = \overline{f(-k)}$ (`main.tex` lines 179, 196) for integer
parameters $a, b \in \mathbb{Z}$. -/
theorem generalTrigCirculantFn_conj_neg_of_int {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b c k : ℤ) :
    generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c k =
      star (generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c (-k)) := by
  simpa only [Complex.ofReal_intCast] using
    generalTrigCirculantFn_conj_neg_of_real hn hζ (a : ℝ) (b : ℝ) c k

private lemma sum_zpow_div_one_sub_pow_of_int {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (m : ℤ) :
    ∑ k ∈ Finset.Ico 1 n, ζ ^ ((k : ℤ) * m) / (1 - ζ ^ k) =
      let r := (m % (n : ℤ)).toNat
      if r = 0 then ((n : ℂ) - 1) / 2 else (r : ℂ) - ((n : ℂ) + 1) / 2 := by
  dsimp only
  set r := (m % (n : ℤ)).toNat
  have hr_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
  have hr_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
  have hr_cast : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_nat_lt : r < n := by omega
  have hrew : ∑ k ∈ Finset.Ico 1 n, ζ ^ ((k : ℤ) * m) / (1 - ζ ^ k) =
      ∑ k ∈ Finset.Ico 1 n, ζ ^ (k * r) / (1 - ζ ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← zpow_natCast]
    refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
    have hmod : (r : ℤ) ≡ m [ZMOD (n : ℤ)] := by
      rw [hr_cast]
      exact Int.mod_modEq m (n : ℤ)
    simpa [Nat.cast_mul] using (hmod.mul_left (k : ℤ)).symm
  rw [hrew]
  split_ifs with hr0
  · simp only [hr0, Nat.mul_zero, pow_zero, one_div]
    exact sum_inv_one_sub_pow hn hζ
  · exact sum_pow_div_one_sub_pow hn hζ (Nat.pos_of_ne_zero hr0) hr_nat_lt

private lemma circulantFnEigenvalue_eq_sum (n : ℕ) (f : ℤ → ℂ) (ζ : ℂ) (i : ℤ) :
    circulantFnEigenvalue n f ζ i = ∑ k : Fin n, f (k : ℤ) * ζ ^ (-((k : ℤ) * i)) :=
  rfl

/-- Closed-form Fourier eigenvalues of `generalTrigCirculantFn n ζ a b c` (`main.tex`
lines 172–220): letting $r_1 = (-i) \bmod n$ and $r_2 = (c - i) \bmod n$ in
$\{0, \ldots, n - 1\}$,
$$\lambda_i(M) = a \cdot \begin{cases} \frac{n - 1}{2}, & r_1 = 0, \\
r_1 - \frac{n + 1}{2}, & r_1 > 0 \end{cases}
+ b \cdot \begin{cases} \frac{n - 1}{2}, & r_2 = 0, \\
r_2 - \frac{n + 1}{2}, & r_2 > 0. \end{cases}$$ -/
theorem circulantFnEigenvalue_generalTrigCirculantFn {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℂ) (c i : ℤ) :
    let r₁ := ((-i) % (n : ℤ)).toNat
    let r₂ := ((c - i) % (n : ℤ)).toNat
    circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ i =
      a * (if r₁ = 0 then ((n : ℂ) - 1) / 2 else (r₁ : ℂ) - ((n : ℂ) + 1) / 2) +
        b * (if r₂ = 0 then ((n : ℂ) - 1) / 2 else (r₂ : ℂ) - ((n : ℂ) + 1) / 2) := by
  intro r₁ r₂
  have hsplit : circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ i =
      a * ∑ k ∈ Finset.Ico 1 n, ζ ^ ((k : ℤ) * (-i)) / (1 - ζ ^ k) +
        b * ∑ k ∈ Finset.Ico 1 n, ζ ^ ((k : ℤ) * (c - i)) / (1 - ζ ^ k) := by
    rw [circulantFnEigenvalue_eq_sum]
    simp only [generalTrigCirculantFn]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (if (n : ℤ) ∣ (k : ℤ) then 0 else (a + b * ζ ^ (c * (k : ℤ))) / (1 - ζ ^ (k : ℤ))) *
          ζ ^ (-((k : ℤ) * i))) n,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, dvd_zero, ↓reduceIte, zero_mul, zero_add]
    have hterm : ∀ k ∈ Finset.Ico 1 n,
        (if (n : ℤ) ∣ (k : ℤ) then 0 else (a + b * ζ ^ (c * (k : ℤ))) / (1 - ζ ^ (k : ℤ))) *
          ζ ^ (-((k : ℤ) * i)) =
        a * (ζ ^ ((k : ℤ) * (-i)) / (1 - ζ ^ k)) +
          b * (ζ ^ ((k : ℤ) * (c - i)) / (1 - ζ ^ k)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hndvd : ¬ ((n : ℤ) ∣ (k : ℤ)) := by
        intro hd
        exact absurd (Nat.le_of_dvd hk.1 (Int.ofNat_dvd.mp hd)) (by omega)
      simp only [hndvd, ↓reduceIte, zpow_natCast]
      have hz_add : ζ ^ (c * (k : ℤ)) * ζ ^ (-((k : ℤ) * i)) = ζ ^ ((k : ℤ) * (c - i)) := by
        rw [← zpow_add₀ (hζ.ne_zero (by omega))]
        congr 1
        ring
      have hmul1 : ζ ^ (-((k : ℤ) * i)) = ζ ^ ((k : ℤ) * (-i)) := by
        congr 1; ring
      calc
        (a + b * ζ ^ (c * (k : ℤ))) / (1 - ζ ^ k) * ζ ^ (-((k : ℤ) * i)) =
            (a * ζ ^ (-((k : ℤ) * i)) + b * (ζ ^ (c * (k : ℤ)) * ζ ^ (-((k : ℤ) * i)))) /
              (1 - ζ ^ k) := by ring
        _ = a * (ζ ^ ((k : ℤ) * (-i)) / (1 - ζ ^ k)) +
              b * (ζ ^ ((k : ℤ) * (c - i)) / (1 - ζ ^ k)) := by
            rw [hz_add, hmul1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, sum_zpow_div_one_sub_pow_of_int hn hζ (-i),
    sum_zpow_div_one_sub_pow_of_int hn hζ (c - i)]

theorem det_circulantFromFn_last_minor_eq_derangements {m : ℕ} {f : ℤ → ℂ}
    (hf0 : f 0 = 0) :
    (principalMinor (circulantFromFn (m + 1) f) (Fin.last m)).det =
      ∑ τ : derangements (Fin m),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin m, f (((j : ℕ) : ℤ) - ((τ.1 j : ℕ) : ℤ)) := by
  rw [Matrix.det_apply]
  have hsupport : ∀ σ : Equiv.Perm (Fin m), σ ∉ derangements (Fin m) →
      (Equiv.Perm.sign σ •
        ∏ i : Fin m, (principalMinor (circulantFromFn (m + 1) f) (Fin.last m)) (σ i) i) = 0 := by
    intro σ hσ
    rw [mem_derangements_iff_fixedPoints_eq_empty] at hσ
    obtain ⟨i0, hi0⟩ := Set.nonempty_iff_ne_empty.mpr hσ
    rw [Function.mem_fixedPoints_iff] at hi0
    have hprod0 : ∏ i : Fin m,
        (principalMinor (circulantFromFn (m + 1) f) (Fin.last m)) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [principalMinor_apply, circulantFromFn_apply, hi0, hf0]
    rw [hprod0, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ derangements (Fin m)))),
    ← Finset.sum_coe_sort]
  · refine Finset.sum_bij (fun τ _ ↦ (⟨(τ.val : Equiv.Perm (Fin m))⁻¹, by
        have hmem : (τ.val : Equiv.Perm (Fin m)) ∈ derangements (Fin m) :=
          (Finset.mem_filter.mp τ.2).2
        rw [mem_derangements_iff_fixedPoints_eq_empty]
        simpa using mem_derangements_iff_fixedPoints_eq_empty.mp hmem⟩ :
      derangements (Fin m))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ _ τ₂ _ h
      have hinv : (τ₁.val : Equiv.Perm (Fin m))⁻¹ = (τ₂.val : Equiv.Perm (Fin m))⁻¹ :=
        congrArg Subtype.val h
      exact Subtype.ext (inv_injective hinv)
    · intro τ _
      refine ⟨⟨(τ.1 : Equiv.Perm (Fin m))⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mem_derangements_iff_fixedPoints_eq_empty]
        simpa using mem_derangements_iff_fixedPoints_eq_empty.mp τ.2⟩⟩, Finset.mem_univ _,
        Subtype.ext (inv_inv τ.1)⟩
    · intro τ _
      rw [Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Fintype.prod_equiv (τ.val : Equiv.Perm (Fin m)) _ _ fun j ↦ ?_
      simp [principalMinor_apply, circulantFromFn_apply, Fin.succAbove_last]
  · intro σ _ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hsupport σ hmem

lemma not_dvd_succ_sub_of_ne {m : ℕ} {a b : Fin m} (hne : a ≠ b) :
    ¬ (((m + 1 : ℕ) : ℤ) ∣ (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
  intro hd
  have ha : (a : ℕ) < m := a.2
  have hb : (b : ℕ) < m := b.2
  obtain ⟨q, hq⟩ := hd
  rcases q with (_ | _ | q) | q <;> try rw [Int.ofNat_eq_natCast] at hq
  · have : (a : ℕ) = (b : ℕ) := by omega
    exact hne (Fin.ext this)
  · omega
  · push_cast at hq
    have : 2 * ((m : ℤ) + 1) ≤ ((m : ℤ) + 1) * ((q : ℤ) + 1 + 1) := by nlinarith
    omega
  · have hneg : Int.negSucc q = -((q : ℤ) + 1) := Int.negSucc_eq q
    rw [hneg] at hq
    have : ((m + 1 : ℕ) : ℤ) * -((q : ℤ) + 1) ≤ -((m + 1 : ℕ) : ℤ) := by nlinarith
    omega

/-- Principal minor determinant formula for the general rational-trigonometric circulant family
(`main.tex` lines 172–220): for $n = m + 1 > 1$, primitive $n$-th root $\zeta$, parameters
$a, b \in \mathbb{C}$ and $c \in \mathbb{Z}$, if the $s$-th Fourier eigenvalue vanishes, then
every $(j, j)$-principal minor determinant equals $\frac{1}{n} \prod_{i \neq s} \lambda_i$. -/
theorem det_principalMinor_generalTrigCirculantFn {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (a b : ℂ) (c : ℤ) {s : Fin (m + 1)}
    (hzero :
      let r₁ := ((-((s : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ)).toNat
      let r₂ := ((c - ((s : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ)).toNat
      a * (if r₁ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
        else (r₁ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) +
      b * (if r₂ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
        else (r₂ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) = 0)
    (j : Fin (m + 1)) :
    (principalMinor
      (circulantFromFn (m + 1) (generalTrigCirculantFn (m + 1) ζ a b c)) j).det =
      ((m + 1 : ℂ))⁻¹ * ∏ i : Fin m,
        let idx : ℤ := ((s.succAbove i : Fin (m + 1)) : ℤ)
        let r₁ := ((-idx) % ((m + 1 : ℕ) : ℤ)).toNat
        let r₂ := ((c - idx) % ((m + 1 : ℕ) : ℤ)).toNat
        a * (if r₁ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
          else (r₁ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) +
        b * (if r₂ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
          else (r₂ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) := by
  have hf_per : IsZPeriodic (m + 1) (generalTrigCirculantFn (m + 1) ζ a b c) :=
    isZPeriodic_generalTrigCirculantFn (by omega) hζ a b c
  have hzero' :
      circulantFnEigenvalue (m + 1) (generalTrigCirculantFn (m + 1) ζ a b c) ζ (s : ℤ) = 0 := by
    rw [circulantFnEigenvalue_generalTrigCirculantFn (by omega : 1 < m + 1) hζ a b c (s : ℤ)]
    exact hzero
  rw [det_principalMinor_circulant hζ hf_per hzero' j]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact circulantFnEigenvalue_generalTrigCirculantFn (by omega : 1 < m + 1) hζ a b c
    ((s.succAbove i : Fin (m + 1)) : ℤ)

/-- Derangement sum specialization ($j = \mathrm{last}$) of
`det_principalMinor_generalTrigCirculantFn` (`main.tex` lines 172–220). -/
theorem sum_derangements_generalTrigCirculantFn {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) (a b : ℂ) (c : ℤ) {s : Fin (m + 1)}
    (hzero :
      let r₁ := ((-((s : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ)).toNat
      let r₂ := ((c - ((s : ℕ) : ℤ)) % ((m + 1 : ℕ) : ℤ)).toNat
      a * (if r₁ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
        else (r₁ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) +
      b * (if r₂ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
        else (r₂ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) = 0) :
    ∑ τ : derangements (Fin m),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ k : Fin m,
            (a + b * ζ ^ (c * (((k : ℕ) : ℤ) - ((τ.1 k : ℕ) : ℤ)))) /
              (1 - ζ ^ (((k : ℕ) : ℤ) - ((τ.1 k : ℕ) : ℤ))) =
      ((m + 1 : ℂ))⁻¹ * ∏ i : Fin m,
        let idx : ℤ := ((s.succAbove i : Fin (m + 1)) : ℤ)
        let r₁ := ((-idx) % ((m + 1 : ℕ) : ℤ)).toNat
        let r₂ := ((c - idx) % ((m + 1 : ℕ) : ℤ)).toNat
        a * (if r₁ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
          else (r₁ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) +
        b * (if r₂ = 0 then (((m + 1 : ℕ) : ℂ) - 1) / 2
          else (r₂ : ℂ) - (((m + 1 : ℕ) : ℂ) + 1) / 2) := by
  have hdet := det_principalMinor_generalTrigCirculantFn hm hζ a b c hzero (Fin.last m)
  have hf0 : generalTrigCirculantFn (m + 1) ζ a b c 0 = 0 := by
    simp [generalTrigCirculantFn]
  rw [det_circulantFromFn_last_minor_eq_derangements hf0] at hdet
  have hLHS :
      ∑ τ : derangements (Fin m),
          (Equiv.Perm.sign τ.1 : ℂ) *
            ∏ k : Fin m,
              generalTrigCirculantFn (m + 1) ζ a b c (((k : ℕ) : ℤ) - ((τ.1 k : ℕ) : ℤ)) =
        ∑ τ : derangements (Fin m),
          (Equiv.Perm.sign τ.1 : ℂ) *
            ∏ k : Fin m,
              (a + b * ζ ^ (c * (((k : ℕ) : ℤ) - ((τ.1 k : ℕ) : ℤ)))) /
                (1 - ζ ^ (((k : ℕ) : ℤ) - ((τ.1 k : ℕ) : ℤ))) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hndvd := not_dvd_succ_sub_of_ne (m := m) (Ne.symm (τ.2 k))
    simp only [generalTrigCirculantFn, hndvd, ↓reduceIte]
  exact hLHS.symm.trans hdet

/-- Unconditional non-degenerate joint-hypothesis witness for
`det_principalMinor_generalTrigCirculantFn` with $m = 3$ ($n = 4$), $\zeta = i$, $a = -3$,
$b = 1$, $c = 1$, $s = 1$, $j = 3$, and minor determinant $\det M_3 = -12 \neq 0$. -/
theorem det_principalMinor_generalTrigCirculantFn_witness :
    let f := generalTrigCirculantFn (3 + 1) Complex.I (-3) 1 1
    let r₁ := ((-(((1 : Fin 4) : ℕ) : ℤ)) % ((3 + 1 : ℕ) : ℤ)).toNat
    let r₂ := (((1 : ℤ) - (((1 : Fin 4) : ℕ) : ℤ)) % ((3 + 1 : ℕ) : ℤ)).toNat
    (0 : ℕ) < 3 ∧
      IsPrimitiveRoot Complex.I (3 + 1) ∧
      IsZPeriodic 4 f ∧
      HasCirculantSymmetry 4 f ∧
      ((-3 : ℂ) * (if r₁ = 0 then (((3 + 1 : ℕ) : ℂ) - 1) / 2
          else (r₁ : ℂ) - (((3 + 1 : ℕ) : ℂ) + 1) / 2) +
        (1 : ℂ) * (if r₂ = 0 then (((3 + 1 : ℕ) : ℂ) - 1) / 2
          else (r₂ : ℂ) - (((3 + 1 : ℕ) : ℂ) + 1) / 2) = 0) ∧
      (principalMinor (circulantFromFn (3 + 1) f) (3 : Fin 4)).det = -12 ∧
      (principalMinor (circulantFromFn (3 + 1) f) (3 : Fin 4)).det ≠ 0 := by
  intro f r₁ r₂
  have hζ : IsPrimitiveRoot Complex.I (3 + 1) := Complex.isPrimitiveRoot_I
  have hf_per : IsZPeriodic 4 f := isZPeriodic_generalTrigCirculantFn (by omega) hζ (-3) 1 1
  have hsym : HasCirculantSymmetry 4 f := hasCirculantSymmetry_of_isZPeriodic (by omega) hf_per
  have hzero :
      (-3 : ℂ) * (if r₁ = 0 then (((3 + 1 : ℕ) : ℂ) - 1) / 2
          else (r₁ : ℂ) - (((3 + 1 : ℕ) : ℂ) + 1) / 2) +
        (1 : ℂ) * (if r₂ = 0 then (((3 + 1 : ℕ) : ℂ) - 1) / 2
          else (r₂ : ℂ) - (((3 + 1 : ℕ) : ℂ) + 1) / 2) = 0 := by
    dsimp only [r₁, r₂]
    norm_num
  have hdet_eq := det_principalMinor_generalTrigCirculantFn (m := 3) (by omega) hζ (-3) 1 1
    (s := (1 : Fin 4)) hzero (3 : Fin 4)
  have hdet : (principalMinor (circulantFromFn (3 + 1) f) (3 : Fin 4)).det = -12 := by
    rw [hdet_eq, Fin.prod_univ_three]
    norm_num [Fin.succAbove]
  exact ⟨by omega, hζ, hf_per, hsym, hzero, hdet, by rw [hdet]; norm_num⟩


/-- The 1-based residue representative $\{s\} \in \{1, \ldots, n\}$ of Section 2 (`main.tex`
lines 201–206): $\{s\} = k$ when $s \equiv k \pmod{n}$ with $1 \le k < n$, and $\{s\} = n$ when
$n \mid s$. -/
@[expose]
def braceMod (n : ℕ) (s : ℤ) : ℕ :=
  if s % (n : ℤ) = 0 then n else (s % (n : ℤ)).toNat

/-- When $n \mid s$, `braceMod n s = n`. -/
theorem braceMod_of_dvd (n : ℕ) {s : ℤ} (hd : (n : ℤ) ∣ s) : braceMod n s = n := by
  simp [braceMod, Int.emod_eq_zero_of_dvd hd]

/-- When $n \nmid s$, `braceMod n s = (s % n).toNat`. -/
theorem braceMod_of_not_dvd (n : ℕ) {s : ℤ} (hnd : ¬ ((n : ℤ) ∣ s)) :
    braceMod n s = (s % (n : ℤ)).toNat := by
  have hne : s % (n : ℤ) ≠ 0 := fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
  simp [braceMod, hne]

/-- If $1 \le k < n$ and $s \equiv k \pmod{n}$, then `braceMod n s = k`. -/
theorem braceMod_eq_of_modEq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {s : ℤ}
    (hs : s ≡ (k : ℤ) [ZMOD (n : ℤ)]) :
    braceMod n s = k := by
  have hmod : s % (n : ℤ) = (k : ℤ) := by
    change s % (n : ℤ) = (k : ℤ) % (n : ℤ) at hs
    rw [hs, Int.emod_eq_of_lt (by omega) (by omega)]
  have hk0 : k ≠ 0 := by omega
  simp [braceMod, hmod, hk0]

/-- For $n > 0$ and any $s \in \mathbb{Z}$, `braceMod n s` lies in $\{1, \ldots, n\}$. -/
theorem braceMod_mem_Icc {n : ℕ} (hn : 0 < n) (s : ℤ) :
    1 ≤ braceMod n s ∧ braceMod n s ≤ n := by
  rw [braceMod]
  split_ifs with h0
  · omega
  · have hge : 0 ≤ s % (n : ℤ) := Int.emod_nonneg s (by omega)
    have hlt : s % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos s (by omega)
    omega

/-- `braceMod n s` is congruent to $s$ modulo $n$. -/
theorem braceMod_modEq {n : ℕ} (hn : 0 < n) (s : ℤ) :
    (braceMod n s : ℤ) ≡ s [ZMOD (n : ℤ)] := by
  rw [braceMod]
  split_ifs with h0
  · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
    rw [Int.modEq_iff_dvd]
    exact ⟨q - 1, by rw [hq]; ring⟩
  · have hge : 0 ≤ s % (n : ℤ) := Int.emod_nonneg s (by omega)
    rw [Int.toNat_of_nonneg hge]
    exact Int.mod_modEq s (n : ℤ)

private lemma circulant_branch_eq_braceMod {n : ℕ} (hn : 1 < n) (m : ℤ) :
    let r := (m % (n : ℤ)).toNat
    (if r = 0 then ((n : ℂ) - 1) / 2 else (r : ℂ) - ((n : ℂ) + 1) / 2) =
      (braceMod n m : ℂ) - ((n : ℂ) + 1) / 2 := by
  dsimp only
  have hge : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
  by_cases hm0 : m % (n : ℤ) = 0
  · simp only [hm0, Int.toNat_zero, ↓reduceIte, braceMod]
    ring
  · have hr0 : (m % (n : ℤ)).toNat ≠ 0 := by omega
    simp only [hr0, ↓reduceIte, braceMod, hm0]

/-- Evaluation of $\sum_{k=0}^{n-1} f(k) \zeta^{ks}$ in terms of `braceMod` (`main.tex`
lines 197–207):
$$\sum_{k=0}^{n-1} f(k) \zeta^{ks} =
a\left(\{s\} - \frac{n+1}{2}\right) + b\left(\{c + s\} - \frac{n+1}{2}\right).$$ -/
theorem sum_generalTrigCirculantFn_zpow_eq {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℂ) (c s : ℤ) :
    ∑ k ∈ Finset.range n, generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * s) =
      a * ((braceMod n s : ℂ) - ((n : ℂ) + 1) / 2) +
        b * ((braceMod n (c + s) : ℂ) - ((n : ℂ) + 1) / 2) := by
  have heig :
      ∑ k ∈ Finset.range n, generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * s) =
        circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ (-s) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * s)) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [neg_neg]
  rw [heig, circulantFnEigenvalue_generalTrigCirculantFn hn hζ a b c (-s)]
  have h1 : ((-(-s)) % (n : ℤ)).toNat = (s % (n : ℤ)).toNat := by simp
  have h2 : ((c - (-s)) % (n : ℤ)).toNat = ((c + s) % (n : ℤ)).toNat := by
    rw [sub_neg_eq_add]
  rw [h1, h2, circulant_branch_eq_braceMod hn s, circulant_branch_eq_braceMod hn (c + s)]

/-- Closed-form expression for `circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ i`
using `braceMod`. -/
theorem circulantFnEigenvalue_generalTrigCirculantFn_eq_braceMod {n : ℕ} (hn : 1 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a b : ℂ) (c i : ℤ) :
    circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ i =
      a * ((braceMod n (-i) : ℂ) - ((n : ℂ) + 1) / 2) +
        b * ((braceMod n (c - i) : ℂ) - ((n : ℂ) + 1) / 2) := by
  have heig :
      circulantFnEigenvalue n (generalTrigCirculantFn n ζ a b c) ζ i =
        ∑ k ∈ Finset.range n,
          generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * (-i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * (-i))) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_neg]
  rw [heig, sum_generalTrigCirculantFn_zpow_eq hn hζ a b c (-i), ← sub_eq_add_neg]

/-- Solvability equivalence `\eqref{eqn:abcEquiv}` (`main.tex` lines 197–207):
$\sum_{k=0}^{n-1} f(k) \zeta^{ks} = 0$ holds if and only if
$a\{s\} + b\{c + s\} = (a + b) \frac{n + 1}{2}$. -/
theorem sum_generalTrigCirculantFn_zpow_eq_zero_iff {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℂ) (c s : ℤ) :
    ∑ k ∈ Finset.range n, generalTrigCirculantFn n ζ a b c (k : ℤ) * ζ ^ ((k : ℤ) * s) = 0 ↔
      a * (braceMod n s : ℂ) + b * (braceMod n (c + s) : ℂ) =
        (a + b) * (((n : ℂ) + 1) / 2) := by
  rw [sum_generalTrigCirculantFn_zpow_eq hn hζ a b c s]
  have halg :
      a * ((braceMod n s : ℂ) - ((n : ℂ) + 1) / 2) +
          b * ((braceMod n (c + s) : ℂ) - ((n : ℂ) + 1) / 2) =
        (a * (braceMod n s : ℂ) + b * (braceMod n (c + s) : ℂ)) -
          (a + b) * (((n : ℂ) + 1) / 2) := by
    ring
  rw [halg, sub_eq_zero]

/-- Integer-parameter criterion for Condition (ii) (`main.tex` lines 197–207): for odd $n > 1$
and $a, b, c, s \in \mathbb{Z}$, a solution to `\eqref{eqn:abcEquiv}` yields
$\lambda_{-s}(M) = 0$. -/
theorem circulantFnEigenvalue_neg_eq_zero_of_abcEquiv {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a b c s : ℤ)
    (habc :
      a * (braceMod n s : ℤ) + b * (braceMod n (c + s) : ℤ) =
        (a + b) * (((n : ℤ) + 1) / 2)) :
    circulantFnEigenvalue n (generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c) ζ (-s) = 0 := by
  have heig :
      circulantFnEigenvalue n (generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c) ζ (-s) =
        ∑ k ∈ Finset.range n,
          generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c (k : ℤ) * ζ ^ ((k : ℤ) * s) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      generalTrigCirculantFn n ζ (a : ℂ) (b : ℂ) c (k : ℤ) * ζ ^ ((k : ℤ) * s)) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [neg_neg]
  rw [heig, sum_generalTrigCirculantFn_zpow_eq_zero_iff hn hζ (a : ℂ) (b : ℂ) c s]
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = (k : ℤ) + 1 := by omega
  have hcast := congrArg (Int.cast : ℤ → ℂ) habc
  rw [hdiv] at hcast
  push_cast at hcast ⊢
  linear_combination hcast

/-- Explicit solution of `\eqref{eqn:abcEquiv}` for $a = b = 1$ (`main.tex` lines 207–220):
for every odd $n > 1$, taking $c = (n - 1)/2$ and $s = (n + 3)/4$ when $n \equiv 1 \pmod{4}$ and
$c = (n + 1)/2$ and $s = (n + 1)/4$ when $n \equiv 3 \pmod{4}$ gives $\{s\} + \{c + s\} = n + 1$.
-/
theorem generalTrigCirculantFn_example_11_abcEquiv {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    let c : ℤ := if n % 4 = 1 then (((n - 1) / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ)
    let s : ℤ := if n % 4 = 1 then (((n + 3) / 4 : ℕ) : ℤ) else (((n + 1) / 4 : ℕ) : ℤ)
    (braceMod n s : ℤ) + (braceMod n (c + s) : ℤ) = (n : ℤ) + 1 := by
  intro c s
  obtain ⟨k, rfl⟩ := hodd
  by_cases hmod4 : (2 * k + 1) % 4 = 1
  · have hc_eq : c = ((((2 * k + 1 - 1) / 2 : ℕ)) : ℤ) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hmod4 h
    have hs_eq : s = ((((2 * k + 1 + 3) / 4 : ℕ)) : ℤ) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hmod4 h
    have hcs_eq : c + s = ((((2 * k + 1 - 1) / 2 + (2 * k + 1 + 3) / 4 : ℕ)) : ℤ) := by
      rw [hc_eq, hs_eq]; push_cast; ring
    have hbs : braceMod (2 * k + 1) s = (2 * k + 1 + 3) / 4 := by
      rw [hs_eq]
      exact braceMod_eq_of_modEq (by omega) (by omega) rfl
    have hbcs :
        braceMod (2 * k + 1) (c + s) = (2 * k + 1 - 1) / 2 + (2 * k + 1 + 3) / 4 := by
      rw [hcs_eq]
      exact braceMod_eq_of_modEq (by omega) (by omega) rfl
    rw [hbs, hbcs]
    omega
  · have hc_eq : c = ((((2 * k + 1 + 1) / 2 : ℕ)) : ℤ) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hmod4
    have hs_eq : s = ((((2 * k + 1 + 1) / 4 : ℕ)) : ℤ) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hmod4
    have hcs_eq : c + s = ((((2 * k + 1 + 1) / 2 + (2 * k + 1 + 1) / 4 : ℕ)) : ℤ) := by
      rw [hc_eq, hs_eq]; push_cast; ring
    have hbs : braceMod (2 * k + 1) s = (2 * k + 1 + 1) / 4 := by
      rw [hs_eq]
      exact braceMod_eq_of_modEq (by omega) (by omega) rfl
    have hle : (2 * k + 1 + 1) / 2 + (2 * k + 1 + 1) / 4 ≤ 2 * k + 1 := by omega
    have hbcs :
        braceMod (2 * k + 1) (c + s) = (2 * k + 1 + 1) / 2 + (2 * k + 1 + 1) / 4 := by
      rw [hcs_eq]
      by_cases hlt : (2 * k + 1 + 1) / 2 + (2 * k + 1 + 1) / 4 < 2 * k + 1
      · exact braceMod_eq_of_modEq (by omega) hlt rfl
      · have heq : (2 * k + 1 + 1) / 2 + (2 * k + 1 + 1) / 4 = 2 * k + 1 := by omega
        rw [heq]
        exact braceMod_of_dvd (2 * k + 1) (dvd_refl _)
    rw [hbs, hbcs]
    omega

/-- Vanishing Fourier eigenvalue $\lambda_{-s}(M) = 0$ for the explicit $a = b = 1$ example
(`main.tex` lines 207–220). -/
theorem generalTrigCirculantFn_example_11_eigenvalue_zero {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    let c : ℤ := if n % 4 = 1 then (((n - 1) / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ)
    let s : ℤ := if n % 4 = 1 then (((n + 3) / 4 : ℕ) : ℤ) else (((n + 1) / 4 : ℕ) : ℤ)
    circulantFnEigenvalue n (generalTrigCirculantFn n ζ 1 1 c) ζ (-s) = 0 := by
  intro c s
  have habc : (braceMod n s : ℤ) + (braceMod n (c + s) : ℤ) = (n : ℤ) + 1 :=
    generalTrigCirculantFn_example_11_abcEquiv hn hodd
  have habc' :
      1 * (braceMod n s : ℤ) + 1 * (braceMod n (c + s) : ℤ) =
        (1 + 1) * (((n : ℤ) + 1) / 2) := by
    obtain ⟨k, rfl⟩ := hodd
    have hdiv : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = (k : ℤ) + 1 := by omega
    rw [hdiv]
    omega
  simpa using circulantFnEigenvalue_neg_eq_zero_of_abcEquiv hn hodd hζ 1 1 c s habc'

/-- Principal minor determinant formula for the explicit $a = b = 1$ family (`main.tex`
lines 207–220), obtained from `det_principalMinor_circulant_of_int` at $s' = -s$. -/
theorem det_principalMinor_generalTrigCirculantFn_example_11 {n : ℕ} (hn : 1 < n)
    (hodd : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    let c : ℤ := if n % 4 = 1 then (((n - 1) / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ)
    let s : ℤ := if n % 4 = 1 then (((n + 3) / 4 : ℕ) : ℤ) else (((n + 1) / 4 : ℕ) : ℤ)
    (Matrix.of fun a b : ((Finset.Icc 1 n).erase j) ↦
        generalTrigCirculantFn n ζ 1 1 c ((a.1 : ℤ) - (b.1 : ℤ))).det =
      (n : ℂ)⁻¹ *
        ∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ ↦ ¬ ((n : ℤ) ∣ ((i : ℤ) - (-s)))),
          circulantFnEigenvalue n (generalTrigCirculantFn n ζ 1 1 c) ζ (i : ℤ) := by
  intro c s
  have hf_per := isZPeriodic_generalTrigCirculantFn (by omega) hζ 1 1 c
  have hzero := generalTrigCirculantFn_example_11_eigenvalue_zero hn hodd hζ
  exact det_principalMinor_circulant_of_int hn hζ hf_per hzero hj

/-- Rational `braceMod` product evaluation of `det_principalMinor_generalTrigCirculantFn_example_11`
for the explicit $a = b = 1$ family (`main.tex` lines 207–220). -/
theorem det_principalMinor_generalTrigCirculantFn_example_11_eq_braceMod {n : ℕ} (hn : 1 < n)
    (hodd : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    let c : ℤ := if n % 4 = 1 then (((n - 1) / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ)
    let s : ℤ := if n % 4 = 1 then (((n + 3) / 4 : ℕ) : ℤ) else (((n + 1) / 4 : ℕ) : ℤ)
    (Matrix.of fun a b : ((Finset.Icc 1 n).erase j) ↦
        generalTrigCirculantFn n ζ 1 1 c ((a.1 : ℤ) - (b.1 : ℤ))).det =
      (n : ℂ)⁻¹ *
        ∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ ↦ ¬ ((n : ℤ) ∣ ((i : ℤ) - (-s)))),
          ((braceMod n (-(i : ℤ)) : ℂ) + (braceMod n (c - (i : ℤ)) : ℂ) - ((n : ℂ) + 1)) := by
  intro c s
  rw [det_principalMinor_generalTrigCirculantFn_example_11 hn hodd hζ hj]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [circulantFnEigenvalue_generalTrigCirculantFn_eq_braceMod hn hζ 1 1 c (i : ℤ)]
  ring

/-- Non-vacuity witness for the explicit $a = b = 1$ family (`main.tex` lines 207–220) in both
congruence classes: $n = 5 \equiv 1 \pmod 4$ ($c = 2, s = 2$, $\det M_1 = 4/5 \neq 0$) and
$n = 3 \equiv 3 \pmod 4$ ($c = 2, s = 1$, $\det M_1 = -1/3 \neq 0$). -/
theorem generalTrigCirculantFn_example_11_witness :
    let ζ₅ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let ζ₃ := Complex.exp (2 * Real.pi * Complex.I / 3)
    IsPrimitiveRoot ζ₅ 5 ∧
      IsZPeriodic 5 (generalTrigCirculantFn 5 ζ₅ 1 1 2) ∧
      (braceMod 5 2 : ℤ) + (braceMod 5 (2 + 2) : ℤ) = 5 + 1 ∧
      circulantFnEigenvalue 5 (generalTrigCirculantFn 5 ζ₅ 1 1 2) ζ₅ (-2) = 0 ∧
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 5).erase 1) ↦
        generalTrigCirculantFn 5 ζ₅ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det = 4 / 5 ∧
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 5).erase 1) ↦
        generalTrigCirculantFn 5 ζ₅ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det ≠ 0 ∧
    IsPrimitiveRoot ζ₃ 3 ∧
      IsZPeriodic 3 (generalTrigCirculantFn 3 ζ₃ 1 1 2) ∧
      (braceMod 3 1 : ℤ) + (braceMod 3 (2 + 1) : ℤ) = 3 + 1 ∧
      circulantFnEigenvalue 3 (generalTrigCirculantFn 3 ζ₃ 1 1 2) ζ₃ (-1) = 0 ∧
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 3).erase 1) ↦
        generalTrigCirculantFn 3 ζ₃ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det = -(1 / 3) ∧
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 3).erase 1) ↦
        generalTrigCirculantFn 3 ζ₃ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det ≠ 0 := by
  intro ζ₅ ζ₃
  have hζ₅ : IsPrimitiveRoot ζ₅ 5 := by
    simpa [ζ₅] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hζ₃ : IsPrimitiveRoot ζ₃ 3 := by
    simpa [ζ₃] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hper₅ : IsZPeriodic 5 (generalTrigCirculantFn 5 ζ₅ 1 1 2) :=
    isZPeriodic_generalTrigCirculantFn (by omega) hζ₅ 1 1 2
  have hper₃ : IsZPeriodic 3 (generalTrigCirculantFn 3 ζ₃ 1 1 2) :=
    isZPeriodic_generalTrigCirculantFn (by omega) hζ₃ 1 1 2
  have habc₅ : (braceMod 5 2 : ℤ) + (braceMod 5 (2 + 2) : ℤ) = 5 + 1 := by
    simpa using generalTrigCirculantFn_example_11_abcEquiv (n := 5) (by omega) (by decide)
  have habc₃ : (braceMod 3 1 : ℤ) + (braceMod 3 (2 + 1) : ℤ) = 3 + 1 := by
    simpa using generalTrigCirculantFn_example_11_abcEquiv (n := 3) (by omega) (by decide)
  have hzero₅ : circulantFnEigenvalue 5 (generalTrigCirculantFn 5 ζ₅ 1 1 2) ζ₅ (-2) = 0 := by
    simpa using generalTrigCirculantFn_example_11_eigenvalue_zero (n := 5) (by omega)
      (by decide) hζ₅
  have hzero₃ : circulantFnEigenvalue 3 (generalTrigCirculantFn 3 ζ₃ 1 1 2) ζ₃ (-1) = 0 := by
    simpa using generalTrigCirculantFn_example_11_eigenvalue_zero (n := 3) (by omega)
      (by decide) hζ₃
  have hdet₅ :
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 5).erase 1) ↦
        generalTrigCirculantFn 5 ζ₅ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det = 4 / 5 := by
    have h := det_principalMinor_generalTrigCirculantFn_example_11_eq_braceMod (n := 5) (by omega)
      (by decide) hζ₅ (j := 1) (by decide)
    have hc : (if (5 : ℕ) % 4 = 1 then (((5 - 1) / 2 : ℕ) : ℤ) else (((5 + 1) / 2 : ℕ) : ℤ)) =
        2 := by decide
    have hs : (if (5 : ℕ) % 4 = 1 then (((5 + 3) / 4 : ℕ) : ℤ) else (((5 + 1) / 4 : ℕ) : ℤ)) =
        2 := by decide
    have hfin : (Finset.Icc 1 5).filter (fun i : ℕ ↦ ¬ (((5 : ℕ) : ℤ) ∣ ((i : ℤ) - (-2)))) =
        {1, 2, 4, 5} := by
      decide
    dsimp only at h
    rw [hc, hs, hfin] at h
    rw [h]
    norm_num [braceMod]
  have hdet₃ :
      (Matrix.of fun a b : ((Finset.Icc (1 : ℕ) 3).erase 1) ↦
        generalTrigCirculantFn 3 ζ₃ 1 1 2 ((a.1 : ℤ) - (b.1 : ℤ))).det = -(1 / 3) := by
    have h := det_principalMinor_generalTrigCirculantFn_example_11_eq_braceMod (n := 3) (by omega)
      (by decide) hζ₃ (j := 1) (by decide)
    have hc : (if (3 : ℕ) % 4 = 1 then (((3 - 1) / 2 : ℕ) : ℤ) else (((3 + 1) / 2 : ℕ) : ℤ)) =
        2 := by decide
    have hs : (if (3 : ℕ) % 4 = 1 then (((3 + 3) / 4 : ℕ) : ℤ) else (((3 + 1) / 4 : ℕ) : ℤ)) =
        1 := by decide
    have hfin : (Finset.Icc 1 3).filter (fun i : ℕ ↦ ¬ (((3 : ℕ) : ℤ) ∣ ((i : ℤ) - (-1)))) =
        {1, 3} := by
      decide
    dsimp only at h
    rw [hc, hs, hfin] at h
    rw [h]
    norm_num [braceMod]
  refine ⟨hζ₅, hper₅, habc₅, hzero₅, hdet₅, ?_, hζ₃, hper₃, habc₃, hzero₃, hdet₃, ?_⟩
  · rw [hdet₅]; norm_num
  · rw [hdet₃]; norm_num

end TrigCirculantFamilies

end Papers.arxiv_2206_05021
