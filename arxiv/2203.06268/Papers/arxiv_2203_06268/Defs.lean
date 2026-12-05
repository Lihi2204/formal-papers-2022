module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Coprime Permutations: Core Definitions, Even-Odd Reduction, and Parameter Bounds

Core definitions and foundational lemmas for enumerating coprime permutations on
$[n] = \{1,\dots,n\}$, following Ashwin Sah and Mehtaab Sawhney,
*Enumerating coprime permutations* (arXiv:2203.06268).

## Main declarations

- **Intervals and coprime permutation counts**: `Papers.arxiv_2203_06268.intervalSet`,
  `Papers.arxiv_2203_06268.oddIntervalSet`, `Papers.arxiv_2203_06268.IsCoprimePerm`,
  `Papers.arxiv_2203_06268.coprimePermCount`,
  `Papers.arxiv_2203_06268.IsCoprimeOddBij`, `Papers.arxiv_2203_06268.coprimeOddCount`, and
  small-value checks
  (`coprimePermCount_{zero,one,two,three,four}`, `coprimeOddCount_{zero,one,two}`).
- **Pomerance's even-odd reduction**: `Papers.arxiv_2203_06268.coprimePermEvenEquiv`,
  `Papers.arxiv_2203_06268.coprimePermCount_two_mul` ($C(2n) = C_0(n)^2$), and
  `Papers.arxiv_2203_06268.coprimePermCount_two_mul_add_one` ($2 C_0(n - 1)^2 \le C(2n + 1)$ for
  $n \ge 1$).
- **Parameters and prime-divisor classes**: `Papers.arxiv_2203_06268.paramW`,
`Papers.arxiv_2203_06268.paramKReal`,
  `Papers.arxiv_2203_06268.paramK`, `Papers.arxiv_2203_06268.paramAlpha`,
  `Papers.arxiv_2203_06268.primesW`, `Papers.arxiv_2203_06268.oddPrimesW`,
  `Papers.arxiv_2203_06268.smallPrimeDivisors`, `Papers.arxiv_2203_06268.smallOddPrimeDivisors`,
  and the classes
  `Papers.arxiv_2203_06268.classA`, `Papers.arxiv_2203_06268.classAGe`,
  `Papers.arxiv_2203_06268.classB`, `Papers.arxiv_2203_06268.classBGe`,
  `Papers.arxiv_2203_06268.classC`, `Papers.arxiv_2203_06268.classCGe` with membership,
  disjointness, and partition sums.
- **Large prime reciprocal sum and eventual parameter bounds**:
  `Papers.arxiv_2203_06268.sum_inv_prime_dvd_gt_W_lt`, `Papers.arxiv_2203_06268.tendsto_paramW`,
  `Papers.arxiv_2203_06268.tendsto_paramKReal`, `Papers.arxiv_2203_06268.tendsto_paramK`,
  `Papers.arxiv_2203_06268.tendsto_paramAlpha`,
  `Papers.arxiv_2203_06268.eventually_paramW_pow_paramK_le`,
  `Papers.arxiv_2203_06268.eventually_paramAlpha_le_exp_neg_sqrt`,
  `Papers.arxiv_2203_06268.eventually_exp_neg_sqrt_le_paramAlpha`,
  `Papers.arxiv_2203_06268.eventually_paramAlpha_le_inv_paramW_pow`,
  `Papers.arxiv_2203_06268.eventually_card_powerset_lt_k_le`,
  `Papers.arxiv_2203_06268.eventually_card_powerset_lt_k_le_rpow`.

## Source correspondence

Formalizes the definitions and preliminary lemmas of `main.tex`
(arXiv:2203.06268):
-  (Section 1, lines 166–168):
`Papers.arxiv_2203_06268.IsCoprimePerm`,
  `Papers.arxiv_2203_06268.coprimePermCount`.
-  (Section 2.1, lines 212–218): `Papers.arxiv_2203_06268.paramW`,
  `Papers.arxiv_2203_06268.paramKReal`, `Papers.arxiv_2203_06268.paramK`,
  `Papers.arxiv_2203_06268.paramAlpha`, `Papers.arxiv_2203_06268.primesW`,
  `Papers.arxiv_2203_06268.classA`, `Papers.arxiv_2203_06268.classAGe`.
-  (Section 3.1, lines 311–313):
`Papers.arxiv_2203_06268.oddIntervalSet`,
  `Papers.arxiv_2203_06268.IsCoprimeOddBij`, `Papers.arxiv_2203_06268.coprimeOddCount`,
  `Papers.arxiv_2203_06268.coprimePermEvenEquiv`,
  `Papers.arxiv_2203_06268.coprimePermCount_two_mul`,
  `Papers.arxiv_2203_06268.coprimePermCount_two_mul_add_one`.
-  (Section 3.1, lines 315–318): `Papers.arxiv_2203_06268.oddPrimesW`,
  `Papers.arxiv_2203_06268.classB`, `Papers.arxiv_2203_06268.classBGe`,
  `Papers.arxiv_2203_06268.classC`, `Papers.arxiv_2203_06268.classCGe`.
-  (Section 3.1, lines 329–335):
`Papers.arxiv_2203_06268.sum_inv_prime_dvd_gt_W_lt`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter

@[expose] public section

/-! ### Intervals $[n]$ and $[n]_{\mathrm{o}}$ -/

/-- The integer interval $[n] = \{1, 2, \dots, n\}$ as a `Finset ℕ`. -/
def intervalSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n
lemma intervalSet_def (n : ℕ) : intervalSet n = Finset.Icc 1 n := rfl
@[simp] lemma mem_intervalSet {n m : ℕ} : m ∈ intervalSet n ↔ 1 ≤ m ∧ m ≤ n := by simp [intervalSet]
@[simp] lemma card_intervalSet (n : ℕ) : (intervalSet n).card = n := by simp [intervalSet]
@[simp] lemma intervalSet_zero : intervalSet 0 = ∅ := by simp [intervalSet]

/-- The set $[n]_{\mathrm{o}} = \{1, 3, \dots, 2n - 1\}$ of the first $n$ odd positive integers. -/
def oddIntervalSet (n : ℕ) : Finset ℕ := (Finset.range n).image (fun i ↦ 2 * i + 1)
lemma oddIntervalSet_def (n : ℕ) :
    oddIntervalSet n = (Finset.range n).image (fun i ↦ 2 * i + 1) := rfl

@[simp]
lemma mem_oddIntervalSet {n m : ℕ} : m ∈ oddIntervalSet n ↔ Odd m ∧ m ≤ 2 * n := by
  rw [oddIntervalSet, Finset.mem_image]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, h.symm⟩, by rw [Finset.mem_range] at hi; omega⟩,
    fun ⟨⟨i, h⟩, hle⟩ ↦ ⟨i, Finset.mem_range.mpr (by omega), h.symm⟩⟩

lemma mem_oddIntervalSet_iff_mod {n m : ℕ} : m ∈ oddIntervalSet n ↔ m % 2 = 1 ∧ m ≤ 2 * n := by
  rw [mem_oddIntervalSet, Nat.odd_iff]

@[simp]
lemma card_oddIntervalSet (n : ℕ) : (oddIntervalSet n).card = n := by
  rw [oddIntervalSet, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

@[simp] lemma oddIntervalSet_zero : oddIntervalSet 0 = ∅ := by simp [oddIntervalSet]

lemma oddIntervalSet_subset_Icc (n : ℕ) : oddIntervalSet n ⊆ Finset.Icc 1 (2 * n) := fun _ hm ↦ by
  rw [mem_oddIntervalSet_iff_mod] at hm; rw [Finset.mem_Icc]; omega

/-! ### Coprime permutations and coprime odd bijections -/

/-- A permutation $\sigma$ of $[n]$ is coprime if $\gcd(m, \sigma(m)) = 1$ for all $m \in [n]$. -/
def IsCoprimePerm {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) : Prop :=
  ∀ m : Finset.Icc 1 n, Nat.Coprime (m : ℕ) (σ m : ℕ)

lemma isCoprimePerm_def {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) :
    IsCoprimePerm σ = ∀ m : Finset.Icc 1 n, Nat.Coprime (m : ℕ) (σ m : ℕ) := rfl

@[simp]
lemma isCoprimePerm_iff {n : ℕ} {σ : Equiv.Perm (Finset.Icc 1 n)} :
    IsCoprimePerm σ ↔ ∀ m : Finset.Icc 1 n, Nat.Coprime (m : ℕ) (σ m : ℕ) := Iff.rfl

/-- Decidability of the coprime-permutation predicate. -/
instance instDecidablePredIsCoprimePerm {n : ℕ} : DecidablePred (@IsCoprimePerm n) := fun _ ↦
  Fintype.decidableForallFintype

lemma IsCoprimePerm.symm {n : ℕ} {σ : Equiv.Perm (Finset.Icc 1 n)} (hσ : IsCoprimePerm
σ) :
    IsCoprimePerm σ.symm := fun m ↦ by
  have h := hσ (σ.symm m); rw [Equiv.apply_symm_apply] at h; exact h.symm

lemma isCoprimePerm_symm_iff {n : ℕ} {σ : Equiv.Perm (Finset.Icc 1 n)} :
    IsCoprimePerm σ.symm ↔ IsCoprimePerm σ :=
  ⟨fun h ↦ by simpa using h.symm, IsCoprimePerm.symm⟩

/-- The number $C(n)$ of coprime permutations on $[n]$. -/
noncomputable def coprimePermCount (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Finset.Icc 1 n) // IsCoprimePerm σ}

lemma coprimePermCount_def (n : ℕ) :
    coprimePermCount n = Fintype.card {σ : Equiv.Perm (Finset.Icc 1 n) // IsCoprimePerm σ} := rfl

/-- A bijection $f : [n]_{\mathrm{o}} \to [n]$ is coprime if $\gcd(j, f(j)) = 1$ for all
$j \in [n]_{\mathrm{o}}$. -/
def IsCoprimeOddBij {n : ℕ} (f : oddIntervalSet n ≃ Finset.Icc 1 n) : Prop :=
  ∀ j : oddIntervalSet n, Nat.Coprime (j : ℕ) (f j : ℕ)

lemma isCoprimeOddBij_def {n : ℕ} (f : oddIntervalSet n ≃ Finset.Icc 1 n) :
    IsCoprimeOddBij f = ∀ j : oddIntervalSet n, Nat.Coprime (j : ℕ) (f j : ℕ) := rfl

@[simp]
lemma isCoprimeOddBij_iff {n : ℕ} {f : oddIntervalSet n ≃ Finset.Icc 1 n} :
    IsCoprimeOddBij f ↔ ∀ j : oddIntervalSet n, Nat.Coprime (j : ℕ) (f j : ℕ) := Iff.rfl

/-- Decidability of the coprime odd-bijection predicate. -/
instance instDecidablePredIsCoprimeOddBij {n : ℕ} : DecidablePred (@IsCoprimeOddBij n) := fun _ ↦
  Fintype.decidableForallFintype

/-- The number $C_0(n)$ of coprime bijections $[n]_{\mathrm{o}} \to [n]$. -/
noncomputable def coprimeOddCount (n : ℕ) : ℕ :=
  Fintype.card {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f}

lemma coprimeOddCount_def (n : ℕ) :
    coprimeOddCount n =
      Fintype.card {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} := rfl

end

public section

/-! ### Pomerance's even-odd reduction -/

private def doubleIcc {n : ℕ} (k : Finset.Icc 1 n) : Finset.Icc 1 (2 * n) :=
  ⟨2 * k.1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp k.2).1; omega,
    by have := (Finset.mem_Icc.mp k.2).2; omega⟩⟩

private def halfIcc {n : ℕ} (m : Finset.Icc 1 (2 * n)) (hm : (m : ℕ) % 2 ≠ 1) : Finset.Icc 1 n :=
  ⟨m.1 / 2, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp m.2).1; omega,
    by have := (Finset.mem_Icc.mp m.2).2; omega⟩⟩

private def iccToOdd {n : ℕ} (m : Finset.Icc 1 (2 * n)) (hm : (m : ℕ) % 2 = 1) :
    oddIntervalSet n :=
  ⟨m.1, mem_oddIntervalSet_iff_mod.mpr ⟨hm, (Finset.mem_Icc.mp m.2).2⟩⟩

private def oddToIcc {n : ℕ} (j : oddIntervalSet n) : Finset.Icc 1 (2 * n) :=
  ⟨j.1, oddIntervalSet_subset_Icc n j.2⟩

private lemma even_image_mem_oddIntervalSet {n : ℕ} {σ : Equiv.Perm (Finset.Icc 1 (2 * n))}
    (hσ : IsCoprimePerm σ) (k : Finset.Icc 1 n) : (σ (doubleIcc k) : ℕ) ∈ oddIntervalSet n := by
  have hcop : Nat.Coprime (2 * k.1) (σ (doubleIcc k) : ℕ) := hσ (doubleIcc k)
  have hnot2 : ¬ 2 ∣ (σ (doubleIcc k) : ℕ) := fun h2 ↦ by
    have h1 := Nat.dvd_gcd (dvd_mul_right 2 k.1) h2; rw [hcop.gcd_eq_one] at h1; omega
  rw [mem_oddIntervalSet_iff_mod]
  exact ⟨by omega, (Finset.mem_Icc.mp (σ (doubleIcc k)).2).2⟩

private def extractEvenMap {n : ℕ}
    (σ : {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ})
    (k : Finset.Icc 1 n) : oddIntervalSet n :=
  ⟨(σ.1 (doubleIcc k) : ℕ), even_image_mem_oddIntervalSet σ.2 k⟩

private lemma bijective_extractEvenMap {n : ℕ}
    (σ : {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ}) :
    Function.Bijective (extractEvenMap σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k₁ k₂ h ↦ ?_, by simp⟩
  have hval : (σ.1 (doubleIcc k₁) : ℕ) = (σ.1 (doubleIcc k₂) : ℕ) :=
    congrArg (fun x : oddIntervalSet n ↦ (x : ℕ)) h
  have hd : doubleIcc k₁ = doubleIcc k₂ := σ.1.injective (Subtype.ext hval)
  exact Subtype.ext (by have := congrArg Subtype.val hd; dsimp [doubleIcc] at this; omega)

private noncomputable def extractOddBij {n : ℕ}
    (σ : {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ}) :
    {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} :=
  ⟨(Equiv.ofBijective (extractEvenMap σ) (bijective_extractEvenMap σ)).symm, fun j ↦ by
    set e := (Equiv.ofBijective (extractEvenMap σ) (bijective_extractEvenMap σ)).symm
    have hej : (extractEvenMap σ (e j) : ℕ) = j.1 := congrArg Subtype.val
      ((Equiv.ofBijective (extractEvenMap σ) (bijective_extractEvenMap σ)).apply_symm_apply j)
    have hcop : Nat.Coprime (2 * (e j : ℕ)) (extractEvenMap σ (e j) : ℕ) := σ.2 (doubleIcc (e j))
    rw [hej] at hcop
    exact (Nat.coprime_mul_iff_left.mp hcop).2.symm⟩

private lemma extractOddBij_symm_apply {n : ℕ}
    (σ : {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ}) (k : Finset.Icc 1 n) :
    ((extractOddBij σ).1.symm k : ℕ) = (σ.1 (doubleIcc k) : ℕ) := rfl

private lemma two_mul_extractOddBij_apply {n : ℕ}
    (σ : {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ}) (j : oddIntervalSet n) :
    2 * ((extractOddBij σ).1 j : ℕ) = (σ.1.symm (oddToIcc j) : ℕ) := by
  set k : Finset.Icc 1 n := (extractOddBij σ).1 j
  have h1 : (σ.1 (doubleIcc k) : ℕ) = j.1 := by
    rw [← extractOddBij_symm_apply]
    exact congrArg Subtype.val ((extractOddBij σ).1.symm_apply_apply j)
  have h2 : σ.1 (doubleIcc k) = oddToIcc j := Subtype.ext h1
  simpa [doubleIcc] using congrArg (fun x ↦ (σ.1.symm x : ℕ)) h2

private def buildEvenFun {n : ℕ}
    (f₁ f₂ : {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f})
    (m : Finset.Icc 1 (2 * n)) : Finset.Icc 1 (2 * n) :=
  if h : (m : ℕ) % 2 = 1 then doubleIcc (f₁.1 (iccToOdd m h))
  else oddToIcc (f₂.1.symm (halfIcc m h))

private lemma buildEvenFun_comp {n : ℕ}
    (f₁ f₂ : {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f})
    (m : Finset.Icc 1 (2 * n)) : buildEvenFun f₂ f₁ (buildEvenFun f₁ f₂ m) = m := by
  by_cases h : (m : ℕ) % 2 = 1
  · simp only [buildEvenFun, h, ↓reduceDIte]
    have hev : ¬ (doubleIcc (f₁.1 (iccToOdd m h)) : ℕ) % 2 = 1 := by dsimp [doubleIcc]; omega
    simp only [hev, ↓reduceDIte]
    have hhalf : halfIcc (doubleIcc (f₁.1 (iccToOdd m h))) hev = f₁.1 (iccToOdd m h) :=
      Subtype.ext (by dsimp [halfIcc, doubleIcc]; omega)
    apply Subtype.ext; rw [hhalf]
    exact congrArg (fun x : oddIntervalSet n ↦ (x : ℕ)) (f₁.1.symm_apply_apply (iccToOdd m h))
  · simp only [buildEvenFun, h, ↓reduceDIte]
    have hodd : (oddToIcc (f₂.1.symm (halfIcc m h)) : ℕ) % 2 = 1 :=
      (mem_oddIntervalSet_iff_mod.mp (f₂.1.symm (halfIcc m h)).2).1
    simp only [hodd, ↓reduceDIte]
    have hto : iccToOdd (oddToIcc (f₂.1.symm (halfIcc m h))) hodd = f₂.1.symm (halfIcc m h) := rfl
    apply Subtype.ext; rw [hto, f₂.1.apply_symm_apply]; dsimp [doubleIcc, halfIcc]; omega

private def buildEvenPerm {n : ℕ}
    (f₁ f₂ : {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f}) :
    {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ} :=
  ⟨⟨buildEvenFun f₁ f₂, buildEvenFun f₂ f₁, buildEvenFun_comp f₁ f₂, buildEvenFun_comp f₂ f₁⟩,
    fun m ↦ by
      change Nat.Coprime (m : ℕ) (buildEvenFun f₁ f₂ m : ℕ)
      by_cases h : (m : ℕ) % 2 = 1
      · simp only [buildEvenFun, h, ↓reduceDIte, doubleIcc]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.mul_right
          (f₁.2 (iccToOdd m h))
      · simp only [buildEvenFun, h, ↓reduceDIte, oddToIcc]
        set k := halfIcc m h
        rw [show (m : ℕ) = 2 * k.1 by dsimp [k, halfIcc]; omega]
        have hodd : (f₂.1.symm k : ℕ) % 2 = 1 :=
          (mem_oddIntervalSet_iff_mod.mp (f₂.1.symm k).2).1
        have hcopk : Nat.Coprime k.1 (f₂.1.symm k : ℕ) := by
          have hk := f₂.2 (f₂.1.symm k); rw [f₂.1.apply_symm_apply] at hk; exact hk.symm
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left hcopk⟩

/-- Explicit bijection between coprime permutations on $[2n]$ and pairs of coprime bijections
$[n]_{\mathrm{o}} \to [n]$. -/
noncomputable def coprimePermEvenEquiv (n : ℕ) :
    {σ : Equiv.Perm (Finset.Icc 1 (2 * n)) // IsCoprimePerm σ} ≃
      {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} ×
      {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} where
  toFun σ := (extractOddBij ⟨σ.1.symm, σ.2.symm⟩, extractOddBij σ)
  invFun p := buildEvenPerm p.1 p.2
  left_inv σ := by
    apply Subtype.ext; ext m
    change (buildEvenFun (extractOddBij ⟨σ.1.symm, σ.2.symm⟩) (extractOddBij σ) m : ℕ) =
      (σ.1 m : ℕ)
    by_cases h : (m : ℕ) % 2 = 1
    · simp only [buildEvenFun, h, ↓reduceDIte, doubleIcc]
      simpa [oddToIcc, iccToOdd] using
        two_mul_extractOddBij_apply ⟨σ.1.symm, σ.2.symm⟩ (iccToOdd m h)
    · simp only [buildEvenFun, h, ↓reduceDIte, oddToIcc]
      rw [extractOddBij_symm_apply]
      exact congrArg (fun x ↦ (σ.1 x : ℕ)) (Subtype.ext (by dsimp [doubleIcc, halfIcc]; omega))
  right_inv p := by
    rcases p with ⟨f₁, f₂⟩
    have hfun : ∀ g₁ g₂ (j : oddIntervalSet n),
        (buildEvenFun g₁ g₂ (oddToIcc j) : ℕ) = 2 * (g₁.1 j : ℕ) := fun g₁ g₂ j ↦ by
      have hj : (j : ℕ) % 2 = 1 := (mem_oddIntervalSet_iff_mod.mp j.2).1
      simp [buildEvenFun, oddToIcc, iccToOdd, doubleIcc, hj]
    refine Prod.ext (Subtype.ext (Equiv.ext fun j ↦ Subtype.ext ?_))
      (Subtype.ext (Equiv.ext fun j ↦ Subtype.ext ?_))
    · dsimp only
      have h := two_mul_extractOddBij_apply
        ⟨(buildEvenPerm f₁ f₂).1.symm, (buildEvenPerm f₁ f₂).2.symm⟩ j
      simp only [Equiv.symm_symm] at h
      have hv : ((buildEvenPerm f₁ f₂).1 (oddToIcc j) : ℕ) = 2 * (f₁.1 j : ℕ) := hfun f₁ f₂ j
      rw [hv] at h; omega
    · dsimp only
      have h := two_mul_extractOddBij_apply (buildEvenPerm f₁ f₂) j
      have hv : ((buildEvenPerm f₁ f₂).1.symm (oddToIcc j) : ℕ) = 2 * (f₂.1 j : ℕ) := hfun f₂ f₁ j
      rw [hv] at h; omega

/-- Pomerance's even-case reduction: $C(2n) = C_0(n)^2$. -/
theorem coprimePermCount_two_mul (n : ℕ) :
    coprimePermCount (2 * n) = coprimeOddCount n ^ 2 := by
  rw [coprimePermCount, coprimeOddCount, Fintype.card_congr (coprimePermEvenEquiv n),
    Fintype.card_prod, sq]

private def topCycleVal (n : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  if x = 2 * n - 1 then if b then 2 * n + 1 else 2 * n
  else if x = 2 * n then if b then 2 * n - 1 else 2 * n + 1
  else if b then 2 * n else 2 * n - 1

private lemma topCycleVal_mem {n x : ℕ} (hn : 1 ≤ n) (b : Bool) :
    topCycleVal n b x ∈ Finset.Icc 1 (2 * n + 1) ∧ ¬ topCycleVal n b x ≤ 2 * (n - 1) := by
  unfold topCycleVal
  split_ifs <;> refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma topCycleVal_comp {n x : ℕ} (hn : 1 ≤ n) (b : Bool)
    (hx1 : ¬ x ≤ 2 * (n - 1)) (hx2 : x ≤ 2 * n + 1) :
    topCycleVal n (!b) (topCycleVal n b x) = x := by
  have hne1 : 2 * n ≠ 2 * n - 1 := by omega
  have hne2 : 2 * n + 1 ≠ 2 * n - 1 := by omega
  have hcases : x = 2 * n - 1 ∨ x = 2 * n ∨ x = 2 * n + 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> cases b <;> simp [topCycleVal, hne1, hne2]

private lemma topCycleVal_coprime {n x : ℕ} (hn : 1 ≤ n) (b : Bool)
    (hx1 : ¬ x ≤ 2 * (n - 1)) (hx2 : x ≤ 2 * n + 1) :
    Nat.Coprime x (topCycleVal n b x) := by
  have hne1 : 2 * n ≠ 2 * n - 1 := by omega
  have hne2 : 2 * n + 1 ≠ 2 * n - 1 := by omega
  have hne3 : 2 * n + 1 ≠ 2 * n := by omega
  have hc1 : Nat.Coprime (2 * n - 1) (2 * n) := by
    simpa [show (2 * n - 1) + 1 = 2 * n by omega] using
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * n - 1))
  have hc2 : Nat.Coprime (2 * n) (2 * n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * n))
  have hc3 : Nat.Coprime (2 * n - 1) (2 * n + 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, Nat.coprime_self_add_right, Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcases : x = 2 * n - 1 ∨ x = 2 * n ∨ x = 2 * n + 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> cases b <;>
    simp only [topCycleVal, ↓reduceIte, Bool.false_eq_true, hne1, hne2, hne3]
  · exact hc1
  · exact hc3
  · exact hc2
  · exact hc1.symm
  · exact hc3.symm
  · exact hc2.symm

private def extendByThreeCycle {n : ℕ} (hn : 1 ≤ n) (b : Bool)
    (τ : Equiv.Perm (Finset.Icc 1 (2 * (n - 1)))) (m : Finset.Icc 1 (2 * n + 1)) :
    Finset.Icc 1 (2 * n + 1) :=
  if h : (m : ℕ) ≤ 2 * (n - 1) then
    let y := τ ⟨m.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp m.2).1, h⟩⟩
    ⟨y.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp y.2).1,
      by have := (Finset.mem_Icc.mp y.2).2; omega⟩⟩
  else ⟨topCycleVal n b m.1, (topCycleVal_mem hn b).1⟩

private lemma extendByThreeCycle_comp {n : ℕ} (hn : 1 ≤ n) (b : Bool)
    (τ : Equiv.Perm (Finset.Icc 1 (2 * (n - 1)))) (m : Finset.Icc 1 (2 * n + 1)) :
    extendByThreeCycle hn (!b) τ.symm (extendByThreeCycle hn b τ m) = m := by
  have hm := Finset.mem_Icc.mp m.2
  by_cases h1 : (m : ℕ) ≤ 2 * (n - 1)
  · set y := τ ⟨m.1, Finset.mem_Icc.mpr ⟨hm.1, h1⟩⟩
    have hy : (y : ℕ) ≤ 2 * (n - 1) := (Finset.mem_Icc.mp y.2).2
    have hstep : extendByThreeCycle hn b τ m =
        ⟨y.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp y.2).1, by omega⟩⟩ := by
      simp [extendByThreeCycle, h1, y]
    rw [hstep]
    simp [extendByThreeCycle, hy, y]
  · have hstep : extendByThreeCycle hn b τ m = ⟨topCycleVal n b m.1, (topCycleVal_mem hn b).1⟩ := by
      simp [extendByThreeCycle, h1]
    rw [hstep]
    simp only [extendByThreeCycle, (topCycleVal_mem hn b).2, ↓reduceDIte]
    exact Subtype.ext (topCycleVal_comp hn b h1 hm.2)

private def extendByThreeCyclePerm {n : ℕ} (hn : 1 ≤ n) (b : Bool)
    (τ : {τ : Equiv.Perm (Finset.Icc 1 (2 * (n - 1))) // IsCoprimePerm τ}) :
    {σ : Equiv.Perm (Finset.Icc 1 (2 * n + 1)) // IsCoprimePerm σ} :=
  ⟨⟨extendByThreeCycle hn b τ.1, extendByThreeCycle hn (!b) τ.1.symm,
    extendByThreeCycle_comp hn b τ.1,
    fun m ↦ by simpa using extendByThreeCycle_comp hn (!b) τ.1.symm m⟩, fun m ↦ by
      have hm := Finset.mem_Icc.mp m.2
      change Nat.Coprime (m : ℕ) (extendByThreeCycle hn b τ.1 m : ℕ)
      by_cases h1 : (m : ℕ) ≤ 2 * (n - 1)
      · simp only [extendByThreeCycle, h1, ↓reduceDIte]
        exact τ.2 ⟨m.1, Finset.mem_Icc.mpr ⟨hm.1, h1⟩⟩
      · simp only [extendByThreeCycle, h1, ↓reduceDIte]
        exact topCycleVal_coprime hn b h1 hm.2⟩

/-- Pomerance's odd-case reduction: $2 C_0(n - 1)^2 \le C(2n + 1)$ for all $n \ge 1$. -/
theorem coprimePermCount_two_mul_add_one (n : ℕ) (hn : 1 ≤ n) :
    2 * coprimeOddCount (n - 1) ^ 2 ≤ coprimePermCount (2 * n + 1) := by
  rw [← coprimePermCount_two_mul (n - 1), coprimePermCount, coprimePermCount]
  let φ : Bool × {τ : Equiv.Perm (Finset.Icc 1 (2 * (n - 1))) // IsCoprimePerm τ} →
      {σ : Equiv.Perm (Finset.Icc 1 (2 * n + 1)) // IsCoprimePerm σ} :=
    fun p ↦ extendByThreeCyclePerm hn p.1 p.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b₁, τ₁⟩ ⟨b₂, τ₂⟩ h
    have hb : b₁ = b₂ := by
      let x : Finset.Icc 1 (2 * n + 1) := ⟨2 * n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hx := congrArg (fun σ ↦ (σ.1 x : ℕ)) h
      have hnotle : ¬ (2 * n - 1) ≤ 2 * (n - 1) := by omega
      change (extendByThreeCycle hn b₁ τ₁.1 x : ℕ) = (extendByThreeCycle hn b₂ τ₂.1 x : ℕ) at hx
      cases b₁ <;> cases b₂ <;> simp [extendByThreeCycle, topCycleVal, x, hnotle] at hx ⊢
    subst hb
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun k ↦ Subtype.ext ?_))
    have hk := Finset.mem_Icc.mp k.2
    let x : Finset.Icc 1 (2 * n + 1) := ⟨k.1, Finset.mem_Icc.mpr ⟨hk.1, by omega⟩⟩
    have hx := congrArg (fun σ ↦ (σ.1 x : ℕ)) h
    change (extendByThreeCycle hn b₁ τ₁.1 x : ℕ) = (extendByThreeCycle hn b₁ τ₂.1 x : ℕ) at hx
    simpa [extendByThreeCycle, x, hk.2] using hx
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj

/-! ### Small-value sanity checks -/

/-- For $n = 0$, the unique permutation of the empty set is vacuously coprime, so $C(0) = 1$. -/
theorem coprimePermCount_zero : coprimePermCount 0 = 1 := by
  rw [coprimePermCount, Fintype.card_eq_one_iff]
  have h0 : ∀ x : Finset.Icc 1 0, False := fun x ↦ by have := Finset.mem_Icc.mp x.2; omega
  exact ⟨⟨1, fun x ↦ (h0 x).elim⟩, fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ (h0 x).elim)⟩

/-- For $n = 0$, $C_0(0) = 1$. -/
theorem coprimeOddCount_zero : coprimeOddCount 0 = 1 := by
  rw [coprimeOddCount, Fintype.card_eq_one_iff]
  have h1 : ∀ x : oddIntervalSet 0, False := fun x ↦ by
    have := mem_oddIntervalSet_iff_mod.mp x.2; omega
  have h2 : ∀ y : Finset.Icc 1 0, False := fun y ↦ by have := Finset.mem_Icc.mp y.2; omega
  exact ⟨⟨⟨fun x ↦ (h1 x).elim, fun y ↦ (h2 y).elim,
      fun x ↦ (h1 x).elim, fun y ↦ (h2 y).elim⟩, fun x ↦ (h1 x).elim⟩,
    fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ (h1 x).elim)⟩

/-- For $n = 1$, $C_0(1) = 1$. -/
theorem coprimeOddCount_one : coprimeOddCount 1 = 1 := by
  rw [coprimeOddCount, Fintype.card_eq_one_iff]
  have h1 : ∀ x : oddIntervalSet 1, (x : ℕ) = 1 := fun x ↦ by
    have := mem_oddIntervalSet_iff_mod.mp x.2; omega
  have h2 : ∀ y : Finset.Icc 1 1, (y : ℕ) = 1 := fun y ↦ by have := Finset.mem_Icc.mp y.2; omega
  let e : oddIntervalSet 1 ≃ Finset.Icc 1 1 :=
    ⟨fun _ ↦ ⟨1, by simp⟩, fun _ ↦ ⟨1, by simp⟩,
      fun x ↦ Subtype.ext (h1 x).symm, fun y ↦ Subtype.ext (h2 y).symm⟩
  exact ⟨⟨e, fun x ↦ by rw [h1 x, h2 (e x)]; exact Nat.coprime_one_left 1⟩,
    fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (by rw [h2 (f x), h2 (e x)]))⟩

/-- For $n = 1$, $C(1) = 1$. -/
theorem coprimePermCount_one : coprimePermCount 1 = 1 := by
  rw [coprimePermCount, Fintype.card_eq_one_iff]
  have h1 : ∀ x : Finset.Icc 1 1, (x : ℕ) = 1 := fun x ↦ by have := Finset.mem_Icc.mp x.2; omega
  exact ⟨⟨1, fun x ↦ by rw [Equiv.Perm.one_apply, h1 x]; exact Nat.coprime_one_left 1⟩,
    fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦
      Subtype.ext (by rw [h1 (σ x), Equiv.Perm.one_apply, h1 x]))⟩

/-- For $n = 2$, $C(2) = 1$. -/
theorem coprimePermCount_two : coprimePermCount 2 = 1 := by
  simpa [coprimeOddCount_one] using coprimePermCount_two_mul 1

/-- For $n = 2$, every bijection $\{1, 3\} \to \{1, 2\}$ is coprime, so $C_0(2) = 2$. -/
theorem coprimeOddCount_two : coprimeOddCount 2 = 2 := by
  rw [coprimeOddCount]
  have hall : ∀ f : oddIntervalSet 2 ≃ Finset.Icc 1 2, IsCoprimeOddBij f := fun f j ↦ by
    have hj := mem_oddIntervalSet_iff_mod.mp j.2
    have hfj := Finset.mem_Icc.mp (f j).2
    have : ((j : ℕ) = 1 ∨ (j : ℕ) = 3) ∧ ((f j : ℕ) = 1 ∨ (f j : ℕ) = 2) := by omega
    rcases this with ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2] <;> decide
  have e1 : {f : oddIntervalSet 2 ≃ Finset.Icc 1 2 // IsCoprimeOddBij f} ≃
      (oddIntervalSet 2 ≃ Finset.Icc 1 2) :=
    ⟨Subtype.val, fun f ↦ ⟨f, hall f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e2 : (oddIntervalSet 2 ≃ Finset.Icc 1 2) ≃ Equiv.Perm (Finset.Icc 1 2) :=
    Equiv.equivCongr (Fintype.equivOfCardEq (by simp)) (Equiv.refl _)
  rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_perm]; simp

private lemma iccThree_cases (x : Finset.Icc 1 3) :
    x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  have hx := Finset.mem_Icc.mp x.2
  have : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
  rcases this with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- For $n = 3$, there are three coprime permutations on $\{1, 2, 3\}$: the transposition $(2\;3)$
and the two $3$-cycles $(1\;2\;3)$ and $(1\;3\;2)$, so $C(3) = 3$. -/
theorem coprimePermCount_three : coprimePermCount 3 = 3 := by
  rw [coprimePermCount]
  let one : Finset.Icc 1 3 := ⟨1, by decide⟩
  let two : Finset.Icc 1 3 := ⟨2, by decide⟩
  let three : Finset.Icc 1 3 := ⟨3, by decide⟩
  let σ₁ : Equiv.Perm (Finset.Icc 1 3) := Equiv.swap two three
  let σ₂ : Equiv.Perm (Finset.Icc 1 3) := Equiv.swap one two * Equiv.swap two three
  let σ₃ : Equiv.Perm (Finset.Icc 1 3) := Equiv.swap one three * Equiv.swap two three
  have hσ₁ : IsCoprimePerm σ₁ := fun m ↦ by rcases iccThree_cases m with rfl | rfl | rfl <;> decide
  have hσ₂ : IsCoprimePerm σ₂ := fun m ↦ by rcases iccThree_cases m with rfl | rfl | rfl <;> decide
  have hσ₃ : IsCoprimePerm σ₃ := fun m ↦ by rcases iccThree_cases m with rfl | rfl | rfl <;> decide
  let eval1 : {σ : Equiv.Perm (Finset.Icc 1 3) // IsCoprimePerm σ} → Finset.Icc 1 3 := (·.1 one)
  have hbij : Function.Bijective eval1 := by
    refine ⟨?_, fun y ↦ ?_⟩
    · rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
      have h1 : (τ₁ one : ℕ) = (τ₂ one : ℕ) := congrArg Subtype.val heq
      have hne : ∀ (τ : Equiv.Perm (Finset.Icc 1 3)), IsCoprimePerm τ →
          (τ two : ℕ) ≠ 2 ∧ (τ three : ℕ) ≠ 3 := fun τ hτ ↦
        ⟨fun h2 ↦ absurd (h2 ▸ hτ two) (by decide), fun h3 ↦ absurd (h3 ▸ hτ three) (by decide)⟩
      have hdist : ∀ (τ : Equiv.Perm (Finset.Icc 1 3)),
          (τ one : ℕ) ≠ (τ two : ℕ) ∧ (τ one : ℕ) ≠ (τ three : ℕ) ∧
            (τ two : ℕ) ≠ (τ three : ℕ) := fun τ ↦
        ⟨fun h ↦ by have := τ.injective (Subtype.ext h); simp [one, two] at this,
         fun h ↦ by have := τ.injective (Subtype.ext h); simp [one, three] at this,
         fun h ↦ by have := τ.injective (Subtype.ext h); simp [two, three] at this⟩
      have ⟨h12, h13⟩ := hne τ₁ hτ₁; have ⟨h22, h23⟩ := hne τ₂ hτ₂
      have ⟨d1a, d1b, d1c⟩ := hdist τ₁; have ⟨d2a, d2b, d2c⟩ := hdist τ₂
      have b1 := Finset.mem_Icc.mp (τ₁ one).2; have b2 := Finset.mem_Icc.mp (τ₁ two).2
      have b3 := Finset.mem_Icc.mp (τ₁ three).2; have c2 := Finset.mem_Icc.mp (τ₂ two).2
      have c3 := Finset.mem_Icc.mp (τ₂ three).2
      dsimp only [one, two, three] at *
      refine Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_)
      rcases iccThree_cases x with rfl | rfl | rfl <;> change (τ₁ _ : ℕ) = (τ₂ _ : ℕ) <;> omega
    · rcases iccThree_cases y with rfl | rfl | rfl
      · refine ⟨⟨σ₁, hσ₁⟩, ?_⟩; change σ₁ one = one; decide
      · refine ⟨⟨σ₂, hσ₂⟩, ?_⟩; change σ₂ one = two; decide
      · refine ⟨⟨σ₃, hσ₃⟩, ?_⟩; change σ₃ one = three; decide
  rw [Fintype.card_congr (Equiv.ofBijective eval1 hbij)]; simp

/-- For $n = 4$, $C(4) = C_0(2)^2 = 4$. -/
theorem coprimePermCount_four : coprimePermCount 4 = 4 := by
  simpa [coprimeOddCount_two] using coprimePermCount_two_mul 2

end

@[expose] public section

/-! ### Parameters $W(n)$, $k(n)$, and $\alpha(n)$ -/

/-- The small-prime cutoff $W(n) = \exp(2^{-10} \sqrt{\log n \log \log n})$. -/
noncomputable def paramW (n : ℕ) : ℝ :=
  Real.exp ((2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log n * Real.log (Real.log n)))
lemma paramW_def (n : ℕ) :
    paramW n = Real.exp ((2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log n * Real.log (Real.log n))) := rfl

/-- The real-valued divisor-count threshold
$k_{\mathbb{R}}(n) = 2^{-5} \sqrt{\log n / \log \log n}$. -/
noncomputable def paramKReal (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ 5 * Real.sqrt (Real.log n / Real.log (Real.log n))
lemma paramKReal_def (n : ℕ) :
    paramKReal n = (2 : ℝ)⁻¹ ^ 5 * Real.sqrt (Real.log n / Real.log (Real.log n)) := rfl

/-- The integer divisor-count threshold $k(n) = \lceil k_{\mathbb{R}}(n) \rceil$. -/
noncomputable def paramK (n : ℕ) : ℕ := Nat.ceil (paramKReal n)
lemma paramK_def (n : ℕ) : paramK n = Nat.ceil (paramKReal n) := rfl

/-- The error parameter $\alpha(n) = \exp(-k_{\mathbb{R}}(n) \log k_{\mathbb{R}}(n))$. -/
noncomputable def paramAlpha (n : ℕ) : ℝ :=
  Real.exp (-(paramKReal n * Real.log (paramKReal n)))
lemma paramAlpha_def (n : ℕ) :
    paramAlpha n = Real.exp (-(paramKReal n * Real.log (paramKReal n))) := rfl

/-- The cutoff $W(n)$ always satisfies $1 \le W(n)$. -/
theorem one_le_paramW (n : ℕ) : 1 ≤ paramW n := Real.one_le_exp (by positivity)
/-- The cutoff $W(n)$ is strictly positive for all $n$. -/
theorem paramW_pos (n : ℕ) : 0 < paramW n := Real.exp_pos _
/-- The real threshold $k_{\mathbb{R}}(n)$ is nonnegative for all $n$. -/
theorem paramKReal_nonneg (n : ℕ) : 0 ≤ paramKReal n := by rw [paramKReal]; positivity
/-- The error parameter $\alpha(n)$ is strictly positive for all $n$. -/
theorem paramAlpha_pos (n : ℕ) : 0 < paramAlpha n := Real.exp_pos _

@[simp] lemma log_paramW (n : ℕ) :
    Real.log (paramW n) =
      (2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log n * Real.log (Real.log n)) := Real.log_exp _
@[simp] lemma log_paramAlpha (n : ℕ) :
    Real.log (paramAlpha n) = -(paramKReal n * Real.log (paramKReal n)) := Real.log_exp _
lemma lt_paramK_iff {n m : ℕ} : m < paramK n ↔ (m : ℝ) < paramKReal n := Nat.lt_ceil
lemma paramK_le_iff {n m : ℕ} : paramK n ≤ m ↔ paramKReal n ≤ (m : ℝ) := Nat.ceil_le
lemma paramKReal_le_paramK (n : ℕ) : paramKReal n ≤ (paramK n : ℝ) := Nat.le_ceil _
lemma paramK_lt_paramKReal_add_one (n : ℕ) : (paramK n : ℝ) < paramKReal n + 1 :=
  Nat.ceil_lt_add_one (paramKReal_nonneg n)

/-! ### Small prime sets and prime-divisor classes -/

/-- The finite set $\mathcal{P}_W(n)$ of all primes $p \le W(n)$. -/
noncomputable def primesW (n : ℕ) : Finset ℕ := (Finset.Icc 1 ⌊paramW n⌋₊).filter Nat.Prime
lemma primesW_def (n : ℕ) : primesW n = (Finset.Icc 1 ⌊paramW n⌋₊).filter Nat.Prime := rfl
@[simp] lemma mem_primesW {n p : ℕ} : p ∈ primesW n ↔ p.Prime ∧ (p : ℝ) ≤ paramW n := by
  rw [primesW, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (paramW_pos n).le]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, hle⟩, fun ⟨hp, hle⟩ ↦ ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩
lemma card_primesW_le (n : ℕ) : ((primesW n).card : ℝ) ≤ paramW n :=
  (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))).trans
    (Nat.floor_le (paramW_pos n).le)

/-- The finite set $\mathcal{P}_W'(n) = \mathcal{P}_W(n) \setminus \{2\}$ of odd primes
$p \le W(n)$. -/
noncomputable def oddPrimesW (n : ℕ) : Finset ℕ := (primesW n).erase 2
lemma oddPrimesW_def (n : ℕ) : oddPrimesW n = (primesW n).erase 2 := rfl
@[simp]
lemma mem_oddPrimesW {n p : ℕ} : p ∈ oddPrimesW n ↔ p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ paramW n := by
  rw [oddPrimesW, Finset.mem_erase, mem_primesW]
  exact ⟨fun ⟨hne, hp, hle⟩ ↦ ⟨hp, lt_of_le_of_ne hp.two_le (Ne.symm hne), hle⟩,
    fun ⟨hp, hgt, hle⟩ ↦ ⟨ne_of_gt hgt, hp, hle⟩⟩
lemma oddPrimesW_subset_primesW (n : ℕ) : oddPrimesW n ⊆ primesW n := Finset.erase_subset _ _
lemma odd_of_mem_oddPrimesW {n p : ℕ} (hp : p ∈ oddPrimesW n) : Odd p := by
  rw [mem_oddPrimesW] at hp; exact hp.1.odd_of_ne_two (ne_of_gt hp.2.1)

/-- The set of primes in $\mathcal{P}_W(n)$ dividing $m$. -/
noncomputable def smallPrimeDivisors (n m : ℕ) : Finset ℕ := (primesW n).filter (· ∣ m)
lemma smallPrimeDivisors_def (n m : ℕ) :
    smallPrimeDivisors n m = (primesW n).filter (· ∣ m) := rfl
@[simp] lemma mem_smallPrimeDivisors {n m p : ℕ} :
    p ∈ smallPrimeDivisors n m ↔ p ∈ primesW n ∧ p ∣ m := by simp [smallPrimeDivisors]
lemma smallPrimeDivisors_subset_primesW (n m : ℕ) : smallPrimeDivisors n m ⊆ primesW n :=
  Finset.filter_subset _ _

/-- The set of odd primes in $\mathcal{P}_W'(n)$ dividing $m$. -/
noncomputable def smallOddPrimeDivisors (n m : ℕ) : Finset ℕ := (oddPrimesW n).filter (· ∣ m)
lemma smallOddPrimeDivisors_def (n m : ℕ) :
    smallOddPrimeDivisors n m = (oddPrimesW n).filter (· ∣ m) := rfl
@[simp] lemma mem_smallOddPrimeDivisors {n m p : ℕ} :
    p ∈ smallOddPrimeDivisors n m ↔ p ∈ oddPrimesW n ∧ p ∣ m := by simp [smallOddPrimeDivisors]
lemma smallOddPrimeDivisors_subset_oddPrimesW (n m : ℕ) :
    smallOddPrimeDivisors n m ⊆ oddPrimesW n := Finset.filter_subset _ _

private def divClass (U P S : Finset ℕ) : Finset ℕ :=
  U.filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ P \ S, ¬ p ∣ m))

private def divClassGe (U P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  U \ (P.powerset.filter (fun S ↦ S.card < k)).biUnion (divClass U P)

private lemma mem_divClass_iff_filter {U P S : Finset ℕ} (hS : S ⊆ P) {m : ℕ} :
    m ∈ divClass U P S ↔ m ∈ U ∧ P.filter (· ∣ m) = S := by
  rw [divClass, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hdvd, hndvd⟩ ↦ ?_, fun heq ↦ ?_⟩
  · ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpP, hpm⟩ ↦ by_contra fun hpS ↦ hndvd p (Finset.mem_sdiff.mpr ⟨hpP, hpS⟩) hpm,
      fun hpS ↦ ⟨hS hpS, hdvd p hpS⟩⟩
  · refine ⟨fun p hpS ↦ by rw [← heq] at hpS; exact (Finset.mem_filter.mp hpS).2,
      fun p hp hpm ↦ ?_⟩
    rw [Finset.mem_sdiff] at hp; exact hp.2 (heq ▸ Finset.mem_filter.mpr ⟨hp.1, hpm⟩)

private lemma mem_divClassGe_iff {U P : Finset ℕ} {k m : ℕ} :
    m ∈ divClassGe U P k ↔ m ∈ U ∧ k ≤ (P.filter (· ∣ m)).card := by
  rw [divClassGe, Finset.mem_sdiff, Finset.mem_biUnion]
  refine and_congr_right fun hmU ↦ ⟨fun hnot ↦ by_contra fun hlt ↦ ?_, fun hle ⟨S, hS, hmS⟩ ↦ ?_⟩
  · push Not at hlt
    exact hnot ⟨P.filter (· ∣ m),
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hlt⟩,
      (mem_divClass_iff_filter (Finset.filter_subset _ _)).mpr ⟨hmU, rfl⟩⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have heq := ((mem_divClass_iff_filter hS.1).mp hmS).2
    rw [← heq] at hS; omega

private lemma disjoint_divClass {U P S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) (hne : S₁ ≠ S₂) :
    Disjoint (divClass U P S₁) (divClass U P S₂) :=
  Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦
    hne (((mem_divClass_iff_filter hS₁).mp hm₁).2.symm.trans
      ((mem_divClass_iff_filter hS₂).mp hm₂).2)

private lemma biUnion_divClass_eq (U P : Finset ℕ) : P.powerset.biUnion (divClass U P) = U := by
  ext m; rw [Finset.mem_biUnion]
  exact ⟨fun ⟨_, _, hmS⟩ ↦ (Finset.mem_filter.mp hmS).1, fun hmU ↦
    ⟨P.filter (· ∣ m), Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      (mem_divClass_iff_filter (Finset.filter_subset _ _)).mpr ⟨hmU, rfl⟩⟩⟩

private lemma sum_card_divClass_eq (U P : Finset ℕ) :
    ∑ S ∈ P.powerset, (divClass U P S).card = U.card := by
  rw [← Finset.card_biUnion, biUnion_divClass_eq]
  exact fun _ hS₁ _ hS₂ hne ↦
    disjoint_divClass (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂) hne

private lemma sum_card_divClass_lt_add_ge (U P : Finset ℕ) (k : ℕ) :
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card < k), (divClass U P S).card) +
      (divClassGe U P k).card = U.card := by
  have hsub : (P.powerset.filter (fun S ↦ S.card < k)).biUnion (divClass U P) ⊆ U :=
    fun _ hm ↦ by rcases Finset.mem_biUnion.mp hm with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
  have hdisj : ((P.powerset.filter (fun S ↦ S.card < k) : Finset (Finset ℕ)) :
      Set (Finset ℕ)).PairwiseDisjoint (divClass U P) := fun _ hS₁ _ hS₂ hne ↦
    disjoint_divClass (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hne
  rw [← Finset.card_biUnion hdisj, divClassGe, add_comm, Finset.card_sdiff_add_card_eq_card hsub]

/-- The divisibility class $A_S(n) \subseteq [n]$ of integers whose prime divisors in
$\mathcal{P}_W(n)$ are exactly $S$ (when $S \subseteq \mathcal{P}_W(n)$). -/
noncomputable def classA (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ primesW n \ S, ¬ p ∣ m))
/-- The exceptional set $A_{\ge k}(n) \subseteq [n]$ of integers having at least $k(n)$ distinct
prime divisors in $\mathcal{P}_W(n)$. -/
noncomputable def classAGe (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n) \ ((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classA n)

lemma classA_def (n : ℕ) (S : Finset ℕ) :
    classA n S =
      (Finset.Icc 1 n).filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ primesW n \ S, ¬ p ∣ m)) := rfl
lemma classAGe_def (n : ℕ) :
    classAGe n = (Finset.Icc 1 n) \
      ((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classA n) := rfl
lemma mem_classA_iff {n : ℕ} {S : Finset ℕ} {m : ℕ} :
    m ∈ classA n S ↔
      m ∈ Finset.Icc 1 n ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ primesW n \ S, ¬ p ∣ m) := by simp [classA]
lemma mem_classA_iff_smallPrimeDivisors {n : ℕ} {S : Finset ℕ} (hS : S ⊆ primesW n) {m : ℕ} :
    m ∈ classA n S ↔ m ∈ Finset.Icc 1 n ∧ smallPrimeDivisors n m = S :=
  mem_divClass_iff_filter hS
lemma mem_classAGe_iff {n m : ℕ} :
    m ∈ classAGe n ↔ m ∈ Finset.Icc 1 n ∧ paramK n ≤ (smallPrimeDivisors n m).card :=
  mem_divClassGe_iff
lemma classA_subset_Icc (n : ℕ) (S : Finset ℕ) : classA n S ⊆ Finset.Icc 1 n :=
  Finset.filter_subset _ _
lemma classAGe_subset_Icc (n : ℕ) : classAGe n ⊆ Finset.Icc 1 n := Finset.sdiff_subset
lemma disjoint_classA {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ primesW n) (hS₂ : S₂ ⊆ primesW n) (hne : S₁ ≠ S₂) :
    Disjoint (classA n S₁) (classA n S₂) := disjoint_divClass hS₁ hS₂ hne
lemma biUnion_classA_eq (n : ℕ) : (primesW n).powerset.biUnion (classA n) = Finset.Icc 1 n :=
  biUnion_divClass_eq (Finset.Icc 1 n) (primesW n)

/-- Partition cardinality identity for $A_S$: $\sum_{S \subseteq \mathcal{P}_W} |A_S| = n$. -/
theorem sum_card_classA_eq (n : ℕ) : ∑ S ∈ (primesW n).powerset, (classA n S).card = n :=
  (sum_card_divClass_eq (Finset.Icc 1 n) (primesW n)).trans (by simp)

/-- Partition cardinality identity splitting $A_S$ ($|S| < k$) and $A_{\ge k}$. -/
theorem sum_card_classA_lt_add_card_classAGe (n : ℕ) :
    (∑ S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n), (classA n S).card) +
      (classAGe n).card = n :=
  (sum_card_divClass_lt_add_ge (Finset.Icc 1 n) (primesW n) (paramK n)).trans (by simp)

/-- The odd-prime divisibility class $B_S(n) \subseteq [n]$ of integers whose odd prime divisors
in $\mathcal{P}_W'(n)$ are exactly $S$ (when $S \subseteq \mathcal{P}_W'(n)$). -/
noncomputable def classB (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m))
/-- The exceptional set $B_{\ge k}(n) \subseteq [n]$ of integers having at least $k(n)$ distinct
odd prime divisors in $\mathcal{P}_W'(n)$. -/
noncomputable def classBGe (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n) \
    ((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classB n)

lemma classB_def (n : ℕ) (S : Finset ℕ) :
    classB n S =
      (Finset.Icc 1 n).filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)) := rfl
lemma classBGe_def (n : ℕ) :
    classBGe n = (Finset.Icc 1 n) \
      ((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classB n) := rfl
lemma mem_classB_iff {n : ℕ} {S : Finset ℕ} {m : ℕ} :
    m ∈ classB n S ↔
      m ∈ Finset.Icc 1 n ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m) := by simp [classB]
lemma mem_classB_iff_smallOddPrimeDivisors {n : ℕ} {S : Finset ℕ} (hS : S ⊆ oddPrimesW n)
    {m : ℕ} : m ∈ classB n S ↔ m ∈ Finset.Icc 1 n ∧ smallOddPrimeDivisors n m = S :=
  mem_divClass_iff_filter hS
lemma mem_classBGe_iff {n m : ℕ} :
    m ∈ classBGe n ↔ m ∈ Finset.Icc 1 n ∧ paramK n ≤ (smallOddPrimeDivisors n m).card :=
  mem_divClassGe_iff
lemma classB_subset_Icc (n : ℕ) (S : Finset ℕ) : classB n S ⊆ Finset.Icc 1 n :=
  Finset.filter_subset _ _
lemma classBGe_subset_Icc (n : ℕ) : classBGe n ⊆ Finset.Icc 1 n := Finset.sdiff_subset
lemma disjoint_classB {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ oddPrimesW n) (hS₂ : S₂ ⊆ oddPrimesW n) (hne : S₁ ≠ S₂) :
    Disjoint (classB n S₁) (classB n S₂) := disjoint_divClass hS₁ hS₂ hne
lemma biUnion_classB_eq (n : ℕ) : (oddPrimesW n).powerset.biUnion (classB n) = Finset.Icc 1 n :=
  biUnion_divClass_eq (Finset.Icc 1 n) (oddPrimesW n)

/-- Partition cardinality identity for $B_S$: $\sum_{S \subseteq \mathcal{P}_W'} |B_S| = n$. -/
theorem sum_card_classB_eq (n : ℕ) : ∑ S ∈ (oddPrimesW n).powerset, (classB n S).card = n :=
  (sum_card_divClass_eq (Finset.Icc 1 n) (oddPrimesW n)).trans (by simp)

/-- Partition cardinality identity splitting $B_S$ ($|S| < k$) and $B_{\ge k}$. -/
theorem sum_card_classB_lt_add_card_classBGe (n : ℕ) :
    (∑ S ∈ (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n), (classB n S).card) +
      (classBGe n).card = n :=
  (sum_card_divClass_lt_add_ge (Finset.Icc 1 n) (oddPrimesW n) (paramK n)).trans (by simp)

/-- The odd-prime divisibility class $C_S(n) \subseteq [n]_{\mathrm{o}}$ of odd integers whose
prime divisors in $\mathcal{P}_W'(n)$ are exactly $S$ (when $S \subseteq \mathcal{P}_W'(n)$). -/
noncomputable def classC (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (oddIntervalSet n).filter (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m))
/-- The exceptional set $C_{\ge k}(n) \subseteq [n]_{\mathrm{o}}$ of odd integers having at least
$k(n)$ distinct prime divisors in $\mathcal{P}_W'(n)$. -/
noncomputable def classCGe (n : ℕ) : Finset ℕ :=
  (oddIntervalSet n) \
    ((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classC n)

lemma classC_def (n : ℕ) (S : Finset ℕ) :
    classC n S = (oddIntervalSet n).filter
      (fun m ↦ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)) := rfl
lemma classCGe_def (n : ℕ) :
    classCGe n = (oddIntervalSet n) \
      ((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).biUnion (classC n) := rfl
lemma mem_classC_iff {n : ℕ} {S : Finset ℕ} {m : ℕ} :
    m ∈ classC n S ↔
      m ∈ oddIntervalSet n ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m) := by
  simp [classC]
lemma mem_classC_iff_smallOddPrimeDivisors {n : ℕ} {S : Finset ℕ} (hS : S ⊆ oddPrimesW n)
    {m : ℕ} : m ∈ classC n S ↔ m ∈ oddIntervalSet n ∧ smallOddPrimeDivisors n m = S :=
  mem_divClass_iff_filter hS
lemma mem_classCGe_iff {n m : ℕ} :
    m ∈ classCGe n ↔ m ∈ oddIntervalSet n ∧ paramK n ≤ (smallOddPrimeDivisors n m).card :=
  mem_divClassGe_iff
lemma classC_subset_oddIntervalSet (n : ℕ) (S : Finset ℕ) : classC n S ⊆ oddIntervalSet n :=
  Finset.filter_subset _ _
lemma classCGe_subset_oddIntervalSet (n : ℕ) : classCGe n ⊆ oddIntervalSet n := Finset.sdiff_subset
lemma disjoint_classC {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ oddPrimesW n) (hS₂ : S₂ ⊆ oddPrimesW n) (hne : S₁ ≠ S₂) :
    Disjoint (classC n S₁) (classC n S₂) := disjoint_divClass hS₁ hS₂ hne
lemma biUnion_classC_eq (n : ℕ) :
    (oddPrimesW n).powerset.biUnion (classC n) = oddIntervalSet n :=
  biUnion_divClass_eq (oddIntervalSet n) (oddPrimesW n)

/-- Partition cardinality identity for $C_S$: $\sum_{S \subseteq \mathcal{P}_W'} |C_S| = n$. -/
theorem sum_card_classC_eq (n : ℕ) : ∑ S ∈ (oddPrimesW n).powerset, (classC n S).card = n :=
  (sum_card_divClass_eq (oddIntervalSet n) (oddPrimesW n)).trans (card_oddIntervalSet n)

/-- Partition cardinality identity splitting $C_S$ ($|S| < k$) and $C_{\ge k}$. -/
theorem sum_card_classC_lt_add_card_classCGe (n : ℕ) :
    (∑ S ∈ (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n), (classC n S).card) +
      (classCGe n).card = n :=
  (sum_card_divClass_lt_add_ge (oddIntervalSet n) (oddPrimesW n) (paramK n)).trans
    (card_oddIntervalSet n)

/-! ### Asymptotics, eventual parameter bounds, and large prime reciprocal sum -/

private lemma eventually_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [(isLittleO_log_rpow_atTop zero_lt_one).bound hc,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] using hx

private lemma tendsto_log_natCast : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast

private lemma sqrt_div_mul_self {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (a * b) := by
  have h1 : Real.sqrt (a / b) * Real.sqrt (b ^ 2) = Real.sqrt (a / b * b ^ 2) :=
    (Real.sqrt_mul (div_nonneg ha hb.le) _).symm
  rw [Real.sqrt_sq hb.le] at h1; rw [h1]; congr 1; field_simp [hb.ne']

private lemma log_paramKReal_eq {n : ℕ} (hlu : 0 < Real.log (n : ℝ))
    (hlv : 0 < Real.log (Real.log (n : ℝ))) :
    Real.log (paramKReal n) =
      -5 * Real.log 2 + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
  rw [paramKReal, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (div_pos hlu hlv)).ne',
    Real.log_pow, Real.log_inv, Real.log_sqrt (div_nonneg hlu.le hlv.le),
    Real.log_div hlu.ne' hlv.ne']
  ring

/-- $W(n) \to \infty$ as $n \to \infty$. -/
theorem tendsto_paramW : Tendsto paramW atTop atTop :=
  Real.tendsto_exp_atTop.comp <| Filter.Tendsto.const_mul_atTop (by positivity) <|
    Real.tendsto_sqrt_atTop.comp (tendsto_log_natCast.atTop_mul_atTop₀ tendsto_log_log_natCast)

/-- $k_{\mathbb{R}}(n) \to \infty$ as $n \to \infty$. -/
theorem tendsto_paramKReal : Tendsto paramKReal atTop atTop := by
  refine Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_sqrt_atTop.comp ?_)
  rw [tendsto_atTop_atTop]
  intro b
  let M : ℝ := max b 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [tendsto_log_natCast.eventually (eventually_log_le_mul (inv_pos.mpr hM_pos)),
    tendsto_log_log_natCast.eventually (eventually_gt_atTop (0 : ℝ))] with n hle hpos
  refine (le_max_left b 1).trans ((le_div_iff₀ hpos).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hle hM_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul

/-- $k(n) \to \infty$ as $n \to \infty$. -/
theorem tendsto_paramK : Tendsto paramK atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp tendsto_paramKReal) (b : ℝ)
  exact ⟨N, fun n hn ↦ Nat.cast_le.mp ((hN n hn).trans (paramKReal_le_paramK n))⟩

/-- $\alpha(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_paramAlpha : Tendsto paramAlpha atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
    tendsto_paramKReal.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_paramKReal)

/-- Eventually $(2 W(n))^{5 k(n)} \le n^{1/8}$. -/
theorem eventually_paramW_pow_paramK_le :
    ∀ᶠ n : ℕ in atTop, (2 * paramW n) ^ (5 * paramK n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  filter_upwards [tendsto_paramKReal.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_paramW.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_natCast.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_natCast.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_ge_atTop 1] with n hk hW hlu hlv hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [← Real.exp_log (pow_pos (by positivity : 0 < 2 * paramW n) _),
    Real.rpow_def_of_pos hn_pos, Real.exp_le_exp, Real.log_pow,
    Real.log_mul two_ne_zero (paramW_pos n).ne']
  have hlog2_le : Real.log 2 ≤ Real.log (paramW n) := Real.log_le_log zero_lt_two hW
  have hk_le : (paramK n : ℝ) ≤ 2 * paramKReal n := by linarith [paramK_lt_paramKReal_add_one n]
  have hsqrt_prod :
      Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) = Real.log (n : ℝ) := by
    rw [← Real.sqrt_mul (div_nonneg hlu.le hlv.le),
      show Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) *
        (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) = Real.log (n : ℝ) ^ 2 by
        field_simp [hlv.ne'], Real.sqrt_sq hlu.le]
  have hprod_eq : paramKReal n * Real.log (paramW n) = (2 : ℝ)⁻¹ ^ 15 * Real.log (n : ℝ) := by
    rw [paramKReal, log_paramW,
      show (2 : ℝ)⁻¹ ^ 5 * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        ((2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) =
        (2 : ℝ)⁻¹ ^ 15 * (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) by ring, hsqrt_prod]
  have hlogW_nn : 0 ≤ Real.log (paramW n) := Real.log_nonneg (one_le_paramW n)
  have h5k_le : ((5 * paramK n : ℕ) : ℝ) ≤ 10 * paramKReal n := by push_cast; linarith
  calc ((5 * paramK n : ℕ) : ℝ) * (Real.log 2 + Real.log (paramW n))
      ≤ (10 * paramKReal n) * (2 * Real.log (paramW n)) :=
        mul_le_mul h5k_le (by linarith)
          (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (by positivity)
    _ = 20 * (paramKReal n * Real.log (paramW n)) := by ring
    _ = 20 * ((2 : ℝ)⁻¹ ^ 15 * Real.log (n : ℝ)) := by rw [hprod_eq]
    _ ≤ Real.log (n : ℝ) * (1 / 8 : ℝ) := by nlinarith

/-- Eventually $\alpha(n) \le \exp(-2^{-7} \sqrt{\log n \log \log n})$. -/
theorem eventually_paramAlpha_le_exp_neg_sqrt :
    ∀ᶠ n : ℕ in atTop,
      paramAlpha n ≤
        Real.exp (-(2 : ℝ)⁻¹ ^ 7 * Real.sqrt (Real.log n * Real.log (Real.log n))) := by
  filter_upwards [tendsto_log_natCast.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_natCast.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_natCast.eventually (eventually_log_le_mul (by norm_num : (0 : ℝ) < 1 / 4)),
    tendsto_log_log_natCast.eventually (eventually_ge_atTop (40 * Real.log 2))]
    with n hlu hlv1 hlogv hbigv
  have hlv : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le zero_lt_one hlv1
  rw [paramAlpha, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  have hlog_ge : (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log (paramKReal n) := by
    rw [log_paramKReal_eq hlu hlv]; linarith
  calc (2 : ℝ)⁻¹ ^ 7 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
      = (2 : ℝ)⁻¹ ^ 7 * (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          Real.log (Real.log (n : ℝ))) := by rw [sqrt_div_mul_self hlu.le hlv]
    _ = paramKReal n * ((1 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) := by rw [paramKReal]; ring
    _ ≤ paramKReal n * Real.log (paramKReal n) :=
        mul_le_mul_of_nonneg_left hlog_ge (paramKReal_nonneg n)

/-- Eventually $\exp(-2^{-5} \sqrt{\log n \log \log n}) \le \alpha(n)$. -/
theorem eventually_exp_neg_sqrt_le_paramAlpha :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(2 : ℝ)⁻¹ ^ 5 * Real.sqrt (Real.log n * Real.log (Real.log n))) ≤
        paramAlpha n := by
  filter_upwards [tendsto_log_natCast.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_natCast.eventually (eventually_ge_atTop (1 : ℝ))] with n hlu hlv1
  have hlv : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le zero_lt_one hlv1
  rw [paramAlpha, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  have hlog_le : Real.log (paramKReal n) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [log_paramKReal_eq hlu hlv]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.log_nonneg hlv1]
  calc paramKReal n * Real.log (paramKReal n)
      ≤ paramKReal n * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (paramKReal_nonneg n)
    _ = (2 : ℝ)⁻¹ ^ 5 * (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          Real.log (Real.log (n : ℝ))) := by rw [paramKReal]; ring
    _ = (2 : ℝ)⁻¹ ^ 5 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [sqrt_div_mul_self hlu.le hlv]

/-- Eventually $\alpha(n) \le W(n)^{-8}$. -/
theorem eventually_paramAlpha_le_inv_paramW_pow :
    ∀ᶠ n : ℕ in atTop, paramAlpha n ≤ (paramW n)⁻¹ ^ 8 := by
  filter_upwards [eventually_paramAlpha_le_exp_neg_sqrt] with n h
  refine h.trans (le_of_eq ?_)
  rw [paramW, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring

private lemma card_powerset_filter_le (P : Finset ℕ) (k : ℕ) :
    (P.powerset.filter (fun S ↦ S.card ≤ k)).card ≤ (P.card + 1) ^ k := by
  classical
  let φ : {S : Finset ℕ // S ∈ P.powerset.filter (fun S ↦ S.card ≤ k)} → (Fin k → Option P) :=
    fun ⟨S, hS⟩ i ↦ if hi : i.1 < S.card then
      let x := S.equivFin.symm ⟨i.1, hi⟩
      some ⟨x.1, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 x.2⟩ else none
  have hmem : ∀ (S : Finset ℕ) (hS : S ∈ P.powerset.filter (fun S ↦ S.card ≤ k)) (x : P),
      x.1 ∈ S ↔ ∃ i : Fin k, φ ⟨S, hS⟩ i = some x := fun S hS x ↦ by
    refine ⟨fun hxS ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · let j := S.equivFin ⟨x.1, hxS⟩
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 (Finset.mem_filter.mp hS).2⟩, ?_⟩
      simp only [φ, j.2, ↓reduceDIte, Option.some.injEq]; exact Subtype.ext (by simp [j])
    · by_cases hlt : i.1 < S.card
      · simp only [φ, hlt, ↓reduceDIte, Option.some.injEq] at hi
        rw [← congrArg Subtype.val hi]; exact (S.equivFin.symm ⟨i.1, hlt⟩).2
      · simp [φ, hlt] at hi
  have hφ_inj : Function.Injective φ := fun ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq ↦ Subtype.ext <| Finset.ext
    fun a ↦ by
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      exact ⟨fun ha ↦ (hmem S₂ hS₂ ⟨a, h1 ha⟩).mpr (heq ▸ (hmem S₁ hS₁ ⟨a, h1 ha⟩).mp ha),
        fun ha ↦ (hmem S₁ hS₁ ⟨a, h2 ha⟩).mpr (heq.symm ▸ (hmem S₂ hS₂ ⟨a, h2 ha⟩).mp ha)⟩
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj

/-- Unconditional bound on the number of subsets of $\mathcal{P}_W(n)$ of size $< k(n)$. -/
theorem card_powerset_lt_k_le (n : ℕ) :
    (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) ≤
      (2 * paramW n) ^ paramK n := by
  have h1 : ((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card ≤
      ((primesW n).card + 1) ^ paramK n :=
    (Finset.card_le_card fun _ hS ↦ by
      rw [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, le_of_lt hS.2⟩).trans
      (card_powerset_filter_le (primesW n) (paramK n))
  calc (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ)
      ≤ (((primesW n).card : ℝ) + 1) ^ paramK n := by exact_mod_cast h1
    _ ≤ (2 * paramW n) ^ paramK n :=
        pow_le_pow_left₀ (by positivity) (by linarith [card_primesW_le n, one_le_paramW n]) _

/-- Eventually the number of subsets of $\mathcal{P}_W(n)$ of size $< k(n)$ is at most
$(2 W(n))^{k(n)}$. -/
theorem eventually_card_powerset_lt_k_le :
    ∀ᶠ n : ℕ in atTop,
      (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) ≤
        (2 * paramW n) ^ paramK n :=
  Eventually.of_forall card_powerset_lt_k_le

/-- Eventually the number of subsets of $\mathcal{P}_W(n)$ of size $< k(n)$ is at most
$n^{1/4}$. -/
theorem eventually_card_powerset_lt_k_le_rpow :
    ∀ᶠ n : ℕ in atTop,
      (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) ≤
        (n : ℝ) ^ (1 / 4 : ℝ) := by
  filter_upwards [eventually_paramW_pow_paramK_le, eventually_ge_atTop 1] with n hpow hn1
  calc (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ)
      ≤ (2 * paramW n) ^ paramK n := card_powerset_lt_k_le n
    _ ≤ (2 * paramW n) ^ (5 * paramK n) :=
        pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)
    _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hpow
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)

/-- Unconditional bound on the number of subsets of $\mathcal{P}_W'(n)$ of size $< k(n)$. -/
theorem card_oddPrimesW_powerset_lt_k_le (n : ℕ) :
    (((oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) ≤
      (2 * paramW n) ^ paramK n :=
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.powerset_mono.mpr (oddPrimesW_subset_primesW n))))).trans (card_powerset_lt_k_le n)

/-- Eventually for all $\ell \in [2n]$, the reciprocal sum of prime divisors of $\ell$ exceeding
$W(n)$ is strictly less than $W(n)^{-1/2}$. -/
theorem sum_inv_prime_dvd_gt_W_lt :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (2 * n),
      ∑ p ∈ ℓ.primeFactors with paramW n < ((p : ℕ) : ℝ), (1 : ℝ) / p <
        (paramW n) ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [tendsto_paramW.eventually (eventually_ge_atTop (Real.exp 1)),
    tendsto_log_natCast.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_natCast.eventually (eventually_ge_atTop (max 1 (Real.log 2))),
    tendsto_log_natCast.eventually
      (eventually_log_le_mul (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 25)),
    eventually_ge_atTop 2] with n hW_ge hlu hlv_ge hlog_u hn2
  have hlogW_ge : 1 ≤ Real.log (paramW n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hW_ge
  have hlv_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlv_ge)
  have hlog2n_lt : Real.log (2 * (n : ℝ)) < (paramW n) ^ (1 / 2 : ℝ) := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
    rw [← Real.exp_log hlog2n_pos, Real.rpow_def_of_pos (paramW_pos n), Real.exp_lt_exp]
    have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
      (Real.log_le_log (by positivity) (by nlinarith : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2)).trans
        (by rw [Real.log_pow]; ring_nf; rfl)
    have hll_le : Real.log (Real.log (2 * (n : ℝ))) ≤ 2 * Real.log (Real.log (n : ℝ)) :=
      (Real.log_le_log hlog2n_pos hlog2n_le).trans (by
        rw [Real.log_mul two_ne_zero hlu.ne']; linarith [le_max_right (1 : ℝ) (Real.log 2)])
    have hsq_lt : (2 * Real.log (Real.log (n : ℝ))) ^ 2 <
        (Real.log (paramW n) * (1 / 2 : ℝ)) ^ 2 := by
      rw [log_paramW,
        show ((2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) *
          (1 / 2 : ℝ)) ^ 2 =
          (2 : ℝ)⁻¹ ^ 22 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ^ 2 by ring,
        Real.sq_sqrt (mul_nonneg hlu.le hlv_pos.le)]
      have hbound : 4 * Real.log (Real.log (n : ℝ)) < (2 : ℝ)⁻¹ ^ 22 * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hlog_u (by norm_num)).trans_lt (by
          rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by norm_num) hlu)
      linarith [mul_lt_mul_of_pos_right hbound hlv_pos]
    exact hll_le.trans_lt (by nlinarith)
  intro ℓ hℓ
  rw [Finset.mem_Icc] at hℓ
  set S : Finset ℕ := ℓ.primeFactors.filter (fun p ↦ paramW n < (p : ℝ))
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ 2 * (n : ℝ) := by
    have h1 : ∏ p ∈ S, p ≤ 2 * n :=
      (Nat.le_of_dvd (by omega)
        (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
          (Nat.prod_primeFactors_dvd ℓ))).trans hℓ.2
    simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr h1
  have hpow_le : (paramW n) ^ S.card ≤ 2 * (n : ℝ) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ (paramW_pos n).le)
      (fun p hp ↦ le_of_lt (Finset.mem_filter.mp hp).2)).trans hprod_le
  have hcard_le : (S.card : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    have hlog := Real.log_le_log (pow_pos (paramW_pos n) S.card) hpow_le
    rw [Real.log_pow] at hlog; nlinarith
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / p ≤ (S.card : ℝ) / paramW n :=
    (Finset.sum_le_sum fun p hp ↦
      one_div_le_one_div_of_le (paramW_pos n) (le_of_lt (Finset.mem_filter.mp hp).2)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
  calc ∑ p ∈ S, (1 : ℝ) / p
      ≤ (S.card : ℝ) / paramW n := hsum_le
    _ ≤ Real.log (2 * (n : ℝ)) / paramW n := div_le_div_of_nonneg_right hcard_le (paramW_pos n).le
    _ < (paramW n) ^ (1 / 2 : ℝ) / paramW n := div_lt_div_of_pos_right hlog2n_lt (paramW_pos n)
    _ = (paramW n) ^ (-(1 / 2 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one (paramW n)]; rw [← Real.rpow_sub (paramW_pos n)]; norm_num

end

end Papers.arxiv_2203_06268
