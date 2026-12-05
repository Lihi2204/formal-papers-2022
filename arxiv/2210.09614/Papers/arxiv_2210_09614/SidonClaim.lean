module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_09614.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Popular-Difference Measure Construction (`arXiv:2210.09614v1`, Claim 1)

Formalization of Claim 1 (`\label{m:measure0}`, `\label{e:measure0}`) from Section 1 and Section 2
(`main.tex:167-173`, `346-376`) of Vsevolod F. Lev and Ilya D. Shkredov, *"The popularity gap"*
(`arXiv:2210.09614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».powSidonSet`: explicit finite Sidon set
  $\{B^i : 0 \le i < M\} \subset \mathbb{Z}$.
* `Papers.«arxiv-2210.09614».claim_measure0`: for every $\varepsilon \in (0, 1)$, there exists a
  finite nonempty set $A \subset \mathbb{Z}$ such that at most $2\varepsilon |A - A|$ elements
  $d \in A - A$ satisfy $r_A(d) \ge (1 - \varepsilon) \frac{2|A|^2}{|A - A|}$.

## Source correspondence

* Section 1 (`\label{s:intro}`), Claim 1 (`\label{m:measure0}`, `\label{e:measure0}`):
  `claim_measure0`.
* Section 2 (`\label{s:prelim}`), Proof of Claim 1: `powSidonSet` and helper lemmas.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2210_09614

section SidonConstruction

/-- Explicit Sidon set $\Lambda = \{B^i : 0 \le i < M\} \subset \mathbb{Z}$. -/
def powSidonSet (B M : ℕ) : Finset ℤ :=
  (Finset.range M).image fun i ↦ (B : ℤ) ^ i

/-- Cardinality of `powSidonSet B M` is `M` whenever `2 ≤ B`. -/
theorem card_powSidonSet {B : ℕ} (hB : 2 ≤ B) (M : ℕ) :
    (powSidonSet B M).card = M := by
  rw [powSidonSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ hij
  have hB1 : (1 : ℤ) < (B : ℤ) := by exact_mod_cast (by omega : 1 < B)
  exact (pow_right_inj₀ (by positivity) hB1.ne').mp hij

private lemma pow_two_sum_eq_imp {B : ℕ} (hB : 3 ≤ B) {i₁ i₂ j₁ j₂ : ℕ}
    (hsum : (B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ = (B : ℤ) ^ j₁ + (B : ℤ) ^ j₂) :
    (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
  have hB1 : (1 : ℤ) < (B : ℤ) := by exact_mod_cast (by omega : 1 < B)
  have hB3 : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hlt_step : ∀ a b : ℕ, a < b → (B : ℤ) ^ a + (B : ℤ) ^ a < (B : ℤ) ^ b := by
    intro a b hab
    have hpow_le : (B : ℤ) ^ (a + 1) ≤ (B : ℤ) ^ b :=
      pow_le_pow_right₀ hB1.le (by omega)
    have hpow_pos : (0 : ℤ) < (B : ℤ) ^ a := by positivity
    calc (B : ℤ) ^ a + (B : ℤ) ^ a = 2 * (B : ℤ) ^ a := by ring
      _ < (B : ℤ) * (B : ℤ) ^ a := by nlinarith
      _ = (B : ℤ) ^ (a + 1) := by rw [pow_succ']
      _ ≤ (B : ℤ) ^ b := hpow_le
  have hmax : max i₁ i₂ = max j₁ j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi1 : (B : ℤ) ^ i₁ ≤ (B : ℤ) ^ (max i₁ i₂) :=
        pow_le_pow_right₀ hB1.le (le_max_left i₁ i₂)
      have hi2 : (B : ℤ) ^ i₂ ≤ (B : ℤ) ^ (max i₁ i₂) :=
        pow_le_pow_right₀ hB1.le (le_max_right i₁ i₂)
      have hj_le : (B : ℤ) ^ (max j₁ j₂) ≤ (B : ℤ) ^ j₁ + (B : ℤ) ^ j₂ := by
        rcases le_total j₁ j₂ with h | h
        · rw [max_eq_right h]
          linarith [show (0 : ℤ) ≤ (B : ℤ) ^ j₁ by positivity]
        · rw [max_eq_left h]
          linarith [show (0 : ℤ) ≤ (B : ℤ) ^ j₂ by positivity]
      linarith [hlt_step (max i₁ i₂) (max j₁ j₂) hlt]
    · have hj1 : (B : ℤ) ^ j₁ ≤ (B : ℤ) ^ (max j₁ j₂) :=
        pow_le_pow_right₀ hB1.le (le_max_left j₁ j₂)
      have hj2 : (B : ℤ) ^ j₂ ≤ (B : ℤ) ^ (max j₁ j₂) :=
        pow_le_pow_right₀ hB1.le (le_max_right j₁ j₂)
      have hi_le : (B : ℤ) ^ (max i₁ i₂) ≤ (B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ := by
        rcases le_total i₁ i₂ with h | h
        · rw [max_eq_right h]
          linarith [show (0 : ℤ) ≤ (B : ℤ) ^ i₁ by positivity]
        · rw [max_eq_left h]
          linarith [show (0 : ℤ) ≤ (B : ℤ) ^ i₂ by positivity]
      linarith [hlt_step (max j₁ j₂) (max i₁ i₂) hgt]
  rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
  · rw [max_eq_right hi, max_eq_right hj] at hmax
    subst hmax
    have hi1 : (B : ℤ) ^ i₁ = (B : ℤ) ^ j₁ := by linarith
    exact Or.inl ⟨(pow_right_inj₀ (by positivity) hB1.ne').mp hi1, rfl⟩
  · rw [max_eq_right hi, max_eq_left hj] at hmax
    subst hmax
    have hi1 : (B : ℤ) ^ i₁ = (B : ℤ) ^ j₂ := by linarith
    exact Or.inr ⟨(pow_right_inj₀ (by positivity) hB1.ne').mp hi1, rfl⟩
  · rw [max_eq_left hi, max_eq_right hj] at hmax
    subst hmax
    have hi2 : (B : ℤ) ^ i₂ = (B : ℤ) ^ j₁ := by linarith
    exact Or.inr ⟨rfl, (pow_right_inj₀ (by positivity) hB1.ne').mp hi2⟩
  · rw [max_eq_left hi, max_eq_left hj] at hmax
    subst hmax
    have hi2 : (B : ℤ) ^ i₂ = (B : ℤ) ^ j₂ := by linarith
    exact Or.inl ⟨rfl, (pow_right_inj₀ (by positivity) hB1.ne').mp hi2⟩

private lemma pow_two_sub_abs_ge {B : ℕ} (hB : 8 ≤ B) {i₁ i₂ j₁ j₂ : ℕ}
    (hne : ¬ ((i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁))) :
    (B : ℤ) / 2 ≤ |(B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ - (B : ℤ) ^ j₁ - (B : ℤ) ^ j₂| := by
  have hB1 : (1 : ℤ) < (B : ℤ) := by exact_mod_cast (by omega : 1 < B)
  have hB8 : (8 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  suffices h : ∀ a₁ a₂ b₁ b₂ : ℕ,
      ¬ ((a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) →
      (max b₁ b₂ < max a₁ a₂ ∨ (max b₁ b₂ = max a₁ a₂ ∧ b₁ + b₂ ≤ a₁ + a₂)) →
      (B : ℤ) / 2 ≤ (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ - (B : ℤ) ^ b₂ by
    have hord :
        (max j₁ j₂ < max i₁ i₂ ∨ (max j₁ j₂ = max i₁ i₂ ∧ j₁ + j₂ ≤ i₁ + i₂)) ∨
        (max i₁ i₂ < max j₁ j₂ ∨ (max i₁ i₂ = max j₁ j₂ ∧ i₁ + i₂ ≤ j₁ + j₂)) := by
      omega
    rcases hord with h1 | h2
    · exact (h i₁ i₂ j₁ j₂ hne h1).trans (le_abs_self _)
    · have hne' : ¬ ((j₁ = i₁ ∧ j₂ = i₂) ∨ (j₁ = i₂ ∧ j₂ = i₁)) := fun h0 ↦
        hne (h0.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
          (fun h2 ↦ Or.inr ⟨h2.2.symm, h2.1.symm⟩))
      have h1 := h j₁ j₂ i₁ i₂ hne' h2
      have habs :
          (B : ℤ) ^ j₁ + (B : ℤ) ^ j₂ - (B : ℤ) ^ i₁ - (B : ℤ) ^ i₂ ≤
            |(B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ - (B : ℤ) ^ j₁ - (B : ℤ) ^ j₂| := by
        calc (B : ℤ) ^ j₁ + (B : ℤ) ^ j₂ - (B : ℤ) ^ i₁ - (B : ℤ) ^ i₂
            = -((B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ - (B : ℤ) ^ j₁ - (B : ℤ) ^ j₂) := by ring
          _ ≤ |(B : ℤ) ^ i₁ + (B : ℤ) ^ i₂ - (B : ℤ) ^ j₁ - (B : ℤ) ^ j₂| := neg_le_abs _
      exact h1.trans habs
  intro a₁ a₂ b₁ b₂ hne' hord
  let m := max a₁ a₂
  have hm_a : (B : ℤ) ^ m ≤ (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ := by
    rcases le_total a₁ a₂ with h | h
    · simp only [m, max_eq_right h]
      linarith [show (0 : ℤ) ≤ (B : ℤ) ^ a₁ by positivity]
    · simp only [m, max_eq_left h]
      linarith [show (0 : ℤ) ≤ (B : ℤ) ^ a₂ by positivity]
  rcases hord with hlt | ⟨heq, hsum_le⟩
  · have hm_pos : 1 ≤ m := by omega
    have hb1 : (B : ℤ) ^ b₁ ≤ (B : ℤ) ^ (m - 1) :=
      pow_le_pow_right₀ hB1.le (by omega)
    have hb2 : (B : ℤ) ^ b₂ ≤ (B : ℤ) ^ (m - 1) :=
      pow_le_pow_right₀ hB1.le (by omega)
    have hm_eq : (B : ℤ) ^ m = (B : ℤ) * (B : ℤ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpow_ge1 : (1 : ℤ) ≤ (B : ℤ) ^ (m - 1) := one_le_pow₀ hB1.le
    have hdiv : (B : ℤ) / 2 ≤ (B : ℤ) - 2 := by omega
    have hmul_ge : (B : ℤ) - 2 ≤ ((B : ℤ) - 2) * (B : ℤ) ^ (m - 1) := by nlinarith
    linarith
  · have hge_diff : ∀ u v : ℕ, u ≠ v → (B : ℤ) - 1 ≤ |(B : ℤ) ^ u - (B : ℤ) ^ v| := by
      intro u v huv
      suffices hlt_diff : ∀ p q : ℕ, p < q → (B : ℤ) - 1 ≤ (B : ℤ) ^ q - (B : ℤ) ^ p by
        rcases lt_or_gt_of_ne huv with hpq | hqp
        · exact (hlt_diff u v hpq).trans (by
            calc (B : ℤ) ^ v - (B : ℤ) ^ u = -((B : ℤ) ^ u - (B : ℤ) ^ v) := by ring
              _ ≤ |(B : ℤ) ^ u - (B : ℤ) ^ v| := neg_le_abs _)
        · exact (hlt_diff v u hqp).trans (le_abs_self _)
      intro p q hpq
      have hq1 : (B : ℤ) ^ (p + 1) ≤ (B : ℤ) ^ q := pow_le_pow_right₀ hB1.le (by omega)
      have hp_ge1 : (1 : ℤ) ≤ (B : ℤ) ^ p := one_le_pow₀ hB1.le
      rw [pow_succ'] at hq1
      nlinarith
    have habs_other :
        (B : ℤ) - 1 ≤ |(B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ - (B : ℤ) ^ b₂| := by
      rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
      · have ha2 : a₂ = b₂ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_right ha, max_eq_right hb] at this
        subst ha2
        have ha1b1 : a₁ ≠ b₁ := fun h ↦ hne' (Or.inl ⟨h, rfl⟩)
        have heq2 : (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ - (B : ℤ) ^ a₂ =
            (B : ℤ) ^ a₁ - (B : ℤ) ^ b₁ := by ring
        rw [heq2]
        exact hge_diff a₁ b₁ ha1b1
      · have ha2 : a₂ = b₁ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_right ha, max_eq_left hb] at this
        subst ha2
        have ha1b2 : a₁ ≠ b₂ := fun h ↦ hne' (Or.inr ⟨h, rfl⟩)
        have heq2 : (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ a₂ - (B : ℤ) ^ b₂ =
            (B : ℤ) ^ a₁ - (B : ℤ) ^ b₂ := by ring
        rw [heq2]
        exact hge_diff a₁ b₂ ha1b2
      · have ha1 : a₁ = b₂ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_left ha, max_eq_right hb] at this
        subst ha1
        have ha2b1 : a₂ ≠ b₁ := fun h ↦ hne' (Or.inr ⟨rfl, h⟩)
        have heq2 : (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ - (B : ℤ) ^ a₁ =
            (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ := by ring
        rw [heq2]
        exact hge_diff a₂ b₁ ha2b1
      · have ha1 : a₁ = b₁ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_left ha, max_eq_left hb] at this
        subst ha1
        have ha2b2 : a₂ ≠ b₂ := fun h ↦ hne' (Or.inl ⟨rfl, h⟩)
        have heq2 : (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ a₁ - (B : ℤ) ^ b₂ =
            (B : ℤ) ^ a₂ - (B : ℤ) ^ b₂ := by ring
        rw [heq2]
        exact hge_diff a₂ b₂ ha2b2
    have hnonneg :
        0 ≤ (B : ℤ) ^ a₁ + (B : ℤ) ^ a₂ - (B : ℤ) ^ b₁ - (B : ℤ) ^ b₂ := by
      rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
      · have ha2 : a₂ = b₂ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_right ha, max_eq_right hb] at this
        have hle1 : b₁ ≤ a₁ := by omega
        have h1 : (B : ℤ) ^ b₁ ≤ (B : ℤ) ^ a₁ := pow_le_pow_right₀ hB1.le hle1
        rw [ha2] at *
        linarith
      · have ha2 : a₂ = b₁ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_right ha, max_eq_left hb] at this
        have hle1 : b₂ ≤ a₁ := by omega
        have h1 : (B : ℤ) ^ b₂ ≤ (B : ℤ) ^ a₁ := pow_le_pow_right₀ hB1.le hle1
        rw [ha2] at *
        linarith
      · have ha1 : a₁ = b₂ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_left ha, max_eq_right hb] at this
        have hle1 : b₁ ≤ a₂ := by omega
        have h1 : (B : ℤ) ^ b₁ ≤ (B : ℤ) ^ a₂ := pow_le_pow_right₀ hB1.le hle1
        rw [ha1] at *
        linarith
      · have ha1 : a₁ = b₁ := by
          have : max a₁ a₂ = max b₁ b₂ := heq.symm
          rwa [max_eq_left ha, max_eq_left hb] at this
        have hle1 : b₂ ≤ a₂ := by omega
        have h1 : (B : ℤ) ^ b₂ ≤ (B : ℤ) ^ a₂ := pow_le_pow_right₀ hB1.le hle1
        rw [ha1] at *
        linarith
    rw [abs_of_nonneg hnonneg] at habs_other
    omega

/-- Disjointness of $(2P - 2P)$ and $(2\Lambda - 2\Lambda)$ outside $\{0\}$ for $P = [1, n]$ and
$\Lambda = \{B^i : i < M\}$ with $B = 4n + 4$. -/
theorem powSidonSet_two_sub_eq_zero {n M : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ q₁ q₂ : ℤ} (hp₁ : p₁ ∈ Finset.Icc (1 : ℤ) n) (hp₂ : p₂ ∈ Finset.Icc (1 : ℤ) n)
    (hq₁ : q₁ ∈ Finset.Icc (1 : ℤ) n) (hq₂ : q₂ ∈ Finset.Icc (1 : ℤ) n)
    {x₁ x₂ y₁ y₂ : ℤ}
    (hx₁ : x₁ ∈ powSidonSet (4 * n + 4) M) (hx₂ : x₂ ∈ powSidonSet (4 * n + 4) M)
    (hy₁ : y₁ ∈ powSidonSet (4 * n + 4) M) (hy₂ : y₂ ∈ powSidonSet (4 * n + 4) M)
    (heq : (p₁ + p₂) - (q₁ + q₂) = (x₁ + x₂) - (y₁ + y₂)) :
    (x₁ + x₂) - (y₁ + y₂) = 0 := by
  rw [Finset.mem_Icc] at hp₁ hp₂ hq₁ hq₂
  rw [powSidonSet, Finset.mem_image] at hx₁ hx₂ hy₁ hy₂
  rcases hx₁ with ⟨i₁, _, rfl⟩
  rcases hx₂ with ⟨i₂, _, rfl⟩
  rcases hy₁ with ⟨j₁, _, rfl⟩
  rcases hy₂ with ⟨j₂, _, rfl⟩
  by_cases hpair : (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  · have hge := pow_two_sub_abs_ge (B := 4 * n + 4) (by omega) hpair
    have hle : |(p₁ + p₂) - (q₁ + q₂)| < ((4 * n + 4 : ℕ) : ℤ) / 2 := by
      rw [abs_lt]
      push_cast
      omega
    push_cast at heq hge hle
    have hge' :
        (4 * (n : ℤ) + 4) / 2 ≤ |(p₁ + p₂) - (q₁ + q₂)| := by
      have hring :
          (4 * (n : ℤ) + 4) ^ i₁ + (4 * (n : ℤ) + 4) ^ i₂ -
            (4 * (n : ℤ) + 4) ^ j₁ - (4 * (n : ℤ) + 4) ^ j₂ = (p₁ + p₂) - (q₁ + q₂) := by
        linarith
      rwa [hring] at hge
    linarith

private lemma card_sub_powSidonSet {B M : ℕ} (hB : 3 ≤ B) (hM1 : 1 ≤ M) :
    (powSidonSet B M - powSidonSet B M).card = M ^ 2 - M + 1 := by
  let Λ := powSidonSet B M
  let offDiag := (Finset.range M ×ˢ Finset.range M).filter fun ij : ℕ × ℕ ↦ ij.1 ≠ ij.2
  have hsplit : Λ - Λ = insert 0 (offDiag.image fun ij ↦ (B : ℤ) ^ ij.1 - (B : ℤ) ^ ij.2) := by
    ext z
    simp only [Finset.mem_sub, Λ, powSidonSet, Finset.mem_image, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_product, offDiag]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      by_cases hij : i = j
      · left; subst hij; ring
      · right; exact ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    · rintro (rfl | ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, _⟩, rfl⟩)
      · exact ⟨(B : ℤ) ^ 0, ⟨0, Finset.mem_range.mpr hM1, rfl⟩,
          (B : ℤ) ^ 0, ⟨0, Finset.mem_range.mpr hM1, rfl⟩, sub_self _⟩
      · exact ⟨(B : ℤ) ^ i, ⟨i, hi, rfl⟩, (B : ℤ) ^ j, ⟨j, hj, rfl⟩, rfl⟩
  have h0_not_mem : (0 : ℤ) ∉ offDiag.image fun ij ↦ (B : ℤ) ^ ij.1 - (B : ℤ) ^ ij.2 := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, offDiag, not_exists,
      not_and]
    rintro ij ⟨_, hne⟩ hzero
    have heq : (B : ℤ) ^ ij.1 = (B : ℤ) ^ ij.2 := sub_eq_zero.mp hzero
    have hB1 : (1 : ℤ) < (B : ℤ) := by exact_mod_cast (by omega : 1 < B)
    exact hne ((pow_right_inj₀ (by positivity) hB1.ne').mp heq)
  have hinj :
      Set.InjOn (fun ij : ℕ × ℕ ↦ (B : ℤ) ^ ij.1 - (B : ℤ) ^ ij.2) (offDiag : Set (ℕ × ℕ)) := by
    intro ij₁ hij₁ ij₂ hij₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, offDiag] at hij₁ hij₂
    have hsum : (B : ℤ) ^ ij₁.1 + (B : ℤ) ^ ij₂.2 = (B : ℤ) ^ ij₂.1 + (B : ℤ) ^ ij₁.2 := by
      linarith
    rcases pow_two_sum_eq_imp hB hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2.symm
    · exact absurd h1 hij₁.2
  have hoff_card : offDiag.card = M * (M - 1) := by
    have hdiag :
        ((Finset.range M ×ˢ Finset.range M).filter fun ij : ℕ × ℕ ↦ ij.1 = ij.2).card = M := by
      have : ((Finset.range M ×ˢ Finset.range M).filter fun ij : ℕ × ℕ ↦ ij.1 = ij.2) =
          (Finset.range M).image fun i ↦ (i, i) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨i, hi, rfl, rfl⟩
        · rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨hm, hm⟩, rfl⟩
      rw [this, Finset.card_image_of_injOn (fun a _ b _ h ↦ (Prod.mk.injEq ..).mp h |>.1),
        Finset.card_range]
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.range M ×ˢ Finset.range M) (p := fun ij : ℕ × ℕ ↦ ij.1 = ij.2)
    rw [Finset.card_product, Finset.card_range, hdiag] at htot
    change M + offDiag.card = M * M at htot
    zify [hM1] at htot ⊢
    linarith
  rw [hsplit, Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injOn hinj, hoff_card]
  have hMle : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
  zify [hM1, hMle]
  ring

private lemma card_Icc_sub_Icc {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc (1 : ℤ) n - Finset.Icc (1 : ℤ) n).card = 2 * n - 1 := by
  have heq : Finset.Icc (1 : ℤ) n - Finset.Icc (1 : ℤ) n =
      Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) := by
    ext z
    simp only [Finset.mem_sub, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      omega
    · intro hz
      by_cases hz0 : 0 ≤ z
      · exact ⟨1 + z, ⟨by omega, by omega⟩, 1, ⟨by omega, by omega⟩, by ring⟩
      · exact ⟨1, ⟨by omega, by omega⟩, 1 - z, ⟨by omega, by omega⟩, by ring⟩
  rw [heq, Int.card_Icc]
  omega

private lemma repCount_Icc_eq {n : ℕ} {z : ℤ}
    (hz : z ∈ Finset.Icc (1 : ℤ) n - Finset.Icc (1 : ℤ) n) :
    repCount (Finset.Icc (1 : ℤ) n) z = n - z.natAbs := by
  rw [repCount_eq_card_filter]
  rw [Finset.mem_sub] at hz
  rcases hz with ⟨a₀, ha₀, b₀, hb₀, rfl⟩
  rw [Finset.mem_Icc] at ha₀ hb₀
  by_cases hab : b₀ ≤ a₀
  · have heq :
        ((Finset.Icc (1 : ℤ) n).filter fun a ↦ a - (a₀ - b₀) ∈ Finset.Icc (1 : ℤ) n) =
          Finset.Icc (1 + (a₀ - b₀)) n := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq, Int.card_Icc]
    omega
  · have heq :
        ((Finset.Icc (1 : ℤ) n).filter fun a ↦ a - (a₀ - b₀) ∈ Finset.Icc (1 : ℤ) n) =
          Finset.Icc 1 (n + (a₀ - b₀)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq, Int.card_Icc]
    omega

private lemma claim_measure0_real_bound {ε n M xAA xGD xGO : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn_ge : 1 / ε + 2 ≤ n) (hM_gt : Real.sqrt (2 / ε) + 1 < M)
    (hn3 : 3 ≤ n) (hM2 : 2 ≤ M)
    (hAA_real : xAA = (2 * n - 1) * (M ^ 2 - M + 1))
    (hdiag_real : xGD ≤ 2 * n - 1)
    (hoff_le : xGO ≤ (M ^ 2 - M) * (2 * ε * n + 1)) :
    xGD + xGO ≤ 2 * ε * xAA := by
  have hM_sq : 2 / ε ≤ M ^ 2 - M + 1 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
    have hsq : 2 / ε ≤ (M - 1) ^ 2 := by
      calc 2 / ε = Real.sqrt (2 / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (M - 1) ^ 2 := by nlinarith
    nlinarith
  have hn_eps : 2 * (ε + 1) ≤ ε * (2 * n - 1) := by
    have h1 : 1 ≤ ε * (n - 2) := by
      have : 1 / ε ≤ n - 2 := by linarith
      calc 1 = ε * (1 / ε) := by field_simp
        _ ≤ ε * (n - 2) := mul_le_mul_of_nonneg_left this hε0.le
    linarith
  have h2 : 2 ≤ ε * (M ^ 2 - M + 1) := by
    calc 2 = ε * (2 / ε) := by field_simp
      _ ≤ ε * (M ^ 2 - M + 1) := mul_le_mul_of_nonneg_left hM_sq hε0.le
  have hΛ_pos : 0 < M ^ 2 - M + 1 := by nlinarith
  have hn_pos : 0 < 2 * n - 1 := by linarith
  have hterm1 : (ε + 1) * (M ^ 2 - M + 1) ≤ (1 / 2 : ℝ) * ε * xAA := by
    rw [hAA_real]
    have : 2 * (ε + 1) * (M ^ 2 - M + 1) ≤ ε * (2 * n - 1) * (M ^ 2 - M + 1) :=
      mul_le_mul_of_nonneg_right hn_eps hΛ_pos.le
    linarith
  have hterm2 : 2 * n * (1 - ε) - 2 ≤ (1 / 2 : ℝ) * ε * xAA := by
    rw [hAA_real]
    have hlt : 2 * n * (1 - ε) - 2 ≤ 2 * n - 1 := by nlinarith
    have hmul : (2 * n - 1) * 2 ≤ (2 * n - 1) * (ε * (M ^ 2 - M + 1)) :=
      mul_le_mul_of_nonneg_left h2 hn_pos.le
    linarith
  calc xGD + xGO
      ≤ (2 * n - 1) + (M ^ 2 - M) * (2 * ε * n + 1) := by linarith
    _ = ε * ((2 * n - 1) * (M ^ 2 - M + 1)) +
          (ε + 1) * (M ^ 2 - M + 1) + (2 * n * (1 - ε) - 2) := by ring
    _ = ε * xAA + (ε + 1) * (M ^ 2 - M + 1) + (2 * n * (1 - ε) - 2) := by rw [hAA_real]
    _ ≤ ε * xAA + (1 / 2 : ℝ) * ε * xAA + (1 / 2 : ℝ) * ε * xAA := by linarith
    _ = 2 * ε * xAA := by ring

private lemma claim_measure0_of_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n M : ℕ}
    (hn_ge : 1 / ε + 2 ≤ (n : ℝ)) (hM_gt : Real.sqrt (2 / ε) + 1 < (M : ℝ))
    (hn3 : 3 ≤ n) (hM2 : 2 ≤ M) (A : Finset ℤ)
    (hA_def : A = Finset.Icc (1 : ℤ) n + powSidonSet (4 * n + 4) M) :
    A.Nonempty ∧
      (((A - A).filter fun d ↦
          (1 - ε) * (2 * (A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) ≤ (repCount A d : ℝ)).card : ℝ) ≤
        2 * ε * ((A - A).card : ℝ) := by
  set P : Finset ℤ := Finset.Icc (1 : ℤ) n
  set Λ : Finset ℤ := powSidonSet (4 * n + 4) M
  have hP_card : P.card = n := by
    rw [Int.card_Icc]
    omega
  have hΛ_card : Λ.card = M := card_powSidonSet (by omega) M
  have hP_nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  have hΛ_nonempty : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hA_nonempty : A.Nonempty := hA_def ▸ hP_nonempty.add hΛ_nonempty
  have hA_inj :
      Set.InjOn (fun pl : ℤ × ℤ ↦ pl.1 + pl.2)
        ((P ×ˢ Λ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨p₁, x₁⟩ h1 ⟨p₂, x₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hdiff : (p₁ + p₁) - (p₂ + p₂) = (x₂ + x₂) - (x₁ + x₁) := by linarith
    have hx_eq :=
      powSidonSet_two_sub_eq_zero (by omega) h1.1 h1.1 h2.1 h2.1 h2.2 h2.2 h1.2 h1.2 hdiff
    have hx12 : x₁ = x₂ := by linarith
    exact Prod.ext (by linarith) hx12
  have hA_image : A = (P ×ˢ Λ).image fun pl : ℤ × ℤ ↦ pl.1 + pl.2 := by
    ext z
    simp only [hA_def, P, Λ, Finset.mem_add, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨(p, x), ⟨hp, hx⟩, rfl⟩
    · rintro ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩
  have hA_card : A.card = n * M := by
    rw [hA_image, Finset.card_image_of_injOn hA_inj, Finset.card_product, hP_card, hΛ_card]
  have hAA_eq : A - A = (P - P) + (Λ - Λ) := by
    ext d
    simp only [hA_def, P, Λ, Finset.mem_sub, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨p₁, hp₁, x₁, hx₁, rfl⟩, _, ⟨p₂, hp₂, x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨p₁ - p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, x₁ - x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, _, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨p₁ + x₁, ⟨p₁, hp₁, x₁, hx₁, rfl⟩, p₂ + x₂, ⟨p₂, hp₂, x₂, hx₂, rfl⟩, by ring⟩
  have hAA_inj :
      Set.InjOn (fun uv : ℤ × ℤ ↦ uv.1 + uv.2)
        (((P - P) ×ˢ (Λ - Λ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_sub, Finset.mem_sub] at h1 h2
    rcases h1 with ⟨⟨p₁, hp₁, q₁, hq₁, rfl⟩, ⟨x₁, hx₁, y₁, hy₁, rfl⟩⟩
    rcases h2 with ⟨⟨p₂, hp₂, q₂, hq₂, rfl⟩, ⟨x₂, hx₂, y₂, hy₂, rfl⟩⟩
    have hdiff : (p₁ + q₂) - (q₁ + p₂) = (x₂ + y₁) - (y₂ + x₁) := by linarith
    have hv_eq := powSidonSet_two_sub_eq_zero (by omega) hp₁ hq₂ hq₁ hp₂ hx₂ hy₁ hy₂ hx₁ hdiff
    have hv12 : x₁ - y₁ = x₂ - y₂ := by linarith
    exact Prod.ext (by linarith) hv12
  have hAA_image : A - A = ((P - P) ×ˢ (Λ - Λ)).image fun uv : ℤ × ℤ ↦ uv.1 + uv.2 := by
    ext d
    simp only [hAA_eq, Finset.mem_add, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  have hPP_card : (P - P).card = 2 * n - 1 := card_Icc_sub_Icc (by omega)
  have hΛΛ_card : (Λ - Λ).card = M ^ 2 - M + 1 := card_sub_powSidonSet (by omega) (by omega)
  have hAA_card : (A - A).card = (2 * n - 1) * (M ^ 2 - M + 1) := by
    rw [hAA_image, Finset.card_image_of_injOn hAA_inj, Finset.card_product, hPP_card, hΛΛ_card]
  have hrep_off : ∀ {u v : ℤ}, u ∈ P - P → v ∈ (Λ - Λ).erase 0 →
      repCount A (u + v) = repCount P u := by
    intro u v hu hv
    rw [repCount_eq_card_filter, repCount_eq_card_filter]
    rw [Finset.mem_erase, Finset.mem_sub] at hv
    rcases hv with ⟨hv0, ⟨x₁, hx₁, y₁, hy₁, rfl⟩⟩
    rw [Finset.mem_sub] at hu
    rcases hu with ⟨p₁, hp₁, q₁, hq₁, rfl⟩
    refine Finset.card_bij (fun a _ ↦ a - x₁) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨haA, hadA⟩
      rw [hA_def] at haA hadA
      rw [Finset.mem_add] at haA hadA
      rcases haA with ⟨p, hp, x, hx, rfl⟩
      rcases hadA with ⟨p', hp', y', hy', hp'y'⟩
      have hdiff : (p₁ + p') - (q₁ + p) = (x + y₁) - (x₁ + y') := by linarith
      have hlam := powSidonSet_two_sub_eq_zero (by omega) hp₁ hp' hq₁ hp hx hy₁ hx₁ hy' hdiff
      have hxx1 : x = x₁ := by
        have hsum : x + y₁ = x₁ + y' := by linarith
        dsimp only [Λ] at hx hx₁ hy₁ hy'
        rw [powSidonSet, Finset.mem_image] at hx hx₁ hy₁ hy'
        rcases hx with ⟨ix, _, rfl⟩
        rcases hx₁ with ⟨ix₁, _, rfl⟩
        rcases hy₁ with ⟨iy₁, _, rfl⟩
        rcases hy' with ⟨iy', _, rfl⟩
        rcases pow_two_sum_eq_imp (by omega) hsum with ⟨h1, _⟩ | ⟨rfl, rfl⟩
        · rw [h1]
        · exact absurd (sub_self _) hv0
      subst hxx1
      have hp_eq : p' = p - (p₁ - q₁) := by linarith
      rw [Finset.mem_filter]
      refine ⟨by simpa using hp, ?_⟩
      have hsub_eq : p + x - x - (p₁ - q₁) = p' := by linarith
      rwa [hsub_eq]
    · intro a₁ _ a₂ _ h
      exact sub_left_inj.mp h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨p + x₁, Finset.mem_filter.mpr ⟨?_, ?_⟩, add_sub_cancel_right p x₁⟩
      · rw [hA_def]
        exact Finset.add_mem_add hp.1 hx₁
      · rw [hA_def]
        have heq : (p + x₁) - ((p₁ - q₁) + (x₁ - y₁)) = (p - (p₁ - q₁)) + y₁ := by ring
        rw [heq]
        exact Finset.add_mem_add hp.2 hy₁
  set thresh : ℝ := (1 - ε) * (2 * (A.card : ℝ) ^ 2 / ((A - A).card : ℝ))
  have hMle : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
  have hΛΛ_real : ((Λ - Λ).card : ℝ) = (M : ℝ) ^ 2 - (M : ℝ) + 1 := by
    rw [hΛΛ_card, Nat.cast_add, Nat.cast_sub hMle, Nat.cast_pow, Nat.cast_one]
  have hAA_real : ((A - A).card : ℝ) = (2 * (n : ℝ) - 1) * ((M : ℝ) ^ 2 - (M : ℝ) + 1) := by
    rw [hAA_card, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, ← hΛΛ_card, hΛΛ_real]
  have hA_real : (A.card : ℝ) = (n : ℝ) * (M : ℝ) := by
    rw [hA_card, Nat.cast_mul]
  have hthresh_gt : (1 - ε) * (n : ℝ) < thresh := by
    have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by
      rw [hAA_real]
      nlinarith
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    dsimp only [thresh]
    rw [mul_lt_mul_iff_right₀ h1ε_pos, lt_div_iff₀ hAA_pos, hA_real, hAA_real]
    nlinarith
  set good : Finset ℤ := (A - A).filter fun d ↦ thresh ≤ (repCount A d : ℝ)
  set goodDiag : Finset ℤ := good.filter fun d ↦ d ∈ P - P
  set goodOff : Finset ℤ := good.filter fun d ↦ d ∉ P - P
  have hgood_split : good.card = goodDiag.card + goodOff.card :=
    (Finset.card_filter_add_card_filter_not (p := fun d ↦ d ∈ P - P)).symm
  have hdiag_le : goodDiag.card ≤ 2 * n - 1 := by
    have hsub : goodDiag ⊆ P - P := fun d hd ↦ (Finset.mem_filter.mp hd).2
    exact (Finset.card_le_card hsub).trans hPP_card.le
  set smallU : Finset ℤ := (P - P).filter fun u ↦ (u.natAbs : ℝ) < ε * (n : ℝ)
  have hsmallU_le : (smallU.card : ℝ) ≤ 2 * ε * (n : ℝ) + 1 := by
    let k : ℕ := ⌊ε * (n : ℝ)⌋₊
    have hsub : smallU ⊆ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_Icc]
      have hnat : u.natAbs ≤ k := Nat.le_floor (by
        have : (u.natAbs : ℝ) ≤ ε * (n : ℝ) := hu.2.le
        exact_mod_cast this)
      omega
    have hcard_le : smallU.card ≤ 2 * k + 1 := by
      calc smallU.card ≤ (Finset.Icc (-(k : ℤ)) (k : ℤ)).card := Finset.card_le_card hsub
        _ = 2 * k + 1 := by rw [Int.card_Icc]; omega
    have hk_le : (k : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    have hcast : (smallU.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  have hoff_sub : goodOff ⊆ (smallU ×ˢ (Λ - Λ).erase 0).image fun uv : ℤ × ℤ ↦ uv.1 + uv.2 := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_filter] at hd
    rcases hd with ⟨⟨hdAA, hd_thresh⟩, hd_notPP⟩
    rw [hAA_eq, Finset.mem_add] at hdAA
    rcases hdAA with ⟨u, hu, v, hv, rfl⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [add_zero] at hd_notPP
      exact hd_notPP hu
    have hv_erase : v ∈ (Λ - Λ).erase 0 := Finset.mem_erase.mpr ⟨hv0, hv⟩
    rw [hrep_off hu hv_erase, repCount_Icc_eq hu] at hd_thresh
    have hu_le_n : u.natAbs ≤ n := by
      rw [Finset.mem_sub] at hu
      rcases hu with ⟨a, ha, b, hb, rfl⟩
      rw [Finset.mem_Icc] at ha hb
      omega
    have hcast_rep : ((n - u.natAbs : ℕ) : ℝ) = (n : ℝ) - (u.natAbs : ℝ) :=
      Nat.cast_sub hu_le_n
    rw [hcast_rep] at hd_thresh
    have hu_abs : (u.natAbs : ℝ) < ε * (n : ℝ) := by linarith
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hu_abs⟩, hv_erase⟩, rfl⟩
  have hoff_le : (goodOff.card : ℝ) ≤ ((M : ℝ) ^ 2 - (M : ℝ)) * (2 * ε * (n : ℝ) + 1) := by
    have hcard1 : goodOff.card ≤ smallU.card * ((Λ - Λ).erase 0).card := by
      calc goodOff.card
          ≤ ((smallU ×ˢ (Λ - Λ).erase 0).image fun uv : ℤ × ℤ ↦ uv.1 + uv.2).card :=
            Finset.card_le_card hoff_sub
        _ ≤ (smallU ×ˢ (Λ - Λ).erase 0).card := Finset.card_image_le
        _ = smallU.card * ((Λ - Λ).erase 0).card := Finset.card_product _ _
    have herase : ((Λ - Λ).erase 0).card = M ^ 2 - M := by
      have h0 : (0 : ℤ) ∈ Λ - Λ := by
        rcases hΛ_nonempty with ⟨x, hx⟩
        simpa using Finset.sub_mem_sub hx hx
      rw [Finset.card_erase_of_mem h0, hΛΛ_card]
      omega
    rw [herase] at hcard1
    have hMdiff : ((M ^ 2 - M : ℕ) : ℝ) = (M : ℝ) ^ 2 - (M : ℝ) := by
      rw [Nat.cast_sub hMle, Nat.cast_pow]
    have hcast : (goodOff.card : ℝ) ≤ (smallU.card : ℝ) * ((M : ℝ) ^ 2 - (M : ℝ)) := by
      rw [← hMdiff]
      exact_mod_cast hcard1
    calc (goodOff.card : ℝ) ≤ (smallU.card : ℝ) * ((M : ℝ) ^ 2 - (M : ℝ)) := hcast
      _ ≤ (2 * ε * (n : ℝ) + 1) * ((M : ℝ) ^ 2 - (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hsmallU_le (by
            have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
            nlinarith)
      _ = ((M : ℝ) ^ 2 - (M : ℝ)) * (2 * ε * (n : ℝ) + 1) := by ring
  refine ⟨hA_nonempty, ?_⟩
  have hdiag_real : (goodDiag.card : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have h1 : (goodDiag.card : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hdiag_le
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
    exact h1
  have hgood_real : (good.card : ℝ) = (goodDiag.card : ℝ) + (goodOff.card : ℝ) := by
    exact_mod_cast hgood_split
  rw [hgood_real]
  exact claim_measure0_real_bound hε0 hε1 hn_ge hM_gt (by exact_mod_cast hn3)
    (by exact_mod_cast hM2) hAA_real hdiag_real hoff_le

/-- **Claim 1 (`\label{m:measure0}`, `\label{e:measure0}`):**
For any $\varepsilon \in (0, 1)$, there exists a finite nonempty set $A \subset \mathbb{Z}$ such
that the number of elements $d \in A - A$ with $r_A(d) \ge (1 - \varepsilon)\frac{2|A|^2}{|A - A|}$
is at most $2\varepsilon |A - A|$. -/
theorem claim_measure0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A : Finset ℤ, A.Nonempty ∧
      (((A - A).filter fun d ↦
          (1 - ε) * (2 * (A.card : ℝ) ^ 2 / ((A - A).card : ℝ)) ≤ (repCount A d : ℝ)).card : ℝ) ≤
        2 * ε * ((A - A).card : ℝ) := by
  let n : ℕ := ⌈1 / ε⌉₊ + 2
  let M : ℕ := ⌊Real.sqrt (2 / ε)⌋₊ + 2
  have hn_ge : 1 / ε + 2 ≤ (n : ℝ) := by
    have : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [n]
    linarith
  have hM_gt : Real.sqrt (2 / ε) + 1 < (M : ℝ) := by
    have : Real.sqrt (2 / ε) < (⌊Real.sqrt (2 / ε)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast [M]
    linarith
  have hn3 : 3 ≤ n := by
    have : (1 : ℝ) < 1 / ε := one_lt_one_div hε0 hε1
    have : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  have hM2 : 2 ≤ M := by omega
  exact ⟨_, claim_measure0_of_params hε0 hε1 hn_ge hM_gt hn3 hM2 _ rfl⟩

end SidonConstruction

end Papers.arxiv_2210_09614
